const express=require('express'),fs=require('fs'),crypto=require('crypto'),bcrypt=require('bcryptjs'),jwt=require('jsonwebtoken');
const PAYSTACK_SECRET=(process.env.PAYSTACK_SECRET||'').replace(/\s+/g,'').replace(/^["']|["']$/g,''),JWT_SECRET=process.env.JWT_SECRET||crypto.randomBytes(32).toString('hex'),BASE_URL=process.env.BASE_URL||process.env.RENDER_EXTERNAL_URL||'http://localhost:3000',PORT=process.env.PORT||3000;
const PRICE=+(process.env.PRICE_KOBO||300000),FREE=6,MIN_WORDS=30000,CREATOR_SHARE=30;
if(!PAYSTACK_SECRET)console.warn('PAYSTACK_SECRET not set: payments are disabled');if(!process.env.JWT_SECRET)console.warn('JWT_SECRET not set: logins reset on every restart');
// NOTE: JSON file store for simplicity. Move to Postgres before real scale.
const DB=process.env.DB_PATH||'data.json',DBURL=process.env.DATABASE_URL;
let db=fs.existsSync(DB)?JSON.parse(fs.readFileSync(DB)):{users:[],novels:[],purchases:[]};
let pool=null,timer=null;
const flush=async()=>{timer=null;if(!pool)return fs.writeFileSync(DB,JSON.stringify(db));try{await pool.query('insert into kv(k,v) values($1,$2) on conflict (k) do update set v=excluded.v',['db',JSON.stringify(db)])}catch(e){console.error('DB save failed',e.message)}};
const save=()=>{if(!pool)return flush();if(!timer)timer=setTimeout(flush,300)};
let dbInfo={db:false,dbHost:null,dbError:null};
async function init(){if(!DBURL){console.warn('DATABASE_URL not set: data is kept in a local file and is LOST on restart');dbInfo.dbError='DATABASE_URL not set';return}
 let u=DBURL.replace(/\s+/g,'');const m=u.match(/postgres(?:ql)?:\/\/.*/i);if(m)u=m[0];
 let host;try{host=new URL(u).hostname}catch(e){dbInfo.dbError='DATABASE_URL is not a valid link';console.error(dbInfo.dbError);return}
 dbInfo.dbHost=host;console.log('Database host: '+host);
 try{const{Pool}=require('pg');const p=new Pool({connectionString:u,ssl:{rejectUnauthorized:false},connectionTimeoutMillis:10000});
  await p.query('create table if not exists kv(k text primary key, v jsonb not null)');
  const r=await p.query('select v from kv where k=$1',['db']);pool=p;if(r.rows[0])db=r.rows[0].v;else await flush();dbInfo.db=true}
 catch(e){dbInfo.dbError=e.message;console.error('Database connection failed, running WITHOUT saving:',e.message)}}
process.on('SIGTERM',async()=>{if(timer)clearTimeout(timer);await flush();process.exit(0)});
const ps=(p,m='GET',b)=>/^pk_/.test(PAYSTACK_SECRET)?Promise.resolve({status:false,message:'PAYSTACK_SECRET contains the PUBLIC key (pk_). Use the SECRET key that starts with sk_'}):!PAYSTACK_SECRET?Promise.resolve({status:false,message:'Payments are not set up yet (PAYSTACK_SECRET is missing)'}):fetch('https://api.paystack.co'+p,{method:m,headers:{Authorization:'Bearer '+PAYSTACK_SECRET,'Content-Type':'application/json'},body:b?JSON.stringify(b):undefined}).then(r=>r.json());
const app=express();app.use(express.json({limit:'12mb',verify:(q,s,buf)=>q.raw=buf}));
const wrap=f=>(q,s)=>Promise.resolve(f(q,s)).catch(e=>{console.error(e);s.status(500).json({error:'Server error'})});
const auth=(q,s,n)=>{try{q.uid=jwt.verify((q.headers.authorization||'').slice(7),JWT_SECRET).id;q.user=db.users.find(u=>u.id===q.uid);if(!q.user)throw 0;if(!q.user.seen||Date.now()-q.user.seen>36e5){q.user.seen=Date.now();save()}n()}catch{s.status(401).json({error:'Please log in'})}};
const optAuth=(q,s,n)=>{try{q.uid=jwt.verify((q.headers.authorization||'').slice(7),JWT_SECRET).id}catch{}n()};
const tok=u=>({token:jwt.sign({id:u.id},JWT_SECRET,{expiresIn:'60d'}),user:{id:u.id,name:u.name,email:u.email,payout:!!u.sub}});
const has=(uid,nv,pre)=>uid&&((!pre&&(nv.owner===uid||isAdminId(uid)))||db.purchases.some(p=>p.userId===uid&&p.novelId===nv.id));
const ADS=process.env.ADS_ENABLED==='true',AD_SECONDS=Math.max(5,+(process.env.AD_SECONDS||50)),AD_DAILY=30,usedAd=new Set();
const adList=(uid,nid)=>uid?(db.adUnlocks||[]).filter(a=>a.userId===uid&&a.novelId===nid).map(a=>a.ch):[];
const adNext=(uid,n)=>{const got=new Set(adList(uid,n.id));for(let i=FREE;i<n.chapters.length;i++)if(!got.has(i))return i;return -1};
const ADMIN=(process.env.ADMIN_EMAIL||'').trim().toLowerCase(),EDIT_FEE=+(process.env.EDIT_FEE_KOBO||50000);
const isAdmin=u=>!!u&&!!ADMIN&&u.email===ADMIN;
const isAdminId=id=>!!id&&isAdmin(db.users.find(u=>u.id===id));
const st=n=>n.status||'approved';
const canSee=(uid,n)=>st(n)==='approved'||n.owner===uid||isAdminId(uid);
const words=t=>(t.trim().match(/\S+/g)||[]).length;
function split(t){const m=[...t.matchAll(/^\s*chapter\s+\d+[^\n]*$/gim)];
 if(m.length>=2)return m.map((a,i)=>({t:a[0].trim(),x:t.slice(a.index+a[0].length,m[i+1]?m[i+1].index:undefined).trim()}));
 const w=t.trim().split(/\s+/),o=[];for(let i=0;i<w.length;i+=1500)o.push({t:'Chapter '+(o.length+1),x:w.slice(i,i+1500).join(' ')});return o}
const pub=n=>({id:n.id,title:n.title,author:n.author,genre:n.genre,desc:n.desc,chapters:n.chapters.length,completed:!!n.completed,status:st(n),note:n.note||''});
function grant(ref,userId,novelId,amount){if(db.purchases.some(p=>p.ref===ref))return;db.purchases.push({ref,userId,novelId,amount,at:Date.now()});save()}

function settle(d){const m=d.metadata||{};
 if(m.type==='edit'){const n=db.novels.find(x=>x.id===m.novelId);if(!n||n.owner!==m.userId||d.amount<EDIT_FEE)return false;
  const paid=db.editPaid=db.editPaid||[];if(!paid.includes(d.reference)){paid.push(d.reference);n.status='editing';save()}return{novelId:n.id,type:'edit'}}
 if(m.novelId&&m.userId&&d.amount>=PRICE){grant(d.reference,m.userId,m.novelId,d.amount);return{novelId:m.novelId,type:'unlock'}}return false}
app.post('/api/register',wrap(async(q,s)=>{const{name,email,password}=q.body;
 if(!name||!email||!password||password.length<6)return s.status(400).json({error:'Name, email and a 6+ character password required'});
 if(db.users.some(u=>u.email===email.toLowerCase()))return s.status(400).json({error:'Email already registered'});
 const u={id:crypto.randomUUID(),name,email:email.toLowerCase(),hash:await bcrypt.hash(password,10),at:Date.now()};db.users.push(u);save();s.json(tok(u))}));
app.post('/api/login',wrap(async(q,s)=>{const u=db.users.find(x=>x.email===(q.body.email||'').toLowerCase());
 if(!u||!await bcrypt.compare(q.body.password||'',u.hash))return s.status(400).json({error:'Wrong email or password'});s.json(tok(u))}));
app.get('/api/banks',wrap(async(q,s)=>{const r=await ps('/bank?country=nigeria');s.json((r.data||[]).map(b=>({name:b.name,code:b.code})))}));
app.post('/api/payout',auth,wrap(async(q,s)=>{const{bank_code,account_number}=q.body;
 const r=await ps('/subaccount','POST',{business_name:q.user.name,settlement_bank:bank_code,account_number,percentage_charge:100-CREATOR_SHARE}); // percentage_charge = YOUR (platform) share
 if(!r.status)return s.status(400).json({error:r.message||'Could not verify bank account'});
 q.user.sub=r.data.subaccount_code;q.user.subs=[...(q.user.subs||[]),r.data.subaccount_code];q.user.bank={name:r.data.settlement_bank||'Bank',acct:'••••'+String(account_number).slice(-4),holder:r.data.account_name||''};save();s.json({ok:true,account_name:r.data.account_name})}));
app.get('/api/novels',(q,s)=>{const t=(q.query.q||'').toLowerCase();let l=db.novels.filter(n=>st(n)==='approved'&&(!t||[n.title,n.author,n.genre].join(' ').toLowerCase().includes(t)));
 const score=n=>(n.reads||0)+db.purchases.filter(p=>p.novelId===n.id).length*10;
 if(q.query.sort==='popular')l=[...l].sort((a,b)=>score(b)-score(a));s.json(l.map(pub))});
app.get('/api/novels/:id',optAuth,(q,s)=>{const n=db.novels.find(x=>x.id===q.params.id);if(!n||!canSee(q.uid,n))return s.status(404).json({error:'Not found'});
 s.json({...pub(n),titles:n.chapters.map(c=>c.t),free:FREE,unlocked:!!has(q.uid,n,q.query.pre==='1'),price:PRICE,mine:n.owner===q.uid,isAdmin:isAdminId(q.uid),editFee:EDIT_FEE,ads:ADS,adList:adList(q.uid,n.id),adNext:q.uid?adNext(q.uid,n):-1,words:(n.owner===q.uid||isAdminId(q.uid))?n.chapters.reduce((a,c)=>a+words(c.x),0):0,progress:((db.users.find(u=>u.id===q.uid)||{}).progress||{})[n.id]||0})});
app.get('/api/novels/:id/ch/:i',optAuth,(q,s)=>{const n=db.novels.find(x=>x.id===q.params.id),i=+q.params.i;
 if(!n||!n.chapters[i]||!canSee(q.uid,n))return s.status(404).json({error:'Not found'});
 if(i>=FREE&&!has(q.uid,n,q.query.pre==='1')&&!adList(q.uid,n.id).includes(i))return s.status(402).json({error:'Locked',price:PRICE});if(i===0){n.reads=(n.reads||0)+1;save()}s.json(n.chapters[i])});
app.post('/api/novels',auth,wrap(async(q,s)=>{if(!q.user.sub)return s.status(400).json({error:'Add your payout bank account first'});
 const{title,genre,desc,text}=q.body;if(!title||!text)return s.status(400).json({error:'Title and text required'});
 const w=words(text);if(w<MIN_WORDS)return s.status(400).json({error:`Your novel has ${w} words. Minimum is ${MIN_WORDS}.`});
 const ch=split(text);if(ch.length<=FREE)return s.status(400).json({error:'Needs more than 6 chapters'});
 const n={id:crypto.randomUUID(),title,author:q.user.name,genre,desc:desc||'',owner:q.uid,sub:q.user.sub,chapters:ch,at:Date.now(),status:isAdmin(q.user)?'approved':'pending'};db.novels.unshift(n);save();s.json(pub(n))}));
app.post('/api/pay/:id',auth,wrap(async(q,s)=>{const n=db.novels.find(x=>x.id===q.params.id);if(!n)return s.status(404).json({error:'Not found'});if(st(n)!=='approved')return s.status(400).json({error:'This novel is not published yet'});
 if(has(q.uid,n,true))return s.status(400).json({error:'Already unlocked'});
 const ref='nn_'+crypto.randomBytes(10).toString('hex');
 const r=await ps('/transaction/initialize','POST',{email:q.user.email,amount:PRICE,currency:'NGN',reference:ref,callback_url:BASE_URL+'/',subaccount:(db.users.find(u=>u.id===n.owner)||{}).sub||n.sub,metadata:{novelId:n.id,userId:q.uid}});
 if(!r.status)return s.status(400).json({error:r.message});s.json({url:r.data.authorization_url})}));
app.get('/api/pay/verify/:ref',auth,wrap(async(q,s)=>{const r=await ps('/transaction/verify/'+q.params.ref);const d=r.data;
 if(r.status&&d.status==='success'&&d.metadata?.userId===q.uid){const o=settle(d);if(o)return s.json({ok:true,novelId:o.novelId,type:o.type})}
 s.status(400).json({error:'Payment not confirmed'})}));
app.post('/api/webhook',(q,s)=>{const h=crypto.createHmac('sha512',PAYSTACK_SECRET).update(q.raw).digest('hex');
 if(h!==q.headers['x-paystack-signature'])return s.sendStatus(401);
 const e=q.body;if(e.event==='charge.success')settle(e.data);s.sendStatus(200)});
app.get('/api/earnings',auth,(q,s)=>{const l=db.novels.filter(n=>n.owner===q.uid).map(n=>{const c=db.purchases.filter(p=>p.novelId===n.id),g=c.reduce((a,p)=>a+p.amount,0);
 return{title:n.title,ads:(db.adUnlocks||[]).filter(a=>a.novelId===n.id).length,sales:c.length,gross:g/100,share:g*CREATOR_SHARE/10000}});const ids=new Map(db.novels.filter(n=>n.owner===q.uid).map(n=>[n.id,n.title]));s.json({novels:l,total:l.reduce((a,x)=>a+x.share,0),bank:q.user.bank||null,history:db.purchases.filter(p=>ids.has(p.novelId)).sort((a,b)=>b.at-a.at).slice(0,50).map(p=>({title:ids.get(p.novelId),share:p.amount*CREATOR_SHARE/10000,at:p.at}))})});
app.get('/api/withdrawals',auth,wrap(async(q,s)=>{const subs=q.user.subs||(q.user.sub?[q.user.sub]:[]);const list=[];let note='';
 for(const c of subs){const x=await ps('/settlement?perPage=50&subaccount='+encodeURIComponent(c));if(x.status)list.push(...(x.data||[]).map(d=>({id:d.id,status:d.status,amount:(d.total_amount||0)/100,date:d.settlement_date})));else note=x.message||''}
 list.sort((a,b)=>new Date(b.date)-new Date(a.date));s.json({list,note})}));
app.post('/api/ad/start',auth,(q,s)=>{if(!ADS)return s.status(400).json({error:'Ads are not enabled'});const n=db.novels.find(x=>x.id===q.body.novelId);if(!n||st(n)!=='approved')return s.status(404).json({error:'Not found'});
 if(has(q.uid,n,true))return s.status(400).json({error:'Already unlocked'});if(adNext(q.uid,n)<0)return s.status(400).json({error:'No more chapters to unlock'});
 const day=Date.now()-864e5;if((db.adUnlocks||[]).filter(a=>a.userId===q.uid&&a.at>day).length>=AD_DAILY)return s.status(429).json({error:'Daily ad limit reached. Come back tomorrow or unlock with payment.'});
 s.json({token:jwt.sign({u:q.uid,n:n.id,jti:crypto.randomBytes(8).toString('hex'),t:Date.now()},JWT_SECRET,{expiresIn:'10m'}),seconds:AD_SECONDS})});
app.post('/api/ad/claim',auth,(q,s)=>{let p;try{p=jwt.verify(q.body.token,JWT_SECRET)}catch{return s.status(400).json({error:'Ad expired. Try again.'})}
 if(!ADS||p.u!==q.uid||usedAd.has(p.jti))return s.status(400).json({error:'Invalid ad claim'});if(Date.now()-p.t<AD_SECONDS*1000-500)return s.status(400).json({error:'Please watch the full ad'});
 const n=db.novels.find(x=>x.id===p.n);if(!n)return s.status(404).json({error:'Not found'});const ch=adNext(q.uid,n);if(ch<0)return s.status(400).json({error:'No more chapters to unlock'});
 usedAd.add(p.jti);(db.adUnlocks=db.adUnlocks||[]).push({userId:q.uid,novelId:n.id,ch,at:Date.now()});save();s.json({chapter:ch})});
const editable=(q,s)=>{const n=db.novels.find(x=>x.id===q.params.id);if(!n||(n.owner!==q.uid&&!isAdminId(q.uid))){s.status(403).json({error:'Not allowed'});return null}return n};
app.get('/api/novels/:id/edit',auth,(q,s)=>{const n=editable(q,s);if(n)s.json({title:n.title,genre:n.genre,desc:n.desc,chapters:n.chapters})});
app.put('/api/novels/:id',auth,(q,s)=>{const n=editable(q,s);if(!n)return;const{title,genre,desc}=q.body;if(!title||!String(title).trim())return s.status(400).json({error:'Title required'});n.title=String(title).trim().slice(0,150);n.genre=String(genre||'').slice(0,40);n.desc=String(desc||'').slice(0,500);save();s.json({ok:true})});
app.put('/api/novels/:id/ch/:i',auth,(q,s)=>{const n=editable(q,s);if(!n)return;const i=+q.params.i;if(!n.chapters[i])return s.status(404).json({error:'Chapter not found'});const x=String(q.body.x||'').trim();if(words(x)<50)return s.status(400).json({error:'Chapter text is too short'});n.chapters[i]={t:String(q.body.t||'Chapter '+(i+1)).trim().slice(0,150),x};save();s.json({ok:true})});
app.delete('/api/novels/:id/ch/:i',auth,(q,s)=>{const n=editable(q,s);if(!n)return;const i=+q.params.i;if(!n.chapters[i])return s.status(404).json({error:'Chapter not found'});if(n.chapters.length<=FREE+1)return s.status(400).json({error:'A novel needs more than '+FREE+' chapters'});n.chapters.splice(i,1);save();s.json({ok:true})});
app.post('/api/novels/:id/submit',auth,(q,s)=>{const n=db.novels.find(x=>x.id===q.params.id);if(!n||n.owner!==q.uid)return s.status(403).json({error:'Not allowed'});if(st(n)!=='changes')return s.status(400).json({error:'Nothing to resubmit'});
 const w=n.chapters.reduce((a,c)=>a+words(c.x),0);if(w<MIN_WORDS)return s.status(400).json({error:'Your novel has '+w+' words. Minimum is '+MIN_WORDS+'.'});n.status='pending';n.note='';save();s.json({ok:true})});
app.post('/api/novels/:id/edit-fee',auth,wrap(async(q,s)=>{const n=db.novels.find(x=>x.id===q.params.id);if(!n||n.owner!==q.uid)return s.status(403).json({error:'Not allowed'});if(st(n)!=='changes')return s.status(400).json({error:'Editing can only be requested after a review asks for changes'});
 const ref='ed_'+crypto.randomBytes(10).toString('hex');const r=await ps('/transaction/initialize','POST',{email:q.user.email,amount:EDIT_FEE,currency:'NGN',reference:ref,callback_url:BASE_URL+'/',metadata:{type:'edit',novelId:n.id,userId:q.uid}});
 if(!r.status)return s.status(400).json({error:r.message});s.json({url:r.data.authorization_url})}));
const adminOnly=(q,s,next)=>isAdmin(q.user)?next():s.status(403).json({error:'Admins only'});
app.get('/api/admin/pending',auth,adminOnly,(q,s)=>s.json(db.novels.filter(n=>['pending','editing','changes'].includes(st(n))).map(pub)));
app.post('/api/admin/novels/:id/review',auth,adminOnly,(q,s)=>{const n=db.novels.find(x=>x.id===q.params.id);if(!n)return s.status(404).json({error:'Not found'});const d=q.body.decision;
 if(d==='approve'){n.status='approved';n.note=''}else if(d==='changes'){n.status='changes';n.note=String(q.body.note||'').slice(0,1000)}else return s.status(400).json({error:'Bad decision'});save();s.json({status:n.status})});
app.get('/api/admin/stats',auth,adminOnly,(q,s)=>{const now=Date.now(),D=864e5,U=db.users,c=f=>U.filter(f).length;const gross=db.purchases.reduce((a,p)=>a+p.amount,0)/100;
 s.json({users:U.length,new24:c(u=>u.at>now-D),new7:c(u=>u.at>now-7*D),active24:c(u=>u.seen>now-D),active7:c(u=>u.seen>now-7*D),writers:new Set(db.novels.map(x=>x.owner)).size,novels:db.novels.length,published:db.novels.filter(x=>st(x)==='approved').length,pending:db.novels.filter(x=>['pending','editing'].includes(st(x))).length,unlocks:db.purchases.length,gross,platform:gross*(100-CREATOR_SHARE)/100,editFees:(db.editPaid||[]).length,adViews:(db.adUnlocks||[]).length})});
const today=()=>new Date().toISOString().slice(0,10),yest=()=>new Date(Date.now()-864e5).toISOString().slice(0,10);
app.post('/api/progress',auth,(q,s)=>{const n=db.novels.find(x=>x.id===q.body.novelId),i=+q.body.ch;if(!n||!(i>=0&&i<n.chapters.length)||(i>=FREE&&!has(q.uid,n)&&!adList(q.uid,n.id).includes(i)))return s.sendStatus(400);(q.user.progress=q.user.progress||{})[n.id]=i;save();s.json({ok:true})});
app.post('/api/lib/:id',auth,(q,s)=>{const l=q.user.lib=q.user.lib||[],i=l.indexOf(q.params.id);i<0?l.push(q.params.id):l.splice(i,1);save();s.json({in:i<0})});
app.post('/api/checkin',auth,(q,s)=>{if(q.user.last!==today()){q.user.streak=q.user.last===yest()?(q.user.streak||0)+1:1;q.user.last=today();save()}s.json({streak:q.user.streak})});
app.get('/api/me',auth,(q,s)=>s.json({admin:isAdmin(q.user),pending:isAdmin(q.user)?db.novels.filter(n=>['pending','editing'].includes(st(n))).length:0,streak:(q.user.last===today()||q.user.last===yest())?q.user.streak||0:0,checked:q.user.last===today(),lib:(q.user.lib||[]).map(id=>db.novels.find(n=>n.id===id)).filter(Boolean).map(n=>({...pub(n),ch:(q.user.progress||{})[n.id]||0}))}));
app.get('/api/config',(q,s)=>s.json({whatsapp:(process.env.SUPPORT_WHATSAPP||'').replace(/\D/g,''),email:process.env.SUPPORT_EMAIL||'',ads:ADS,adSeconds:AD_SECONDS,adHtml:process.env.AD_HTML||'',adVideo:/^https:\/\/.+\.(mp4|webm)(\?.*)?$/i.test(process.env.AD_VIDEO_URL||'')?process.env.AD_VIDEO_URL:'',adScript:/^https:\/\//.test(process.env.AD_SCRIPT_URL||'')?process.env.AD_SCRIPT_URL:''}));
app.get('/api/health',(q,s)=>s.json({ok:true,payments:!!PAYSTACK_SECRET,keyType:(PAYSTACK_SECRET.match(/^(sk|pk)_(live|test)_/)||['none'])[0],...dbInfo}));
app.get('/api/mine',auth,(q,s)=>s.json(db.novels.filter(n=>n.owner===q.uid).map(pub)));
app.post('/api/novels/:id/chapters',auth,(q,s)=>{const n=db.novels.find(x=>x.id===q.params.id);if(!n||n.owner!==q.uid)return s.status(403).json({error:'Only the author can add chapters'});
 const text=(q.body.text||'').trim();if(words(text)<200)return s.status(400).json({error:'Chapter text is too short (200 words minimum)'});
 const multi=[...text.matchAll(/^\s*chapter\s+\d+[^\n]*$/gim)].length>=2;
 const add=multi?split(text):[{t:(q.body.title||'').trim()||'Chapter '+(n.chapters.length+1),x:text}];
 n.chapters.push(...add);save();s.json({added:add.length,chapters:n.chapters.length})});
app.post('/api/novels/:id/complete',auth,(q,s)=>{const n=db.novels.find(x=>x.id===q.params.id);if(!n||n.owner!==q.uid)return s.sendStatus(403);n.completed=!!q.body.completed;save();s.json({completed:n.completed})});
const P=require('path');['index.html','manifest.json','sw.js','icon-192.png','icon-512.png'].forEach(f=>app.get('/'+f,(q,r)=>r.sendFile(P.join(__dirname,f))));
app.get('/',(q,r)=>r.sendFile(P.join(__dirname,'index.html')));init().then(()=>app.listen(PORT,()=>console.log('NovelNest on '+PORT))).catch(e=>{console.error('Startup failed',e);process.exit(1)});
