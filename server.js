// Demo server. Do NOT overwrite your existing server.js with this file.
// If yours already serves index.html, no server change is needed.
const express = require('express');
const path = require('path');

const app = express();
const PORT = process.env.PORT || 3000;

app.use(express.static(path.join(__dirname, 'public')));

app.listen(PORT, () => console.log(`NovelNest running on port ${PORT}`));
