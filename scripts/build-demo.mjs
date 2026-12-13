// Builds the offline single-player sandbox (offline.html) as one self-contained page: dist-demo/index.html,
// with every script and stylesheet inline, so it can be hosted as a single static file with no game server.
// Usage: node scripts/build-demo.mjs
import { build } from 'vite';
import { readFile, writeFile, readdir, rm } from 'node:fs/promises';
import path from 'node:path';

const OUT = path.resolve('dist-demo');

const TITLE = 'Banners of Aethra: offline sandbox';
const SEARCH =
  'A playable single-player sandbox of Banners of Aethra, a browser fantasy strategy game with towns, heroes and ' +
  'hex-grid battles. You explore a fog-covered adventure map, gather resources, build up your town, recruit ' +
  'creatures and fight monsters and rival heroes in turn-based battles. Painted, procedural fantasy art on a ' +
  'parchment-and-gold interface. A turn-based strategy game in the classic heroes-and-castles tradition.';

const WELCOME = `
<div id="demo-welcome" role="dialog" aria-modal="true" aria-labelledby="demo-welcome-title">
  <div class="dw-card">
    <h1 id="demo-welcome-title">Banners of Aethra</h1>
    <p class="dw-lead">This page runs the whole game in your browser against a simulated server, with three
      computer-held realms as neighbours. The full game is an online world that many players share, with chat,
      alliances and trading.</p>
    <ul>
      <li><b>Move:</b> click your hero, click a tile to see the path (green is reachable today), then click it again to go.</li>
      <li><b>Fight:</b> walk into monsters to battle on a hex field. Play each creature yourself, or press Auto.</li>
      <li><b>Build:</b> open your town from the right panel to build one structure a day and recruit creatures.</li>
      <li><b>Days:</b> a new day starts every minute and restores your heroes' movement.</li>
    </ul>
    <p class="dw-keys">Keys: H hero, T town, Space next hero, arrows or WASD scroll, Esc closes a dialog.
      Best in a wide window.</p>
    <button type="button" id="demo-welcome-go">Play</button>
  </div>
</div>`;

const WELCOME_CSS = `
#demo-welcome{position:fixed;inset:0;z-index:10000;display:grid;place-items:center;padding:16px;
  background:rgba(8,6,4,.72)}
#demo-welcome[hidden]{display:none}
#demo-welcome .dw-card{max-width:560px;width:100%;max-height:calc(100vh - 32px);overflow:auto;
  padding:24px 28px;border-radius:10px;border:2px solid #b8913a;
  background:linear-gradient(#f3e6c4,#e4cf9e);color:#2b1d0e;font:16px/1.5 Georgia,'Times New Roman',serif;
  box-shadow:0 12px 40px rgba(0,0,0,.6)}
#demo-welcome h1{margin:0 0 8px;font-size:32px;line-height:1.1;color:#5a2a0c}
#demo-welcome ul{margin:12px 0;padding-left:20px}
#demo-welcome li{margin:4px 0}
#demo-welcome .dw-lead{margin:0}
#demo-welcome .dw-keys{margin:8px 0 16px;font-size:14px;color:#4a3820}
#demo-welcome button{min-height:44px;padding:8px 32px;border-radius:6px;border:2px solid #6e4a12;
  background:linear-gradient(#e7c35d,#b8862c);color:#2b1d0e;font:bold 17px Georgia,serif;cursor:pointer}
#demo-welcome button:focus-visible{outline:3px solid #fff;outline-offset:2px}`;

// Runs before the game's module script, so its capturing key listener sees keys first and keeps the game's
// shortcuts quiet while the card is up.
const WELCOME_JS = `{
  const w = document.getElementById('demo-welcome');
  const go = document.getElementById('demo-welcome-go');
  const onKey = (e) => {
    if (e.key === 'Escape' || e.key === 'Enter' || e.key === ' ') { e.preventDefault(); close(); }
    e.stopImmediatePropagation();
  };
  const close = () => { w.hidden = true; window.removeEventListener('keydown', onKey, true); };
  go.addEventListener('click', close);
  window.addEventListener('keydown', onKey, true);
}`;

/** Makes text safe inside an inline <script> or <style> element. */
function inlineSafe(text, tag) {
  return text.replace(new RegExp(`</(${tag})`, 'gi'), '<\\/$1').replace(/<!--/g, '<\\!--');
}

const escAttr = (s) => s.replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;');

await build({
  configFile: false,
  root: '.',
  publicDir: false,
  base: './',
  logLevel: 'warn',
  build: {
    outDir: OUT,
    emptyOutDir: true,
    target: 'es2022',
    chunkSizeWarningLimit: 8000,
    modulePreload: false,
    cssCodeSplit: false,
    rollupOptions: {
      input: { offline: 'offline.html' },
      output: { codeSplitting: false },
    },
  },
});

let html = await readFile(path.join(OUT, 'offline.html'), 'utf8');
const assetsDir = path.join(OUT, 'assets');

// Inline the entry script and the stylesheet.
html = await replaceAsync(html, /<script\b[^>]*\bsrc="\.\/assets\/([^"]+\.js)"[^>]*><\/script>/g, async (_m, file) => {
  const js = await readFile(path.join(assetsDir, file), 'utf8');
  return `<script type="module">${inlineSafe(js, 'script')}</script>`;
});
html = await replaceAsync(html, /<link\b[^>]*\brel="stylesheet"[^>]*\bhref="\.\/assets\/([^"]+\.css)"[^>]*>/g, async (_m, file) => {
  const css = await readFile(path.join(assetsDir, file), 'utf8');
  return `<style>${inlineSafe(css, 'style')}</style>`;
});
if (/\.\/assets\//.test(html)) throw new Error('dist-demo: a reference to ./assets/ is left in the page');

// Title, search description, and the welcome card.
html = html
  .replace(/<title>[^<]*<\/title>/, `<title>${TITLE}</title>\n    <meta name="claude:search" content="${escAttr(SEARCH)}" />`)
  .replace(
    /<meta name="description"[^>]*>/,
    '<meta name="description" content="A single-player sandbox of the Banners of Aethra strategy game, running entirely in the browser." />',
  )
  .replace('</head>', `<style>${WELCOME_CSS}</style>\n  </head>`)
  .replace('<div id="app">', `${WELCOME}\n    <div id="app">`)
  .replace(/<\/body>(?![\s\S]*<\/body>)/, `<script>${WELCOME_JS}</script>\n  </body>`);

for (const needle of ['claude:search', 'demo-welcome', '<script type="module">']) {
  if (!html.includes(needle)) throw new Error(`dist-demo: missing ${needle}`);
}

await writeFile(path.join(OUT, 'index.html'), html);
for (const entry of await readdir(OUT)) {
  if (entry !== 'index.html') await rm(path.join(OUT, entry), { recursive: true, force: true });
}
console.log(`dist-demo/index.html: ${(Buffer.byteLength(html) / 1024).toFixed(0)} KB`);

async function replaceAsync(text, re, fn) {
  const parts = [];
  let last = 0;
  for (const m of text.matchAll(re)) {
    parts.push(text.slice(last, m.index), await fn(...m));
    last = m.index + m[0].length;
  }
  parts.push(text.slice(last));
  return parts.join('');
}
