// Screenshot helper for the map-art preview page (agent: map-art).
// Usage: node scripts/shot-map.cjs --only=terrain --out=map-art-terrain.png [--clip=x,y,w,h] [--t=1.3] [--port=5174] [--anim=1] [--zoom=2]
// --zoom enlarges the screenshot (device scale factor) for close inspection; canvases stay 1:1 internally.
// Requires the Vite dev server running on the given port (npx vite --port 5174 --strictPort).
const { chromium } = require('playwright');
const fs = require('fs');
const path = require('path');

const args = Object.fromEntries(process.argv.slice(2).map((a) => {
  const m = /^--([^=]+)=?(.*)$/.exec(a);
  return m ? [m[1], m[2] || '1'] : [a, '1'];
}));
const port = args.port || '5174';
const only = args.only || 'terrain';
const out = args.out || `map-art-${only}.png`;
const qs = new URLSearchParams({ only });
if (args.t) qs.set('t', args.t);
if (args.anim) qs.set('anim', '1');

(async () => {
  const browser = await chromium.launch();
  const page = await browser.newPage({ viewport: { width: 1700, height: 1000 }, deviceScaleFactor: Number(args.zoom || 1) });
  const logs = [];
  page.on('console', (m) => logs.push(`[${m.type()}] ${m.text()}`));
  page.on('pageerror', (e) => logs.push(`[pageerror] ${e.message}`));
  await page.goto(`http://localhost:${port}/preview-map.html?${qs}`);
  await page.waitForFunction(() => window.__previewDone === true, null, { timeout: 120000 });
  if (args.anim) await page.waitForTimeout(3000);
  const statsText = await page.textContent('#stats');
  const dir = path.join(__dirname, '..', 'screenshots');
  fs.mkdirSync(dir, { recursive: true });
  const canvas = await page.$('canvas');
  if (!canvas) throw new Error('no canvas');
  const box = await canvas.boundingBox();
  let clip = { x: box.x, y: box.y, width: box.width, height: box.height };
  if (args.clip) {
    const [x, y, w, h] = args.clip.split(',').map(Number);
    clip = { x: box.x + x, y: box.y + y, width: w, height: h };
  }
  await page.screenshot({ path: path.join(dir, out), clip, fullPage: true });
  console.log(statsText);
  for (const l of logs) console.log(l);
  console.log('saved', path.join('screenshots', out));
  await browser.close();
})().catch((e) => {
  console.error(e);
  process.exit(1);
});
