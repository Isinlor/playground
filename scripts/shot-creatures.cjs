// Screenshot helper for the creature / battlefield / town art preview (agent: battle-art).
// Usage (with `npx vite --port 5175 --strictPort` running):
//   node scripts/shot-creatures.cjs grid=only=grid poses=only=poses "zoom=only=zoom&ids=militia,lancer&size=160"
// Each argument is <name>=<query string>; the image is saved to screenshots/battle-art-<name>.png.
const { chromium } = require('playwright');
const fs = require('fs');

const port = process.env.PORT || 5175;

(async () => {
  fs.mkdirSync('screenshots', { recursive: true });
  const browser = await chromium.launch();
  const page = await browser.newPage({ viewport: { width: 1400, height: 900 }, deviceScaleFactor: 1 });
  page.on('console', (m) => {
    if (m.type() === 'error' || m.type() === 'warning') console.log('[console]', m.type(), m.text());
  });
  page.on('pageerror', (e) => console.log('[pageerror]', e.message));
  for (const arg of process.argv.slice(2)) {
    const i = arg.indexOf('=');
    const name = arg.slice(0, i);
    const q = arg.slice(i + 1);
    const t0 = Date.now();
    await page.goto(`http://localhost:${port}/preview-creatures.html?${q}`);
    await page.waitForFunction(() => window.__ready === true, null, { timeout: 120000 });
    const out = `screenshots/battle-art-${name}.png`;
    await page.locator('#root').screenshot({ path: out });
    const perf = await page.evaluate(() => window.__perf);
    if (perf) console.log('perf ms/frame:', perf.toFixed(3), await page.evaluate(() => document.getElementById('perf-result')?.textContent));
    const errs = await page.locator('.err').allTextContents();
    errs.forEach((e) => console.log('[err]', e));
    console.log('saved', out, `(${Date.now() - t0} ms)`);
  }
  await browser.close();
})().catch((e) => {
  console.error(e);
  process.exit(1);
});
