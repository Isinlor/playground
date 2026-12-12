#!/usr/bin/env node
// Reusable Playwright screenshot helper (agent: client-harness).
//
// Usage:
//   node scripts/shot.cjs <url> <out.png> [steps...] [options]
//
//   <url>      full URL, or a path such as "/offline.html?battle=1" (uses http://localhost:<port>)
//   <out.png>  bare names go to screenshots/<out.png>; paths with a "/" are used as given
//
// Steps run in the order given, after the page has loaded (and window.__game is ready when present):
//   --wait=ms           wait (repeatable)
//   --eval="js"         evaluate JS in the page and print the JSON result (repeatable; async allowed)
//   --waitfor="js"      wait until the JS expression is truthy (timeout 15 s)
//   --click=x,y         mouse click at viewport coordinates (repeatable)
//   --rclick=x,y        right click
//   --dblclick=x,y      double click
//   --move=x,y          move the mouse (hover)
//   --press=Key         keyboard press, e.g. --press=Escape or --press=KeyH
//   --type="text"       type text into the focused element
//   --clicksel="css"    click the first element matching a CSS selector
//   --shot=name.png     take an intermediate screenshot
//
// Options:
//   --w=1440 --h=900    viewport (default 1440x900)
//   --dpr=1             device scale factor (default 1)
//   --port=5181         port for path-only URLs (default 5181)
//   --full              full-page screenshot
//   --selector="css"    screenshot only this element
//   --clip=x,y,w,h      screenshot only this rectangle
//   --settle=ms         wait after load before the steps (default 600)
//   --strict            exit with code 1 if there were console errors or page errors
//   --quiet             do not print console warnings / logs, only errors
//
// Prints console errors / page errors (and warnings + logs unless --quiet) and the saved path.
const { chromium } = require('playwright');
const fs = require('fs');
const path = require('path');

function parseArgs(argv) {
  const positional = [];
  const steps = [];
  const opts = {};
  const stepKeys = new Set(['wait', 'eval', 'waitfor', 'click', 'rclick', 'dblclick', 'move', 'press', 'type', 'clicksel', 'shot']);
  for (const a of argv) {
    const m = /^--([^=]+)(?:=([\s\S]*))?$/.exec(a);
    if (!m) {
      positional.push(a);
      continue;
    }
    const [, key, value = '1'] = m;
    if (stepKeys.has(key)) steps.push({ key, value });
    else opts[key] = value;
  }
  return { positional, steps, opts };
}

function outPath(name) {
  if (name.includes('/') || name.includes(path.sep)) return path.resolve(name);
  return path.join(__dirname, '..', 'screenshots', name);
}

function xy(value) {
  const [x, y] = value.split(',').map(Number);
  if (!Number.isFinite(x) || !Number.isFinite(y)) throw new Error(`bad coordinates: ${value}`);
  return { x, y };
}

async function main() {
  const { positional, steps, opts } = parseArgs(process.argv.slice(2));
  if (positional.length < 2) {
    console.log(fs.readFileSync(__filename, 'utf8').split('\n').slice(1, 35).map((l) => l.replace(/^\/\/ ?/, '')).join('\n'));
    process.exit(2);
  }
  const port = opts.port || '5181';
  let url = positional[0];
  if (url.startsWith('/')) url = `http://localhost:${port}${url}`;
  const out = outPath(positional[1]);
  fs.mkdirSync(path.dirname(out), { recursive: true });

  const width = Number(opts.w || 1440);
  const height = Number(opts.h || 900);
  const browser = await chromium.launch();
  const page = await browser.newPage({ viewport: { width, height }, deviceScaleFactor: Number(opts.dpr || 1) });
  const errors = [];
  const logs = [];
  page.on('console', (m) => {
    const line = `[console.${m.type()}] ${m.text()}`;
    if (m.type() === 'error') errors.push(line);
    else logs.push(line);
  });
  page.on('pageerror', (e) => errors.push(`[pageerror] ${e.message}\n${e.stack || ''}`));
  page.on('requestfailed', (r) => errors.push(`[requestfailed] ${r.url()} ${r.failure() ? r.failure().errorText : ''}`));

  await page.goto(url, { waitUntil: 'load' });
  // When the page exposes the game hook, wait until the store is initialized.
  await page
    .waitForFunction(() => !('__game' in window) || !!(window.__game && window.__game.store && window.__game.store.map), null, { timeout: 15000 })
    .catch(() => errors.push('[shot] timed out waiting for window.__game.store.map'));
  await page.waitForTimeout(Number(opts.settle || 600));

  for (const { key, value } of steps) {
    switch (key) {
      case 'wait':
        await page.waitForTimeout(Number(value));
        break;
      case 'eval': {
        const result = await page.evaluate(`(async () => (${value}))()`).catch((e) => `EVAL ERROR: ${e.message}`);
        console.log(`[eval] ${value}\n  => ${JSON.stringify(result)}`);
        break;
      }
      case 'waitfor':
        await page.waitForFunction(value, null, { timeout: 15000 }).catch(() => errors.push(`[shot] timed out waiting for: ${value}`));
        break;
      case 'click': {
        const p = xy(value);
        await page.mouse.click(p.x, p.y);
        break;
      }
      case 'rclick': {
        const p = xy(value);
        await page.mouse.click(p.x, p.y, { button: 'right' });
        break;
      }
      case 'dblclick': {
        const p = xy(value);
        await page.mouse.dblclick(p.x, p.y);
        break;
      }
      case 'move': {
        const p = xy(value);
        await page.mouse.move(p.x, p.y);
        break;
      }
      case 'press':
        await page.keyboard.press(value);
        break;
      case 'type':
        await page.keyboard.type(value);
        break;
      case 'clicksel':
        await page.click(value, { timeout: 5000 }).catch((e) => errors.push(`[shot] click ${value} failed: ${e.message}`));
        break;
      case 'shot': {
        const p = outPath(value);
        await page.screenshot({ path: p, fullPage: !!opts.full });
        console.log('saved', path.relative(process.cwd(), p));
        break;
      }
    }
  }

  if (opts.selector) {
    const el = await page.$(opts.selector);
    if (!el) throw new Error(`selector not found: ${opts.selector}`);
    await el.screenshot({ path: out });
  } else if (opts.clip) {
    const [x, y, w, h] = opts.clip.split(',').map(Number);
    await page.screenshot({ path: out, clip: { x, y, width: w, height: h } });
  } else {
    await page.screenshot({ path: out, fullPage: !!opts.full });
  }

  if (!opts.quiet) for (const l of logs) console.log(l);
  for (const e of errors) console.log(e);
  console.log(`console errors: ${errors.length}`);
  console.log('saved', path.relative(process.cwd(), out));
  await browser.close();
  if (opts.strict && errors.length) process.exit(1);
}

main().catch((e) => {
  console.error(e);
  process.exit(1);
});
