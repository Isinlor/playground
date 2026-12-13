// Seamless per-terrain ground textures for the adventure map (agent: map-art).
// Each texture is S x S pixels (S = 5 tiles) and tiles perfectly; the terrain baker samples them per pixel
// in world space, so neighbouring chunks always line up. Water is stored as a signed modulation map
// (128 = neutral) that is added on top of the depth-dependent water colour.
import type { Ctx } from '../paint';
import { PFbm, PNoise, Prng, ramp, smoothstep, clamp01 } from './noise';

export const TEX_TILES = 5;

export interface TerrainTextures {
  /** Texture edge length in px. */
  S: number;
  /** RGBA, terrain-major: texture of terrain k starts at k * S * S * 4. */
  data: Uint8ClampedArray;
  /** Crack glow (0..255) of the lava texture, S x S; lets the renderer dim cracks per world region. */
  lavaGlow: Uint8Array;
}

type RGB = [number, number, number];

/** Call fn at (x,y) and at the wrapped copies needed so a shape of radius m tiles seamlessly. */
function wrapped(S: number, x: number, y: number, m: number, fn: (x: number, y: number) => void): void {
  const xs = [x];
  if (x < m) xs.push(x + S);
  if (x > S - m) xs.push(x - S);
  const ys = [y];
  if (y < m) ys.push(y + S);
  if (y > S - m) ys.push(y - S);
  for (const yy of ys) for (const xx of xs) fn(xx, yy);
}

function fillBase(ctx: Ctx, S: number, f: (u: number, v: number, x: number, y: number) => RGB): void {
  const img = ctx.createImageData(S, S);
  const d = img.data;
  for (let y = 0; y < S; y++) {
    const v = y / S;
    for (let x = 0; x < S; x++) {
      const c = f(x / S, v, x, y);
      const o = (y * S + x) * 4;
      d[o] = c[0];
      d[o + 1] = c[1];
      d[o + 2] = c[2];
      d[o + 3] = 255;
    }
  }
  ctx.putImageData(img, 0, 0);
}

function mixRGB(a: RGB, b: RGB, t: number): RGB {
  return [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
}

function dot(ctx: Ctx, x: number, y: number, r: number, color: string): void {
  ctx.fillStyle = color;
  ctx.beginPath();
  ctx.arc(x, y, r, 0, Math.PI * 2);
  ctx.fill();
}

/** Little pebble with top-left highlight and bottom-right shadow. */
function pebble(ctx: Ctx, x: number, y: number, rx: number, ry: number, base: string, hi: string, sh: string): void {
  ctx.fillStyle = sh;
  ctx.beginPath();
  ctx.ellipse(x + rx * 0.35, y + ry * 0.45, rx, ry, 0, 0, Math.PI * 2);
  ctx.fill();
  ctx.fillStyle = base;
  ctx.beginPath();
  ctx.ellipse(x, y, rx, ry, 0, 0, Math.PI * 2);
  ctx.fill();
  ctx.fillStyle = hi;
  ctx.beginPath();
  ctx.ellipse(x - rx * 0.3, y - ry * 0.35, rx * 0.45, ry * 0.4, 0, 0, Math.PI * 2);
  ctx.fill();
}

function crack(ctx: Ctx, r: Prng, x: number, y: number, len: number, color: string, width: number): void {
  ctx.strokeStyle = color;
  ctx.lineWidth = width;
  ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(x, y);
  let a = r.range(0, Math.PI * 2);
  let cx = x;
  let cy = y;
  const steps = 3 + Math.floor(len / 4);
  for (let i = 0; i < steps; i++) {
    a += r.range(-0.9, 0.9);
    cx += Math.cos(a) * len / steps;
    cy += Math.sin(a) * len / steps;
    ctx.lineTo(cx, cy);
  }
  ctx.stroke();
}

// ----- terrain painters ---------------------------------------------------------------------------

function paintGrass(ctx: Ctx, S: number, k: number): void {
  const n1 = new PFbm(4, 3, 101);
  const n2 = new PFbm(16, 2, 102);
  const n3 = new PNoise(64, 103);
  const ny = new PFbm(2, 3, 104);
  const col = ramp([[0.2, '#2f6a22'], [0.42, '#3f8a2a'], [0.6, '#56a034'], [0.8, '#7ab843']]);
  const yellow: RGB = [150, 178, 70];
  fillBase(ctx, S, (u, v) => {
    let t = 0.6 * n1.at(u, v) + 0.28 * n2.at(u, v) + 0.12 * n3.at(u * 64, v * 64);
    t = (t - 0.5) * 1.5 + 0.52;
    const c = col(t);
    return mixRGB(c, yellow, 0.3 * smoothstep(0.5, 0.75, ny.at(u, v)));
  });
  const r = new Prng(1001);
  // soft dark clumps (shadowed grass hollows)
  for (let i = 0; i < 150; i++) {
    const x = r.range(0, S), y = r.range(0, S), rr = r.range(2, 5) * k;
    wrapped(S, x, y, rr + 2, (xx, yy) => {
      ctx.fillStyle = 'rgba(24,62,18,0.22)';
      ctx.beginPath();
      ctx.ellipse(xx, yy, rr * 1.3, rr * 0.8, 0, 0, Math.PI * 2);
      ctx.fill();
    });
  }
  // grass blades: dark root, light tip, leaning slightly
  const blades = ['rgba(34,82,24,0.55)', 'rgba(58,118,38,0.5)', 'rgba(104,164,62,0.45)', 'rgba(146,198,88,0.42)'];
  const nBlades = Math.floor((S * S) / 44);
  ctx.lineCap = 'round';
  for (let i = 0; i < nBlades; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    const len = r.range(2, 4.2) * k;
    const a = -Math.PI / 2 + r.range(-0.45, 0.45);
    const c = blades[Math.floor(r.next() * blades.length)];
    wrapped(S, x, y, 6 * k, (xx, yy) => {
      ctx.strokeStyle = c;
      ctx.lineWidth = 0.9 * k;
      ctx.beginPath();
      ctx.moveTo(xx, yy);
      ctx.lineTo(xx + Math.cos(a) * len, yy + Math.sin(a) * len);
      ctx.stroke();
    });
  }
  // sunlit specks
  for (let i = 0; i < 260; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    wrapped(S, x, y, 2, (xx, yy) => dot(ctx, xx, yy, 0.6 * k, 'rgba(190,226,120,0.55)'));
  }
  // flower clusters
  const flowerCols = ['#ffffff', '#fff070', '#ffd23a', '#ff9cc4', '#b9d4ff', '#ffffff', '#f7f3c8'];
  for (let i = 0; i < 16; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    const c = r.pick(flowerCols);
    const n = r.int(3, 7);
    for (let j = 0; j < n; j++) {
      const fx = x + r.range(-5, 5) * k, fy = y + r.range(-3.5, 3.5) * k;
      const fr = r.range(0.8, 1.3) * k;
      wrapped(S, fx, fy, 4, (xx, yy) => {
        dot(ctx, xx + 0.6 * k, yy + 0.7 * k, fr, 'rgba(20,50,10,0.45)');
        dot(ctx, xx, yy, fr, c);
        dot(ctx, xx - fr * 0.3, yy - fr * 0.3, fr * 0.45, 'rgba(255,255,255,0.7)');
      });
    }
  }
}

function paintDirt(ctx: Ctx, S: number, k: number): void {
  const n1 = new PFbm(4, 3, 201);
  const n2 = new PFbm(16, 3, 202);
  const col = ramp([[0.2, '#5a3f26'], [0.45, '#7c5b38'], [0.62, '#93714a'], [0.85, '#ad8b5e']]);
  fillBase(ctx, S, (u, v) => {
    let t = 0.62 * n1.at(u, v) + 0.38 * n2.at(u, v);
    t = (t - 0.5) * 1.5 + 0.52;
    return col(t);
  });
  const r = new Prng(2001);
  for (let i = 0; i < 40; i++) {
    const x = r.range(0, S), y = r.range(0, S), rr = r.range(4, 10) * k;
    wrapped(S, x, y, rr * 1.5, (xx, yy) => {
      ctx.fillStyle = r.chance(0.5) ? 'rgba(70,48,28,0.16)' : 'rgba(180,150,105,0.14)';
      ctx.beginPath();
      ctx.ellipse(xx, yy, rr * 1.4, rr * 0.8, 0, 0, Math.PI * 2);
      ctx.fill();
    });
  }
  for (let i = 0; i < 26; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    const seed = r.int(0, 1e9);
    wrapped(S, x, y, 16 * k, (xx, yy) => crack(ctx, new Prng(seed), xx, yy, 12 * k, 'rgba(55,36,20,0.4)', 0.9 * k));
  }
  for (let i = 0; i < 700; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    wrapped(S, x, y, 2, (xx, yy) => dot(ctx, xx, yy, 0.55 * k, r.chance(0.5) ? 'rgba(60,40,22,0.5)' : 'rgba(196,166,120,0.5)'));
  }
  for (let i = 0; i < 80; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    const rx = r.range(1, 2.4) * k, ry = rx * r.range(0.6, 0.85);
    const g = r.int(0, 2);
    const base = ['#8d806e', '#7a6a58', '#9a8a70'][g];
    wrapped(S, x, y, 4, (xx, yy) => pebble(ctx, xx, yy, rx, ry, base, 'rgba(225,212,190,0.85)', 'rgba(40,28,16,0.45)'));
  }
  ctx.lineCap = 'round';
  for (let i = 0; i < 22; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    const n = r.int(3, 6);
    const seeds = Array.from({ length: n }, () => [r.range(-0.6, 0.6), r.range(2, 4) * k] as const);
    wrapped(S, x, y, 6 * k, (xx, yy) => {
      for (const [a, len] of seeds) {
        ctx.strokeStyle = 'rgba(120,118,52,0.75)';
        ctx.lineWidth = 0.9 * k;
        ctx.beginPath();
        ctx.moveTo(xx, yy);
        ctx.lineTo(xx + Math.sin(a) * len, yy - Math.cos(a) * len);
        ctx.stroke();
      }
    });
  }
}

function paintSand(ctx: Ctx, S: number, k: number): void {
  const n1 = new PFbm(4, 3, 301);
  const n2 = new PFbm(8, 2, 302);
  const col = ramp([[0.2, '#c3a05e'], [0.45, '#d9bb7c'], [0.65, '#e7cf96'], [0.9, '#f4e4b4']]);
  fillBase(ctx, S, (u, v) => {
    let t = 0.7 * n1.at(u, v) + 0.3 * n2.at(u * 2, v * 2);
    t = (t - 0.5) * 1.4 + 0.55;
    const c = col(t);
    // wind ripples: periodic sine bands bent by noise, lit on one side
    const ph = Math.PI * 2 * (3 * u + 11 * v) + n2.at(u, v) * 9;
    const s = Math.sin(ph);
    const crest = smoothstep(0.55, 0.95, s) * 18 - smoothstep(-0.2, -0.75, s) * 0 - smoothstep(0.1, -0.6, s) * 10;
    const amp = 0.5 + 0.5 * n1.at(u * 2 + 0.3, v * 2);
    return [c[0] + crest * amp, c[1] + crest * amp * 0.92, c[2] + crest * amp * 0.75];
  });
  const r = new Prng(3001);
  for (let i = 0; i < 900; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    wrapped(S, x, y, 2, (xx, yy) => dot(ctx, xx, yy, 0.5 * k, r.chance(0.6) ? 'rgba(150,115,60,0.45)' : 'rgba(255,248,220,0.6)'));
  }
  for (let i = 0; i < 18; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    const rx = r.range(0.9, 1.8) * k;
    wrapped(S, x, y, 4, (xx, yy) => pebble(ctx, xx, yy, rx, rx * 0.7, '#b59a72', 'rgba(255,245,225,0.85)', 'rgba(90,60,25,0.4)'));
  }
}

function paintSnow(ctx: Ctx, S: number, k: number): void {
  const n1 = new PFbm(8, 3, 401);
  const n2 = new PFbm(4, 3, 402);
  const base: RGB = [234, 241, 249];
  const shadow: RGB = [190, 206, 228];
  const white: RGB = [253, 254, 255];
  const e = 1 / 200;
  fillBase(ctx, S, (u, v) => {
    const a = n1.at(u, v);
    let c = mixRGB(base, shadow, smoothstep(0.56, 0.8, a) * 0.55);
    c = mixRGB(c, white, smoothstep(0.46, 0.28, a) * 0.75);
    // soft drifts: emboss of a broad noise, lit from the top-left, blue in the lee
    const sl = (n2.at(u - e, v - e) - n2.at(u + e, v + e)) * 260;
    const lit = Math.max(0, sl), lee = Math.min(0, sl);
    return [c[0] + lit * 0.5 + lee * 1.1, c[1] + lit * 0.5 + lee * 0.8, c[2] + lit * 0.4 + lee * 0.35];
  });
  const r = new Prng(4001);
  for (let i = 0; i < 240; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    const big = r.chance(0.12);
    wrapped(S, x, y, 3, (xx, yy) => {
      dot(ctx, xx, yy, (big ? 0.85 : 0.5) * k, 'rgba(255,255,255,0.95)');
      if (big) {
        ctx.fillStyle = 'rgba(255,255,255,0.55)';
        ctx.fillRect(xx - 1.8 * k, yy - 0.25 * k, 3.6 * k, 0.5 * k);
        ctx.fillRect(xx - 0.25 * k, yy - 1.8 * k, 0.5 * k, 3.6 * k);
      }
    });
  }
  for (let i = 0; i < 140; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    wrapped(S, x, y, 2, (xx, yy) => dot(ctx, xx, yy, 0.5 * k, 'rgba(120,150,195,0.3)'));
  }
  // tiny wind scallops
  ctx.lineCap = 'round';
  for (let i = 0; i < 40; i++) {
    const x = r.range(0, S), y = r.range(0, S), w = r.range(3, 6) * k;
    wrapped(S, x, y, w + 2, (xx, yy) => {
      ctx.strokeStyle = 'rgba(150,175,212,0.35)';
      ctx.lineWidth = 0.9 * k;
      ctx.beginPath();
      ctx.moveTo(xx - w, yy);
      ctx.quadraticCurveTo(xx, yy + 1.6 * k, xx + w, yy);
      ctx.stroke();
      ctx.strokeStyle = 'rgba(255,255,255,0.8)';
      ctx.beginPath();
      ctx.moveTo(xx - w, yy - 0.9 * k);
      ctx.quadraticCurveTo(xx, yy + 0.7 * k, xx + w, yy - 0.9 * k);
      ctx.stroke();
    });
  }
}

function paintSwamp(ctx: Ctx, S: number, k: number): void {
  const n1 = new PFbm(4, 3, 501);
  const np = new PFbm(4, 3, 502);
  const n3 = new PNoise(32, 503);
  const mud = ramp([[0.2, '#30331c'], [0.45, '#454a2a'], [0.65, '#5a6034'], [0.85, '#727a42']]);
  const water: RGB = [40, 62, 54];
  const deep: RGB = [28, 44, 40];
  const rim: RGB = [128, 150, 108];
  fillBase(ctx, S, (u, v) => {
    let t = 0.86 * n1.at(u, v) + 0.14 * n3.at(u * 32, v * 32);
    t = (t - 0.5) * 1.35 + 0.5;
    let c = mud(t);
    const p = np.at(u, v);
    if (p > 0.56) {
      // wet dark mud around each puddle (all transitions are smooth so the edges stay anti-aliased)
      c = mixRGB(c, [36, 40, 22], smoothstep(0.56, 0.6, p) * 0.5 * (1 - smoothstep(0.6, 0.625, p)));
      // puddle: dark murky water, lighter rim on the lower-right (reflected sky), shadowed upper-left bank
      const inner = smoothstep(0.6, 0.7, p);
      if (inner > 0) c = mixRGB(c, mixRGB(water, deep, smoothstep(0.66, 0.8, p)), inner);
      const rw = smoothstep(0.59, 0.606, p) * (1 - smoothstep(0.624, 0.642, p)) * 0.55;
      if (rw > 0) {
        const pg = np.at(u - 0.008, v - 0.008) - p; // >0: we are on the lower-right side of the slope
        c = mixRGB(c, mixRGB([26, 30, 18], rim, smoothstep(-0.006, 0.006, pg)), rw);
      }
    }
    return c;
  });
  const r = new Prng(5001);
  // lily pads on puddles
  for (let i = 0; i < 60; i++) {
    const u = r.next(), v = r.next();
    if (np.at(u, v) < 0.68) continue;
    const x = u * S, y = v * S, rr = r.range(1.4, 2.4) * k;
    const a0 = r.range(0, Math.PI * 2);
    wrapped(S, x, y, 4, (xx, yy) => {
      ctx.fillStyle = 'rgba(20,35,20,0.5)';
      ctx.beginPath();
      ctx.ellipse(xx + 0.6 * k, yy + 0.6 * k, rr, rr * 0.7, 0, 0, Math.PI * 2);
      ctx.fill();
      ctx.fillStyle = '#5f8f3c';
      ctx.beginPath();
      ctx.ellipse(xx, yy, rr, rr * 0.7, 0, a0 + 0.35, a0 + Math.PI * 2);
      ctx.lineTo(xx, yy);
      ctx.fill();
      dot(ctx, xx - rr * 0.3, yy - rr * 0.25, rr * 0.35, 'rgba(170,210,120,0.6)');
    });
  }
  // grass tufts and reeds on the mud
  ctx.lineCap = 'round';
  for (let i = 0; i < 90; i++) {
    const u = r.next(), v = r.next();
    if (np.at(u, v) > 0.6) continue;
    const x = u * S, y = v * S;
    const reed = r.chance(0.35);
    const n = reed ? r.int(3, 6) : r.int(3, 5);
    const parts = Array.from({ length: n }, () => [r.range(-3, 3) * k, r.range(-0.35, 0.35), r.range(reed ? 5 : 2.5, reed ? 9 : 4.5) * k] as const);
    wrapped(S, x, y, 12 * k, (xx, yy) => {
      for (const [ox, a, len] of parts) {
        ctx.strokeStyle = reed ? 'rgba(122,132,60,0.9)' : 'rgba(84,110,44,0.75)';
        ctx.lineWidth = (reed ? 1.1 : 0.9) * k;
        ctx.beginPath();
        ctx.moveTo(xx + ox, yy);
        const tx = xx + ox + Math.sin(a) * len, ty = yy - Math.cos(a) * len;
        ctx.lineTo(tx, ty);
        ctx.stroke();
        if (reed && len > 7 * k) {
          ctx.fillStyle = '#5a3c22';
          ctx.beginPath();
          ctx.ellipse(tx, ty + 1.4 * k, 0.9 * k, 1.8 * k, a, 0, Math.PI * 2);
          ctx.fill();
        }
      }
    });
  }
  for (let i = 0; i < 500; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    wrapped(S, x, y, 2, (xx, yy) => dot(ctx, xx, yy, 0.55 * k, r.chance(0.5) ? 'rgba(20,24,12,0.45)' : 'rgba(140,150,90,0.35)'));
  }
}

function paintRough(ctx: Ctx, S: number, k: number): void {
  const n1 = new PFbm(4, 3, 601);
  const n2 = new PFbm(8, 3, 602);
  const hill = new PFbm(4, 2, 603);
  const col = ramp([[0.2, '#6a5a3c'], [0.45, '#8c7650'], [0.65, '#a58e63'], [0.88, '#c2ad80']]);
  const grey: RGB = [138, 134, 122];
  fillBase(ctx, S, (u, v) => {
    let t = 0.6 * n1.at(u, v) + 0.4 * n2.at(u, v);
    t = (t - 0.5) * 1.4 + 0.5;
    let c = col(t);
    c = mixRGB(c, grey, smoothstep(0.55, 0.75, n2.at(u + 0.37, v + 0.21)) * 0.6);
    // low bumps lit from the top-left
    const e = 1 / 256;
    const sl = (hill.at(u - e, v - e) - hill.at(u + e, v + e)) * 420;
    return [c[0] + sl, c[1] + sl, c[2] + sl * 0.9];
  });
  const r = new Prng(6001);
  for (let i = 0; i < 36; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    const seed = r.int(0, 1e9);
    wrapped(S, x, y, 18 * k, (xx, yy) => {
      crack(ctx, new Prng(seed), xx + 0.7 * k, yy + 0.7 * k, 14 * k, 'rgba(220,200,160,0.35)', 0.8 * k);
      crack(ctx, new Prng(seed), xx, yy, 14 * k, 'rgba(50,38,24,0.55)', 0.9 * k);
    });
  }
  for (let i = 0; i < 600; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    wrapped(S, x, y, 2, (xx, yy) => dot(ctx, xx, yy, 0.55 * k, r.chance(0.5) ? 'rgba(60,48,30,0.45)' : 'rgba(220,205,170,0.45)'));
  }
  for (let i = 0; i < 70; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    const rx = r.range(1.2, 3) * k;
    const g = r.int(0, 2);
    wrapped(S, x, y, 5, (xx, yy) => pebble(ctx, xx, yy, rx, rx * 0.72, ['#8f8a7c', '#9d8f74', '#7d786c'][g], 'rgba(235,228,210,0.85)', 'rgba(40,30,18,0.5)'));
  }
  ctx.lineCap = 'round';
  for (let i = 0; i < 26; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    const parts = Array.from({ length: r.int(3, 6) }, () => [r.range(-0.7, 0.7), r.range(2, 4.5) * k] as const);
    wrapped(S, x, y, 6 * k, (xx, yy) => {
      for (const [a, len] of parts) {
        ctx.strokeStyle = 'rgba(170,150,70,0.8)';
        ctx.lineWidth = 0.9 * k;
        ctx.beginPath();
        ctx.moveTo(xx, yy);
        ctx.lineTo(xx + Math.sin(a) * len, yy - Math.cos(a) * len);
        ctx.stroke();
      }
    });
  }
}

let lavaNoise: { n1: PFbm; c1: PFbm; c2: PFbm; nm: PFbm; n3: PNoise } | null = null;
function lavaN() {
  return (lavaNoise ??= { n1: new PFbm(4, 3, 701), c1: new PFbm(4, 3, 702), c2: new PFbm(8, 3, 704), nm: new PFbm(2, 2, 705), n3: new PNoise(32, 703) });
}

/** Glow of the crack network at texture coords (u, v): [glow 0..1, halo 0..1]. */
function lavaCrack(u: number, v: number): [number, number] {
  const { c1, c2, nm } = lavaN();
  const mask = smoothstep(0.32, 0.62, nm.at(u, v));
  const r1 = 1 - Math.abs(2 * c1.at(u, v) - 1);
  const r2 = 1 - Math.abs(2 * c2.at(u, v) - 1);
  const major = smoothstep(0.925, 0.98, r1) * (0.45 + 0.55 * mask);
  const minor = smoothstep(0.955, 0.99, r2) * 0.7 * mask;
  const halo = smoothstep(0.8, 0.93, r1) * 0.32 * (0.4 + 0.6 * mask);
  return [Math.max(major, minor), halo];
}

function paintLava(ctx: Ctx, S: number, k: number): void {
  const { n1, n3 } = lavaN();
  const basalt = ramp([[0.2, '#161010'], [0.45, '#251c1a'], [0.7, '#352a26'], [0.9, '#463830']]);
  const glow = ramp([[0, '#4a1204'], [0.35, '#a82e08'], [0.65, '#f05a0e'], [0.88, '#ffa42a'], [1, '#ffe27a']]);
  const e = 1 / 240;
  fillBase(ctx, S, (u, v) => {
    let t = 0.8 * n1.at(u, v) + 0.2 * n3.at(u * 32, v * 32);
    t = (t - 0.5) * 1.5 + 0.5;
    let c = basalt(t);
    // cooled plates: emboss lit from the top-left
    const sl = (n1.at(u - e, v - e) - n1.at(u + e, v + e)) * 520;
    c = [c[0] + sl, c[1] + sl * 0.9, c[2] + sl * 0.8];
    // glowing crack network: major cracks (ridged noise) plus thin minor ones, denser in some areas
    const [g, halo] = lavaCrack(u, v);
    if (halo > 0) c = mixRGB(c, [120, 30, 8], halo);
    if (g > 0) c = mixRGB(c, glow(g), Math.min(1, g * 1.3));
    return c;
  });
  const r = new Prng(7001);
  for (let i = 0; i < 260; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    wrapped(S, x, y, 2, (xx, yy) => dot(ctx, xx, yy, 0.55 * k, r.chance(0.75) ? 'rgba(110,100,95,0.35)' : 'rgba(255,140,40,0.5)'));
  }
}

/** Water modulation map: 128 = neutral; brighter wave crests and darker troughs. */
function paintWater(ctx: Ctx, S: number, k: number): void {
  const n1 = new PFbm(4, 3, 801);
  const n2 = new PFbm(16, 2, 802);
  fillBase(ctx, S, (u, v) => {
    const a = (n1.at(u, v) - 0.5) * 26 + (n2.at(u, v) - 0.5) * 10;
    const ph = Math.PI * 2 * (1 * u + 9 * v) + n1.at(u, v) * 10;
    const s = Math.sin(ph) * 4;
    const m = 128 + a + s;
    return [m, m, m];
  });
  const r = new Prng(8001);
  ctx.lineCap = 'round';
  for (let i = 0; i < 70; i++) {
    const x = r.range(0, S), y = r.range(0, S);
    const w = r.range(4, 9) * k;
    const bright = r.chance(0.75);
    wrapped(S, x, y, w + 4, (xx, yy) => {
      ctx.strokeStyle = 'rgba(70,70,70,0.35)';
      ctx.lineWidth = 1.2 * k;
      ctx.beginPath();
      ctx.moveTo(xx - w, yy + 1.2 * k);
      ctx.quadraticCurveTo(xx, yy - 1.2 * k, xx + w, yy + 1.2 * k);
      ctx.stroke();
      ctx.strokeStyle = bright ? 'rgba(200,200,200,0.55)' : 'rgba(170,170,170,0.4)';
      ctx.lineWidth = 1 * k;
      ctx.beginPath();
      ctx.moveTo(xx - w, yy);
      ctx.quadraticCurveTo(xx, yy - 2.2 * k, xx + w, yy);
      ctx.stroke();
    });
  }
}

const PAINTERS = [paintGrass, paintDirt, paintSand, paintSnow, paintSwamp, paintRough, paintLava, paintWater];

const texCache = new Map<number, TerrainTextures>();

/** Seamless textures for all 8 terrains at tile size T (cached per tile size). */
export function getTerrainTextures(T: number): TerrainTextures {
  const key = Math.round(T);
  let tx = texCache.get(key);
  if (tx) return tx;
  const S = Math.round(T * TEX_TILES);
  const k = T / 48;
  const data = new Uint8ClampedArray(PAINTERS.length * S * S * 4);
  // Every texture is read back once: a CPU-backed (willReadFrequently) canvas avoids GPU readback
  // stalls and Chrome's "multiple readback operations" warning.
  const cv = document.createElement('canvas');
  cv.width = cv.height = S;
  const ctx = cv.getContext('2d', { willReadFrequently: true })!;
  PAINTERS.forEach((paint, i) => {
    ctx.clearRect(0, 0, S, S);
    ctx.globalAlpha = 1;
    ctx.globalCompositeOperation = 'source-over';
    paint(ctx, S, k);
    data.set(ctx.getImageData(0, 0, S, S).data, i * S * S * 4);
  });
  const lavaGlow = new Uint8Array(S * S);
  for (let y = 0; y < S; y++) {
    for (let x = 0; x < S; x++) lavaGlow[y * S + x] = Math.round(Math.min(1, lavaCrack(x / S, y / S)[0] * 1.3) * 255);
  }
  tx = { S, data, lavaGlow };
  texCache.set(key, tx);
  return tx;
}

/** Average colour of each terrain texture (used for minimap-like fallbacks and sprite tinting). */
export function terrainAverage(T: number, terrain: number): [number, number, number] {
  const { S, data } = getTerrainTextures(T);
  let r = 0, g = 0, b = 0;
  const off = terrain * S * S * 4;
  const step = 97;
  let n = 0;
  for (let i = 0; i < S * S; i += step) {
    r += data[off + i * 4];
    g += data[off + i * 4 + 1];
    b += data[off + i * 4 + 2];
    n++;
  }
  return [clamp01(r / n / 255) * 255, clamp01(g / n / 255) * 255, clamp01(b / n / 255) * 255];
}
