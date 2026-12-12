// Procedural hero portraits (agent: map-art).
// A seeded bust in a faction frame: skin tone, face shape, eyes, brows, nose, mouth, hair style and
// colour, beard, age marks, face paint, and class/faction headgear and garments over a faction
// backdrop. Painted in a 100-unit space at 2x the output size and downsampled, so the same
// composition reads at 48 px and at 96 px. Light comes from the top-left.
import type { FactionId } from '../../../shared/types';
import { makeCanvas, mix, shade, type Ctx } from '../paint';
import { Prng } from './noise';

type Kind = 'might' | 'magic';

interface Look {
  skin: string; hair: string; eye: string; glowEyes: boolean;
  faceW: number; faceH: number; jaw: number; chin: number;
  hairStyle: number; fringe: number; beard: number; brow: number; mouth: number; age: number;
  headgear: number; scar: boolean; earring: boolean; paint: boolean; freckles: boolean;
}

const SKINS = ['#f3d2b4', '#ecc29e', '#dca67c', '#c68c60', '#a06a46', '#7a4c30'];
const HAIRS = ['#1e1612', '#3a261a', '#5e3a22', '#8a4a24', '#b0743a', '#d8b46a', '#ece0c2', '#a2a2aa', '#86301c'];
const EYES = ['#5a3a1e', '#3a6aa8', '#4a7a3a', '#6a7480', '#8a6a2a', '#2e2a28'];

function pickLook(seed: number, faction: FactionId, kind: Kind): Look {
  const r = new Prng((seed * 7919 + 13) >>> 0);
  let skin = r.pick(SKINS);
  if (faction === 'covenant' && r.chance(0.35)) skin = r.pick(['#d6cec6', '#c4bec8', '#bab2aa']);
  const age = r.chance(0.3) ? 2 : r.chance(0.4) ? 1 : 0;
  let hair = r.pick(HAIRS);
  if (age === 2 && r.chance(0.65)) hair = r.pick(['#ece8de', '#bcbcc4', '#a2a2aa']);
  const beardy = r.chance(0.5);
  const glowEyes = faction === 'covenant' && kind === 'magic' && r.chance(0.5);
  return {
    skin, hair, eye: glowEyes ? '#b47cff' : r.pick(EYES), glowEyes,
    faceW: r.range(13.6, 15.6), faceH: r.range(17.6, 19.6), jaw: r.range(0.78, 1.04), chin: r.range(0.32, 0.58),
    hairStyle: r.int(0, 6), fringe: r.int(0, 2), beard: beardy ? r.int(1, 5) : 0, brow: r.range(1.1, 1.9), mouth: r.range(-1, 1),
    age, headgear: r.next(), scar: r.chance(0.15), earring: !beardy && r.chance(0.3),
    paint: (faction === 'sylvan' && r.chance(0.35)) || (faction === 'covenant' && r.chance(0.25)),
    freckles: r.chance(0.18),
  };
}

interface Frame { outer: string; inner: string; bg0: string; bg1: string; far: string }
const FRAMES: Record<FactionId, Frame> = {
  dominion: { outer: '#c8a040', inner: '#5a3e0c', bg0: '#6a8cc8', bg1: '#1c2c58', far: '#2a3e74' },
  sylvan: { outer: '#8a6238', inner: '#34200c', bg0: '#78ac52', bg1: '#173016', far: '#204a20' },
  covenant: { outer: '#6e6474', inner: '#1c1622', bg0: '#74448e', bg1: '#140c1c', far: '#2a1a36' },
};

/** Paint a portrait into a new canvas of `size` px. */
export function renderPortrait(seed: number, faction: FactionId, kind: Kind, size: number): HTMLCanvasElement {
  const S = Math.max(96, size * 2);
  const [hc, ctx] = makeCanvas(S, S);
  ctx.scale(S / 100, S / 100);
  const look = pickLook(seed, faction, kind);
  const fr = FRAMES[faction];
  background(ctx, faction, fr, seed);
  ctx.save();
  ctx.beginPath();
  ctx.rect(5, 5, 90, 90);
  ctx.clip();
  // the bust is drawn in its own space and enlarged around the upper chest
  ctx.translate(50, 44);
  ctx.scale(1.22, 1.22);
  ctx.translate(-50, -44);
  bust(ctx, look, faction, kind, seed);
  ctx.restore();
  vignette(ctx);
  frame(ctx, fr);
  const [c, cctx] = makeCanvas(size, size);
  cctx.imageSmoothingEnabled = true;
  cctx.imageSmoothingQuality = 'high';
  cctx.drawImage(hc, 0, 0, size, size);
  return c;
}

// ---------------------------------------------------------------------------------------------
// backdrop and frame

function background(ctx: Ctx, faction: FactionId, fr: Frame, seed: number): void {
  const g = ctx.createRadialGradient(40, 32, 4, 50, 50, 74);
  g.addColorStop(0, fr.bg0);
  g.addColorStop(1, fr.bg1);
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, 100, 100);
  const r = new Prng((seed * 131 + 5) >>> 0);
  if (faction === 'dominion') {
    ctx.save();
    ctx.translate(46, 38);
    for (let i = 0; i < 16; i++) {
      ctx.rotate(Math.PI / 8);
      ctx.fillStyle = 'rgba(255,230,160,0.08)';
      ctx.beginPath();
      ctx.moveTo(0, 0);
      ctx.lineTo(-5, -75);
      ctx.lineTo(5, -75);
      ctx.closePath();
      ctx.fill();
    }
    ctx.restore();
    // distant towers with pointed roofs
    ctx.fillStyle = fr.far;
    for (const [x, w, h] of [[8, 7, 30], [17, 5, 22], [84, 8, 34], [93, 5, 24]]) {
      ctx.fillRect(x - w / 2, 100 - h, w, h);
      ctx.beginPath();
      ctx.moveTo(x - w / 2 - 1, 100 - h);
      ctx.lineTo(x, 100 - h - w * 1.1);
      ctx.lineTo(x + w / 2 + 1, 100 - h);
      ctx.fill();
    }
  } else if (faction === 'sylvan') {
    for (let i = 0; i < 16; i++) {
      ctx.fillStyle = `rgba(${r.chance(0.5) ? '230,255,170' : '140,210,100'},${r.range(0.06, 0.16)})`;
      ctx.beginPath();
      ctx.arc(r.range(5, 95), r.range(5, 60), r.range(3, 9), 0, Math.PI * 2);
      ctx.fill();
    }
    // tree silhouettes
    ctx.fillStyle = fr.far;
    for (const [x, s] of [[6, 1.1], [16, 0.8], [86, 1.2], [96, 0.9]]) {
      ctx.fillRect(x - 1.2 * s, 100 - 22 * s, 2.4 * s, 22 * s);
      for (let j = 0; j < 3; j++) {
        ctx.beginPath();
        ctx.moveTo(x - 9 * s + j * 1.6 * s, 100 - 12 * s - j * 9 * s);
        ctx.lineTo(x, 100 - 26 * s - j * 9 * s);
        ctx.lineTo(x + 9 * s - j * 1.6 * s, 100 - 12 * s - j * 9 * s);
        ctx.fill();
      }
    }
  } else {
    // ember sky and jagged spires
    const eg = ctx.createLinearGradient(0, 60, 0, 100);
    eg.addColorStop(0, 'rgba(255,110,40,0)');
    eg.addColorStop(1, 'rgba(255,110,40,0.28)');
    ctx.fillStyle = eg;
    ctx.fillRect(0, 60, 100, 40);
    ctx.fillStyle = fr.far;
    for (const [x, w, h] of [[7, 6, 36], [15, 4, 26], [86, 6, 40], [94, 4, 28]]) {
      ctx.beginPath();
      ctx.moveTo(x - w / 2, 100);
      ctx.lineTo(x - w / 2, 100 - h);
      ctx.lineTo(x, 100 - h - w * 2.4);
      ctx.lineTo(x + w / 2, 100 - h);
      ctx.lineTo(x + w / 2, 100);
      ctx.fill();
    }
    for (let i = 0; i < 18; i++) {
      ctx.fillStyle = `rgba(255,${Math.round(r.range(110, 190))},60,${r.range(0.25, 0.6)})`;
      ctx.beginPath();
      ctx.arc(r.range(5, 95), r.range(5, 85), r.range(0.5, 1.3), 0, Math.PI * 2);
      ctx.fill();
    }
  }
  // soft light behind the head
  const h = ctx.createRadialGradient(44, 38, 0, 44, 38, 36);
  h.addColorStop(0, 'rgba(255,250,230,0.3)');
  h.addColorStop(1, 'rgba(255,250,230,0)');
  ctx.fillStyle = h;
  ctx.fillRect(0, 0, 100, 100);
}

function vignette(ctx: Ctx): void {
  const g = ctx.createRadialGradient(46, 42, 30, 50, 50, 72);
  g.addColorStop(0, 'rgba(0,0,0,0)');
  g.addColorStop(1, 'rgba(0,0,0,0.38)');
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, 100, 100);
}

function frame(ctx: Ctx, fr: Frame): void {
  const w = 5.5;
  const p = new Path2D();
  p.rect(0, 0, 100, 100);
  p.rect(w, w, 100 - 2 * w, 100 - 2 * w);
  const g = ctx.createLinearGradient(0, 0, 100, 100);
  g.addColorStop(0, shade(fr.outer, 0.5));
  g.addColorStop(0.4, fr.outer);
  g.addColorStop(1, shade(fr.outer, -0.5));
  ctx.fillStyle = g;
  ctx.fill(p, 'evenodd');
  ctx.strokeStyle = fr.inner;
  ctx.lineWidth = 1.2;
  ctx.strokeRect(0.6, 0.6, 98.8, 98.8);
  ctx.strokeRect(w - 0.4, w - 0.4, 100 - 2 * w + 0.8, 100 - 2 * w + 0.8);
  ctx.strokeStyle = 'rgba(255,255,255,0.38)';
  ctx.lineWidth = 0.6;
  ctx.strokeRect(2, 2, 96, 96);
  for (const [x, y] of [[2.8, 2.8], [97.2, 2.8], [2.8, 97.2], [97.2, 97.2]]) {
    const sg = ctx.createRadialGradient(x - 0.6, y - 0.6, 0, x, y, 2.2);
    sg.addColorStop(0, '#ffffff');
    sg.addColorStop(0.5, shade(fr.outer, 0.2));
    sg.addColorStop(1, fr.inner);
    ctx.fillStyle = sg;
    ctx.beginPath();
    ctx.arc(x, y, 2.2, 0, Math.PI * 2);
    ctx.fill();
  }
  const ig = ctx.createLinearGradient(0, w, 0, w + 6);
  ig.addColorStop(0, 'rgba(0,0,0,0.4)');
  ig.addColorStop(1, 'rgba(0,0,0,0)');
  ctx.fillStyle = ig;
  ctx.fillRect(w, w, 100 - 2 * w, 6);
}

// ---------------------------------------------------------------------------------------------
// helpers

function fill(ctx: Ctx, p: Path2D, f: string | CanvasGradient, stroke: string | null, lw = 0.8): void {
  ctx.fillStyle = f;
  ctx.fill(p);
  if (stroke) {
    ctx.strokeStyle = stroke;
    ctx.lineWidth = lw;
    ctx.lineJoin = 'round';
    ctx.stroke(p);
  }
}

function rgbaHex(hex: string, a: number): string {
  const n = parseInt(hex.slice(1), 16);
  return `rgba(${(n >> 16) & 255},${(n >> 8) & 255},${n & 255},${a})`;
}

function hairGrad(ctx: Ctx, hair: string, x: number, y0: number, y1: number): CanvasGradient {
  const g = ctx.createLinearGradient(x - 12, y0, x + 10, y1);
  g.addColorStop(0, shade(hair, 0.32));
  g.addColorStop(0.45, hair);
  g.addColorStop(1, shade(hair, -0.45));
  return g;
}

/** Soft elliptical spot of `color` ('rgba(r,g,b,a)') fading to transparent. */
function blob(ctx: Ctx, x: number, y: number, rx: number, ry: number, color: string): void {
  const m = Math.max(rx, ry);
  const g = ctx.createRadialGradient(x, y, 0, x, y, m);
  g.addColorStop(0, color);
  g.addColorStop(1, color.replace(/[\d.]+\)$/, '0)'));
  ctx.save();
  ctx.translate(x, y);
  ctx.scale(rx / m, ry / m);
  ctx.translate(-x, -y);
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.arc(x, y, m, 0, Math.PI * 2);
  ctx.fill();
  ctx.restore();
}

function facePath(cx: number, cy: number, fw: number, fh: number, jaw: number, chin: number): Path2D {
  const p = new Path2D();
  p.moveTo(cx, cy - fh);
  p.bezierCurveTo(cx + fw * 1.05, cy - fh, cx + fw, cy - fh * 0.1, cx + fw * 0.98, cy + fh * 0.15);
  p.bezierCurveTo(cx + fw * jaw, cy + fh * 0.65, cx + fw * chin, cy + fh, cx, cy + fh);
  p.bezierCurveTo(cx - fw * chin, cy + fh, cx - fw * jaw, cy + fh * 0.65, cx - fw * 0.98, cy + fh * 0.15);
  p.bezierCurveTo(cx - fw, cy - fh * 0.1, cx - fw * 1.05, cy - fh, cx, cy - fh);
  p.closePath();
  return p;
}

// ---------------------------------------------------------------------------------------------
// the bust

function bust(ctx: Ctx, L: Look, faction: FactionId, kind: Kind, seed: number): void {
  const cx = 50, cy = 46;
  const fw = L.faceW, fh = L.faceH;
  const hood = kind === 'magic' && L.headgear < 0.5;
  const helm = kind === 'might' && L.headgear < 0.62;
  const circlet = !hood && !helm && L.headgear < 0.85;
  const longHair = L.hairStyle === 1 || L.hairStyle === 4;
  if (!hood && !helm && (longHair || L.hairStyle === 5)) backHair(ctx, L, cx, cy, fw);
  if (hood) hoodBack(ctx, faction, cx, cy, fw);
  garment(ctx, faction, kind, cx);
  // neck with the jaw's shadow
  const neck = new Path2D();
  neck.moveTo(cx - 6.6, cy + fh * 0.55);
  neck.lineTo(cx - 7.4, cy + fh + 10);
  neck.lineTo(cx + 7.4, cy + fh + 10);
  neck.lineTo(cx + 6.6, cy + fh * 0.55);
  neck.closePath();
  const ng = ctx.createLinearGradient(cx - 7, 0, cx + 7, 0);
  ng.addColorStop(0, shade(L.skin, -0.08));
  ng.addColorStop(1, shade(L.skin, -0.42));
  fill(ctx, neck, ng, shade(L.skin, -0.6), 0.6);
  ctx.save();
  ctx.clip(neck);
  ctx.fillStyle = 'rgba(50,20,10,0.32)';
  ctx.beginPath();
  ctx.ellipse(cx, cy + fh * 0.8, 9, 4.6, 0, 0, Math.PI * 2);
  ctx.fill();
  ctx.restore();
  collar(ctx, faction, kind, cx, cy + fh + 7.5);
  // ears
  for (const sx of [-1, 1]) {
    const ex = cx + sx * (fw - 0.4), ey = cy + 2;
    const ear = new Path2D();
    ear.ellipse(ex, ey, 2.7, 4.5, sx * 0.2, 0, Math.PI * 2);
    fill(ctx, ear, sx < 0 ? shade(L.skin, -0.05) : shade(L.skin, -0.28), shade(L.skin, -0.58), 0.6);
    ctx.strokeStyle = rgbaHex(shade(L.skin, -0.5), 0.6);
    ctx.lineWidth = 0.5;
    ctx.beginPath();
    ctx.arc(ex + sx * 0.3, ey, 1.6, -Math.PI / 2, Math.PI / 2, sx < 0);
    ctx.stroke();
    if (L.earring && sx < 0) {
      ctx.fillStyle = '#e8c547';
      ctx.beginPath();
      ctx.arc(ex - 0.4, ey + 4.8, 1.1, 0, Math.PI * 2);
      ctx.fill();
    }
  }
  // face
  const face = facePath(cx, cy, fw, fh, L.jaw, L.chin);
  const fg = ctx.createRadialGradient(cx - fw * 0.35, cy - fh * 0.32, 2, cx + fw * 0.1, cy + fh * 0.1, fw * 1.6);
  fg.addColorStop(0, shade(L.skin, 0.2));
  fg.addColorStop(0.5, L.skin);
  fg.addColorStop(1, shade(L.skin, -0.36));
  fill(ctx, face, fg, shade(L.skin, -0.6), 0.9);
  ctx.save();
  ctx.clip(face);
  // shadow side
  const sg = ctx.createLinearGradient(cx + 2, 0, cx + fw, 0);
  sg.addColorStop(0, 'rgba(60,25,12,0)');
  sg.addColorStop(1, 'rgba(60,25,12,0.3)');
  ctx.fillStyle = sg;
  ctx.fillRect(cx, cy - fh, fw + 2, fh * 2 + 4);
  // forehead light, cheekbone light, cheek warmth, jaw shade
  blob(ctx, cx - 4, cy - fh * 0.55, 7, 4, 'rgba(255,248,235,0.22)');
  blob(ctx, cx - 8, cy + 4, 4, 2.6, 'rgba(255,245,230,0.2)');
  for (const sx of [-1, 1]) blob(ctx, cx + sx * 8, cy + 8, 4.6, 3.4, 'rgba(225,95,80,0.2)');
  blob(ctx, cx + 2, cy + fh + 1, fw * 0.7, 3.4, 'rgba(70,30,15,0.25)');
  if (L.beard === 1) {
    ctx.fillStyle = rgbaHex(L.hair, 0.3);
    ctx.beginPath();
    ctx.ellipse(cx, cy + fh * 0.6, fw * 0.82, fh * 0.44, 0, 0, Math.PI);
    ctx.fill();
  }
  if (L.age >= 1) {
    ctx.strokeStyle = 'rgba(90,40,20,0.36)';
    ctx.lineWidth = 0.6;
    ctx.beginPath();
    ctx.moveTo(cx - 4.8, cy + 8.6);
    ctx.quadraticCurveTo(cx - 6.8, cy + 12, cx - 5.4, cy + 15.4);
    ctx.moveTo(cx + 4.8, cy + 8.6);
    ctx.quadraticCurveTo(cx + 6.8, cy + 12, cx + 5.4, cy + 15.4);
    if (L.age >= 2) {
      ctx.moveTo(cx - 6, cy - 9.5);
      ctx.quadraticCurveTo(cx, cy - 10.4, cx + 6, cy - 9.5);
      ctx.moveTo(cx - 5, cy - 12);
      ctx.quadraticCurveTo(cx, cy - 12.8, cx + 5, cy - 12);
      ctx.moveTo(cx + 10, cy + 0.5);
      ctx.lineTo(cx + 11.6, cy - 0.5);
      ctx.moveTo(cx - 10, cy + 0.5);
      ctx.lineTo(cx - 11.6, cy - 0.5);
    }
    ctx.stroke();
  }
  if (L.freckles) {
    const r = new Prng((seed * 17 + 3) >>> 0);
    ctx.fillStyle = rgbaHex(shade(L.skin, -0.45), 0.45);
    for (let i = 0; i < 14; i++) {
      const sx = r.chance(0.5) ? -1 : 1;
      ctx.beginPath();
      ctx.arc(cx + sx * r.range(3, 9), cy + r.range(4, 8), r.range(0.3, 0.55), 0, Math.PI * 2);
      ctx.fill();
    }
  }
  if (L.paint) facePaint(ctx, faction, cx, cy);
  ctx.restore();
  // rim light on the lit cheek
  ctx.strokeStyle = 'rgba(255,240,220,0.4)';
  ctx.lineWidth = 1;
  ctx.beginPath();
  ctx.ellipse(cx, cy, fw - 1, fh - 1, 0, Math.PI * 0.86, Math.PI * 1.24);
  ctx.stroke();
  features(ctx, L, cx, cy, kind);
  if (L.scar) {
    ctx.strokeStyle = 'rgba(150,55,45,0.75)';
    ctx.lineWidth = 0.8;
    ctx.beginPath();
    ctx.moveTo(cx + 5, cy - 6);
    ctx.lineTo(cx + 9, cy + 6);
    ctx.stroke();
    ctx.strokeStyle = 'rgba(255,220,200,0.4)';
    ctx.lineWidth = 0.4;
    ctx.beginPath();
    ctx.moveTo(cx + 4.6, cy - 6);
    ctx.lineTo(cx + 8.6, cy + 6);
    ctx.stroke();
  }
  if (L.beard >= 2) beard(ctx, L, cx, cy, fw, fh);
  if (hood) hoodFront(ctx, faction, cx, cy, fw, fh);
  else if (helm) helmet(ctx, faction, cx, cy, fw, fh);
  else {
    hairTop(ctx, L, cx, cy, fw, fh);
    if (circlet) circletOn(ctx, faction, kind, cx, cy, fw, fh);
  }
}

function facePaint(ctx: Ctx, faction: FactionId, cx: number, cy: number): void {
  if (faction === 'sylvan') {
    // green woad stripes across the cheeks
    ctx.strokeStyle = 'rgba(60,130,60,0.6)';
    ctx.lineWidth = 1.1;
    ctx.lineCap = 'round';
    for (const sx of [-1, 1]) {
      for (let i = 0; i < 2; i++) {
        ctx.beginPath();
        ctx.moveTo(cx + sx * 4.5, cy + 5 + i * 2.2);
        ctx.lineTo(cx + sx * 10.5, cy + 3.6 + i * 2.2);
        ctx.stroke();
      }
    }
  } else {
    // ash mark down over the eye
    ctx.strokeStyle = 'rgba(40,30,40,0.55)';
    ctx.lineWidth = 1.4;
    ctx.lineCap = 'round';
    ctx.beginPath();
    ctx.moveTo(cx - 6.4, cy - 8);
    ctx.lineTo(cx - 6.4, cy + 8);
    ctx.stroke();
  }
}

function features(ctx: Ctx, L: Look, cx: number, cy: number, kind: Kind): void {
  const ey = cy + 1.6;
  const pale = L.hair === '#ece0c2' || L.hair === '#ece8de';
  const browCol = shade(pale ? '#9a8a70' : L.hair, -0.28);
  for (const sx of [-1, 1]) {
    const ex = cx + sx * 6.4;
    // socket shade
    blob(ctx, ex + 0.4, ey - 0.6, 5, 3.2, 'rgba(80,35,18,0.22)');
    // white of the eye
    const eye = new Path2D();
    eye.moveTo(ex - 3.9, ey + 0.1);
    eye.quadraticCurveTo(ex - 0.4, ey - 3.2, ex + 3.9, ey);
    eye.quadraticCurveTo(ex + 0.2, ey + 2.4, ex - 3.9, ey + 0.1);
    ctx.fillStyle = '#f4efe6';
    ctx.fill(eye);
    ctx.save();
    ctx.clip(eye);
    // iris with the lid's shadow
    const ig = ctx.createRadialGradient(ex + 0.3, ey + 0.4, 0.2, ex + 0.3, ey - 0.2, 2.3);
    ig.addColorStop(0, L.glowEyes ? '#ffffff' : shade(L.eye, 0.35));
    ig.addColorStop(0.7, L.eye);
    ig.addColorStop(1, shade(L.eye, -0.5));
    ctx.fillStyle = ig;
    ctx.beginPath();
    ctx.arc(ex + 0.3, ey - 0.2, 2.2, 0, Math.PI * 2);
    ctx.fill();
    if (!L.glowEyes) {
      ctx.fillStyle = '#120a06';
      ctx.beginPath();
      ctx.arc(ex + 0.3, ey - 0.2, 0.95, 0, Math.PI * 2);
      ctx.fill();
    }
    ctx.fillStyle = 'rgba(40,20,10,0.28)';
    ctx.fillRect(ex - 4, ey - 3.4, 8, 1.6);
    ctx.restore();
    ctx.fillStyle = '#ffffff';
    ctx.beginPath();
    ctx.arc(ex - 0.5, ey - 1, 0.55, 0, Math.PI * 2);
    ctx.fill();
    // upper lid line with a small wing at the outer corner; faint lower lid
    ctx.strokeStyle = '#26160c';
    ctx.lineWidth = 1.15;
    ctx.lineCap = 'round';
    ctx.beginPath();
    ctx.moveTo(ex - 4, ey + 0.2);
    ctx.quadraticCurveTo(ex - 0.4, ey - 3.4, ex + 4.1, ey - 0.1);
    ctx.stroke();
    ctx.beginPath();
    const outer = ex + sx * 4.1;
    ctx.moveTo(outer, ey - 0.1);
    ctx.lineTo(outer + sx * 0.9, ey - 0.8);
    ctx.stroke();
    ctx.strokeStyle = rgbaHex(shade(L.skin, -0.55), 0.55);
    ctx.lineWidth = 0.5;
    ctx.beginPath();
    ctx.moveTo(ex - 3.2, ey + 1);
    ctx.quadraticCurveTo(ex, ey + 2.6, ex + 3.4, ey + 0.6);
    ctx.stroke();
    if (L.glowEyes) blob(ctx, ex + 0.3, ey - 0.2, 4, 3, 'rgba(190,140,255,0.45)');
    // tapered brow (a sterner tilt for might classes)
    const tilt = kind === 'might' ? 1 : 0;
    const bi = ex - sx * 3.9, bo = ex + sx * 4.3;
    const by = ey - 4.6;
    const br = new Path2D();
    br.moveTo(bi, by + 0.6 + tilt * 0.6 - L.brow * 0.5);
    br.quadraticCurveTo(ex, by - 1.8 - L.brow * 0.5, bo, by + 0.4 - tilt * 0.3);
    br.quadraticCurveTo(ex, by - 1.6 + L.brow * 0.5, bi, by + 0.6 + tilt * 0.6 + L.brow * 0.5);
    br.closePath();
    ctx.fillStyle = browCol;
    ctx.fill(br);
  }
  // nose: bridge shade on the far side, nostrils, tip highlight, cast shadow
  const ns = ctx.createLinearGradient(cx, 0, cx + 3.2, 0);
  ns.addColorStop(0, 'rgba(70,30,15,0)');
  ns.addColorStop(1, 'rgba(70,30,15,0.3)');
  ctx.fillStyle = ns;
  ctx.beginPath();
  ctx.moveTo(cx + 0.6, cy + 0.5);
  ctx.quadraticCurveTo(cx + 2.8, cy + 6, cx + 3.2, cy + 9.4);
  ctx.lineTo(cx + 0.6, cy + 9.6);
  ctx.closePath();
  ctx.fill();
  blob(ctx, cx + 0.8, cy + 10.8, 3.6, 1.3, 'rgba(70,28,14,0.32)');
  ctx.strokeStyle = shade(L.skin, -0.5);
  ctx.lineWidth = 0.75;
  ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(cx - 2.6, cy + 8.6);
  ctx.quadraticCurveTo(cx - 2.2, cy + 10, cx - 0.8, cy + 9.8);
  ctx.moveTo(cx + 3.2, cy + 8.6);
  ctx.quadraticCurveTo(cx + 2.8, cy + 10, cx + 1.4, cy + 9.8);
  ctx.stroke();
  blob(ctx, cx - 0.3, cy + 7.4, 1.4, 1.2, 'rgba(255,245,230,0.5)');
  blob(ctx, cx - 0.4, cy + 3.4, 0.8, 2.6, 'rgba(255,245,230,0.3)');
  // mouth
  const my = cy + 13.8;
  const lip = mix(L.skin, '#a8483a', 0.42);
  ctx.fillStyle = shade(lip, -0.1);
  ctx.beginPath();
  ctx.moveTo(cx - 4.4, my);
  ctx.quadraticCurveTo(cx - 1.6, my - 1.6, cx, my - 0.8);
  ctx.quadraticCurveTo(cx + 1.6, my - 1.6, cx + 4.4, my);
  ctx.closePath();
  ctx.fill();
  ctx.fillStyle = lip;
  ctx.beginPath();
  ctx.moveTo(cx - 4, my);
  ctx.quadraticCurveTo(cx, my + 3 + L.mouth * 0.3, cx + 4, my);
  ctx.closePath();
  ctx.fill();
  blob(ctx, cx - 0.6, my + 1.3, 1.6, 0.6, 'rgba(255,240,230,0.35)');
  ctx.strokeStyle = shade(lip, -0.55);
  ctx.lineWidth = 0.75;
  ctx.beginPath();
  ctx.moveTo(cx - 4.6, my - L.mouth * 0.5);
  ctx.quadraticCurveTo(cx, my + 0.6 + L.mouth * 0.5, cx + 4.6, my - L.mouth * 0.5);
  ctx.stroke();
  blob(ctx, cx, my + 4.2, 3.4, 1.2, 'rgba(70,28,14,0.22)');
  blob(ctx, cx - 1.4, my + 6.4, 2.2, 1.4, 'rgba(255,245,230,0.18)');
}

function beard(ctx: Ctx, L: Look, cx: number, cy: number, fw: number, fh: number): void {
  const col = L.hair;
  if (L.beard === 2 || L.beard === 5 || L.beard === 4) {
    // full (2), long (5) or forked (4) beard; the mouth stays visible
    const len = L.beard === 5 ? 15 : L.beard === 4 ? 10 : 5;
    const p = new Path2D();
    p.moveTo(cx - fw * 0.96, cy + 1);
    p.quadraticCurveTo(cx - fw * 0.95, cy + fh + len * 0.5, cx - (L.beard === 4 ? 3 : 0), cy + fh + len);
    if (L.beard === 4) {
      p.lineTo(cx, cy + fh + len * 0.6);
      p.lineTo(cx + 3, cy + fh + len);
    }
    p.quadraticCurveTo(cx + fw * 0.95, cy + fh + len * 0.5, cx + fw * 0.96, cy + 1);
    p.lineTo(cx + fw * 0.72, cy + 6);
    p.quadraticCurveTo(cx + 6.4, cy + 11.4, cx + 4.8, cy + 12.6);
    p.quadraticCurveTo(cx, cy + 11.2, cx - 4.8, cy + 12.6);
    p.quadraticCurveTo(cx - 6.4, cy + 11.4, cx - fw * 0.72, cy + 6);
    p.closePath();
    fill(ctx, p, hairGrad(ctx, col, cx, cy, cy + fh + len), shade(col, -0.55), 0.7);
    ctx.save();
    ctx.clip(p);
    ctx.lineWidth = 0.55;
    for (let i = -6; i <= 6; i++) {
      ctx.strokeStyle = i % 2 ? rgbaHex(shade(col, -0.45), 0.55) : rgbaHex(shade(col, 0.4), 0.4);
      ctx.beginPath();
      ctx.moveTo(cx + i * 2.2, cy + 8);
      ctx.quadraticCurveTo(cx + i * 2.4, cy + fh, cx + i * 1.4, cy + fh + len);
      ctx.stroke();
    }
    ctx.restore();
    // the lower lip shows through
    ctx.fillStyle = mix(L.skin, '#a8483a', 0.42);
    ctx.beginPath();
    ctx.ellipse(cx, cy + 14.6, 3.4, 1.2, 0, 0, Math.PI * 2);
    ctx.fill();
  } else if (L.beard === 3) {
    const p = new Path2D();
    p.moveTo(cx - 3.6, cy + 15.6);
    p.quadraticCurveTo(cx - 3, cy + fh + 4, cx, cy + fh + 6.5);
    p.quadraticCurveTo(cx + 3, cy + fh + 4, cx + 3.6, cy + 15.6);
    p.quadraticCurveTo(cx, cy + 16.6, cx - 3.6, cy + 15.6);
    fill(ctx, p, hairGrad(ctx, col, cx, cy + 14, cy + fh + 6), shade(col, -0.55), 0.6);
  }
  // moustache
  const m = new Path2D();
  m.moveTo(cx, cy + 11.4);
  m.quadraticCurveTo(cx - 4.2, cy + 10.4, cx - 6.8, cy + 14.8);
  m.quadraticCurveTo(cx - 3.2, cy + 12.8, cx, cy + 13);
  m.quadraticCurveTo(cx + 3.2, cy + 12.8, cx + 6.8, cy + 14.8);
  m.quadraticCurveTo(cx + 4.2, cy + 10.4, cx, cy + 11.4);
  fill(ctx, m, hairGrad(ctx, col, cx, cy + 10, cy + 15), shade(col, -0.6), 0.5);
}

function backHair(ctx: Ctx, L: Look, cx: number, cy: number, fw: number): void {
  const len = L.hairStyle === 1 ? 34 : L.hairStyle === 4 ? 22 : 12;
  const p = new Path2D();
  p.moveTo(cx - fw - 2, cy - 8);
  p.bezierCurveTo(cx - fw - 7, cy + len * 0.4, cx - fw - 5, cy + len * 0.8, cx - fw - 1, cy + len);
  p.lineTo(cx + fw + 1, cy + len);
  p.bezierCurveTo(cx + fw + 5, cy + len * 0.8, cx + fw + 7, cy + len * 0.4, cx + fw + 2, cy - 8);
  p.closePath();
  fill(ctx, p, hairGrad(ctx, shade(L.hair, -0.15), cx, cy - 10, cy + len), shade(L.hair, -0.6), 0.7);
}

/** Hair on top of the head: a dome with a shaped hairline, sheen and locks that follow the skull. */
function hairTop(ctx: Ctx, L: Look, cx: number, cy: number, fw: number, fh: number): void {
  const col = L.hair;
  const st = L.hairStyle;
  const out = shade(col, -0.58);
  if (st === 2) {
    // bald crown with hair at the sides and back
    for (const sx of [-1, 1]) {
      const s = new Path2D();
      s.moveTo(cx + sx * (fw + 0.8), cy - 6);
      s.quadraticCurveTo(cx + sx * (fw + 2.4), cy + 1, cx + sx * (fw - 0.2), cy + 6);
      s.lineTo(cx + sx * (fw - 1.6), cy - 1);
      s.quadraticCurveTo(cx + sx * (fw - 1), cy - 5, cx + sx * (fw - 2), cy - 8);
      s.closePath();
      fill(ctx, s, hairGrad(ctx, col, cx, cy - 8, cy + 6), out, 0.5);
    }
    blob(ctx, cx - 5, cy - fh + 4.6, 5, 2.4, 'rgba(255,255,255,0.3)');
    return;
  }
  const sideY = st === 0 || st === 3 || st === 6 ? cy + 2.5 : cy + 8;
  const p = new Path2D();
  p.moveTo(cx - fw - 1.6, sideY);
  p.bezierCurveTo(cx - fw - 3.4, cy - fh * 0.7, cx - fw * 0.7, cy - fh - 5.6, cx + 0.5, cy - fh - 5.2);
  p.bezierCurveTo(cx + fw * 0.8, cy - fh - 5.2, cx + fw + 3.4, cy - fh * 0.7, cx + fw + 1.6, sideY);
  // sideburn / side lock down to sideY, then the hairline across the forehead
  p.lineTo(cx + fw - 1.2, sideY - 1);
  p.lineTo(cx + fw - 0.8, cy - fh * 0.3);
  if (st === 6) {
    // swept back with a widow's peak
    p.quadraticCurveTo(cx + fw * 0.45, cy - fh * 0.78, cx, cy - fh * 0.56);
    p.quadraticCurveTo(cx - fw * 0.45, cy - fh * 0.78, cx - fw + 0.8, cy - fh * 0.3);
  } else if (L.fringe === 0) {
    // side-swept fringe falling to the left
    p.bezierCurveTo(cx + fw * 0.4, cy - fh * 0.62, cx - fw * 0.2, cy - fh * 0.5, cx - fw * 0.7, cy - fh * 0.2);
    p.lineTo(cx - fw + 0.8, cy - fh * 0.12);
  } else if (L.fringe === 1) {
    // centre parting
    p.quadraticCurveTo(cx + fw * 0.5, cy - fh * 0.5, cx + 0.5, cy - fh * 0.8);
    p.quadraticCurveTo(cx - fw * 0.5, cy - fh * 0.5, cx - fw + 0.8, cy - fh * 0.3);
  } else {
    // short straight fringe with jagged tips
    const n = 6;
    for (let i = 0; i <= n; i++) {
      const x = cx + fw - 1.5 - (i / n) * (fw * 2 - 3);
      p.lineTo(x, cy - fh * 0.46 + (i % 2 ? 1.6 : 0));
    }
    p.lineTo(cx - fw + 0.8, cy - fh * 0.3);
  }
  p.lineTo(cx - fw + 1.2, sideY - 1);
  p.closePath();
  fill(ctx, p, hairGrad(ctx, col, cx, cy - fh - 5, cy), out, 0.75);
  ctx.save();
  ctx.clip(p);
  // locks radiating from the crown, following the skull
  const crownX = st === 6 ? cx : L.fringe === 1 ? cx + 0.5 : cx + 4;
  const crownY = cy - fh - 6;
  for (let i = 0; i < 16; i++) {
    const a = Math.PI * (0.08 + (i / 15) * 0.84);
    const ex = cx + Math.cos(Math.PI - a) * (fw + 3), ey = cy - fh * 0.15 - Math.sin(a) * fh * 0.35;
    ctx.strokeStyle = i % 3 === 0 ? rgbaHex(shade(col, 0.45), 0.3) : rgbaHex(shade(col, -0.5), i % 2 ? 0.34 : 0.2);
    ctx.lineWidth = i % 3 === 0 ? 0.8 : 0.6;
    ctx.beginPath();
    ctx.moveTo(crownX, crownY);
    ctx.quadraticCurveTo((crownX + ex) / 2 + (ex - cx) * 0.25, crownY + 2, ex, ey + 4);
    ctx.stroke();
  }
  // sheen band
  ctx.strokeStyle = rgbaHex(shade(col, 0.6), 0.4);
  ctx.lineWidth = 2.4;
  ctx.beginPath();
  ctx.ellipse(cx - 1, cy - fh * 0.55, fw * 0.75, fh * 0.42, 0, Math.PI * 1.1, Math.PI * 1.55);
  ctx.stroke();
  ctx.restore();
  // shadow the hair casts on the forehead
  ctx.save();
  ctx.clip(facePath(cx, cy, L.faceW, L.faceH, L.jaw, L.chin));
  blob(ctx, cx + 1, cy - fh * 0.42, fw * 0.9, 3, 'rgba(50,20,10,0.25)');
  ctx.restore();
  if (st === 1 || st === 4) {
    // side locks falling in front of the shoulders
    const len = st === 1 ? 30 : 18;
    for (const sx of [-1, 1]) {
      const s = new Path2D();
      s.moveTo(cx + sx * (fw + 1.6), cy - 4);
      s.bezierCurveTo(cx + sx * (fw + 4), cy + len * 0.3, cx + sx * (fw + (st === 4 ? 5 : 2)), cy + len * 0.7, cx + sx * (fw + 1), cy + len);
      s.lineTo(cx + sx * (fw - 2.6), cy + len - 3);
      s.bezierCurveTo(cx + sx * (fw - 1.6), cy + len * 0.5, cx + sx * (fw - 1.4), cy + 6, cx + sx * (fw - 1.6), cy - 2);
      s.closePath();
      fill(ctx, s, hairGrad(ctx, col, cx + sx * fw, cy - 4, cy + len), out, 0.6);
      ctx.strokeStyle = rgbaHex(shade(col, 0.4), 0.4);
      ctx.lineWidth = 0.6;
      ctx.beginPath();
      ctx.moveTo(cx + sx * (fw + 0.6), cy);
      ctx.quadraticCurveTo(cx + sx * (fw + 2.4), cy + len * 0.5, cx + sx * (fw + 0.4), cy + len - 2);
      ctx.stroke();
    }
  }
  if (st === 3) {
    const kn = new Path2D();
    kn.ellipse(cx + 1, cy - fh - 6, 4.2, 3.6, 0, 0, Math.PI * 2);
    fill(ctx, kn, hairGrad(ctx, col, cx, cy - fh - 10, cy - fh - 2), out, 0.6);
    ctx.fillStyle = '#c9a46a';
    ctx.fillRect(cx - 2.4, cy - fh - 3.6, 6.8, 1.4);
  }
  if (st === 5) {
    for (const sx of [-1, 1]) {
      for (let i = 0; i < 6; i++) {
        const b = new Path2D();
        b.ellipse(cx + sx * (fw + 0.6), cy + 7 + i * 4.4, 2.5, 2.8, sx * 0.3, 0, Math.PI * 2);
        fill(ctx, b, i % 2 ? col : shade(col, 0.18), out, 0.5);
      }
    }
  }
}

function helmet(ctx: Ctx, faction: FactionId, cx: number, cy: number, fw: number, fh: number): void {
  if (faction === 'dominion') {
    // open-faced sallet with a nasal guard, gold brow band and a crest plume
    const pl = new Path2D();
    pl.moveTo(cx - 1, cy - fh - 5);
    pl.bezierCurveTo(cx - 4, cy - fh - 15, cx + 10, cy - fh - 13, cx + 17, cy - fh - 3);
    pl.bezierCurveTo(cx + 8, cy - fh - 7, cx + 3, cy - fh - 5, cx + 1, cy - fh - 4);
    pl.closePath();
    fill(ctx, pl, '#3a6ac0', '#1a2a5a', 0.7);
    ctx.strokeStyle = 'rgba(255,255,255,0.35)';
    ctx.lineWidth = 0.6;
    ctx.beginPath();
    ctx.moveTo(cx, cy - fh - 7);
    ctx.quadraticCurveTo(cx + 6, cy - fh - 11, cx + 12, cy - fh - 6);
    ctx.stroke();
    const p = new Path2D();
    p.moveTo(cx - fw - 2.6, cy + 5);
    p.bezierCurveTo(cx - fw - 3.2, cy - fh - 7, cx + fw + 3.2, cy - fh - 7, cx + fw + 2.6, cy + 5);
    p.lineTo(cx + fw - 0.8, cy + 5);
    p.lineTo(cx + fw - 0.8, cy - fh * 0.32);
    p.lineTo(cx - fw + 0.8, cy - fh * 0.32);
    p.lineTo(cx - fw + 0.8, cy + 5);
    p.closePath();
    const g = ctx.createLinearGradient(cx - fw, cy - fh - 4, cx + fw, cy + 2);
    g.addColorStop(0, '#ffffff');
    g.addColorStop(0.35, '#ccd0dc');
    g.addColorStop(1, '#5a6070');
    fill(ctx, p, g, '#2a2e3c', 0.9);
    blob(ctx, cx - 5, cy - fh - 1, 4, 2.4, 'rgba(255,255,255,0.6)');
    ctx.fillStyle = '#e8c547';
    ctx.fillRect(cx - fw + 0.8, cy - fh * 0.32 - 2.2, fw * 2 - 1.6, 2.2);
    ctx.fillStyle = 'rgba(120,80,10,0.6)';
    ctx.fillRect(cx - fw + 0.8, cy - fh * 0.32 - 0.5, fw * 2 - 1.6, 0.5);
    for (const sx of [-1, 1]) {
      ctx.fillStyle = '#e8e4d8';
      ctx.beginPath();
      ctx.arc(cx + sx * (fw + 0.6), cy + 2.4, 0.9, 0, Math.PI * 2);
      ctx.fill();
    }
    const n = new Path2D();
    n.moveTo(cx - 1.5, cy - fh * 0.32);
    n.lineTo(cx + 1.5, cy - fh * 0.32);
    n.lineTo(cx + 1.1, cy + 6.4);
    n.lineTo(cx - 1.1, cy + 6.4);
    n.closePath();
    fill(ctx, n, '#d8dce6', '#2a2e3c', 0.6);
  } else if (faction === 'sylvan') {
    // leather hood with a leaf wreath
    const p = new Path2D();
    p.moveTo(cx - fw - 3.2, cy + 11);
    p.bezierCurveTo(cx - fw - 5, cy - fh - 8, cx + fw + 5, cy - fh - 8, cx + fw + 3.2, cy + 11);
    p.lineTo(cx + fw - 0.4, cy + 6);
    p.quadraticCurveTo(cx + fw - 1, cy - fh * 0.55, cx, cy - fh * 0.62);
    p.quadraticCurveTo(cx - fw + 1, cy - fh * 0.55, cx - fw + 0.4, cy + 6);
    p.closePath();
    const g = ctx.createLinearGradient(cx - fw, cy - fh, cx + fw, cy + 8);
    g.addColorStop(0, '#a4844e');
    g.addColorStop(1, '#4a3418');
    fill(ctx, p, g, '#2a1a08', 0.8);
    ctx.save();
    ctx.clip(p);
    ctx.strokeStyle = 'rgba(40,24,8,0.4)';
    ctx.lineWidth = 0.6;
    ctx.setLineDash([1.2, 1.2]);
    ctx.beginPath();
    ctx.moveTo(cx, cy - fh - 6);
    ctx.lineTo(cx, cy - fh * 0.62);
    ctx.stroke();
    ctx.setLineDash([]);
    ctx.restore();
    for (let i = 0; i < 9; i++) {
      const a = Math.PI * (1.08 + i * 0.105);
      const lx = cx + Math.cos(a) * (fw + 0.4), ly = cy - 1 + Math.sin(a) * (fh * 0.78);
      const lg = ctx.createLinearGradient(lx - 2, ly - 2, lx + 2, ly + 2);
      lg.addColorStop(0, i % 2 ? '#9ad066' : '#b8e07a');
      lg.addColorStop(1, '#3e6a24');
      ctx.fillStyle = lg;
      ctx.beginPath();
      ctx.ellipse(lx, ly, 2.8, 1.5, a + Math.PI / 2, 0, Math.PI * 2);
      ctx.fill();
    }
  } else {
    // dark horned helm with cheek guards and a bone brow
    for (const sx of [-1, 1]) {
      const h = new Path2D();
      h.moveTo(cx + sx * (fw - 2), cy - fh * 0.7);
      h.bezierCurveTo(cx + sx * (fw + 8), cy - fh * 0.9, cx + sx * (fw + 10), cy - fh - 7, cx + sx * (fw + 5), cy - fh - 11);
      h.bezierCurveTo(cx + sx * (fw + 6), cy - fh - 5, cx + sx * (fw + 3), cy - fh * 0.9, cx + sx * (fw - 3), cy - fh * 0.45);
      h.closePath();
      const hg = ctx.createLinearGradient(cx + sx * fw, cy - fh - 11, cx + sx * fw, cy - fh * 0.5);
      hg.addColorStop(0, '#f2ead6');
      hg.addColorStop(1, '#8a8068');
      fill(ctx, h, hg, '#3a3426', 0.7);
    }
    const p = new Path2D();
    p.moveTo(cx - fw - 2.6, cy + 10);
    p.bezierCurveTo(cx - fw - 3.2, cy - fh - 7, cx + fw + 3.2, cy - fh - 7, cx + fw + 2.6, cy + 10);
    p.lineTo(cx + fw - 3, cy + 10);
    p.lineTo(cx + fw - 2, cy - fh * 0.26);
    p.lineTo(cx - fw + 2, cy - fh * 0.26);
    p.lineTo(cx - fw + 3, cy + 10);
    p.closePath();
    const g = ctx.createLinearGradient(cx - fw, cy - fh, cx + fw, cy + 4);
    g.addColorStop(0, '#9690a2');
    g.addColorStop(0.45, '#4a4454');
    g.addColorStop(1, '#1c1822');
    fill(ctx, p, g, '#0e0a12', 0.9);
    blob(ctx, cx - 5, cy - fh - 1, 3.6, 2.2, 'rgba(255,255,255,0.35)');
    ctx.fillStyle = '#d2c8b0';
    ctx.fillRect(cx - fw + 2, cy - fh * 0.26 - 1.8, fw * 2 - 4, 1.8);
    ctx.fillStyle = '#ff7a2e';
    ctx.beginPath();
    ctx.arc(cx, cy - fh * 0.64, 1.7, 0, Math.PI * 2);
    ctx.fill();
    blob(ctx, cx, cy - fh * 0.64, 3.4, 3.4, 'rgba(255,140,60,0.5)');
  }
}

function hoodColors(faction: FactionId): [string, string] {
  return faction === 'dominion' ? ['#ece4cc', '#e8c547'] : faction === 'sylvan' ? ['#4f7a34', '#c9a46a'] : ['#2e2438', '#b47cff'];
}

function hoodBack(ctx: Ctx, faction: FactionId, cx: number, cy: number, fw: number): void {
  const [col] = hoodColors(faction);
  const p = new Path2D();
  p.moveTo(cx - fw - 7, cy + 36);
  p.bezierCurveTo(cx - fw - 10, cy - 10, cx - fw - 2, cy - 30, cx, cy - 30);
  p.bezierCurveTo(cx + fw + 2, cy - 30, cx + fw + 10, cy - 10, cx + fw + 7, cy + 36);
  p.closePath();
  const g = ctx.createLinearGradient(cx - fw, cy - 30, cx + fw, cy + 30);
  g.addColorStop(0, shade(col, 0.2));
  g.addColorStop(1, shade(col, -0.5));
  fill(ctx, p, g, shade(col, -0.62), 0.9);
}

function hoodFront(ctx: Ctx, faction: FactionId, cx: number, cy: number, fw: number, fh: number): void {
  const [col, trim] = hoodColors(faction);
  const p = new Path2D();
  p.moveTo(cx - fw - 6, cy + 30);
  p.bezierCurveTo(cx - fw - 8, cy - fh - 10, cx + fw + 8, cy - fh - 10, cx + fw + 6, cy + 30);
  p.lineTo(cx + fw + 1, cy + 22);
  p.bezierCurveTo(cx + fw + 1, cy - fh * 0.2, cx + fw * 0.6, cy - fh * 0.85, cx, cy - fh * 0.85);
  p.bezierCurveTo(cx - fw * 0.6, cy - fh * 0.85, cx - fw - 1, cy - fh * 0.2, cx - fw - 1, cy + 22);
  p.closePath();
  const g = ctx.createLinearGradient(cx - fw, cy - fh, cx + fw, cy + 20);
  g.addColorStop(0, shade(col, 0.3));
  g.addColorStop(0.5, col);
  g.addColorStop(1, shade(col, -0.45));
  fill(ctx, p, g, shade(col, -0.62), 0.9);
  ctx.save();
  ctx.clip(p);
  ctx.strokeStyle = rgbaHex(shade(col, -0.5), 0.5);
  ctx.lineWidth = 0.7;
  for (const sx of [-1, 1]) {
    ctx.beginPath();
    ctx.moveTo(cx + sx * (fw + 3), cy - fh);
    ctx.quadraticCurveTo(cx + sx * (fw + 5.5), cy, cx + sx * (fw + 3.6), cy + 26);
    ctx.stroke();
  }
  ctx.restore();
  // the hood shadows the forehead
  ctx.save();
  ctx.clip(facePath(cx, cy, fw, fh, 1, 0.5));
  const sg = ctx.createLinearGradient(0, cy - fh, 0, cy - fh * 0.15);
  sg.addColorStop(0, 'rgba(20,10,20,0.6)');
  sg.addColorStop(1, 'rgba(20,10,20,0)');
  ctx.fillStyle = sg;
  ctx.fillRect(cx - fw, cy - fh, fw * 2, fh);
  ctx.restore();
  ctx.strokeStyle = trim;
  ctx.lineWidth = 1.5;
  ctx.beginPath();
  ctx.moveTo(cx - fw - 1, cy + 22);
  ctx.bezierCurveTo(cx - fw - 1, cy - fh * 0.2, cx - fw * 0.6, cy - fh * 0.85, cx, cy - fh * 0.85);
  ctx.bezierCurveTo(cx + fw * 0.6, cy - fh * 0.85, cx + fw + 1, cy - fh * 0.2, cx + fw + 1, cy + 22);
  ctx.stroke();
  if (faction === 'sylvan') {
    ctx.lineCap = 'round';
    for (const pass of [0, 1]) {
      ctx.strokeStyle = pass ? '#e8dab4' : '#6a5434';
      ctx.lineWidth = pass ? 1.6 : 2.6;
      for (const sx of [-1, 1]) {
        ctx.beginPath();
        ctx.moveTo(cx + sx * 7, cy - fh - 3);
        ctx.quadraticCurveTo(cx + sx * 13, cy - fh - 9, cx + sx * 14, cy - fh - 17);
        ctx.moveTo(cx + sx * 10.6, cy - fh - 7.4);
        ctx.lineTo(cx + sx * 17.4, cy - fh - 10);
        ctx.moveTo(cx + sx * 13.4, cy - fh - 12.6);
        ctx.lineTo(cx + sx * 10, cy - fh - 17);
        ctx.stroke();
      }
    }
  } else if (faction === 'dominion') {
    const sg2 = ctx.createRadialGradient(cx - 0.6, cy - fh - 2.2, 0, cx, cy - fh - 1.6, 3);
    sg2.addColorStop(0, '#fff6c0');
    sg2.addColorStop(1, '#c89a20');
    ctx.fillStyle = sg2;
    ctx.beginPath();
    ctx.arc(cx, cy - fh - 1.6, 2.8, 0, Math.PI * 2);
    ctx.fill();
  } else {
    blob(ctx, cx, cy - fh - 2, 3, 3, 'rgba(180,124,255,0.6)');
  }
}

function circletOn(ctx: Ctx, faction: FactionId, kind: Kind, cx: number, cy: number, fw: number, fh: number): void {
  const col = faction === 'covenant' ? '#d2c8b0' : faction === 'sylvan' ? '#9ad066' : '#e8c547';
  const y = cy - fh * 0.5;
  ctx.strokeStyle = shade(col, -0.5);
  ctx.lineWidth = 2.6;
  ctx.beginPath();
  ctx.ellipse(cx, y, fw * 1.0, 3, 0, Math.PI * 0.04, Math.PI * 0.96, true);
  ctx.stroke();
  ctx.strokeStyle = col;
  ctx.lineWidth = 1.5;
  ctx.stroke();
  ctx.strokeStyle = 'rgba(255,255,255,0.5)';
  ctx.lineWidth = 0.5;
  ctx.beginPath();
  ctx.ellipse(cx, y - 0.4, fw * 1.0, 3, 0, Math.PI * 1.15, Math.PI * 1.45);
  ctx.stroke();
  const gem = faction === 'dominion' ? '#4a8aff' : faction === 'sylvan' ? '#ffe08a' : '#b47cff';
  const gy = y - 3;
  const gr = kind === 'magic' ? 2.3 : 1.7;
  const gg = ctx.createRadialGradient(cx - gr * 0.3, gy - gr * 0.3, 0, cx, gy, gr);
  gg.addColorStop(0, '#ffffff');
  gg.addColorStop(0.45, gem);
  gg.addColorStop(1, shade(gem, -0.45));
  ctx.fillStyle = gg;
  ctx.beginPath();
  ctx.arc(cx, gy, gr, 0, Math.PI * 2);
  ctx.fill();
  if (kind === 'magic') blob(ctx, cx, gy, 4.5, 4.5, `rgba(${faction === 'dominion' ? '120,170,255' : faction === 'sylvan' ? '255,230,140' : '190,140,255'},0.4)`);
}

function garment(ctx: Ctx, faction: FactionId, kind: Kind, cx: number): void {
  const top = 71;
  const p = new Path2D();
  p.moveTo(cx - 42, 104);
  p.bezierCurveTo(cx - 42, top + 8, cx - 31, top, cx - 12, top - 2);
  p.lineTo(cx + 12, top - 2);
  p.bezierCurveTo(cx + 31, top, cx + 42, top + 8, cx + 42, 104);
  p.closePath();
  let base: string, trim: string;
  if (kind === 'might') {
    base = faction === 'dominion' ? '#c8ccd8' : faction === 'sylvan' ? '#7a5a34' : '#4a4454';
    trim = faction === 'dominion' ? '#e8c547' : faction === 'sylvan' ? '#8aa850' : '#d2c8b0';
  } else {
    base = faction === 'dominion' ? '#f0e8d4' : faction === 'sylvan' ? '#4f7a34' : '#3a2e48';
    trim = faction === 'dominion' ? '#e8c547' : faction === 'sylvan' ? '#c9a46a' : '#b47cff';
  }
  const g = ctx.createLinearGradient(cx - 30, top, cx + 30, 104);
  g.addColorStop(0, shade(base, 0.35));
  g.addColorStop(0.5, base);
  g.addColorStop(1, shade(base, -0.5));
  fill(ctx, p, g, shade(base, -0.66), 1);
  if (kind === 'might') {
    if (faction === 'dominion') {
      const tb = new Path2D();
      tb.moveTo(cx - 14, 104);
      tb.lineTo(cx - 11.5, top + 5);
      tb.lineTo(cx + 11.5, top + 5);
      tb.lineTo(cx + 14, 104);
      tb.closePath();
      const tg = ctx.createLinearGradient(cx - 12, 0, cx + 12, 0);
      tg.addColorStop(0, '#4070bc');
      tg.addColorStop(1, '#1e3c74');
      fill(ctx, tb, tg, '#13284c', 0.8);
      ctx.strokeStyle = '#e8c547';
      ctx.lineWidth = 0.8;
      ctx.stroke(tb);
      const sg = ctx.createRadialGradient(cx - 1, top + 15, 0, cx, top + 16, 4.4);
      sg.addColorStop(0, '#fff6c0');
      sg.addColorStop(1, '#c89a20');
      ctx.fillStyle = sg;
      ctx.beginPath();
      ctx.arc(cx, top + 16, 4, 0, Math.PI * 2);
      ctx.fill();
    } else if (faction === 'sylvan') {
      // leather strap with a buckle
      ctx.strokeStyle = '#3a2410';
      ctx.lineWidth = 2.2;
      ctx.beginPath();
      ctx.moveTo(cx - 20, top + 2);
      ctx.lineTo(cx + 16, 104);
      ctx.stroke();
      ctx.fillStyle = '#c9a46a';
      ctx.beginPath();
      ctx.arc(cx - 6, top + 12.6, 1.6, 0, Math.PI * 2);
      ctx.fill();
    }
    // pauldrons
    for (const sx of [-1, 1]) {
      const pd = new Path2D();
      pd.ellipse(cx + sx * 27, top + 9, 14, 8.4, sx * 0.25, Math.PI, 0);
      pd.closePath();
      const pg = ctx.createLinearGradient(cx + sx * 20 - 6, top, cx + sx * 34, top + 12);
      pg.addColorStop(0, shade(base, sx < 0 ? 0.45 : 0.15));
      pg.addColorStop(1, shade(base, -0.4));
      fill(ctx, pd, pg, shade(base, -0.66), 0.9);
      ctx.strokeStyle = trim;
      ctx.lineWidth = 1.3;
      ctx.beginPath();
      ctx.ellipse(cx + sx * 27, top + 9, 12.4, 6.8, sx * 0.25, Math.PI * 1.05, Math.PI * 1.95);
      ctx.stroke();
      blob(ctx, cx + sx * 27 - 4, top + 3, 4, 1.8, 'rgba(255,255,255,0.35)');
      if (faction === 'covenant') {
        for (let i = 0; i < 3; i++) {
          const sxp = cx + sx * (20 + i * 5);
          const sp = new Path2D();
          sp.moveTo(sxp - 1.6, top + 3 - i);
          sp.lineTo(sxp + sx * 1, top - 6 - i);
          sp.lineTo(sxp + 1.6, top + 3 - i);
          sp.closePath();
          fill(ctx, sp, '#d2c8b0', '#3a3426', 0.5);
        }
      }
    }
    if (faction === 'sylvan') {
      // fur collar
      for (let i = 0; i < 12; i++) {
        ctx.fillStyle = i % 2 ? '#cbb38a' : '#a48a60';
        ctx.beginPath();
        ctx.ellipse(cx - 18 + i * 3.3, top + 0.6 + Math.abs(i - 5.5) * 0.6, 3, 4, 0, 0, Math.PI * 2);
        ctx.fill();
      }
    }
  } else {
    // mantle with trimmed edges and a glowing pendant
    ctx.strokeStyle = trim;
    ctx.lineWidth = 2;
    ctx.beginPath();
    ctx.moveTo(cx - 13, top - 1);
    ctx.lineTo(cx - 9, 104);
    ctx.moveTo(cx + 13, top - 1);
    ctx.lineTo(cx + 9, 104);
    ctx.stroke();
    ctx.strokeStyle = rgbaHex(shade(base, -0.5), 0.5);
    ctx.lineWidth = 0.8;
    for (const sx of [-1, 1]) {
      ctx.beginPath();
      ctx.moveTo(cx + sx * 24, top + 4);
      ctx.quadraticCurveTo(cx + sx * 27, top + 16, cx + sx * 25, 104);
      ctx.stroke();
    }
    const pc = faction === 'dominion' ? '#e8c547' : faction === 'sylvan' ? '#8cc25a' : '#ff7a2e';
    ctx.strokeStyle = shade(pc, -0.35);
    ctx.lineWidth = 0.8;
    ctx.beginPath();
    ctx.moveTo(cx - 8, top);
    ctx.quadraticCurveTo(cx, top + 14, cx + 8, top);
    ctx.stroke();
    const pg = ctx.createRadialGradient(cx - 1, top + 11, 0, cx, top + 12, 3.6);
    pg.addColorStop(0, '#ffffff');
    pg.addColorStop(0.4, pc);
    pg.addColorStop(1, shade(pc, -0.45));
    ctx.fillStyle = pg;
    ctx.beginPath();
    ctx.arc(cx, top + 12, 3.3, 0, Math.PI * 2);
    ctx.fill();
    blob(ctx, cx, top + 12, 6, 6, `rgba(${faction === 'dominion' ? '255,230,140' : faction === 'sylvan' ? '170,255,140' : '255,140,60'},0.3)`);
  }
}

function collar(ctx: Ctx, faction: FactionId, kind: Kind, cx: number, y: number): void {
  const col = kind === 'might'
    ? (faction === 'dominion' ? '#a8acb8' : faction === 'sylvan' ? '#5a4024' : '#3a3444')
    : (faction === 'dominion' ? '#e0d6bc' : faction === 'sylvan' ? '#3e6428' : '#2a2036');
  const p = new Path2D();
  p.moveTo(cx - 12, y - 4);
  p.quadraticCurveTo(cx, y + 6, cx + 12, y - 4);
  p.lineTo(cx + 14, y + 2);
  p.quadraticCurveTo(cx, y + 12, cx - 14, y + 2);
  p.closePath();
  const g = ctx.createLinearGradient(cx - 12, y - 4, cx + 12, y + 8);
  g.addColorStop(0, shade(col, 0.3));
  g.addColorStop(1, shade(col, -0.35));
  fill(ctx, p, g, shade(col, -0.62), 0.8);
}
