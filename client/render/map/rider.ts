// Mounted hero for the adventure map (agent: map-art).
// A barded horse with a caped rider, faction-specific helmet/hood and weapon, and a banner pole whose
// flag is animated per frame by the caller. Frames (idle + 4 trot frames) are baked per
// (faction, class kind, player colour, facing, tile size) and cached; drawing a hero costs a shadow,
// one drawImage and a flag.
import type { FactionId } from '../../../shared/types';
import type { PlayerColor } from '../../../shared/constants';
import { makeCanvas, mix, shade, type Ctx } from '../paint';

export interface RiderFrame {
  c: HTMLCanvasElement;
  ax: number;
  ay: number;
  /** Top of the banner pole, relative to the anchor (already mirrored for the facing). */
  pole: [number, number];
  /** Staff orb (magic classes), relative to the anchor; null for might classes. */
  orb: [number, number] | null;
}

interface HorsePal { light: string; mid: string; dark: string; outline: string; mane: string; eye: string; hoof: string }
interface RiderPal {
  armor: string; armorDark: string; trim: string; skin: string; robe: string;
  horse: HorsePal; trimCloth: string;
}

const PALS: Record<FactionId, RiderPal> = {
  dominion: {
    armor: '#cfd4de', armorDark: '#7a8294', trim: '#e8c547', skin: '#e8b890', robe: '#f2ead8',
    horse: { light: '#f4f0e8', mid: '#cfc8bc', dark: '#8a8276', outline: '#4e483e', mane: '#e2dacb', eye: '#1a1410', hoof: '#5a5048' },
    trimCloth: '#e8c547',
  },
  sylvan: {
    armor: '#6a8a46', armorDark: '#34502a', trim: '#c9a46a', skin: '#d8a478', robe: '#5a7a3a',
    horse: { light: '#c8864a', mid: '#9a5c2e', dark: '#5e3618', outline: '#32190a', mane: '#3a2212', eye: '#140c06', hoof: '#3a2a1a' },
    trimCloth: '#c9e27a',
  },
  covenant: {
    armor: '#5a5466', armorDark: '#2a2632', trim: '#d2c8b0', skin: '#c8bcb0', robe: '#3a2e48',
    horse: { light: '#5a5262', mid: '#38323e', dark: '#1e1a24', outline: '#0e0c12', mane: '#141018', eye: '#ff7a2e', hoof: '#16121a' },
    trimCloth: '#b47cff',
  },
};

const frameCache = new Map<string, RiderFrame>();

/** Cached rider frame. frame 0 = standing, 1..4 = trot cycle. Anchor = ground point under the horse. */
export function riderFrame(faction: FactionId, kind: 'might' | 'magic', color: PlayerColor, facing: 1 | -1, frame: number, T: number): RiderFrame {
  const key = `${faction}|${kind}|${color.main}|${facing}|${frame}|${Math.round(T)}`;
  let f = frameCache.get(key);
  if (f) return f;
  const k0 = T / 48, k = k0 * 1.15;
  const w = Math.ceil(T * 1.5), h = Math.ceil(T * 1.3);
  const ax = Math.round(w / 2), ay = h - Math.ceil(3 * k0);
  const [raw, ctx] = makeCanvas(w, h);
  ctx.translate(ax, ay);
  if (facing < 0) ctx.scale(-1, 1);
  const pal = PALS[faction];
  const local = drawRider(ctx, k, pal, faction, kind, color, frame);
  // thin dark silhouette outline (olive, translucent) so the small sprite reads on any ground
  const [c, octx] = makeCanvas(w, h);
  for (const [dx, dy] of [[-1, 0], [1, 0], [0, -1], [0, 1]]) octx.drawImage(raw, dx, dy);
  octx.globalCompositeOperation = 'source-in';
  octx.fillStyle = 'rgba(22,24,10,0.6)';
  octx.fillRect(0, 0, w, h);
  octx.globalCompositeOperation = 'source-over';
  octx.drawImage(raw, 0, 0);
  f = {
    c, ax, ay,
    pole: [local.pole[0] * facing, local.pole[1]],
    orb: local.orb ? [local.orb[0] * facing, local.orb[1]] : null,
  };
  frameCache.set(key, f);
  return f;
}

function fillStroke(ctx: Ctx, p: Path2D, fill: string | CanvasGradient, stroke: string, lw: number): void {
  ctx.fillStyle = fill;
  ctx.fill(p);
  ctx.strokeStyle = stroke;
  ctx.lineWidth = lw;
  ctx.lineJoin = 'round';
  ctx.stroke(p);
}

/** One leg: hip (x, y) to hoof, swing angle a (radians, + = forward), knee bend b. */
function leg(ctx: Ctx, k: number, x: number, y: number, a: number, b: number, front: boolean, pal: HorsePal, far: boolean): void {
  const L1 = 5.2 * k, L2 = 5.4 * k;
  const kx = x + Math.sin(a) * L1, ky = y + Math.cos(a) * L1;
  const a2 = a + (front ? -b : b * 0.6);
  const hx = kx + Math.sin(a2) * L2, hy = ky + Math.cos(a2) * L2;
  const col = far ? pal.dark : pal.mid;
  ctx.lineCap = 'round';
  ctx.lineJoin = 'round';
  ctx.strokeStyle = pal.outline;
  ctx.lineWidth = 4.4 * k;
  ctx.beginPath();
  ctx.moveTo(x, y);
  ctx.lineTo(kx, ky);
  ctx.lineTo(hx, hy);
  ctx.stroke();
  ctx.strokeStyle = col;
  ctx.lineWidth = 3 * k;
  ctx.stroke();
  // upper leg is thicker (forearm / gaskin)
  ctx.lineWidth = 3.8 * k;
  ctx.beginPath();
  ctx.moveTo(x, y);
  ctx.lineTo(x + (kx - x) * 0.6, y + (ky - y) * 0.6);
  ctx.stroke();
  ctx.strokeStyle = far ? shade(col, -0.1) : pal.light;
  ctx.lineWidth = 0.9 * k;
  ctx.beginPath();
  ctx.moveTo(x - 0.8 * k, y + 1 * k);
  ctx.lineTo(kx - 0.7 * k, ky);
  ctx.lineTo(hx - 0.6 * k, hy - 1.4 * k);
  ctx.stroke();
  // hoof
  ctx.fillStyle = pal.hoof;
  ctx.beginPath();
  ctx.ellipse(hx + 0.5 * k, hy + 0.2 * k, 1.9 * k, 1.2 * k, 0, 0, Math.PI * 2);
  ctx.fill();
}

function drawRider(ctx: Ctx, k: number, pal: RiderPal, faction: FactionId, kind: 'might' | 'magic', color: PlayerColor, frame: number): { pole: [number, number]; orb: [number, number] | null } {
  const hp = pal.horse;
  const trot = frame > 0;
  const p = ((frame - 1) / 4) * Math.PI * 2;
  const sA = trot ? Math.sin(p) : 0, sB = trot ? Math.sin(p + Math.PI) : 0;
  const lift = (s: number) => (trot ? Math.max(0, s) * 0.9 : 0.05);
  // ---- far legs and tail
  leg(ctx, k, 6.5 * k, -10 * k, 0.32 * sB, lift(sB), true, hp, true);
  leg(ctx, k, -7 * k, -10.5 * k, 0.3 * sA, lift(sA) * 0.7, false, hp, true);
  const tail = new Path2D();
  tail.moveTo(-10 * k, -16 * k);
  tail.bezierCurveTo(-15 * k, -16 * k, -16 * k, -9 * k, -14.5 * k + (trot ? sA * 1.2 * k : 0), -4 * k);
  tail.bezierCurveTo(-13 * k, -8 * k, -12.5 * k, -12 * k, -9.5 * k, -13 * k);
  tail.closePath();
  fillStroke(ctx, tail, hp.mane, shade(hp.mane, -0.5), 0.8 * k);
  // ---- body
  const body = new Path2D();
  body.moveTo(8.5 * k, -17.5 * k);
  body.bezierCurveTo(11 * k, -14 * k, 10 * k, -10 * k, 6 * k, -9.5 * k);
  body.bezierCurveTo(2 * k, -8.6 * k, -4 * k, -8.6 * k, -7.5 * k, -9.6 * k);
  body.bezierCurveTo(-11.5 * k, -10.5 * k, -11.5 * k, -16.5 * k, -8.5 * k, -17.6 * k);
  body.bezierCurveTo(-4 * k, -19 * k, 4 * k, -18.6 * k, 8.5 * k, -17.5 * k);
  body.closePath();
  const bg = ctx.createLinearGradient(-4 * k, -19 * k, 2 * k, -8 * k);
  bg.addColorStop(0, hp.light);
  bg.addColorStop(0.55, hp.mid);
  bg.addColorStop(1, hp.dark);
  fillStroke(ctx, body, bg, hp.outline, 1 * k);
  // ---- neck and head
  const neck = new Path2D();
  neck.moveTo(5 * k, -17.5 * k);
  neck.bezierCurveTo(7 * k, -22 * k, 9 * k, -25 * k, 11.5 * k, -27 * k);
  neck.lineTo(14.2 * k, -25.2 * k);
  neck.bezierCurveTo(13 * k, -21 * k, 11.5 * k, -16 * k, 9.5 * k, -13 * k);
  neck.closePath();
  const ng = ctx.createLinearGradient(6 * k, -26 * k, 13 * k, -14 * k);
  ng.addColorStop(0, hp.light);
  ng.addColorStop(1, hp.dark);
  fillStroke(ctx, neck, ng, hp.outline, 1 * k);
  const head = new Path2D();
  head.moveTo(11 * k, -27.5 * k);
  head.bezierCurveTo(12.5 * k, -29 * k, 15 * k, -28.5 * k, 16 * k, -26.5 * k);
  head.lineTo(19 * k, -22.2 * k);
  head.bezierCurveTo(19.6 * k, -20.6 * k, 18.4 * k, -19.8 * k, 17 * k, -20.6 * k);
  head.lineTo(13.6 * k, -23 * k);
  head.closePath();
  const hg = ctx.createLinearGradient(12 * k, -29 * k, 18 * k, -20 * k);
  hg.addColorStop(0, hp.light);
  hg.addColorStop(1, hp.mid);
  fillStroke(ctx, head, hg, hp.outline, 1 * k);
  // ears, eye, nostril
  fillStroke(ctx, poly2([12.2 * k, -28 * k, 12.6 * k, -31 * k, 13.8 * k, -28.4 * k]), hp.mid, hp.outline, 0.7 * k);
  ctx.fillStyle = hp.eye;
  ctx.beginPath();
  ctx.arc(14.6 * k, -25.6 * k, 0.75 * k, 0, Math.PI * 2);
  ctx.fill();
  if (faction === 'covenant') {
    ctx.fillStyle = 'rgba(255,140,40,0.45)';
    ctx.beginPath();
    ctx.arc(14.6 * k, -25.6 * k, 1.8 * k, 0, Math.PI * 2);
    ctx.fill();
  }
  ctx.fillStyle = shade(hp.dark, -0.3);
  ctx.beginPath();
  ctx.arc(18.2 * k, -21.4 * k, 0.5 * k, 0, Math.PI * 2);
  ctx.fill();
  // mane
  ctx.strokeStyle = hp.mane;
  ctx.lineWidth = 2.2 * k;
  ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(11.4 * k, -27.6 * k);
  ctx.quadraticCurveTo(7.5 * k, -24 * k, 5.5 * k, -18.5 * k);
  ctx.stroke();
  ctx.strokeStyle = shade(hp.mane, -0.45);
  ctx.lineWidth = 0.7 * k;
  ctx.stroke();
  // bridle / reins
  ctx.strokeStyle = '#3a2410';
  ctx.lineWidth = 0.7 * k;
  ctx.beginPath();
  ctx.moveTo(17.4 * k, -21.8 * k);
  ctx.lineTo(13.4 * k, -26 * k);
  ctx.moveTo(16.4 * k, -22.6 * k);
  ctx.lineTo(4 * k, -21 * k);
  ctx.stroke();
  // ---- near legs (the caparison covers their tops)
  leg(ctx, k, 7 * k, -10.2 * k, 0.32 * sA, lift(sA), true, hp, false);
  leg(ctx, k, -6.5 * k, -10.4 * k, 0.3 * sB, lift(sB) * 0.7, false, hp, false);
  // ---- caparison in the player's colour: long cloth with a scalloped hem, trim band and emblem
  const bard = new Path2D();
  bard.moveTo(7.8 * k, -18.4 * k);
  bard.bezierCurveTo(10.4 * k, -15.6 * k, 10.6 * k, -11 * k, 10 * k, -7.8 * k);
  const hem = 9;
  for (let i = 0; i <= hem; i++) {
    const x = 10 * k - (i / hem) * 21 * k;
    const y = -7.6 * k + (i % 2 ? 1.3 * k : 0) + (trot ? Math.sin(i * 1.1 + p * 2) * 0.5 * k : 0);
    bard.lineTo(x, y);
  }
  bard.bezierCurveTo(-11.8 * k, -11 * k, -11.6 * k, -16.4 * k, -8.4 * k, -18.2 * k);
  bard.bezierCurveTo(-3 * k, -19.8 * k, 3 * k, -19.6 * k, 7.8 * k, -18.4 * k);
  bard.closePath();
  const cg = ctx.createLinearGradient(-6 * k, -20 * k, 5 * k, -7 * k);
  cg.addColorStop(0, color.light);
  cg.addColorStop(0.4, color.main);
  cg.addColorStop(1, color.dark);
  fillStroke(ctx, bard, cg, shade(color.dark, -0.45), 0.9 * k);
  ctx.save();
  ctx.clip(bard);
  // folds
  ctx.strokeStyle = 'rgba(0,0,0,0.18)';
  ctx.lineWidth = 0.8 * k;
  for (const fx of [-6.5, -1.5, 4.5]) {
    ctx.beginPath();
    ctx.moveTo((fx + 0.6) * k, -15 * k);
    ctx.quadraticCurveTo((fx - 0.4) * k, -11 * k, (fx + (trot ? sA * 0.4 : 0)) * k, -6 * k);
    ctx.stroke();
  }
  ctx.strokeStyle = 'rgba(255,255,255,0.22)';
  ctx.lineWidth = 0.7 * k;
  ctx.beginPath();
  ctx.moveTo(-8 * k, -17.6 * k);
  ctx.quadraticCurveTo(0, -19 * k, 7.4 * k, -17.8 * k);
  ctx.stroke();
  // trim band above the hem
  ctx.strokeStyle = pal.trimCloth;
  ctx.lineWidth = 1.2 * k;
  ctx.beginPath();
  ctx.moveTo(11 * k, -9.4 * k);
  ctx.lineTo(-12 * k, -9.4 * k);
  ctx.stroke();
  // faction emblem on the flank
  ctx.fillStyle = pal.trimCloth;
  emblem(ctx, k, faction, -2.4 * k, -13.6 * k, 2.6 * k);
  ctx.restore();
  // saddle
  fillStroke(ctx, poly2([-4.5 * k, -18.8 * k, 3 * k, -18.8 * k, 2 * k, -16.6 * k, -4 * k, -16.6 * k]), '#5a3a1e', '#2a1a0a', 0.6 * k);

  // ---- rider (drawn a little larger than life about the saddle, storybook proportions)
  const RS = 1.22, sx0 = -0.5 * k, sy0 = -18.6 * k;
  ctx.save();
  ctx.translate(sx0, sy0);
  ctx.scale(RS, RS);
  ctx.translate(-sx0, -sy0);
  const skin = pal.skin;
  // cape streaming back over the horse's rump
  const sway = trot ? sA * 0.9 * k : 0;
  const cape = new Path2D();
  cape.moveTo(1.2 * k, -27.6 * k);
  cape.bezierCurveTo(-4.5 * k, -27.4 * k, -9 * k, -23.6 * k, -12.6 * k, -16.4 * k + sway);
  cape.quadraticCurveTo(-11.4 * k, -14.6 * k + sway * 0.6, -10 * k, -15.4 * k + sway * 0.4);
  cape.quadraticCurveTo(-8.8 * k, -14 * k, -7.2 * k, -15.6 * k);
  cape.bezierCurveTo(-5 * k, -19.6 * k, -2 * k, -21.4 * k, 1.4 * k, -21.6 * k);
  cape.closePath();
  const capeG = ctx.createLinearGradient(-9 * k, -27 * k, -3 * k, -15 * k);
  capeG.addColorStop(0, color.light);
  capeG.addColorStop(0.35, color.main);
  capeG.addColorStop(1, color.dark);
  fillStroke(ctx, cape, capeG, shade(color.dark, -0.45), 0.8 * k);
  ctx.strokeStyle = 'rgba(0,0,0,0.2)';
  ctx.lineWidth = 0.7 * k;
  ctx.beginPath();
  ctx.moveTo(-3 * k, -25 * k);
  ctx.quadraticCurveTo(-6.5 * k, -21 * k, -9 * k, -16 * k + sway * 0.5);
  ctx.stroke();
  // banner pole (held across the back)
  const poleTop: [number, number] = [-4.2 * k, -39.5 * k];
  ctx.strokeStyle = '#3a2814';
  ctx.lineWidth = 1.2 * k;
  ctx.beginPath();
  ctx.moveTo(-2.4 * k, -17 * k);
  ctx.lineTo(poleTop[0], poleTop[1]);
  ctx.stroke();
  ctx.strokeStyle = 'rgba(255,230,190,0.4)';
  ctx.lineWidth = 0.45 * k;
  ctx.beginPath();
  ctx.moveTo(-2.7 * k, -18 * k);
  ctx.lineTo(poleTop[0] - 0.3 * k, poleTop[1] + 1 * k);
  ctx.stroke();
  // near leg in the stirrup
  fillStroke(ctx, poly2([-0.5 * k, -19 * k, 2.6 * k, -19 * k, 3.4 * k, -14.5 * k, 4.6 * k, -13.4 * k, 1.4 * k, -13.2 * k, 0.2 * k, -15 * k]), pal.armorDark, shade(pal.armorDark, -0.5), 0.6 * k);
  // torso
  const torso = new Path2D();
  torso.moveTo(-2.8 * k, -18.6 * k);
  torso.lineTo(-2.6 * k, -25 * k);
  torso.quadraticCurveTo(0, -28 * k, 2.8 * k, -25.4 * k);
  torso.lineTo(3 * k, -18.6 * k);
  torso.closePath();
  const tg = ctx.createLinearGradient(-3 * k, -27 * k, 3 * k, -19 * k);
  const body1 = kind === 'magic' ? pal.robe : pal.armor;
  tg.addColorStop(0, shade(body1, 0.35));
  tg.addColorStop(0.5, body1);
  tg.addColorStop(1, shade(body1, -0.35));
  fillStroke(ctx, torso, tg, shade(body1, -0.6), 0.8 * k);
  ctx.strokeStyle = pal.trim;
  ctx.lineWidth = 0.8 * k;
  ctx.beginPath();
  ctx.moveTo(-2.7 * k, -20 * k);
  ctx.lineTo(3 * k, -20 * k);
  if (kind === 'magic') {
    ctx.moveTo(0.2 * k, -26.6 * k);
    ctx.lineTo(0.2 * k, -18.8 * k);
  }
  ctx.stroke();
  // head
  const hx = 0.4 * k, hy = -29.4 * k;
  ctx.fillStyle = skin;
  ctx.beginPath();
  ctx.ellipse(hx, hy, 2.3 * k, 2.6 * k, 0, 0, Math.PI * 2);
  ctx.fill();
  ctx.strokeStyle = shade(skin, -0.55);
  ctx.lineWidth = 0.6 * k;
  ctx.stroke();
  helmet(ctx, k, faction, kind, hx, hy, pal, color);
  // weapon arm
  let orb: [number, number] | null = null;
  if (kind === 'might') {
    // couched lance (Dominion) / spear (Sylvan) / glaive (Covenant) with a pennon
    ctx.strokeStyle = '#5a3a1e';
    ctx.lineWidth = 1.2 * k;
    ctx.beginPath();
    ctx.moveTo(-3 * k, -19 * k);
    ctx.lineTo(16 * k, -33 * k);
    ctx.stroke();
    const tipCol = faction === 'covenant' ? '#9a9aa8' : '#d8dce6';
    ctx.fillStyle = tipCol;
    ctx.beginPath();
    if (faction === 'covenant') {
      ctx.moveTo(15 * k, -32 * k);
      ctx.quadraticCurveTo(20 * k, -37 * k, 18.5 * k, -31 * k);
      ctx.closePath();
    } else {
      ctx.moveTo(15.4 * k, -32.6 * k);
      ctx.lineTo(19 * k, -35.6 * k);
      ctx.lineTo(16.6 * k, -31.6 * k);
      ctx.closePath();
    }
    ctx.fill();
    ctx.strokeStyle = shade(tipCol, -0.6);
    ctx.lineWidth = 0.5 * k;
    ctx.stroke();
    // arm
    fillStroke(ctx, poly2([1 * k, -25 * k, 3.4 * k, -24.6 * k, 4.6 * k, -21.6 * k, 2.6 * k, -20.6 * k]), pal.armor, shade(pal.armor, -0.6), 0.6 * k);
    // shield on the near side
    const sh = new Path2D();
    sh.moveTo(-1 * k, -25 * k);
    sh.lineTo(4 * k, -25 * k);
    sh.lineTo(4 * k, -21 * k);
    sh.quadraticCurveTo(3.6 * k, -18 * k, 1.5 * k, -17 * k);
    sh.quadraticCurveTo(-0.6 * k, -18 * k, -1 * k, -21 * k);
    sh.closePath();
    const sg = ctx.createLinearGradient(-1 * k, -25 * k, 4 * k, -17 * k);
    sg.addColorStop(0, color.light);
    sg.addColorStop(1, color.dark);
    fillStroke(ctx, sh, sg, pal.trim, 0.8 * k);
    ctx.fillStyle = pal.trim;
    emblem(ctx, k, faction, 1.5 * k, -21.6 * k, 1.4 * k);
  } else {
    // staff with a glowing orb
    const top: [number, number] = [8 * k, -36 * k];
    ctx.strokeStyle = '#5a3a1e';
    ctx.lineWidth = 1.2 * k;
    ctx.beginPath();
    ctx.moveTo(6 * k, -15 * k);
    ctx.lineTo(top[0], top[1]);
    ctx.stroke();
    const orbCol = faction === 'dominion' ? '#fff0a0' : faction === 'sylvan' ? '#b8ff9a' : '#c89cff';
    const og = ctx.createRadialGradient(top[0] - 0.6 * k, top[1] - 1.6 * k, 0, top[0], top[1] - 1 * k, 2.4 * k);
    og.addColorStop(0, '#ffffff');
    og.addColorStop(0.5, orbCol);
    og.addColorStop(1, shade(orbCol, -0.4));
    ctx.fillStyle = og;
    ctx.beginPath();
    ctx.arc(top[0], top[1] - 1 * k, 2.2 * k, 0, Math.PI * 2);
    ctx.fill();
    if (faction === 'sylvan') {
      // little antler fork holding the orb
      ctx.strokeStyle = '#7a5a34';
      ctx.lineWidth = 0.7 * k;
      ctx.beginPath();
      ctx.moveTo(top[0], top[1]);
      ctx.lineTo(top[0] - 2 * k, top[1] - 3 * k);
      ctx.moveTo(top[0], top[1]);
      ctx.lineTo(top[0] + 2 * k, top[1] - 3 * k);
      ctx.stroke();
    }
    orb = [top[0], top[1] - 1 * k];
    fillStroke(ctx, poly2([1 * k, -25 * k, 3.4 * k, -24.6 * k, 6.6 * k, -22 * k, 5.6 * k, -20.6 * k, 2.6 * k, -21.6 * k]), pal.robe, shade(pal.robe, -0.6), 0.6 * k);
    ctx.fillStyle = skin;
    ctx.beginPath();
    ctx.arc(6.2 * k, -21.6 * k, 0.9 * k, 0, Math.PI * 2);
    ctx.fill();
  }
  ctx.restore();
  const tr = (q: [number, number]): [number, number] => [sx0 + (q[0] - sx0) * RS, sy0 + (q[1] - sy0) * RS];
  return { pole: tr(poleTop), orb: orb ? tr(orb) : null };
}

function poly2(pts: number[]): Path2D {
  const p = new Path2D();
  p.moveTo(pts[0], pts[1]);
  for (let i = 2; i < pts.length; i += 2) p.lineTo(pts[i], pts[i + 1]);
  p.closePath();
  return p;
}

function emblem(ctx: Ctx, k: number, faction: FactionId, x: number, y: number, r: number): void {
  ctx.beginPath();
  if (faction === 'dominion') {
    // sun disc with rays
    ctx.arc(x, y, r * 0.55, 0, Math.PI * 2);
    ctx.fill();
    ctx.lineWidth = 0.5 * k;
    ctx.strokeStyle = ctx.fillStyle as string;
    for (let i = 0; i < 8; i++) {
      const a = (i / 8) * Math.PI * 2;
      ctx.moveTo(x + Math.cos(a) * r * 0.7, y + Math.sin(a) * r * 0.7);
      ctx.lineTo(x + Math.cos(a) * r, y + Math.sin(a) * r);
    }
    ctx.stroke();
  } else if (faction === 'sylvan') {
    // leaf
    ctx.moveTo(x, y - r);
    ctx.quadraticCurveTo(x + r, y, x, y + r);
    ctx.quadraticCurveTo(x - r, y, x, y - r);
    ctx.fill();
  } else {
    // flame
    ctx.moveTo(x, y - r);
    ctx.quadraticCurveTo(x + r, y, x + r * 0.5, y + r);
    ctx.lineTo(x - r * 0.5, y + r);
    ctx.quadraticCurveTo(x - r, y, x, y - r);
    ctx.fill();
  }
}

function helmet(ctx: Ctx, k: number, faction: FactionId, kind: 'might' | 'magic', hx: number, hy: number, pal: RiderPal, color: PlayerColor): void {
  if (faction === 'dominion' && kind === 'might') {
    // great helm with a plume in the player's colour
    const p = new Path2D();
    p.moveTo(hx - 2.6 * k, hy + 2.6 * k);
    p.lineTo(hx - 2.6 * k, hy - 1 * k);
    p.quadraticCurveTo(hx - 2.4 * k, hy - 3.6 * k, hx, hy - 3.6 * k);
    p.quadraticCurveTo(hx + 2.6 * k, hy - 3.6 * k, hx + 2.8 * k, hy - 1 * k);
    p.lineTo(hx + 2.8 * k, hy + 2.6 * k);
    p.closePath();
    const g = ctx.createLinearGradient(hx - 2.6 * k, hy - 3 * k, hx + 2.8 * k, hy + 2 * k);
    g.addColorStop(0, '#ffffff');
    g.addColorStop(0.5, pal.armor);
    g.addColorStop(1, pal.armorDark);
    fillStroke(ctx, p, g, shade(pal.armorDark, -0.5), 0.6 * k);
    ctx.fillStyle = '#1a1a22';
    ctx.fillRect(hx - 0.4 * k, hy - 0.8 * k, 3.2 * k, 0.8 * k);
    ctx.fillStyle = pal.trim;
    ctx.fillRect(hx - 0.3 * k, hy - 3.6 * k, 0.6 * k, 6 * k);
    const pl = new Path2D();
    pl.moveTo(hx, hy - 3.4 * k);
    pl.bezierCurveTo(hx - 2 * k, hy - 7 * k, hx - 5 * k, hy - 6 * k, hx - 6.5 * k, hy - 3 * k);
    pl.bezierCurveTo(hx - 4.5 * k, hy - 4 * k, hx - 2 * k, hy - 4 * k, hx, hy - 3 * k);
    fillStroke(ctx, pl, color.light, color.dark, 0.5 * k);
  } else if (faction === 'dominion') {
    // white hood with a golden sun circlet
    const p = new Path2D();
    p.moveTo(hx - 3 * k, hy + 3 * k);
    p.quadraticCurveTo(hx - 3.4 * k, hy - 3.8 * k, hx + 0.6 * k, hy - 3.6 * k);
    p.quadraticCurveTo(hx + 3.4 * k, hy - 3 * k, hx + 2.6 * k, hy + 0.2 * k);
    p.lineTo(hx + 1.6 * k, hy - 1.4 * k);
    p.quadraticCurveTo(hx - 0.6 * k, hy - 1.6 * k, hx - 0.8 * k, hy + 3 * k);
    p.closePath();
    fillStroke(ctx, p, '#f4eedc', '#8a8068', 0.6 * k);
    ctx.fillStyle = pal.trim;
    ctx.beginPath();
    ctx.arc(hx + 1.2 * k, hy - 2.6 * k, 1 * k, 0, Math.PI * 2);
    ctx.fill();
  } else if (faction === 'sylvan' && kind === 'might') {
    // leather cap with a feather
    const p = new Path2D();
    p.moveTo(hx - 2.6 * k, hy);
    p.quadraticCurveTo(hx - 2.4 * k, hy - 3.8 * k, hx + 0.4 * k, hy - 3.6 * k);
    p.quadraticCurveTo(hx + 3 * k, hy - 3.2 * k, hx + 3.2 * k, hy - 0.4 * k);
    p.closePath();
    fillStroke(ctx, p, '#6a8a40', '#2a3a14', 0.6 * k);
    ctx.strokeStyle = '#e8e0c8';
    ctx.lineWidth = 1 * k;
    ctx.beginPath();
    ctx.moveTo(hx - 1 * k, hy - 3 * k);
    ctx.quadraticCurveTo(hx - 3 * k, hy - 7 * k, hx - 5 * k, hy - 7.5 * k);
    ctx.stroke();
  } else if (faction === 'sylvan') {
    // green hood with antlers
    ctx.strokeStyle = '#d8c8a0';
    ctx.lineWidth = 0.9 * k;
    ctx.lineCap = 'round';
    for (const sx of [-1, 1]) {
      ctx.beginPath();
      ctx.moveTo(hx + sx * 1.2 * k, hy - 3 * k);
      ctx.lineTo(hx + sx * 2.8 * k, hy - 6.5 * k);
      ctx.moveTo(hx + sx * 2 * k, hy - 4.8 * k);
      ctx.lineTo(hx + sx * 3.8 * k, hy - 5.4 * k);
      ctx.moveTo(hx + sx * 2.6 * k, hy - 6 * k);
      ctx.lineTo(hx + sx * 2 * k, hy - 7.8 * k);
      ctx.stroke();
    }
    const p = new Path2D();
    p.moveTo(hx - 3 * k, hy + 3 * k);
    p.quadraticCurveTo(hx - 3.4 * k, hy - 3.8 * k, hx + 0.6 * k, hy - 3.6 * k);
    p.quadraticCurveTo(hx + 3.4 * k, hy - 3 * k, hx + 2.6 * k, hy + 0.2 * k);
    p.lineTo(hx + 1.6 * k, hy - 1.4 * k);
    p.quadraticCurveTo(hx - 0.6 * k, hy - 1.6 * k, hx - 0.8 * k, hy + 3 * k);
    p.closePath();
    fillStroke(ctx, p, '#4f7a34', '#22380e', 0.6 * k);
  } else if (kind === 'might') {
    // dark horned helm
    ctx.strokeStyle = '#e8e0cc';
    ctx.lineWidth = 1.1 * k;
    ctx.lineCap = 'round';
    ctx.beginPath();
    ctx.moveTo(hx - 1.8 * k, hy - 2.6 * k);
    ctx.quadraticCurveTo(hx - 4.6 * k, hy - 4 * k, hx - 4 * k, hy - 7 * k);
    ctx.moveTo(hx + 2 * k, hy - 2.6 * k);
    ctx.quadraticCurveTo(hx + 4.8 * k, hy - 4 * k, hx + 4.2 * k, hy - 7 * k);
    ctx.stroke();
    const p = new Path2D();
    p.moveTo(hx - 2.6 * k, hy + 2.6 * k);
    p.lineTo(hx - 2.6 * k, hy - 1 * k);
    p.quadraticCurveTo(hx - 2 * k, hy - 4.2 * k, hx, hy - 4.4 * k);
    p.quadraticCurveTo(hx + 2.2 * k, hy - 4.2 * k, hx + 2.8 * k, hy - 1 * k);
    p.lineTo(hx + 2.8 * k, hy + 2.6 * k);
    p.closePath();
    const g = ctx.createLinearGradient(hx - 2.6 * k, hy - 3 * k, hx + 2.8 * k, hy + 2 * k);
    g.addColorStop(0, '#8a8496');
    g.addColorStop(0.5, pal.armor);
    g.addColorStop(1, pal.armorDark);
    fillStroke(ctx, p, g, '#120e16', 0.6 * k);
    ctx.fillStyle = '#ff7a2e';
    ctx.fillRect(hx + 0.4 * k, hy - 0.8 * k, 2.2 * k, 0.7 * k);
  } else {
    // deep violet-trimmed hood with glowing eyes
    const p = new Path2D();
    p.moveTo(hx - 3.2 * k, hy + 3.2 * k);
    p.quadraticCurveTo(hx - 3.6 * k, hy - 4 * k, hx + 0.2 * k, hy - 5 * k);
    p.quadraticCurveTo(hx + 3.6 * k, hy - 3.4 * k, hx + 3 * k, hy + 1 * k);
    p.lineTo(hx + 2.8 * k, hy + 3 * k);
    p.closePath();
    fillStroke(ctx, p, '#2e2438', '#0e0a12', 0.6 * k);
    ctx.fillStyle = '#120c18';
    ctx.beginPath();
    ctx.ellipse(hx + 1.2 * k, hy, 1.6 * k, 2.2 * k, 0, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = '#c89cff';
    ctx.fillRect(hx + 0.6 * k, hy - 0.6 * k, 0.8 * k, 0.6 * k);
    ctx.fillRect(hx + 1.8 * k, hy - 0.6 * k, 0.8 * k, 0.6 * k);
    ctx.strokeStyle = '#b47cff';
    ctx.lineWidth = 0.6 * k;
    ctx.beginPath();
    ctx.moveTo(hx - 3.2 * k, hy + 3.2 * k);
    ctx.quadraticCurveTo(hx - 3.6 * k, hy - 4 * k, hx + 0.2 * k, hy - 5 * k);
    ctx.stroke();
  }
  void mix;
}
