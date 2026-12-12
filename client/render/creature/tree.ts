// Oakheart (walking tree) and Thornling (briar sprite). Agent: battle-art.
import { bipedPose, solveBiped, type BipedDims, type BipedRig } from './biped';
import {
  add, along, blobShape, clamp, ell, eyeGlow, fillOl, glow, has, hash01, kf, leaf, limb, litGrad, mid, mix, ol, osc,
  poly, polyShape, pt, radLit, rgba, ribbon, rot, sampleCurve, shade, smooth, smoothPath, stroke, TAU, vGrad, type P, type Pt,
} from './kit';

// ----- Oakheart ----------------------------------------------------------------------------------

const TREE: BipedDims = {
  hipY: -24, thigh: 12.5, shin: 12, torso: 44, upper: 19, fore: 18, headR: 0,
  shN: pt(-10, -40), shF: pt(12, -42), neck: pt(2, -44), hipN: pt(-7, 0), hipF: pt(7, -1),
  stance: 9, stride: 12, lift: 5, baseLean: 0.03, ankle: 2,
};

export function paintTree(P: P): void {
  const ctx = P.ctx;
  const pose = bipedPose(P, TREE, {
    restN: { hand: pt(-2, -10), ang: 0 }, restF: { hand: pt(16, -16), ang: 0 }, melee: 'swing', shoot: null,
    freeF: true, freeN: true, twoHanded: false, mounted: false, heavy: 1,
  });
  if (P.st.pose === 'attack') {
    // both branches slam down together
    const k = P.st.k;
    const raise = kf(k, [[0, 0], [0.32, 1], [0.46, 0], [1, 0]]);
    const slam = kf(k, [[0, 0], [0.36, 0], [0.5, 1], [0.68, 1], [1, 0]]);
    pose.handN = add(pose.root, -4 + 30 * slam, -66 * raise + 4 * slam - 8);
    pose.handF = add(pose.root, 8 + 28 * slam, -72 * raise + 2 * slam - 12);
  }
  const R = solveBiped(TREE, pose);
  const bark = P.art.primary, leaves = P.art.secondary, glowC = P.art.accent;
  if (P.st.pose === 'dead') {
    const e = smooth(clamp(P.st.k / 0.8, 0, 1));
    if (e >= 1) return fallenTree(P, 1);
    ctx.save();
    ctx.translate(28 * e, -6 * e);
    ctx.rotate(-1.35 * e);
    drawTree(P, R, bark, leaves, glowC, 1 - e);
    ctx.restore();
    if (e > 0.6) fallenLeaves(P, (e - 0.6) / 0.4);
    return;
  }
  drawTree(P, R, bark, leaves, glowC, 1);
}

function drawTree(P: P, R: BipedRig, bark: string, leaves: string, glowC: string, life: number): void {
  const ctx = P.ctx;
  // far root-leg and far branch arm
  rootLeg(P, R.hipFw, R.kneeF, R.ankleF, shade(bark, -0.2));
  branchArm(P, R.shFw, R.elbF, R.hF, shade(bark, -0.2), leaves, true);
  rootLeg(P, R.hipNw, R.kneeN, R.ankleN, bark);
  // trunk in the torso frame
  ctx.save();
  ctx.translate(R.root.x, R.root.y);
  ctx.rotate(R.lean);
  const trunk = [pt(-15, 6), pt(-17, -10), pt(-14, -26), pt(-15, -40), pt(-10, -48), pt(10, -50), pt(16, -40), pt(14, -24), pt(17, -8), pt(15, 6)];
  blobShape(P, trunk, bark, { radial: true, hi: 0.28, lo: -0.4 });
  if (P.detail > 0) {
    // bark grooves
    for (let i = 0; i < 6; i++) {
      const x = -12 + i * 5;
      const pts = sampleCurve([pt(x, 4), pt(x + Math.sin(i * 2.1) * 2.5, -14), pt(x - Math.cos(i * 1.7) * 2, -30), pt(x * 0.8, -46)], 8);
      ctx.beginPath(); smoothPath(ctx, pts, false);
      stroke(P, rgba(shade(bark, -0.55), 0.6), i % 2 ? 1.1 : 0.7);
    }
    ell(P, -8, -18, 3, 4, shade(bark, -0.25), 0.2, { w: 0.7 });
    ctx.beginPath(); ctx.ellipse(-8, -18, 1.4, 2, 0.2, 0, TAU); ctx.fillStyle = rgba(shade(bark, -0.6), 0.9); ctx.fill();
  }
  // face: heavy brow, glowing eyes, mouth crack, moss beard
  const fy = -33;
  blobShape(P, [pt(1, fy - 4), pt(16, fy - 6), pt(18, fy - 2), pt(4, fy)], shade(bark, 0.1), { tension: 0.4, w: 0.8 });
  ctx.beginPath(); ctx.ellipse(6, fy + 2.5, 2.8, 2.2, 0, 0, TAU); ctx.fillStyle = '#140c06'; ctx.fill();
  ctx.beginPath(); ctx.ellipse(13.5, fy + 2, 2.4, 2, 0, 0, TAU); ctx.fill();
  if (life > 0.3) { eyeGlow(P, 6, fy + 2.5, 1.5, glowC); eyeGlow(P, 13.5, fy + 2, 1.3, glowC); }
  ctx.beginPath(); ctx.moveTo(4, fy + 11); ctx.quadraticCurveTo(9, fy + 13, 15, fy + 10);
  stroke(P, '#1a0f08', 1.6);
  blobShape(P, [pt(2, fy + 12), pt(16, fy + 11), pt(15, fy + 20), pt(10, fy + 27), pt(7, fy + 20), pt(3, fy + 24)], leaves, { tension: 0.7, w: 0.7, hi: 0.2 });
  ctx.restore();
  // canopy
  canopy(P, R, leaves, glowC);
  branchArm(P, R.shNw, R.elbN, R.hN, bark, leaves, false);
}

function rootLeg(P: P, hip: Pt, knee: Pt, ankle: Pt, bark: string): void {
  limb(P, hip, knee, 15, 12, bark);
  limb(P, knee, ankle, 12, 10, bark);
  // splayed root toes
  for (let i = 0; i < 4; i++) {
    const a = -0.15 + i * 0.4;
    const toe = along(add(ankle, 0, 1), a, 9 + (i % 2) * 3);
    limb(P, add(ankle, 0, 0.5), toe, 5, 1.6, shade(bark, -0.05 * i), { w: 0.7 });
  }
  const back = along(add(ankle, 0, 1), Math.PI - 0.2, 8);
  limb(P, add(ankle, 0, 0.5), back, 4.5, 1.6, shade(bark, -0.1), { w: 0.7 });
}

function branchArm(P: P, sh: Pt, elb: Pt, hand: Pt, bark: string, leaves: string, far: boolean): void {
  limb(P, sh, elb, 10, 7.5, bark);
  limb(P, elb, hand, 7.5, 5, bark);
  const a = Math.atan2(hand.y - elb.y, hand.x - elb.x);
  for (let i = 0; i < 3; i++) {
    const ta = a - 0.55 + i * 0.55;
    const mid1 = along(hand, ta, 6);
    const tip = along(mid1, ta + 0.35, 6);
    limb(P, hand, mid1, 3.2, 2.2, shade(bark, -0.05), { w: 0.6 });
    limb(P, mid1, tip, 2.2, 0.8, shade(bark, -0.08), { w: 0.5 });
  }
  if (P.detail > 0) {
    leaf(P, mid(sh, elb, 0.5), a - 1.9, 8, shade(leaves, far ? -0.2 : 0.1), 0.7);
    leaf(P, mid(elb, hand, 0.4), a - 2.2, 7, shade(leaves, far ? -0.25 : 0), 0.7);
    // hanging vine
    const v0 = mid(sh, elb, 0.8);
    const sw = osc(P, 0.5, far ? 1 : 0) * 2;
    const vine = sampleCurve([v0, add(v0, sw, 9), add(v0, -sw * 0.5, 18)], 6);
    P.ctx.beginPath(); smoothPath(P.ctx, vine, false);
    stroke(P, ol('#4a8030'), 1.8); P.ctx.beginPath(); smoothPath(P.ctx, vine, false); stroke(P, '#5f9a3a', 0.9);
    leaf(P, vine[3], 0.4, 4.5, '#8cc850', 0.5);
    leaf(P, vine[5], 2.6, 4, '#6fb040', 0.5);
  }
}

function canopy(P: P, R: BipedRig, leaves: string, glowC: string): void {
  const ctx = P.ctx;
  const top = add(R.neckW, -3, -14);
  const sway = osc(P, 0.42) * 2.2 + (P.st.pose === 'move' ? Math.sin(P.st.cyc * TAU * 2) * 1.5 : 0);
  ctx.save();
  ctx.translate(top.x, top.y);
  ctx.rotate(R.lean * 0.6 + sway * 0.01);
  // a few branches poking out
  const bark = P.art.primary;
  limb(P, pt(-2, 12), pt(-22, -6), 6, 2.5, shade(bark, -0.1), { w: 0.7 });
  limb(P, pt(4, 12), pt(24, -10), 6, 2.5, shade(bark, -0.1), { w: 0.7 });
  // leaf clusters: back (dark) to front (light)
  const clusters: [number, number, number, number][] = [
    [-26, -2, 15, -0.28], [24, -4, 15, -0.26], [-12, -18, 17, -0.18], [12, -20, 17, -0.15], [0, -2, 19, -0.1],
    [-24, 10, 12, -0.12], [26, 8, 12, -0.12], [-4, -30, 14, -0.02], [-14, 4, 14, 0.02], [14, 2, 14, 0.04], [2, -14, 15, 0.08],
  ];
  for (let i = 0; i < clusters.length; i++) {
    const [x, y, r, dk] = clusters[i];
    leafCluster(P, x + sway * (y < 0 ? 0.4 : 0.2), y, r, shade(leaves, dk), i);
  }
  // glinting motes / flowers
  if (P.detail > 0) {
    for (let i = 0; i < 5; i++) {
      const x = -20 + i * 10, y = -24 + Math.sin(i * 2.3) * 10;
      ctx.beginPath(); ctx.arc(x, y, 1.3, 0, TAU); ctx.fillStyle = rgba(glowC, 0.9); ctx.fill();
    }
  }
  ctx.restore();
}

function leafCluster(P: P, x: number, y: number, r: number, c: string, seed: number): void {
  const ctx = P.ctx;
  const pts: Pt[] = [];
  const n = 9;
  for (let i = 0; i < n; i++) {
    const a = (i / n) * TAU;
    const rr = r * (0.82 + 0.25 * hash01(seed * 31 + i));
    pts.push(pt(x + Math.cos(a) * rr, y + Math.sin(a) * rr * 0.85));
  }
  ctx.beginPath(); smoothPath(ctx, pts, true, 1.2);
  fillOl(P, c, radLit(P, x, y, r, c, 0.32, -0.32), 0.8);
  if (P.detail > 0) {
    // leaf scallops on the lit side
    for (let i = 0; i < 4; i++) {
      const a = -2.4 + i * 0.45;
      const p = pt(x + Math.cos(a) * r * 0.6, y + Math.sin(a) * r * 0.55);
      ctx.beginPath(); ctx.arc(p.x, p.y, r * 0.22, Math.PI * 1.05, Math.PI * 1.95);
      stroke(P, rgba(shade(c, 0.45), 0.8), 0.8);
    }
  }
}

function fallenTree(P: P, e: number): void {
  const bark = P.art.primary, leaves = P.art.secondary;
  // fallen trunk with its crown of leaves spilled on the ground
  const ctx = P.ctx;
  for (const [x, y, rx, ry, d] of [[-58, -10, 15, 10, -0.12], [-44, -16, 14, 10, 0.02], [-66, -4, 11, 6, -0.2], [-40, -5, 12, 6, -0.08]] as const) {
    ell(P, x, y, rx, ry, shade(leaves, d), 0, { w: 0.8 });
  }
  limb(P, pt(-42, -8), pt(30, -9), 18, 15, bark);
  if (P.detail > 0) {
    for (let i = 0; i < 4; i++) {
      ctx.beginPath(); ctx.moveTo(-36 + i * 16, -15); ctx.quadraticCurveTo(-30 + i * 16, -10, -36 + i * 16, -3);
      stroke(P, rgba(shade(bark, -0.5), 0.6), 0.8);
    }
  }
  ell(P, 31, -9, 5, 7.5, shade(bark, 0.15), 0, { w: 0.8 });
  ctx.beginPath(); ctx.ellipse(31, -9, 3, 5, 0, 0, TAU); stroke(P, rgba(shade(bark, -0.4), 0.8), 0.6);
  fallenLeaves(P, e);
}

function fallenLeaves(P: P, e: number): void {
  const leaves = P.art.secondary;
  for (let i = 0; i < 14; i++) {
    const x = -50 + hash01(i * 7) * 90, y = -1 - hash01(i * 7 + 1) * 6;
    const a = hash01(i * 7 + 2) * TAU;
    leaf(P, pt(x * (0.6 + 0.4 * e), y), a, 6 + hash01(i) * 3, shade(i % 3 ? leaves : '#b8a040', -0.1 - (i % 2) * 0.12), 0.6);
  }
}

// ----- Thornling ---------------------------------------------------------------------------------

export function paintPlant(P: P): void {
  const ctx = P.ctx;
  const st = P.st, k = st.k;
  const vine = P.art.primary, leafC = P.art.secondary, flower = P.art.accent;
  let c = pt(0, -40), sq = 0, lean = 0, claw = 0, wilt = 0;
  let legPh = 0;
  switch (st.pose) {
    case 'idle': {
      const b = Math.sin(st.cyc * TAU * 2);
      c = add(c, 0, -Math.abs(b) * 2.5);
      sq = -b * 0.04;
      break;
    }
    case 'move': legPh = st.cyc; c = add(c, 0, -Math.abs(Math.sin(st.cyc * TAU * 2)) * 4); lean = 0.12; break;
    case 'attack': {
      const l = kf(k, [[0, 0], [0.3, -0.5], [0.48, 1], [0.66, 1], [1, 0]]);
      c = add(c, 16 * Math.max(0, l) - 4 * Math.max(0, -l), -6 * Math.max(0, l) + 3 * Math.max(0, -l));
      sq = 0.1 * Math.max(0, -l) - 0.06 * Math.max(0, l);
      lean = 0.25 * Math.max(0, l);
      claw = Math.max(0, l);
      break;
    }
    case 'hit': { const h = kf(k, [[0, 0], [0.2, 1], [1, 0]]); c = add(c, -6 * h, 3 * h); sq = 0.18 * h; lean = -0.2 * h; break; }
    case 'dead': wilt = smooth(clamp(k / 0.8, 0, 1)); break;
    default: { const h = kf(k, [[0, 0], [0.4, 1], [1, 0]]); c = add(c, 0, -6 * h); claw = h * 0.5; }
  }
  if (wilt > 0) {
    c = { x: c.x, y: c.y + 28 * wilt };
    sq = 0.45 * wilt;
  }
  const r = 24;
  // legs: little roots scuttling
  for (let i = 0; i < 4; i++) {
    const far = i % 2 === 0;
    const bx = c.x - 12 + i * 8;
    const ph = legPh + i * 0.25;
    const lift = st.pose === 'move' ? Math.max(0, Math.sin(ph * TAU)) * 6 : 0;
    const fx = bx + (st.pose === 'move' ? Math.cos(ph * TAU) * 6 : (i - 1.5) * 3);
    const foot = wilt > 0 ? pt(bx + (i - 1.5) * 8 * wilt, -1) : pt(fx, -1 - lift);
    const knee = pt((bx + foot.x) / 2 + (i - 1.5) * 2.5, (c.y + r * 0.6 + foot.y) / 2 - 4);
    const col = shade(vine, far ? -0.2 : 0);
    limb(P, pt(bx, c.y + r * 0.5), knee, 4.5, 3.4, col, { w: 0.7 });
    limb(P, knee, foot, 3.4, 1.6, col, { w: 0.6 });
  }
  ctx.save();
  ctx.translate(c.x, c.y);
  ctx.rotate(lean);
  ctx.scale(1 + sq, 1 - sq);
  // far arm
  twigArm(P, pt(8, -2), claw, shade(vine, -0.2), true);
  // bramble ball body: twisted strands
  blobShape(P, [pt(-r, 2), pt(-r * 0.8, -r * 0.7), pt(0, -r), pt(r * 0.8, -r * 0.7), pt(r, 2), pt(r * 0.7, r * 0.75), pt(0, r * 0.95), pt(-r * 0.7, r * 0.75)], vine, { radial: true, tension: 1 });
  if (P.detail > 0) {
    for (let i = 0; i < 7; i++) {
      const a0 = (i / 7) * TAU + 0.3;
      ctx.beginPath();
      ctx.arc(Math.cos(a0) * 5, Math.sin(a0) * 4, r * (0.55 + (i % 3) * 0.13), a0, a0 + 2.1);
      stroke(P, rgba(shade(vine, i % 2 ? 0.35 : -0.4), 0.75), i % 2 ? 1.1 : 1.4);
    }
  }
  // thorns
  for (let i = 0; i < 11; i++) {
    const a = (i / 11) * TAU + 0.2;
    const b = pt(Math.cos(a) * r * 0.95, Math.sin(a) * r * 0.9);
    const tip = along(b, a + 0.3, 6);
    polyShape(P, [along(b, a + 1.8, 2), tip, along(b, a - 1.2, 2)], i % 2 ? '#c8a070' : '#a87a50', { w: 0.5 });
  }
  // face hollow with glowing eyes
  ctx.beginPath(); ctx.ellipse(r * 0.42, -r * 0.08, r * 0.38, r * 0.26, -0.1, 0, TAU);
  ctx.fillStyle = '#10180a'; ctx.fill();
  const eye = '#f6ff8a';
  if (wilt < 0.7) {
    eyeGlow(P, r * 0.3, -r * 0.1, 2, eye);
    eyeGlow(P, r * 0.62, -r * 0.14, 1.8, eye);
  }
  // leaf crown + flower
  const droop = wilt * 1.6;
  leaf(P, pt(-6, -r * 0.92), -2.1 + droop, 13, leafC, 0.8);
  leaf(P, pt(4, -r * 0.95), -1.2 + droop * 0.6, 12, shade(leafC, -0.12), 0.8);
  leaf(P, pt(-12, -r * 0.7), -2.7 + droop * 0.4, 10, shade(leafC, 0.1), 0.8);
  const fp = add(pt(-1, -r - 3), 0, 0);
  const sway = osc(P, 0.55) * 1.5;
  ctx.save();
  ctx.translate(fp.x + sway * 0.4, fp.y);
  ctx.rotate(droop + sway * 0.05);
  limb(P, pt(0, 4), pt(0, -4), 1.8, 1.4, '#4a7a2a', { w: 0.5 });
  for (let i = 0; i < 5; i++) {
    const a = (i / 5) * TAU - Math.PI / 2;
    blobShape(P, [pt(0, -5), along(pt(0, -5), a - 0.45, 6.5), along(pt(0, -5), a, 8), along(pt(0, -5), a + 0.45, 6.5)], shade(flower, i % 2 ? -0.08 : 0.08), { tension: 0.7, w: 0.6 });
  }
  ell(P, 0, -5, 2.4, 2.4, '#ffe066', 0, { w: 0.5, hi: 0.5 });
  ctx.restore();
  // near arm
  twigArm(P, pt(-6, 4), claw, vine, false);
  ctx.restore();
  if (wilt > 0.3) fallenLeaves(P, wilt);
}

function twigArm(P: P, sh: Pt, claw: number, c: string, far: boolean): void {
  const elb = add(sh, 9 + claw * 4, 6 - claw * 10);
  const hand = add(elb, 9 + claw * 8, -2 - claw * 6);
  limb(P, sh, elb, 4.2, 3.4, c, { w: 0.7 });
  limb(P, elb, hand, 3.4, 2.6, c, { w: 0.7 });
  for (let i = 0; i < 3; i++) {
    const a = -0.6 + i * 0.5 - claw * 0.3;
    const tip = along(hand, a, 6);
    polyShape(P, [along(hand, a + 1.5, 1.2), tip, along(hand, a - 1.5, 1.2)], far ? '#9a7048' : '#c8a070', { w: 0.5 });
  }
}

export { glow, has, litGrad, mix, poly, ribbon, rot, vGrad };
