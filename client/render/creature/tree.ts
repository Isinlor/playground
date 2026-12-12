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
    const col = shade(vine, far ? -0.24 : -0.06);
    const rp = sampleCurve([pt(bx, c.y + r * 0.45), knee, add(foot, 0, -1)], 7);
    ribbon(P, rp, (u) => 6.2 - u * 4, litGrad(P, knee.x, knee.y, 8, col, 0.3, -0.34), ol(col), { w: 0.7 });
    // root toes splaying on the ground
    if (P.detail > 0) for (const dx of [-2.6, 2.8]) {
      ctx.beginPath(); ctx.moveTo(foot.x, foot.y - 1); ctx.quadraticCurveTo(foot.x + dx * 0.6, foot.y, foot.x + dx, foot.y + 0.6);
      stroke(P, ol(col), 2.2); ctx.beginPath(); ctx.moveTo(foot.x, foot.y - 1); ctx.quadraticCurveTo(foot.x + dx * 0.6, foot.y, foot.x + dx, foot.y + 0.6); stroke(P, col, 1.1);
    }
  }
  ctx.save();
  ctx.translate(c.x, c.y);
  ctx.rotate(lean);
  ctx.scale(1 + sq, 1 - sq);
  // far arm
  twigArm(P, pt(8, -2), claw, shade(vine, -0.2), true);
  // bramble knot body: a dark core wrapped by twisted, lit strands with hooked thorns
  const rx = 21, ry = 24;
  const E = (a: number, k = 1): Pt => pt(Math.cos(a) * rx * k, Math.sin(a) * ry * k);
  blobShape(P, [E(3.2), E(3.9, 1.03), E(4.7, 1.06), E(5.5, 1.02), E(6.1), E(0.75, 0.98), E(1.57, 1.02), E(2.4, 0.98)], shade(vine, -0.34), { radial: true, tension: 1 });
  const strands: readonly [number, number, number, number][] = [
    [3.05, 0.15, -0.5, 8], [3.95, 1.25, 0.42, 7.2], [2.25, 5.35, 0.36, 6.6],
    [4.55, 1.95, -0.44, 7], [3.5, 5.95, 0.58, 6], [0.85, 4.05, -0.34, 5.6], [5.0, 2.6, 0.3, 5.2],
  ];
  for (let i = 0; i < strands.length; i++) {
    const [a0, a1, bend, w] = strands[i];
    const p0 = E(a0, 1.1), p2 = E(a1, 1.1);
    const m = mid(p0, p2);
    const d = Math.hypot(p2.x - p0.x, p2.y - p0.y) || 1;
    const p1 = add(m, (-(p2.y - p0.y) / d) * bend * ry, ((p2.x - p0.x) / d) * bend * ry);
    const pts: Pt[] = [];
    for (let j = 0; j <= 8; j++) {
      const u = j / 8, v = 1 - u;
      pts.push(pt(v * v * p0.x + 2 * v * u * p1.x + u * u * p2.x, v * v * p0.y + 2 * v * u * p1.y + u * u * p2.y));
    }
    const sc = shade(vine, (i % 3) * 0.07 - 0.05);
    ribbon(P, pts, (u) => w * (0.5 + 0.5 * Math.sin(Math.PI * (0.1 + 0.8 * u))), litGrad(P, m.x, m.y, d / 2, sc, 0.34, -0.32), ol(sc), { w: 0.8 });
    if (P.detail > 0) {
      ctx.beginPath(); smoothPath(ctx, pts.slice(2, -2).map((q) => add(q, -0.5, -1.1)), false);
      stroke(P, rgba(shade(sc, 0.5), 0.5), 0.7);
    }
  }
  // hooked thorns: dark red base, pale tip, spread around the silhouette
  for (let i = 0; i < 13; i++) {
    const a = (i / 13) * TAU + 0.15 + hash01(i * 3.1) * 0.25;
    const b = E(a, 0.96);
    const len = 6.5 + hash01(i * 7.7) * 4.5;
    const hook = (hash01(i * 5.3) - 0.5) * 0.9;
    thorn(P, b, a, len, hook);
  }
  // face hollow with glowing eyes
  ctx.beginPath(); ctx.ellipse(r * 0.42, -r * 0.08, r * 0.4, r * 0.28, -0.1, 0, TAU);
  const fg = ctx.createRadialGradient(r * 0.45, -r * 0.1, 0, r * 0.42, -r * 0.08, r * 0.4);
  fg.addColorStop(0, '#2a3a10'); fg.addColorStop(1, '#0c1206');
  ctx.fillStyle = fg; ctx.fill();
  stroke(P, rgba(shade(vine, -0.6), 0.9), 0.9);
  const eye = '#f6ff8a';
  if (wilt < 0.7) {
    eyeGlow(P, r * 0.3, -r * 0.1, 2, eye);
    eyeGlow(P, r * 0.62, -r * 0.14, 1.8, eye);
  }
  // leaf crown + flower
  const droop = wilt * 1.6;
  // curling tendrils with leaves
  for (const [bx, dir, len] of [[-9, -1, 16], [7, 1, 13]] as const) {
    const sw = osc(P, 0.5, bx) * 1.2;
    const t0 = pt(bx, -ry * 0.86), t1 = pt(bx + dir * 5 + sw, -ry - len * 0.55 + droop * 8), t2 = pt(bx + dir * 11 + sw, -ry - len * 0.8 + droop * 12), t3 = pt(bx + dir * 13 + sw, -ry - len * 0.45 + droop * 14);
    const tp = sampleCurve([t0, t1, t2, t3], 8);
    ribbon(P, tp, (u) => 3.4 * (1 - u * 0.7), shade(vine, 0.05), ol(vine), { w: 0.7 });
    leaf(P, tp[3], dir > 0 ? -0.5 + droop : -2.6 + droop, 9, leafC, 0.8);
    leaf(P, tp[5], dir > 0 ? 0.6 + droop : -3.6 + droop, 7, shade(leafC, -0.12), 0.8);
  }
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
  const elb = add(sh, 10 + claw * 4, 7 - claw * 11);
  const hand = add(elb, 10 + claw * 9, -2 - claw * 7);
  const vp = sampleCurve([sh, add(mid(sh, elb), 0, 1.5), elb, add(mid(elb, hand), 0.5, -1), hand], 9);
  ribbon(P, vp, (u) => 4.8 - u * 2.2, litGrad(P, elb.x, elb.y, 10, c, 0.3, -0.32), ol(c), { w: 0.75 });
  // thorns along the whip and a three-thorn claw
  for (let i = 2; i < 8; i += 2) {
    const a = Math.atan2(vp[i + 1].y - vp[i - 1].y, vp[i + 1].x - vp[i - 1].x);
    thorn(P, vp[i], a - Math.PI / 2 - 0.5, 3.6, -0.3, far);
  }
  for (let i = 0; i < 3; i++) {
    const a = -0.65 + i * 0.55 - claw * 0.35;
    thorn(P, hand, a, 7, 0.35, far);
  }
}

/** Hooked thorn rising from base b in direction a (hook bends it sideways). */
function thorn(P: P, b: Pt, a: number, len: number, hook: number, far = false): void {
  const ctx = P.ctx;
  const n = a + Math.PI / 2;
  const w = Math.max(1.4, len * 0.24);
  const tip = along(along(b, a, len), n, hook * len * 0.4);
  const l = along(b, n, -w), r = along(b, n, w);
  const cl = along(along(b, a, len * 0.5), n, -w * 0.4 + hook * len * 0.1), cr = along(along(b, a, len * 0.5), n, w * 0.4 + hook * len * 0.1);
  ctx.beginPath(); ctx.moveTo(l.x, l.y); ctx.quadraticCurveTo(cl.x, cl.y, tip.x, tip.y); ctx.quadraticCurveTo(cr.x, cr.y, r.x, r.y); ctx.closePath();
  const base = far ? '#6a3a26' : '#8a4a2c', point = far ? '#b8a07a' : '#ecd8a8';
  const g = ctx.createLinearGradient(b.x, b.y, tip.x, tip.y);
  g.addColorStop(0, base); g.addColorStop(0.55, mix(base, point, 0.6)); g.addColorStop(1, point);
  ctx.fillStyle = g; ctx.fill();
  stroke(P, ol(base), 0.6);
}

export { glow, has, litGrad, mix, poly, ribbon, rot, vGrad };
