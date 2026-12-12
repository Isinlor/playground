// Quadruped beasts: dire wolves, moss-maned grove hounds and skeletal gravehounds. Agent: battle-art.
import {
  add, along, blobShape, boneLimb, clamp, ell, eyeGlow, fillOl, frac, glow, has, ik2, kf, leaf, limb, mid, mix, ol, poly,
  polyShape, pt, radLit, rgba, ribbon, rot, sampleCurve, shade, smooth, smoothPath, stroke, TAU, vertebrae, vGrad, type P, type Pt,
} from './kit';

interface BeastRig {
  pivot: Pt;
  pitch: number;
  headA: number;
  jaw: number;
  tail: number;
  legs: { attach: Pt; paw: Pt; front: boolean; far: boolean }[];
  dead: number;
}

const PIVOT = pt(-2, -36);

function toWorld(R: { pivot: Pt; pitch: number }, x: number, y: number): Pt {
  const r = rot(x - PIVOT.x, y - PIVOT.y, R.pitch);
  return { x: R.pivot.x + r.x, y: R.pivot.y + r.y };
}

function gallopPaw(p: number, ax: number, front: boolean): Pt {
  const ph = frac(p);
  const stance = 0.4;
  if (ph < stance) return pt(ax + 10 - 21 * (ph / stance), -1.5);
  const s = (ph - stance) / (1 - stance);
  return pt(ax - 11 + 21 * smooth(s), -1.5 - (front ? 12 : 10) * Math.sin(Math.PI * s));
}

function beastRig(P: P): BeastRig {
  const st = P.st, k = st.k;
  let pivot = pt(PIVOT.x, PIVOT.y), pitch = 0, headA = 0, jaw = 0.05, tail = 0, dead = 0;
  let phase: number | null = null;
  let lunge = 0, crouch = 0;
  switch (st.pose) {
    case 'idle': {
      const b = Math.sin(st.cyc * TAU);
      pivot = add(pivot, 0, b * 0.7);
      headA = Math.sin(st.cyc * TAU + 1) * 0.04;
      jaw = 0.12 + 0.06 * Math.sin(st.cyc * TAU * 2); // panting
      tail = Math.sin(st.cyc * TAU * 2) * 0.25;
      break;
    }
    case 'move':
      phase = st.cyc;
      pitch = Math.sin(st.cyc * TAU) * 0.07;
      pivot = add(pivot, 0, -2 - Math.cos(st.cyc * TAU * 2) * 1.6);
      headA = Math.sin(st.cyc * TAU + 1.4) * 0.08;
      jaw = 0.2;
      tail = 0.35;
      break;
    case 'attack': {
      crouch = kf(k, [[0, 0], [0.3, 1], [0.42, 0], [1, 0]]);
      lunge = kf(k, [[0, 0], [0.32, 0], [0.5, 1], [0.66, 1], [1, 0]]);
      pivot = add(pivot, -4 * crouch + 18 * lunge, 5 * crouch - 6 * lunge);
      pitch = 0.06 * crouch - 0.12 * lunge;
      headA = 0.15 * crouch - 0.1 * lunge;
      jaw = kf(k, [[0, 0.1], [0.38, 0.15], [0.5, 0.75], [0.6, 0.1], [1, 0.1]]);
      tail = 0.5 * lunge;
      break;
    }
    case 'hit': {
      const r = kf(k, [[0, 0], [0.2, 1], [1, 0]]);
      pivot = add(pivot, -6 * r, 1 * r);
      pitch = -0.1 * r;
      headA = -0.35 * r;
      jaw = 0.1 + 0.4 * r;
      tail = -0.5 * r;
      break;
    }
    case 'dead': {
      dead = smooth(clamp(k / 0.8, 0, 1));
      pivot = add(pivot, 0, 22 * dead);
      pitch = 0.15 * dead;
      headA = -0.9 * dead; // relative to the neck, which sinks by 0.9 * dead radians
      jaw = 0.1 + 0.12 * dead;
      tail = -0.2 * dead;
      break;
    }
    default: {
      const r = kf(k, [[0, 0], [0.4, 1], [1, 0]]);
      headA = -0.3 * r;
      jaw = 0.1 + 0.5 * r; // howl
    }
  }
  const R: BeastRig = { pivot, pitch, headA, jaw, tail, legs: [], dead };
  const legs: [Pt, boolean, boolean, number][] = [
    [pt(-23, -31), false, true, 0.0], [pt(13, -30), true, true, 0.5], [pt(-27, -30), false, false, 0.1], [pt(18, -29), true, false, 0.6],
  ];
  for (const [a, front, far, off] of legs) {
    const aw = toWorld(R, a.x, a.y);
    let paw: Pt;
    if (phase !== null) paw = gallopPaw(phase + off, aw.x, front);
    else paw = pt(a.x + (front ? 3 : -2) + (far ? 3 : 0), -1.5);
    if (st.pose === 'attack') {
      if (front) paw = add(paw, 16 * lunge, -10 * lunge);
      else paw = add(paw, 6 * lunge, 0);
    }
    if (dead > 0) {
      const lie = front ? pt(aw.x + 21, -2) : pt(aw.x - 18, -2);
      paw = { x: paw.x + (lie.x - paw.x) * dead, y: paw.y + (lie.y - paw.y) * dead };
    }
    R.legs.push({ attach: aw, paw, front, far });
  }
  return R;
}

interface Coat { fur: string; belly: string; dark: string; eye: string; mane: string | null; vines: boolean; skel: boolean; bone: string; }

function coatFor(P: P): Coat {
  const a = P.art;
  return {
    fur: a.primary, belly: has(P, 'vines') ? shade(a.primary, 0.25) : a.secondary, dark: shade(a.primary, -0.35), eye: a.accent,
    mane: has(P, 'vines') ? a.secondary : null, vines: has(P, 'vines'), skel: has(P, 'skeletal'), bone: a.primary,
  };
}

/** Torso outline in body space (shared by the body painter and the haunch clip). */
const BODY_PTS: readonly Pt[] = [pt(27, -47), pt(29, -33), pt(21, -21), pt(6, -23), pt(-12, -27), pt(-27, -26), pt(-36, -33), pt(-36, -44), pt(-24, -49), pt(-4, -47), pt(13, -52)];

/** Adds a tapered capsule (a -> b) to the current path. */
function capsule(ctx: P['ctx'], a: Pt, b: Pt, wa: number, wb: number): void {
  const ang = Math.atan2(b.y - a.y, b.x - a.x);
  ctx.moveTo(a.x + Math.cos(ang + Math.PI / 2) * wa / 2, a.y + Math.sin(ang + Math.PI / 2) * wa / 2);
  ctx.arc(a.x, a.y, wa / 2, ang + Math.PI / 2, ang + Math.PI * 1.5);
  ctx.arc(b.x, b.y, wb / 2, ang - Math.PI / 2, ang + Math.PI / 2);
  ctx.closePath();
}

/** Clips to everything outside the torso, so a near leg's outline does not draw a ring on the flank. */
function clipOutsideBody(P: P, R: BeastRig): void {
  const ctx = P.ctx;
  ctx.beginPath();
  ctx.save();
  ctx.translate(R.pivot.x, R.pivot.y);
  ctx.rotate(R.pitch);
  ctx.translate(-PIVOT.x, -PIVOT.y);
  smoothPath(ctx, BODY_PTS, true, 1);
  ctx.restore();
  ctx.rect(-400, -400, 800, 800);
  ctx.clip('evenodd');
}

const lerpPt = (a: Pt, b: Pt, t: number): Pt => ({ x: a.x + (b.x - a.x) * t, y: a.y + (b.y - a.y) * t });

function drawLeg(P: P, C: Coat, L: BeastRig['legs'][number], R: BeastRig): void {
  const ctx = P.ctx;
  const dk = L.far ? -0.2 : 0;
  if (C.skel) {
    const pole = L.front ? pt(1, 0.2) : pt(-1, 0.2);
    const j = ik2(L.attach, L.paw, L.front ? 15 : 15.5, L.front ? 14 : 13.5, pole);
    const b = shade(C.bone, dk);
    boneLimb(P, L.attach, j.m, 4.4, b);
    boneLimb(P, j.m, j.e, 3.7, b);
    for (let t = 0; t < 3; t++) limb(P, j.e, along(j.e, 0.15 + t * 0.32, 5.4), 1.9, 1.2, b, { w: 0.55 });
    return;
  }
  // Three segments: front = upper arm, forearm, pastern (elbow points back);
  // hind = thigh, shin, hock (stifle points forward, hock back).
  const dead = R.dead;
  const lift = clamp((-1.5 - L.paw.y) / 10, 0, 1);
  let j1: Pt, j2: Pt;
  if (L.front) {
    const reach = P.st.pose === 'attack' ? lift : 0;
    const off = lerpPt(lerpPt(pt(-1 + 4 * lift, -6.5 + lift), pt(-5, -2.5), reach), pt(-5, -1), dead);
    const ik = ik2(L.attach, add(L.paw, off.x, off.y), 10, 13, lerpPt(pt(-1, 0.15), pt(0.2, 1), dead));
    j1 = ik.m; j2 = ik.e;
  } else {
    const off = lerpPt(pt(-4.5 + 2 * lift, -10.5 + lift), pt(6, -1), dead);
    const ik = ik2(L.attach, add(L.paw, off.x, off.y), 12, 12, lerpPt(pt(1, 0.3), pt(-0.2, 1), dead));
    j1 = ik.m; j2 = ik.e;
  }
  j1 = pt(j1.x, Math.min(j1.y, -1.6));
  j2 = pt(j2.x, Math.min(j2.y, -1.6));
  const pts = [L.attach, j1, j2, L.paw];
  const wd = L.front ? [9, 6.4, 4.7, 4.3] : [13, 7.4, 4.7, 4.3];
  const c = shade(C.fur, dk);
  // outline pass (one union shape, so joints show no seams); near legs skip the part over the torso
  ctx.save();
  if (!L.far) clipOutsideBody(P, R);
  ctx.beginPath();
  for (let i = 0; i < 3; i++) capsule(ctx, pts[i], pts[i + 1], wd[i] + 1.5, wd[i + 1] + 1.5);
  ctx.fillStyle = ol(c);
  ctx.fill();
  ctx.restore();
  // fill pass: one cylinder gradient across the leg plus darkening toward the paw
  const axA = Math.atan2(L.paw.y - L.attach.y, L.paw.x - L.attach.x);
  let nx = -Math.sin(axA), ny = Math.cos(axA);
  if (nx * P.lx * 0.6 + ny * -1 < 0) { nx = -nx; ny = -ny; }
  const m = mid(L.attach, L.paw);
  const W = L.front ? 5.5 : 7;
  const g = ctx.createLinearGradient(m.x + nx * W, m.y + ny * W, m.x - nx * W, m.y - ny * W);
  g.addColorStop(0, shade(c, 0.3));
  g.addColorStop(0.45, c);
  g.addColorStop(1, shade(c, -0.34));
  ctx.beginPath();
  for (let i = 0; i < 3; i++) capsule(ctx, pts[i], pts[i + 1], wd[i], wd[i + 1]);
  ctx.fillStyle = g;
  ctx.fill();
  const lowY = Math.max(L.paw.y, j2.y), topY = L.attach.y + 6;
  if (lowY - topY > 2) {
    const v = ctx.createLinearGradient(0, topY, 0, lowY);
    v.addColorStop(0, rgba(shade(c, -0.5), 0));
    v.addColorStop(1, rgba(shade(c, -0.5), 0.32));
    ctx.fillStyle = v;
    ctx.fill();
  }
  if (P.detail > 0) {
    // muscle contour on the haunch / shoulder and a soft rim on the lit edge
    const hip = L.attach;
    ctx.beginPath();
    if (L.front) { ctx.moveTo(hip.x - 3.5, hip.y + 1); ctx.quadraticCurveTo(j1.x - 3, j1.y - 2, j1.x - 1, j1.y + 2); }
    else { ctx.moveTo(hip.x + 5, hip.y + 1); ctx.quadraticCurveTo(j1.x + 2.5, j1.y - 4, j1.x - 1, j1.y + 2.5); }
    stroke(P, rgba(shade(c, -0.5), 0.45), 0.8);
  }
  // paw with claws
  const paw = L.paw;
  ell(P, paw.x + 1.8, paw.y + 0.2, 4, 2.6, shade(c, -0.05), 0, { w: 0.7 });
  if (P.detail > 0) for (let t = 0; t < 3; t++) {
    const cp = pt(paw.x + 4.2 + t * 0.4, paw.y + 0.4 + t * 0.7);
    ctx.beginPath(); ctx.moveTo(cp.x, cp.y); ctx.lineTo(cp.x + 2, cp.y + 1);
    stroke(P, '#e8e0d0', 0.7);
  }
  if (C.vines) {
    // vine spiral around the lower leg
    const vp: Pt[] = [];
    for (let i = 0; i <= 6; i++) {
      const u = i / 6;
      const p = mid(j1, j2, u);
      vp.push(add(p, Math.sin(u * TAU * 1.5) * 3, 0));
    }
    ctx.beginPath(); smoothPath(ctx, vp, false);
    stroke(P, ol(C.mane!), 2.2); ctx.beginPath(); smoothPath(ctx, vp, false); stroke(P, C.mane!, 1.2);
    leaf(P, vp[3], -0.6, 4.5, shade(C.mane!, 0.1), 0.6);
  }
}

function drawBody(P: P, C: Coat, R: BeastRig): void {
  const ctx = P.ctx;
  ctx.save();
  ctx.translate(R.pivot.x, R.pivot.y);
  ctx.rotate(R.pitch);
  ctx.translate(-PIVOT.x, -PIVOT.y);
  // tail
  const tw = R.tail;
  const tail = C.skel
    ? sampleCurve([pt(-33, -44), pt(-44, -50 + tw * 6), pt(-55, -48 + tw * 10), pt(-63, -42 + tw * 14)], 8)
    : sampleCurve([pt(-33, -44), pt(-45, -47 + tw * 8), pt(-54, -40 + tw * 12), pt(-58, -29 + tw * 16)], 9);
  if (C.skel) {
    vertebrae(P, tail, 4.4, 2.2, C.bone, false);
  } else {
    // bushy brush: thick in the middle, pointed tip
    ribbon(P, tail, (u) => 6 + Math.sin(Math.min(1, u * 1.15) * Math.PI) * 9 * (1 - u * 0.35), vGrad(P, -52, -26, C.fur, 0.22, -0.32), ol(C.fur));
    if (P.detail > 0) for (let i = 2; i < tail.length - 1; i += 2) {
      const p = tail[i];
      ctx.beginPath(); ctx.moveTo(p.x + 2, p.y - 2); ctx.quadraticCurveTo(p.x - 1, p.y + 1, p.x - 3, p.y + 4);
      stroke(P, rgba(shade(C.fur, -0.45), 0.45), 0.7);
    }
    if (C.vines) { const tip = tail[tail.length - 1]; leaf(P, tip, -0.4 + tw, 9, C.mane!, 0.8); leaf(P, add(tip, -2, 1), 0.5 + tw, 7, shade(C.mane!, -0.15), 0.8); }
    else if (P.detail > 0) { ctx.beginPath(); smoothPath(ctx, tail.map((p) => add(p, 0, 1.5)), false); stroke(P, rgba(C.belly, 0.6), 1.2); }
  }
  if (C.skel) {
    drawSkeletonBody(P, C);
  } else {
    // torso: deep chest, tucked waist
    blobShape(P, BODY_PTS, C.fur, { radial: true, hi: 0.3, lo: -0.38 });
    // belly / chest lighter fur
    const belly = [pt(28, -38), pt(21, -22), pt(4, -24), pt(-14, -28), pt(-6, -31), pt(12, -32)];
    P.ctx.beginPath(); smoothPath(ctx, belly, true, 0.8);
    ctx.fillStyle = rgba(C.belly, 0.75); ctx.fill();
    if (P.detail > 0) {
      // fur strokes
      for (let i = 0; i < 7; i++) {
        const x = -28 + i * 8;
        ctx.beginPath(); ctx.moveTo(x, -45 + Math.abs(i - 3) * 0.5); ctx.quadraticCurveTo(x - 3, -41, x - 5, -38);
        stroke(P, rgba(shade(C.fur, -0.45), 0.4), 0.7);
      }
      ctx.beginPath(); ctx.moveTo(-20, -44); ctx.quadraticCurveTo(-30, -38, -26, -28);
      stroke(P, rgba(shade(C.fur, -0.45), 0.5), 0.9);
    }
    if (C.mane) {
      // mossy mane along the neck and back with little leaves
      const m = C.mane;
      // the part that runs up the neck folds away as the neck sinks in death
      const fold = (p: Pt): Pt => (p.x > 14 ? pt(14 + (p.x - 14) * (1 - 0.7 * R.dead), p.y + (-51 - p.y) * 0.7 * R.dead) : p);
      if (P.detail > 0) for (let i = 0; i < 5; i++) leaf(P, fold(pt(8 - i * 7.5, -53 + i * 0.9)), -1.75 - i * 0.16, 6.5, i % 2 ? shade(m, 0.2) : shade(m, -0.1), 0.6);
      mossClumps(P, ([[10, -52.5, 4.8], [3, -51.5, 4.6], [-4.5, -50.5, 4.4], [-12, -50, 4.2], [-19, -49.5, 3.8], [-25, -47.5, 3.2]] as const).map(([x, y, r]) => { const q = fold(pt(x, y)); return [q.x, q.y, r] as [number, number, number]; }), m);
    }
  }
  drawHead(P, C, R);
  ctx.restore();
}

/** Lumpy moss made of overlapping clumps: one outlined union, lit top-left, with soft per-clump highlights. */
function mossClumps(P: P, cl: readonly (readonly [number, number, number])[], color: string): void {
  const ctx = P.ctx;
  const build = (g: number) => { for (const [x, y, r] of cl) { ctx.moveTo(x + r + g, y); ctx.arc(x, y, r + g, 0, TAU); } };
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (const [x, y, r] of cl) { x0 = Math.min(x0, x - r); y0 = Math.min(y0, y - r); x1 = Math.max(x1, x + r); y1 = Math.max(y1, y + r); }
  ctx.beginPath(); build(P.lw * 0.8);
  ctx.fillStyle = ol(color); ctx.fill();
  ctx.beginPath(); build(0);
  ctx.fillStyle = radLit(P, (x0 + x1) / 2, (y0 + y1) / 2, Math.max(x1 - x0, y1 - y0) / 2, color, 0.3, -0.42);
  ctx.fill();
  if (P.detail === 0) return;
  ctx.save();
  ctx.clip();
  for (const [x, y, r] of cl) {
    const hx = x + P.lx * r * 0.3, hy = y - r * 0.35;
    const g = ctx.createRadialGradient(hx, hy, 0, hx, hy, r * 0.75);
    g.addColorStop(0, rgba(shade(color, 0.42), 0.55));
    g.addColorStop(1, rgba(shade(color, 0.42), 0));
    ctx.fillStyle = g;
    ctx.fillRect(x - r, y - r, r * 2, r * 2);
    // darker crease along the clump's lower edge
    ctx.beginPath(); ctx.arc(x, y, r * 0.92, 0.2, Math.PI - 0.2);
    ctx.strokeStyle = rgba(shade(color, -0.5), 0.35); ctx.lineWidth = P.lw * 0.7; ctx.stroke();
  }
  ctx.restore();
}

function drawSkeletonBody(P: P, C: Coat): void {
  const ctx = P.ctx;
  const b = C.bone;
  // tattered hide
  const hide = P.art.secondary;
  blobShape(P, [pt(-26, -44), pt(4, -48), pt(18, -50), pt(10, -38), pt(0, -34), pt(-8, -40), pt(-16, -33), pt(-24, -38)], hide, { tension: 0.4, w: 0.8, hi: 0.15 });
  // dark cavity with a cinder heart behind the ribs, then the ember glow over everything
  ctx.beginPath(); smoothPath(ctx, [pt(-6, -46), pt(14, -49), pt(27, -40), pt(22, -28), pt(4, -26), pt(-6, -33)], true, 0.9);
  const cg = ctx.createRadialGradient(9, -37, 0.5, 9, -37, 16);
  cg.addColorStop(0, mix(P.art.accent, '#fff0c0', 0.3));
  cg.addColorStop(0.3, mix(P.art.accent, '#2a0c06', 0.3));
  cg.addColorStop(0.75, mix(b, '#140a10', 0.85));
  cg.addColorStop(1, mix(b, '#140a10', 0.9));
  ctx.fillStyle = cg; ctx.fill();
  P.front.push(() => { glow(P, 8, -36, 16, P.art.accent, 0.38); glow(P, 9, -37, 5, '#fff0c0', 0.4); });
  // pelvis
  blobShape(P, [pt(-34, -40), pt(-24, -44), pt(-20, -36), pt(-28, -30), pt(-35, -33)], b, { w: 0.8 });
  // spine
  const spine = sampleCurve([pt(-30, -42), pt(-12, -47), pt(8, -48), pt(22, -50), pt(30, -56)], 11);
  vertebrae(P, spine, 4.6, 4.2, b, true);
  // ribs
  for (let i = 0; i < 6; i++) {
    const x = -6 + i * 5;
    ctx.beginPath(); ctx.moveTo(x, -47); ctx.quadraticCurveTo(x + 5, -36, x + 1, -26 - Math.abs(i - 3));
    stroke(P, ol(b), 3.6); ctx.beginPath(); ctx.moveTo(x, -47); ctx.quadraticCurveTo(x + 5, -36, x + 1, -26 - Math.abs(i - 3)); stroke(P, b, 2.3);
  }
  // sternum
  ctx.beginPath(); ctx.moveTo(0, -26); ctx.quadraticCurveTo(14, -24, 26, -32);
  stroke(P, ol(b), 2.6); ctx.beginPath(); ctx.moveTo(0, -26); ctx.quadraticCurveTo(14, -24, 26, -32); stroke(P, b, 1.4);
  // shoulder blade
  blobShape(P, [pt(14, -50), pt(22, -48), pt(20, -34), pt(14, -36)], shade(b, -0.05), { w: 0.7 });
}

function drawHead(P: P, C: Coat, R: BeastRig): void {
  const ctx = P.ctx;
  ctx.save();
  if (R.dead > 0) {
    // the neck sinks forward so the head comes to rest on the ground
    ctx.translate(20, -45); ctx.rotate(R.dead * 0.9); ctx.translate(-20, 45);
  }
  drawNeckHead(P, C, R);
  ctx.restore();
}

function drawNeckHead(P: P, C: Coat, R: BeastRig): void {
  const ctx = P.ctx;
  // neck
  if (C.skel) {
    const neck = sampleCurve([pt(26, -52), pt(32, -56), pt(38, -58)], 4);
    neck.forEach((p) => ell(P, p.x, p.y, 2.6, 2.2, C.bone, 0, { w: 0.6 }));
  } else {
    blobShape(P, [pt(13, -53), pt(29, -66), pt(43, -66), pt(42, -50), pt(31, -36), pt(19, -39)], C.fur, { hi: 0.3 });
    if (C.mane) {
      // lush moss ruff wrapping the neck and shoulders, sprouting leaves and little flowers
      const m = C.mane;
      if (P.detail > 0) {
        for (const [x, y, a, l] of [[34, -67, -1.9, 8], [27, -64, -2.3, 9], [19, -59, -2.6, 8], [13, -51, -2.9, 7]] as const) leaf(P, pt(x, y), a, l, shade(m, (x % 3) * 0.06 - 0.05), 0.7);
      }
      mossClumps(P, [[33, -63, 6], [27, -60.5, 6.8], [21, -56.5, 6.8], [16, -51.5, 6.2], [13.5, -46, 5.6], [31, -55, 5.2], [24.5, -50, 5.8], [18.5, -43.5, 5.2], [26, -43, 4.4]], m);
      if (P.detail > 0) for (const [x, y] of [[29, -62], [19, -52], [24, -45]] as const) {
        for (let i = 0; i < 5; i++) { const a = (i / 5) * TAU; ctx.beginPath(); ctx.arc(x + Math.cos(a) * 1.3, y + Math.sin(a) * 1.3, 1.05, 0, TAU); ctx.fillStyle = C.eye; ctx.fill(); }
        ctx.beginPath(); ctx.arc(x, y, 0.8, 0, TAU); ctx.fillStyle = '#b8562a'; ctx.fill();
      }
    } else {
      // shaggy fur collar with a jagged lower edge
      const ruff: Pt[] = [pt(16, -56), pt(28, -66), pt(36, -64)];
      for (let i = 0; i <= 6; i++) ruff.push(pt(38 - i * 3.6 + (i % 2) * 1.5, -54 + i * 3.2 + (i % 2 ? 4 : 0)));
      ruff.push(pt(14, -42));
      ctx.beginPath(); poly(ctx, ruff);
      fillOl(P, C.fur, vGrad(P, -66, -30, shade(C.fur, 0.12), 0.22, -0.3), 0.8);
      if (P.detail > 0) for (let i = 0; i < 4; i++) {
        ctx.beginPath(); ctx.moveTo(30 - i * 4, -58 + i * 2); ctx.quadraticCurveTo(28 - i * 4, -50 + i * 2, 30 - i * 4.5, -44 + i * 2);
        stroke(P, rgba(shade(C.fur, 0.4), 0.55), 0.8);
      }
    }
  }
  ctx.save();
  ctx.translate(38, -60);
  ctx.rotate(R.headA);
  ctx.scale(1.15, 1.15);
  const jaw = R.jaw;
  if (C.skel) {
    // skull: cranium, long snout, separate jaw
    ctx.save(); ctx.translate(4, 4); ctx.rotate(jaw);
    blobShape(P, [pt(-2, 0), pt(18, 1), pt(20, 3), pt(4, 6)], shade(C.bone, -0.06), { tension: 0.4, w: 0.8 });
    if (P.detail > 0) for (let i = 0; i < 4; i++) polyShape(P, [pt(8 + i * 3, 0.5), pt(9 + i * 3, -1.8), pt(10 + i * 3, 0.5)], '#f0e8d8', { w: 0.4 });
    ctx.restore();
    blobShape(P, [pt(-6, -2), pt(-2, -9), pt(8, -9), pt(22, -4), pt(23, 1), pt(8, 3), pt(-4, 4)], C.bone, { radial: true, tension: 0.6 });
    ctx.beginPath(); ctx.ellipse(5, -4, 3, 2.6, 0, 0, TAU); ctx.fillStyle = '#1a0e0a'; ctx.fill();
    eyeGlow(P, 5.4, -4, 1.1, C.eye);
    ctx.beginPath(); ctx.ellipse(21, -2.6, 1.4, 1, 0, 0, TAU); ctx.fillStyle = '#2a1810'; ctx.fill();
    polyShape(P, [pt(-3, -7), pt(-7, -14), pt(1, -9)], shade(C.bone, -0.1), { w: 0.6 });
    ctx.restore();
    return;
  }
  const fur = C.fur;
  // lower jaw
  ctx.save(); ctx.translate(6, 3); ctx.rotate(jaw);
  blobShape(P, [pt(-4, -1), pt(15, 0), pt(17, 2.5), pt(4, 5), pt(-4, 3)], shade(fur, -0.1), { tension: 0.5, w: 0.8 });
  if (jaw > 0.12) {
    ctx.beginPath(); poly(ctx, [pt(0, -0.5), pt(15, 0), pt(14, 1.2), pt(0, 1.4)]); ctx.fillStyle = '#7a2a2a'; ctx.fill();
    if (P.detail > 0) for (let i = 0; i < 3; i++) polyShape(P, [pt(9 + i * 2.5, -0.2), pt(10 + i * 2.5, -2.4), pt(11 + i * 2.5, -0.2)], '#f4eee0', { w: 0.35 });
  }
  ctx.restore();
  // ears
  polyShape(P, [pt(-3, -6), pt(-4, -18), pt(4, -8)], shade(fur, -0.15), { w: 0.8 });
  polyShape(P, [pt(1, -7), pt(2, -19), pt(8, -8)], fur, { w: 0.8 });
  if (P.detail > 0) polyShape(P, [pt(2.6, -8), pt(3, -15), pt(6, -8.5)], '#c99a8a', { w: 0 });
  // skull + snout
  blobShape(P, [pt(-7, 2), pt(-5, -8), pt(4, -11), pt(12, -7), pt(22, -3), pt(24, 1), pt(19, 4), pt(6, 5), pt(-3, 6)], fur, { radial: true, tension: 0.7 });
  // muzzle lighter + nose
  if (P.detail > 0) { ctx.beginPath(); ctx.ellipse(15, 1, 7, 3, 0.1, 0, TAU); ctx.fillStyle = rgba(C.belly, 0.6); ctx.fill(); }
  ell(P, 23.5, -1.2, 1.9, 1.5, '#1a1212', 0, { w: 0 });
  // snarl line
  ctx.beginPath(); ctx.moveTo(10, 2.4); ctx.quadraticCurveTo(16, 1.6, 22, 3);
  stroke(P, shade(fur, -0.55), 0.7);
  if (jaw <= 0.12 && P.detail > 0) polyShape(P, [pt(15, 2.6), pt(16, 5), pt(17, 2.6)], '#f4eee0', { w: 0.35 });
  // eye with brow (closed once dead)
  if (R.dead > 0.6) {
    ctx.beginPath(); ctx.moveTo(4.8, -4.6); ctx.quadraticCurveTo(7, -3.2, 9.2, -4.4); stroke(P, shade(fur, -0.6), 0.9);
  } else {
    ell(P, 7, -4.2, 2, 1.5, C.eye, -0.15, { w: 0.5, hi: 0.5 });
    ell(P, 7.3, -4.2, 0.8, 1.2, '#140c06', 0, { w: 0 });
    ctx.beginPath(); ctx.moveTo(3.5, -6.6); ctx.lineTo(10, -5.6); stroke(P, shade(fur, -0.5), 1.1);
  }
  if (C.vines && P.detail > 0) leaf(P, pt(0, -8), -2.4, 6, C.mane!, 0.7);
  ctx.restore();
}

export function paintBeast(P: P): void {
  const C = coatFor(P);
  const R = beastRig(P);
  if (P.st.pose === 'dead' && C.skel && P.st.k > 0.45) {
    drawBonePileBeast(P, C, smooth(clamp((P.st.k - 0.45) / 0.45, 0, 1)));
    return;
  }
  for (const L of R.legs) if (L.far) drawLeg(P, C, L, R);
  drawBody(P, C, R);
  for (const L of R.legs) if (!L.far) drawLeg(P, C, L, R);
}

function drawBonePileBeast(P: P, C: Coat, spread: number): void {
  const b = C.bone;
  const ctx = P.ctx;
  const bones: [number, number, number, number][] = [[-20, -2, 0.1, 16], [6, -1.5, -0.25, 15], [-6, -5, 0.7, 13], [16, -4, -0.8, 12], [-28, -3, -0.4, 10]];
  for (const [x, y, a, len] of bones) {
    const c = pt(x * (0.7 + 0.3 * spread), y);
    const p0 = along(c, a, -len / 2), p1 = along(c, a, len / 2);
    limb(P, p0, p1, 2.6, 2.6, b, { w: 0.7 });
    ell(P, p0.x, p0.y, 2, 1.8, b, 0, { w: 0.6 }); ell(P, p1.x, p1.y, 2, 1.8, b, 0, { w: 0.6 });
  }
  for (let i = 0; i < 4; i++) {
    ctx.beginPath(); ctx.arc(-6 + i * 4, -3, 6, Math.PI * 1.05, Math.PI * 1.85);
    stroke(P, ol(b), 2.8); ctx.beginPath(); ctx.arc(-6 + i * 4, -3, 6, Math.PI * 1.05, Math.PI * 1.85); stroke(P, b, 1.5);
  }
  ctx.save();
  ctx.translate(14 + spread * 4, -6);
  ctx.rotate(0.2);
  blobShape(P, [pt(-6, -1), pt(-3, -7), pt(6, -7), pt(18, -3), pt(18, 1), pt(4, 2)], b, { radial: true });
  ctx.beginPath(); ctx.ellipse(3, -3.5, 2.4, 2, 0, 0, TAU); ctx.fillStyle = '#1a0e0a'; ctx.fill();
  if (spread < 0.7) eyeGlow(P, 3, -3.5, 0.8 * (1 - spread), C.eye);
  ctx.restore();
}

export { fillOl };
