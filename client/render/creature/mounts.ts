// Mounted creatures: armored horses, great elk and storm-hawks carrying humanoid riders.
// Agent: battle-art.
import { buildRider, paintHumanoidBack, paintHumanoidFront, type HumanoidBuild } from './humanoid';
import {
  add, along, blobShape, clamp, ell, eyeGlow, fillOl, fireBand, flameCluster, flameTongue, frac, glow, has, ik2, kf, leaf, limb,
  litGrad, mid, mix, ol, osc, poly, polyShape, pt, rgba, ribbon, rot, sampleCurve, shade, smooth, smoothPath,
  stroke, TAU, vGrad, type P, type Pt,
} from './kit';

interface Steed {
  coat: string;
  mane: string;
  hoof: string;
  /** cloth caparison color (null = none) */
  cap: string | null;
  capTrim: string;
  /** plate barding */
  plate: string | null;
  saddle: string;
  fire: boolean;
  elk: boolean;
  antler: string;
}

function steedFor(P: P): Steed {
  const a = P.art;
  if (a.mount === 'elk') {
    return { coat: '#8f6239', mane: '#4e3019', hoof: '#2e2420', cap: a.secondary, capTrim: a.accent, plate: null, saddle: '#5a3a22', fire: false, elk: true, antler: a.accent };
  }
  if (has(P, 'flaming')) {
    return { coat: '#2b2328', mane: '#ff5a1f', hoof: '#1a1416', cap: null, capTrim: a.secondary, plate: a.primary, saddle: '#2a2026', fire: true, elk: false, antler: a.accent };
  }
  return { coat: '#e9e3d8', mane: '#cbc2b2', hoof: '#3a3232', cap: a.secondary, capTrim: a.accent, plate: has(P, 'heavy') ? a.primary : null, saddle: '#6b4426', fire: false, elk: false, antler: a.accent };
}

// ----- quadruped mount rig ------------------------------------------------------------------------

interface LegState { attach: Pt; hoof: Pt; front: boolean; far: boolean; }

interface MountRig {
  pivot: Pt;   // body pivot (world)
  pitch: number;
  seat: Pt;
  headA: number;
  tail: number;
  legs: LegState[];
  dead: number;
  rear: number;
}

const BODY_PIVOT = pt(0, -44);

function bodyToWorld(M: { pivot: Pt; pitch: number }, x: number, y: number): Pt {
  const r = rot(x - BODY_PIVOT.x, y - BODY_PIVOT.y, M.pitch);
  return { x: M.pivot.x + r.x, y: M.pivot.y + r.y };
}

/** Hoof target for a gallop phase relative to the leg attach x. */
function gallopHoof(p: number, ax: number, front: boolean): Pt {
  const ph = frac(p);
  const stance = 0.42;
  if (ph < stance) return pt(ax + 11 - 23 * (ph / stance), -2);
  const s = (ph - stance) / (1 - stance);
  return pt(ax - 12 + 23 * smooth(s), -2 - (front ? 17 : 12) * Math.sin(Math.PI * s));
}

function mountRig(P: P, elk: boolean): MountRig {
  const st = P.st;
  const k = st.k;
  let pivot = pt(BODY_PIVOT.x, BODY_PIVOT.y - (elk ? 4 : 0));
  let pitch = 0, headA = 0, tail = 0, rear = 0;
  const legH = elk ? 4 : 0;
  const attach = {
    fn: pt(25, -38), ff: pt(19, -39), hn: pt(-29, -40), hf: pt(-23, -41),
  };
  let phase: number | null = null;
  let dead = 0;
  switch (st.pose) {
    case 'idle': {
      const b = Math.sin(st.cyc * TAU);
      pivot = add(pivot, 0, b * 0.6);
      headA = Math.sin(st.cyc * TAU + 0.8) * 0.05;
      tail = Math.sin(st.cyc * TAU * 2) * 0.3;
      break;
    }
    case 'move':
      phase = st.cyc;
      pitch = Math.sin(st.cyc * TAU) * 0.05;
      pivot = add(pivot, 0, -2 - Math.cos(st.cyc * TAU * 2) * 1.5);
      headA = Math.sin(st.cyc * TAU + 1.2) * 0.12;
      tail = 0.5 + Math.sin(st.cyc * TAU) * 0.2;
      break;
    case 'attack': {
      rear = kf(k, [[0, 0], [0.3, 1], [0.42, 0.2], [0.55, 0], [1, 0]]);
      const lunge = kf(k, [[0, 0], [0.3, -0.2], [0.5, 1], [0.66, 1], [1, 0]]);
      pitch = -0.22 * rear + 0.06 * lunge;
      pivot = add(pivot, 12 * lunge - 3 * rear, -4 * rear);
      headA = -0.3 * rear + 0.15 * lunge;
      tail = 0.3 + 0.5 * lunge;
      break;
    }
    case 'hit': {
      const r = kf(k, [[0, 0], [0.18, 1], [0.5, 0.6], [1, 0]]);
      pitch = -0.08 * r;
      pivot = add(pivot, -6 * r, 0);
      headA = -0.35 * r;
      tail = -0.3 * r;
      break;
    }
    case 'shoot':
    case 'cast': {
      const r = kf(k, [[0, 0], [0.3, 1], [0.7, 1], [1, 0]]);
      pitch = -0.04 * r;
      headA = -0.1 * r;
      break;
    }
    case 'dead': {
      dead = smooth(clamp(k / 0.8, 0, 1));
      pivot = add(pivot, 4 * dead, 25 * dead);
      pitch = 0.06 * dead;
      headA = 0.9 * dead;
      tail = -0.4 * dead;
      break;
    }
  }
  const M: MountRig = { pivot, pitch, seat: pt(0, 0), headA, tail, legs: [], dead, rear };
  const legs: [Pt, boolean, boolean, number][] = [
    [attach.hf, false, true, 0], [attach.ff, true, true, 0.45], [attach.hn, false, false, 0.12], [attach.fn, true, false, 0.57],
  ];
  for (const [a, front, far, off] of legs) {
    const aw = bodyToWorld(M, a.x, a.y - legH * 0);
    let hoof: Pt;
    if (phase !== null) hoof = gallopHoof(phase + off, aw.x, front);
    else hoof = pt(a.x + (front ? 2 : -4) + (far ? 3 : 0), -2);
    if (st.pose === 'idle' && !front && !far) hoof = add(hoof, 2, -3); // resting hind leg
    if (st.pose === 'attack' && front) {
      hoof = add(hoof, 10 * M.rear, -26 * M.rear);
    }
    if (st.pose === 'hit' && front) hoof = add(hoof, -3, 0);
    if (dead > 0) {
      const lie = front ? pt(aw.x + 24, -3) : pt(aw.x - 22, -3);
      hoof = { x: hoof.x + (lie.x - hoof.x) * dead, y: hoof.y + (lie.y - hoof.y) * dead };
    }
    M.legs.push({ attach: aw, hoof, front, far });
  }
  M.seat = bodyToWorld(M, -4, elk ? -57 : -55);
  return M;
}

const lerpP = (a: Pt, b: Pt, t: number): Pt => ({ x: a.x + (b.x - a.x) * t, y: a.y + (b.y - a.y) * t });

/** Barrel outlines in body space (shared by the body painter and the near-leg outline clip). */
const HORSE_BARREL: readonly Pt[] = [pt(34, -54), pt(40, -45), pt(33, -33), pt(14, -29), pt(-10, -29.5), pt(-27, -33), pt(-38, -39), pt(-43, -47), pt(-38, -56), pt(-24, -56.5), pt(-6, -52.5), pt(12, -55.5)];
const ELK_BARREL: readonly Pt[] = [pt(30, -58), pt(36, -47), pt(30, -35), pt(12, -32), pt(-10, -32), pt(-26, -35), pt(-36, -42), pt(-40, -50), pt(-35, -58), pt(-20, -59), pt(-4, -56), pt(14, -60)];

/** Adds a tapered capsule (a -> b) to the current path. */
function capsule(ctx: P['ctx'], a: Pt, b: Pt, wa: number, wb: number): void {
  const ang = Math.atan2(b.y - a.y, b.x - a.x);
  ctx.moveTo(a.x + Math.cos(ang + Math.PI / 2) * wa / 2, a.y + Math.sin(ang + Math.PI / 2) * wa / 2);
  ctx.arc(a.x, a.y, wa / 2, ang + Math.PI / 2, ang + Math.PI * 1.5);
  ctx.arc(b.x, b.y, wb / 2, ang - Math.PI / 2, ang + Math.PI / 2);
  ctx.closePath();
}

/** Clips to everything outside the barrel, so a near leg's outline does not ring the flank. */
function clipOutsideBarrel(P: P, M: MountRig, elk: boolean): void {
  const ctx = P.ctx;
  ctx.beginPath();
  ctx.save();
  ctx.translate(M.pivot.x, M.pivot.y);
  ctx.rotate(M.pitch);
  ctx.translate(-BODY_PIVOT.x, -BODY_PIVOT.y);
  smoothPath(ctx, elk ? ELK_BARREL : HORSE_BARREL, true, 1);
  ctx.restore();
  ctx.rect(-400, -400, 800, 800);
  ctx.clip('evenodd');
}

/**
 * One horse/elk leg as a single outlined shape: forearm (or gaskin), knee (hock), slim cannon,
 * fetlock bump, sloped pastern and a hoof whose sole stays flat while planted.
 */
function drawLeg(P: P, S: Steed, L: LegState, M: MountRig, elk: boolean): void {
  const ctx = P.ctx;
  const dk = L.far ? -0.22 : 0;
  const coat = shade(S.coat, dk);
  const sc = elk ? 1.13 : 1;
  const ws = elk ? 0.82 : 1;
  const dead = M.dead;
  const lift = clamp((-2.5 - L.hoof.y) / 11, 0, 1);
  // coronet (top of the hoof) and fetlock; the pastern flexes so a lifted hoof trails behind
  const cor = add(L.hoof, 0, -1.2);
  let fo = L.front ? lerpP(pt(-2.4, -4.6), pt(3.6, -3.2), lift) : lerpP(pt(-2.0, -4.8), pt(3.2, -3.6), lift);
  if (dead > 0) fo = lerpP(fo, L.front ? pt(-4.6, -1.4) : pt(4.6, -1.4), dead);
  const fet = add(cor, fo.x * sc, fo.y * sc);
  const up = (L.front ? 16.6 : 19) * sc, low = (L.front ? 13.8 : 15.5) * sc;
  const pole = lerpP(L.front ? pt(1, 0.05) : pt(-1, 0.12), pt(0, 1), dead);
  const ik = ik2(L.attach, fet, up, low, pole);
  const knee = ik.m;
  const fetlock = ik.e;
  const coronet = add(fetlock, -fo.x * sc, -fo.y * sc);
  const canMid = lerpP(knee, fetlock, 0.55);
  const pts = [L.attach, knee, canMid, fetlock, coronet];
  const wd = (L.front ? [10, 5.8, 3.9, 4.9, 3.9] : [13, 5.6, 4.0, 4.9, 3.9]).map((w) => w * ws);
  // point of hock: a short knob projecting back from the hock
  const hockKnob = L.front ? null : add(knee, -2.2 * ws, -1.6);
  const build = (grow: number) => {
    for (let i = 0; i < pts.length - 1; i++) capsule(ctx, pts[i], pts[i + 1], wd[i] + grow, wd[i + 1] + grow);
    if (hockKnob) capsule(ctx, add(knee, 0.6, 0.6), hockKnob, wd[1] + grow, 2.6 * ws + grow);
  };
  // outline pass: one union shape, so the joints show no seams
  ctx.save();
  if (!L.far) clipOutsideBarrel(P, M, elk);
  ctx.beginPath(); build(1.5);
  ctx.fillStyle = ol(coat);
  ctx.fill();
  ctx.restore();
  // fill pass: cylinder shading across the leg, darker toward the hoof
  const axA = Math.atan2(fetlock.y - L.attach.y, fetlock.x - L.attach.x);
  let nx = -Math.sin(axA), ny = Math.cos(axA);
  if (nx * P.lx * 0.6 + ny * -1 < 0) { nx = -nx; ny = -ny; }
  const m = lerpP(L.attach, fetlock, 0.45);
  const W = (L.front ? 5 : 6.5) * ws;
  const g = ctx.createLinearGradient(m.x + nx * W, m.y + ny * W, m.x - nx * W, m.y - ny * W);
  g.addColorStop(0, shade(coat, 0.3));
  g.addColorStop(0.42, coat);
  g.addColorStop(1, shade(coat, -0.36));
  ctx.beginPath(); build(0);
  ctx.fillStyle = g;
  ctx.fill();
  // lower-leg tone: elk have dark legs, horses darken softly toward the hoof
  const topY = Math.min(knee.y, fetlock.y) - 2, lowY = Math.max(coronet.y, fetlock.y) + 1;
  if (lowY - topY > 2) {
    const lc = elk ? shade(S.mane, dk) : shade(coat, -0.42);
    const v = ctx.createLinearGradient(0, topY, 0, lowY);
    v.addColorStop(0, rgba(lc, 0));
    v.addColorStop(0.55, rgba(lc, elk ? 0.6 : 0.16));
    v.addColorStop(1, rgba(lc, elk ? 0.85 : 0.34));
    ctx.fillStyle = v;
    ctx.fill();
  }
  if (P.detail > 0) {
    // muscle contour on the forearm / gaskin, and the tendon line down the cannon
    const a0 = L.attach;
    ctx.beginPath();
    if (L.front) { ctx.moveTo(a0.x - 3.6 * ws, a0.y + 3); ctx.quadraticCurveTo(knee.x - 2.6 * ws, (a0.y + knee.y) / 2 + 2, knee.x - 1.4 * ws, knee.y - 1); }
    else { ctx.moveTo(a0.x + 5.4 * ws, a0.y + 2); ctx.quadraticCurveTo(knee.x + 3.6 * ws, (a0.y + knee.y) / 2, knee.x + 1.6 * ws, knee.y - 1.5); }
    stroke(P, rgba(shade(coat, -0.5), 0.42), 0.8);
    const back = Math.atan2(fetlock.y - knee.y, fetlock.x - knee.x) + Math.PI / 2; // points to the rear side
    const t0 = along(lerpP(knee, fetlock, 0.18), back, 1.25 * ws), t1 = along(lerpP(knee, fetlock, 0.86), back, 1.3 * ws);
    ctx.beginPath(); ctx.moveTo(t0.x, t0.y); ctx.lineTo(t1.x, t1.y);
    stroke(P, rgba(shade(coat, 0.35), L.far ? 0.25 : 0.45), 0.6);
  }
  // fetlock feathering on the heavy horses (fire on the infernal steed)
  if (!elk && P.detail > 0 && !S.fire) {
    const fc = shade(S.mane, 0.06 + dk);
    const pa = Math.atan2(coronet.y - fetlock.y, coronet.x - fetlock.x);
    const rear = along(fetlock, pa + Math.PI / 2, 1.8);
    for (let i = 0; i < 4; i++) {
      const b = lerpP(add(fetlock, 0, -1.5), rear, i / 3);
      const tip = along(b, pa + 0.45 + i * 0.1, 3.6 + (i % 2) * 1.1);
      ctx.beginPath(); ctx.moveTo(b.x, b.y); ctx.quadraticCurveTo(b.x - 1.6, (b.y + tip.y) / 2, tip.x, tip.y);
      stroke(P, rgba(i % 2 ? shade(fc, -0.25) : fc, 0.9), 1.3);
    }
  }
  // hoof: front wall parallel to the pastern, flat sole, dark horn with a lit top-left
  const u = (() => { const dx = coronet.x - fetlock.x, dy = coronet.y - fetlock.y, d = Math.hypot(dx, dy) || 1; return pt(dx / d, dy / d); })();
  const v = pt(u.y, -u.x); // toward the toe
  const hw = (elk ? 1.8 : 2.3) * ws, hl = elk ? 4.2 : 4.4;
  const P0 = add(coronet, v.x * hw, v.y * hw);
  const P1 = add(coronet, -v.x * (hw + 0.2), -v.y * (hw + 0.2));
  const toe = add(P0, u.x * hl, u.y * hl);
  const heel = add(P1, u.x * hl * 0.48, u.y * hl * 0.48);
  const hc = shade(S.hoof, dk);
  ctx.beginPath(); ctx.moveTo(P0.x, P0.y); ctx.lineTo(toe.x, toe.y);
  ctx.quadraticCurveTo((toe.x + heel.x) / 2, (toe.y + heel.y) / 2 + 0.5, heel.x, heel.y);
  ctx.lineTo(P1.x, P1.y); ctx.closePath();
  const hg = ctx.createLinearGradient(P1.x, P1.y, toe.x, toe.y);
  hg.addColorStop(0, shade(hc, -0.25)); hg.addColorStop(0.5, hc); hg.addColorStop(1, shade(hc, 0.32));
  fillOl(P, hc, hg, 0.8);
  if (elk) {
    // cloven split
    const sm = lerpP(P0, P1, 0.42), se = lerpP(toe, heel, 0.4);
    ctx.beginPath(); ctx.moveTo(sm.x, sm.y); ctx.lineTo(se.x, se.y);
    stroke(P, rgba(shade(hc, -0.6), 0.8), 0.6);
  } else if (P.detail > 0) {
    ctx.beginPath(); ctx.moveTo(P0.x, P0.y); ctx.lineTo(P1.x, P1.y);
    stroke(P, rgba(shade(S.hoof, 0.5), 0.55), 0.8); // coronet band
  }
  if (S.fire) {
    const e = mid(toe, heel);
    P.front.push(() => {
      glow(P, e.x, e.y - 1, 7, '#ff6a1f', 0.5);
      flameTongue(P, e.x - 0.5, e.y, 7, 4.5, e.x * 0.1, '#ff5a1f', '#ffcf5a', undefined, -0.25);
    });
  }
}

function drawSteedBody(P: P, S: Steed, M: MountRig, elk: boolean): void {
  const ctx = P.ctx;
  ctx.save();
  ctx.translate(M.pivot.x, M.pivot.y);
  ctx.rotate(M.pitch);
  ctx.translate(-BODY_PIVOT.x, -BODY_PIVOT.y);
  const coat = S.coat;
  // tail
  const sw = M.tail;
  const tailPts = sampleCurve([pt(-41, -50), pt(-50 - sw * 4, -44 + sw * 6), pt(-55 - sw * 9, -30 + sw * 4), pt(-52 - sw * 8, -14 + sw * 2)], 8);
  if (S.fire) {
    P.front.push(() => {
      // body frame (closure runs in the body transform)
      glow(P, tailPts[3].x, tailPts[3].y, 20, '#ff5a1f', 0.3);
      fireBand(P, tailPts.map((q) => add(q, 1, 1)), 13, 5, '#ff5a1f', '#ffb43a', '#fff0b0', -0.55, 5);
    });
    ribbon(P, tailPts, (u) => 7 * (1 - u * 0.6), rgba('#3a1a10', 0.9), null);
  } else if (elk) {
    blobShape(P, [pt(-41, -52), pt(-45, -50), pt(-44, -44), pt(-40, -46)], S.mane, { w: 0.7 });
  } else {
    ribbon(P, tailPts, (u) => 9 * (1 - u * 0.55), vGrad(P, -50, -12, S.mane, 0.25, -0.3), ol(S.mane));
    if (P.detail > 0) {
      ctx.beginPath(); smoothPath(ctx, tailPts.map((p) => add(p, 1, 0)), false);
      stroke(P, rgba(shade(S.mane, 0.4), 0.7), 0.7);
    }
  }
  // body barrel
  blobShape(P, elk ? ELK_BARREL : HORSE_BARREL, coat, { radial: true, hi: 0.3, lo: -0.38 });
  // muscle shading: shoulder and haunch
  if (P.detail > 0) {
    ctx.beginPath(); ctx.moveTo(20, -52); ctx.quadraticCurveTo(14, -40, 24, -34);
    stroke(P, rgba(shade(coat, -0.45), 0.45), 1);
    ctx.beginPath(); ctx.moveTo(-18, -54); ctx.quadraticCurveTo(-30, -48, -26, -35);
    stroke(P, rgba(shade(coat, -0.45), 0.45), 1);
  }
  if (elk) {
    // pale rump patch and shaggy neck mane
    blobShape(P, [pt(-34, -56), pt(-40, -50), pt(-38, -41), pt(-30, -44), pt(-28, -52)], '#e0cfa6', { w: 0.6 });
  }
  // neck
  const neck = elk
    ? [pt(10, -58), pt(25, -78), pt(37, -96), pt(47, -95), pt(49, -84), pt(41, -62), pt(34, -50)]
    : [pt(8, -54), pt(20, -72), pt(32, -86), pt(42, -84), pt(46, -75), pt(41, -58), pt(36, -47)];
  blobShape(P, neck, coat, { hi: 0.3, lo: -0.3 });
  if (elk) {
    const sh = S.mane;
    blobShape(P, [pt(36, -90), pt(45, -84), pt(46, -70), pt(40, -58), pt(31, -62), pt(32, -76)], sh, { tension: 0.8, w: 0.8 });
    if (P.detail > 0) for (let i = 0; i < 4; i++) {
      ctx.beginPath(); ctx.moveTo(37 + i * 2, -82 + i * 5); ctx.lineTo(35 + i * 2.5, -74 + i * 5);
      stroke(P, rgba(shade(sh, 0.35), 0.7), 0.6);
    }
  }
  ctx.restore();
}

/** Body-frame parts drawn over the near legs: caparison, barding, saddle, head and mane. */
function drawSteedTop(P: P, S: Steed, M: MountRig, elk: boolean): void {
  const ctx = P.ctx;
  ctx.save();
  ctx.translate(M.pivot.x, M.pivot.y);
  ctx.rotate(M.pitch);
  ctx.translate(-BODY_PIVOT.x, -BODY_PIVOT.y);
  // barding / caparison
  if (S.cap) drawCaparison(P, S, elk);
  if (S.plate) drawPlateBarding(P, S);
  // saddle
  drawSaddle(P, S, elk);
  // head
  drawSteedHead(P, S, M, elk);
  // mane
  if (!elk) {
    const manePts = [pt(34, -88), pt(28, -80), pt(21, -71), pt(14, -62), pt(9, -56)];
    if (S.fire) {
      P.front.push(() => {
        // body frame (closure runs in the body transform)
        fireBand(P, [add(manePts[0], 2, 0), ...manePts.slice(1).map((q) => add(q, -0.5, 2.5))], 18, 3, '#ff5a1f', '#ffb43a', '#fff0b0', -0.6 - (P.st.pose === 'move' ? 0.25 : 0), 5);
      });
    } else {
      const mc = S.mane;
      for (let i = 0; i < manePts.length - 1; i++) {
        const p0 = manePts[i], p1 = manePts[i + 1];
        const wv = osc(P, 0.7, i) * 1.5 + (P.st.pose === 'move' ? -2 : 0);
        blobShape(P, [add(p0, 1, -1), add(p1, 1, -1), add(mid(p0, p1), -6 + wv, 5)], i % 2 ? shade(mc, -0.08) : mc, { tension: 0.6, w: 0.7 });
      }
    }
  }
  ctx.restore();
}

function drawCaparison(P: P, S: Steed, elk: boolean): void {
  const ctx = P.ctx;
  const c = S.cap!;
  if (elk) {
    // saddle blanket only
    const pts = [pt(-16, -57), pt(9, -59), pt(12, -44), pt(-14, -42)];
    ctx.beginPath(); smoothPath(ctx, pts, true, 0.3);
    fillOl(P, c, vGrad(P, -58, -42, c, 0.2, -0.35));
    ctx.beginPath(); ctx.moveTo(12, -45); ctx.lineTo(-14, -43);
    stroke(P, S.capTrim, 1.6);
    if (P.detail > 0) {
      for (let i = 0; i < 4; i++) leaf(P, pt(-10 + i * 6.5, -43), Math.PI / 2 + 0.2, 4.5, i % 2 ? shade(c, 0.25) : S.capTrim, 0.6);
    }
    return;
  }
  const bottom = -22;
  const wv = P.st.pose === 'move' ? Math.sin(P.st.cyc * TAU * 2) * 1.5 : 0;
  const pts: Pt[] = [pt(31, -57), pt(41, -46), pt(39, bottom + 2 + wv)];
  // dagged lower edge
  for (let i = 0; i <= 8; i++) {
    const x = 36 - i * 10;
    pts.push(pt(x, bottom + (i % 2 ? 3 : 0) + wv * (i % 2 ? 1 : -1)));
  }
  pts.push(pt(-46, -36), pt(-44, -50), pt(-36, -58), pt(-18, -58), pt(0, -54), pt(14, -57));
  ctx.beginPath(); poly(ctx, pts);
  fillOl(P, c, vGrad(P, -58, bottom, c, 0.22, -0.38));
  if (P.detail > 0) {
    // trim band near the hem
    ctx.save();
    ctx.beginPath(); poly(ctx, pts); ctx.clip();
    ctx.fillStyle = S.capTrim;
    ctx.fillRect(-50, bottom - 3.5, 100, 2.6);
    ctx.fillStyle = rgba(shade(c, -0.5), 0.35);
    for (let x = -40; x < 40; x += 10) ctx.fillRect(x, -50, 1.2, 28);
    ctx.restore();
    // sun emblem on the flank
    ell(P, -14, -40, 6, 6, S.capTrim, 0, { w: 0.7, hi: 0.5 });
    ctx.save();
    ctx.translate(-14, -40);
    for (let i = 0; i < 8; i++) {
      const a = (i / 8) * TAU;
      ctx.beginPath(); ctx.moveTo(Math.cos(a) * 6.5, Math.sin(a) * 6.5); ctx.lineTo(Math.cos(a) * 9, Math.sin(a) * 9);
      stroke(P, S.capTrim, 1.2);
    }
    ctx.restore();
  }
  // neck cover (crinet cloth)
  const neck = [pt(14, -56), pt(22, -72), pt(33, -84), pt(38, -80), pt(31, -66), pt(30, -54)];
  ctx.beginPath(); smoothPath(ctx, neck, true, 0.6);
  fillOl(P, c, vGrad(P, -84, -54, c, 0.25, -0.3));
}

function drawPlateBarding(P: P, S: Steed): void {
  const m = S.plate!;
  const ctx = P.ctx;
  // peytral (chest plate)
  blobShape(P, [pt(30, -56), pt(41, -47), pt(36, -34), pt(26, -36), pt(26, -52)], m, { hi: 0.45, radial: true });
  // flank plate
  blobShape(P, [pt(-30, -56), pt(-6, -54), pt(10, -55), pt(12, -38), pt(-10, -35), pt(-32, -38), pt(-40, -46)], shade(m, -0.05), { hi: 0.4, tension: 0.5 });
  if (P.detail > 0) {
    ctx.beginPath(); ctx.moveTo(-36, -40); ctx.quadraticCurveTo(-12, -33, 12, -39);
    stroke(P, S.capTrim, 1.4);
    ctx.beginPath(); ctx.moveTo(-26, -53); ctx.quadraticCurveTo(-8, -50, 8, -52);
    stroke(P, rgba('#ffffff', 0.3), 1);
    for (let i = 0; i < 4; i++) ell(P, -26 + i * 11, -41, 1, 1, shade(m, 0.5), 0, { w: 0 });
  }
  // crinet (neck plates)
  for (let i = 0; i < 3; i++) {
    const b = pt(14 + i * 7, -58 - i * 9);
    blobShape(P, [b, add(b, 9, -9), add(b, 13, -4), add(b, 5, 4)], shade(m, 0.05 * i), { tension: 0.4, w: 0.8, hi: 0.45 });
  }
}

function drawSaddle(P: P, S: Steed, elk: boolean): void {
  const y = elk ? -58 : -55;
  const s = S.saddle;
  blobShape(P, [pt(-13, y - 3), pt(-9, y - 1), pt(4, y - 0.5), pt(9, y - 4), pt(11, y + 2), pt(-12, y + 3)], s, { tension: 0.5, hi: 0.35 });
  // girth strap
  limb(P, pt(2, y + 2), pt(4, -31), 2.6, 2.4, shade(s, -0.2), { w: 0.6 });
}

function drawSteedHead(P: P, S: Steed, M: MountRig, elk: boolean): void {
  const ctx = P.ctx;
  const poll = elk ? pt(42, -95) : pt(36, -86);
  ctx.save();
  ctx.translate(poll.x, poll.y);
  ctx.rotate(M.headA);
  const coat = S.coat;
  if (elk) drawAntlers(P, S);
  // ear
  polyShape(P, elk ? [pt(-1, -1), pt(-6, -9), pt(3, -3)] : [pt(0, -1), pt(-1, -11), pt(6, -3)], shade(coat, -0.08), { w: 0.7 });
  const head = elk
    ? [pt(-2, 0), pt(6, -3), pt(18, 4), pt(29, 13), pt(33, 19), pt(31, 24), pt(24, 25), pt(14, 17), pt(5, 12), pt(0, 7)]
    : [pt(-1, 0), pt(6, -3), pt(20, 8), pt(28, 16), pt(32, 22), pt(29, 27), pt(22, 26), pt(13, 16), pt(6, 11), pt(1, 6)];
  blobShape(P, head, coat, { radial: true, hi: 0.35 });
  if (S.plate) {
    // chanfron
    blobShape(P, [pt(4, -2.5), pt(20, 7), pt(27, 15), pt(22, 18), pt(10, 9), pt(3, 4)], S.plate, { hi: 0.5, w: 0.8 });
    polyShape(P, [pt(8, -1), pt(6, -9), pt(12, 1)], shade(S.plate, 0.2), { w: 0.7 });
  } else if (S.cap && !elk) {
    blobShape(P, [pt(4, -2.5), pt(20, 7), pt(26, 14), pt(21, 17), pt(10, 9), pt(3, 4)], shade('#c3ccd6', 0), { hi: 0.5, w: 0.8 });
  }
  // eye
  if (S.fire) eyeGlow(P, 11, 4, 1.6, '#ffb030');
  else {
    ell(P, 11, 4, 1.7, 1.4, '#1c1410', 0, { w: 0 });
    if (P.detail > 0) { ctx.fillStyle = 'rgba(255,255,255,0.8)'; ctx.beginPath(); ctx.arc(11.5, 3.5, 0.5, 0, TAU); ctx.fill(); }
  }
  // nostril + mouth
  ell(P, elk ? 30 : 29, elk ? 18 : 21, 1.3, 1, shade(coat, -0.5), 0, { w: 0 });
  ctx.beginPath(); ctx.moveTo(elk ? 31 : 30, elk ? 22 : 25); ctx.lineTo(elk ? 26 : 25, elk ? 22 : 25);
  stroke(P, shade(coat, -0.5), 0.6);
  // bridle
  ctx.beginPath(); ctx.moveTo(4, 9); ctx.lineTo(24, 17); ctx.moveTo(8, -1); ctx.lineTo(4, 11);
  stroke(P, S.fire ? '#5a3a30' : '#4a2e1c', 1.2);
  if (S.fire) {
    P.front.push(() => glow(P, 12, 4, 10, '#ff6a1f', 0.25)); // head frame
  }
  ctx.restore();
}

function drawAntlers(P: P, S: Steed): void {
  const ctx = P.ctx;
  const ac = S.antler;
  const tine = (a: Pt, b: Pt, w: number, c: string) => {
    ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y);
    stroke(P, ol(c), w + 1.4);
    ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y);
    stroke(P, c, w);
  };
  for (const side of [1, 0]) {
    const c = shade(ac, side ? -0.15 : 0.05);
    const o = side ? pt(-3, -1) : pt(2, 0);
    const beam = sampleCurve([add(o, 2, -2), add(o, 0, -14), add(o, -6, -26), add(o, -12, -36)], 6);
    ctx.beginPath(); smoothPath(ctx, beam, false);
    stroke(P, ol(c), 4.6); ctx.beginPath(); smoothPath(ctx, beam, false); stroke(P, c, 3.2);
    tine(beam[1], add(beam[1], 8, -5), 2.2, c);
    tine(beam[2], add(beam[2], 8, -8), 2.2, c);
    tine(beam[3], add(beam[3], 5, -10), 2, c);
    tine(beam[4], add(beam[4], 2, -10), 1.8, c);
    tine(beam[5], add(beam[5], -3, -7), 1.6, c);
  }
}

// ----- great hawk ---------------------------------------------------------------------------------

interface HawkRig { body: Pt; pitch: number; wingN: number; wingF: number; fold: number; seat: Pt; talon: number; headA: number; dead: number; }

function hawkRig(P: P): HawkRig {
  const st = P.st, k = st.k;
  let body = pt(0, -50), pitch = 0, talon = 0, headA = 0, fold = 0, dead = 0;
  let flap = 0;
  switch (st.pose) {
    case 'idle': flap = st.cyc * 2; break;
    case 'move': flap = st.cyc; pitch = 0.08; break;
    case 'attack': {
      const dive = kf(k, [[0, 0], [0.32, -0.6], [0.5, 1], [0.66, 1], [1, 0]]);
      pitch = 0.22 * Math.max(0, dive) - 0.12 * Math.max(0, -dive);
      body = add(body, 12 * Math.max(0, dive), 6 * Math.max(0, dive) - 6 * Math.max(0, -dive));
      talon = Math.max(0, dive);
      flap = 0.25 + k * 0.9;
      break;
    }
    case 'hit': {
      const r = kf(k, [[0, 0], [0.2, 1], [1, 0]]);
      pitch = -0.2 * r; body = add(body, -6 * r, -2 * r); flap = 0.1 + r * 0.2; headA = -0.3 * r;
      break;
    }
    case 'dead': {
      dead = smooth(clamp(k / 0.8, 0, 1));
      body = add(body, 0, 36 * dead);
      pitch = 0.05 * dead;
      fold = 0;
      flap = 0.5;
      headA = 0.7 * dead;
      break;
    }
    default: flap = st.cyc * 2 + k;
  }
  // wing angle: up -1.25 .. down 0.55 (radians from the horizontal-back line)
  const w = Math.sin(flap * TAU);
  const bob = -w * 3;
  if (st.pose !== 'dead') body = add(body, 0, bob);
  let wingN = -0.35 + w * 0.9;
  let wingF = wingN - 0.32;
  if (dead > 0) { wingN = wingN + (0.25 - wingN) * dead; wingF = wingF + (-0.05 - wingF) * dead; }
  const seat = add(rotAround(add(body, -6, -12), body, pitch), 0, 0);
  return { body, pitch, wingN, wingF, fold, seat, talon, headA, dead };
}

function rotAround(p: Pt, c: Pt, a: number): Pt {
  const r = rot(p.x - c.x, p.y - c.y, a);
  return { x: c.x + r.x, y: c.y + r.y };
}

function drawWing(P: P, H: HawkRig, far: boolean): void {
  const ctx = P.ctx;
  const brown = P.art.secondary;
  const c = shade(brown, far ? -0.22 : 0);
  const root = rotAround(add(H.body, far ? 10 : 6, -12), H.body, H.pitch);
  const a = (far ? H.wingF : H.wingN) + H.pitch - Math.PI / 2 - 0.55;
  // wing direction: mostly upward/back when raised, sideways when level
  const len = far ? 76 : 88;
  const dir = a;
  const elbow = along(root, dir, len * 0.42);
  const tip = along(elbow, dir - 0.35, len * 0.6);
  ctx.save();
  // primaries (long fingers at the tip)
  for (let i = 0; i < 7; i++) {
    const base = mid(elbow, tip, 0.3 + i * 0.11);
    const fa = dir - 0.35 + 1.0 + i * 0.14;
    const fl = 24 - i * 1.6;
    const fe = along(base, fa + Math.PI * 0.5 - 0.2, fl);
    blobShape(P, [along(base, fa, -2), fe, along(base, fa, 2.4)], shade(c, -0.12 - i * 0.02), { tension: 0.5, w: 0.6 });
  }
  // covert + secondaries
  const tr0 = along(root, dir + Math.PI / 2 + 0.25, 24);
  const tr1 = along(elbow, dir + Math.PI / 2 + 0.1, 30);
  const tr2 = along(tip, dir + Math.PI / 2 - 0.3, 10);
  const pts = [root, elbow, tip, tr2, tr1, tr0];
  ctx.beginPath(); smoothPath(ctx, pts, true, 0.45);
  fillOl(P, c, litGrad(P, elbow.x, elbow.y, 30, c, 0.3, -0.35));
  if (P.detail > 0) {
    // feather rows
    for (let r = 1; r <= 2; r++) {
      ctx.beginPath();
      const q0 = mid(root, tr0, r * 0.33), q1 = mid(elbow, tr1, r * 0.33), q2 = mid(tip, tr2, r * 0.33);
      ctx.moveTo(q0.x, q0.y); ctx.quadraticCurveTo(q1.x, q1.y, q2.x, q2.y);
      stroke(P, rgba(shade(c, -0.5), 0.55), 0.8);
    }
    for (let i = 0; i < 7; i++) {
      const b = mid(tr0, tr1, i / 6), e = mid(mid(root, elbow, i / 6), b, 0.45);
      ctx.beginPath(); ctx.moveTo(e.x, e.y); ctx.lineTo(b.x, b.y);
      stroke(P, rgba(shade(c, -0.45), 0.4), 0.6);
    }
    ctx.beginPath(); ctx.moveTo(root.x, root.y); ctx.lineTo(elbow.x, elbow.y); ctx.lineTo(tip.x, tip.y);
    stroke(P, rgba(shade(c, 0.45), 0.7), 0.9);
  }
  ctx.restore();
}

function drawHawkBody(P: P, H: HawkRig): void {
  const ctx = P.ctx;
  const brown = P.art.secondary;
  const cream = '#efe2c2';
  const gold = '#e8b830';
  ctx.save();
  ctx.translate(H.body.x, H.body.y);
  ctx.rotate(H.pitch);
  ctx.scale(1.22, 1.22);
  // tail fan
  const tailC = shade(brown, -0.1);
  for (let i = 0; i < 5; i++) {
    const a = Math.PI + 0.25 - i * 0.12;
    const b = pt(-26, -4);
    const e = along(b, a, 26 - Math.abs(i - 2) * 2);
    blobShape(P, [along(b, a + Math.PI / 2, 3), e, along(b, a - Math.PI / 2, 3)], i % 2 ? tailC : shade(tailC, 0.1), { tension: 0.5, w: 0.7 });
    if (P.detail > 0) { const q = mid(b, e, 0.75); ctx.beginPath(); ctx.arc(q.x, q.y, 1.1, 0, TAU); ctx.fillStyle = rgba(cream, 0.8); ctx.fill(); }
  }
  // talons
  const tl = H.talon;
  for (const far of [true, false]) {
    const hip = pt(far ? 4 : 0, 6);
    const foot = add(hip, -10 + 22 * tl + (far ? 3 : 0), 14 - 4 * tl);
    limb(P, hip, foot, 4.2, 3, shade(gold, far ? -0.2 : 0), { w: 0.7 });
    for (let t = 0; t < 3; t++) {
      const ta = 0.4 + t * 0.55 - tl * 0.6;
      const tp = along(foot, ta, 4.5);
      limb(P, foot, tp, 1.8, 1.2, shade(gold, far ? -0.2 : 0), { w: 0.5 });
    }
    // feathered thigh
    blobShape(P, [add(hip, -5, -4), add(hip, 5, -4), add(hip, 3, 5), add(hip, -3, 6)], shade(cream, far ? -0.2 : -0.05), { w: 0.6 });
  }
  // body
  blobShape(P, [pt(22, -12), pt(26, -2), pt(18, 8), pt(2, 11), pt(-18, 7), pt(-30, -1), pt(-24, -10), pt(-4, -14)], brown, { radial: true });
  // breast
  blobShape(P, [pt(23, -10), pt(26, -1), pt(18, 8), pt(6, 9), pt(10, -3)], cream, { tension: 0.7, w: 0.7 });
  if (P.detail > 0) {
    for (let i = 0; i < 4; i++) {
      ctx.beginPath(); ctx.moveTo(14 + i * 2.5, -4 + i * 2.5); ctx.quadraticCurveTo(17 + i * 2.5, -3 + i * 2.5, 19 + i * 2, -5 + i * 2.5);
      stroke(P, rgba(shade(brown, -0.2), 0.7), 0.7);
    }
  }
  // head
  ctx.save();
  ctx.translate(24, -12);
  ctx.rotate(H.headA);
  blobShape(P, [pt(-6, 2), pt(-4, -8), pt(4, -12), pt(11, -9), pt(13, -3), pt(8, 3), pt(0, 5)], '#f6f0e2', { radial: true });
  // beak
  const beak = [pt(10, -9), pt(19, -6), pt(20, -1.5), pt(17, -3), pt(11, -2)];
  blobShape(P, beak, gold, { tension: 0.4, hi: 0.45, w: 0.8 });
  ctx.beginPath(); ctx.moveTo(11, -4.5); ctx.lineTo(18.5, -3.5); stroke(P, ol(gold), 0.6);
  ell(P, 7, -7, 1.6, 1.5, '#1a120a', 0, { w: 0 });
  ell(P, 7, -7, 2.4, 2.3, '#e8a020', 0, { w: 0.5 });
  ell(P, 7.2, -7, 1.2, 1.2, '#140c06', 0, { w: 0 });
  ctx.beginPath(); ctx.moveTo(3, -9.5); ctx.lineTo(10, -9); stroke(P, rgba('#5a4030', 0.8), 1);
  ctx.restore();
  // harness strap
  ctx.beginPath(); ctx.moveTo(-4, -13); ctx.quadraticCurveTo(-2, 0, 2, 10);
  stroke(P, '#4a2e1c', 1.8);
  ctx.restore();
}

// ----- entry -------------------------------------------------------------------------------------

export function paintMounted(P: P): void {
  const ctx = P.ctx;
  const mount = P.art.mount;
  ctx.save();
  if (mount === 'hawk') {
    ctx.scale(0.92, 0.92);
    const H = hawkRig(P);
    const B = buildRider(P, H.seat, H.pitch);
    applyRiderDeath(P, B, H.dead);
    drawWing(P, H, true);
    paintHumanoidBack(P, B, true);
    drawHawkBody(P, H);
    drawWing(P, H, false);
    paintHumanoidFront(P, B, true);
    ctx.restore();
    return;
  }
  ctx.scale(0.9, 0.9);
  const S = steedFor(P);
  const elk = S.elk;
  const M = mountRig(P, elk);
  const B = buildRider(P, M.seat, M.pitch);
  applyRiderDeath(P, B, M.dead);
  for (const L of M.legs) if (L.far) drawLeg(P, S, L, M, elk);
  paintHumanoidBack(P, B, true);
  drawSteedBody(P, S, M, elk);
  for (const L of M.legs) if (!L.far) drawLeg(P, S, L, M, elk);
  drawSteedTop(P, S, M, elk);
  paintHumanoidFront(P, B, true);
  // reins from the bit to the rider's far hand
  const bit = bodyToWorld(M, elk ? 62 : 61, elk ? -76 : -63);
  ctx.beginPath(); ctx.moveTo(bit.x, bit.y); ctx.quadraticCurveTo((bit.x + B.rig.hF.x) / 2, Math.max(bit.y, B.rig.hF.y) + 6, B.rig.hF.x, B.rig.hF.y);
  stroke(P, '#3a2416', 1);
  ctx.restore();
}

/** Slump the rider forward when the mount collapses. */
function applyRiderDeath(P: P, B: HumanoidBuild, dead: number): void {
  if (dead <= 0) return;
  const R = B.rig;
  void P;
  const pivot = R.root;
  const a = 0.85 * dead;
  const keys: (keyof typeof R)[] = ['shNw', 'shFw', 'elbN', 'elbF', 'hN', 'hF', 'neckW', 'headC'];
  for (const key of keys) {
    const p = R[key] as Pt;
    (R as unknown as Record<string, Pt>)[key as string] = rotAround(p, pivot, a);
  }
  R.lean += a;
  R.headTilt += 0.4 * dead;
  R.wN = R.wN + (0.35 - R.wN) * dead;
}

export { clamp, flameCluster, mix };
