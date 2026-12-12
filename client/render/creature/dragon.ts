// Dragons: the vine-scaled Verdant Wyrm and the skeletal Ashwing. Agent: battle-art.
import {
  add, along, blobShape, clamp, ell, eyeGlow, fillOl, flameTongue, glow, has, ik2, kf, leaf, limb, litGrad, mid, mix, ol,
  osc, poly, polyShape, pt, rgba, ribbon, rot, sampleCurve, shade, smooth, smoothPath, stroke, TAU, vGrad, type P, type Pt,
} from './kit';

const PIVOT = pt(0, -42);

interface DragonRig {
  pivot: Pt;
  pitch: number;
  neck: Pt[];      // control points (body frame)
  headA: number;
  jaw: number;
  tailSway: number;
  wingRaise: number; // 0 = level/down, 1 = fully raised
  wingSpread: number;
  legsTuck: number;
  breath: number;
  dead: number;
  lunge: number;
}

function rig(P: P): DragonRig {
  const st = P.st, k = st.k;
  let pivot = pt(PIVOT.x, PIVOT.y), pitch = 0, headA = 0, jaw = 0.06, tailSway = 0, wingRaise = 0.7, wingSpread = 0.75;
  let legsTuck = 0, breath = 0, dead = 0, lunge = 0;
  let neckLift = 0, neckFwd = 0;
  switch (st.pose) {
    case 'idle': {
      const b = Math.sin(st.cyc * TAU);
      pivot = add(pivot, 0, b * 0.8);
      headA = Math.sin(st.cyc * TAU + 0.7) * 0.06;
      tailSway = Math.sin(st.cyc * TAU) * 0.5;
      wingRaise = 0.72 + 0.08 * Math.sin(st.cyc * TAU * 2);
      wingSpread = 0.7 + 0.05 * Math.sin(st.cyc * TAU * 2);
      neckLift = b * 1.5;
      jaw = 0.06 + 0.04 * Math.max(0, Math.sin(st.cyc * TAU * 2));
      break;
    }
    case 'move': {
      const f = Math.sin(st.cyc * TAU);
      pivot = add(pivot, 0, -26 + f * 4);
      pitch = -0.04;
      wingRaise = 0.5 + 0.5 * f;
      wingSpread = 1;
      legsTuck = 1;
      tailSway = Math.sin(st.cyc * TAU + 1) * 0.4 - 0.2;
      neckFwd = 4;
      headA = 0.05;
      break;
    }
    case 'attack': {
      const back = kf(k, [[0, 0], [0.32, 1], [0.45, 0], [1, 0]]);
      lunge = kf(k, [[0, 0], [0.34, 0], [0.5, 1], [0.66, 1], [1, 0]]);
      jaw = kf(k, [[0, 0.06], [0.3, 0.5], [0.45, 0.85], [0.66, 0.7], [1, 0.06]]);
      breath = has(P, 'flaming') ? kf(k, [[0, 0], [0.42, 0], [0.5, 1], [0.7, 1], [0.85, 0], [1, 0]]) : 0;
      pivot = add(pivot, -6 * back + 10 * lunge, -2 * back);
      pitch = -0.08 * back + 0.06 * lunge;
      neckLift = 14 * back - 8 * lunge;
      neckFwd = -10 * back + 16 * lunge;
      headA = -0.3 * back + 0.25 * lunge;
      wingRaise = 0.7 + 0.3 * back - 0.2 * lunge;
      wingSpread = 0.8 + 0.2 * back;
      tailSway = 0.4 * back - 0.3 * lunge;
      break;
    }
    case 'hit': {
      const r = kf(k, [[0, 0], [0.2, 1], [1, 0]]);
      pivot = add(pivot, -8 * r, 0);
      pitch = -0.1 * r;
      headA = -0.4 * r;
      neckLift = 6 * r;
      neckFwd = -8 * r;
      jaw = 0.06 + 0.5 * r;
      wingRaise = 0.7 + 0.25 * r;
      break;
    }
    case 'shoot':
    case 'cast': {
      const r = kf(k, [[0, 0], [0.4, 1], [0.7, 1], [1, 0]]);
      neckLift = 10 * r;
      headA = -0.35 * r;
      jaw = 0.06 + 0.7 * r;
      wingRaise = 0.7 + 0.3 * r;
      wingSpread = 0.75 + 0.25 * r;
      breath = has(P, 'flaming') ? r : 0;
      break;
    }
    case 'dead': {
      dead = smooth(clamp(k / 0.8, 0, 1));
      pivot = add(pivot, 0, 16 * dead);
      pitch = 0.04 * dead;
      neckLift = -38 * dead;
      neckFwd = 14 * dead;
      headA = 0.5 * dead;
      jaw = 0.06 + 0.25 * dead;
      wingRaise = 0.7 - 0.75 * dead;
      wingSpread = 0.75 + 0.1 * dead;
      tailSway = -0.3 * dead;
      break;
    }
  }
  const neck = [pt(28, -54), pt(42 + neckFwd * 0.3, -64 - neckLift * 0.3), pt(42 + neckFwd * 0.7, -80 - neckLift * 0.7), pt(52 + neckFwd, -92 - neckLift)];
  return { pivot, pitch, neck, headA, jaw, tailSway, wingRaise, wingSpread, legsTuck, breath, dead, lunge };
}

function toWorld(R: DragonRig, p: Pt): Pt {
  const r = rot(p.x - PIVOT.x, p.y - PIVOT.y, R.pitch);
  return { x: R.pivot.x + r.x, y: R.pivot.y + r.y };
}

interface Hide { scale: string; belly: string; membrane: string; bone: string; horn: string; eye: string; skel: boolean; vines: boolean; fire: boolean; }

function hideFor(P: P): Hide {
  const a = P.art;
  const skel = has(P, 'skeletal');
  return {
    scale: a.primary, belly: skel ? a.primary : a.secondary, membrane: a.secondary, bone: skel ? a.primary : shade(a.primary, -0.1),
    horn: skel ? shade(a.primary, -0.15) : '#7a5a34', eye: a.accent, skel, vines: has(P, 'vines'), fire: has(P, 'flaming'),
  };
}

// ----- wings ---------------------------------------------------------------------------------------

function drawWing(P: P, H: Hide, R: DragonRig, far: boolean): void {
  const ctx = P.ctx;
  const sh = toWorld(R, far ? pt(14, -64) : pt(6, -61));
  const back = toWorld(R, far ? pt(-26, -58) : pt(-36, -52));
  const raise = R.wingRaise, spread = R.wingSpread;
  const dk = far ? -0.22 : 0;
  // Flapping is a vertical squash of the whole wing about the shoulder (2D side-view trick):
  // raise 1 = fully up, ~0.35 = edge-on, 0 = swept down in front of the body.
  const flap = clamp((raise - 0.32) / 0.45, -0.75, 1.15);
  ctx.save();
  ctx.translate(sh.x, sh.y);
  ctx.scale(1, flap);
  ctx.translate(-sh.x, -sh.y);
  const a1 = -1.32 - 0.1 * spread + (far ? 0.42 : 0) + R.pitch;
  const elbow = along(sh, a1, far ? 19 : 21);
  const a2 = a1 - 1.0 + (1 - spread) * 0.3;
  const wrist = along(elbow, a2, far ? 23 : 26);
  const fingers: Pt[] = [];
  const fl = [50, 54, 50, 42];
  const fs = (far ? 0.84 : 1) * (0.72 + spread * 0.28);
  for (let i = 0; i < 4; i++) {
    const fa = a2 + 0.3 - i * (0.42 + spread * 0.2);
    fingers.push(along(wrist, fa, fl[i] * fs));
  }
  // membrane: wrist -> finger tips with scalloped edges -> back to body
  const memC = shade(H.skel ? H.membrane : mix(H.membrane, H.scale, 0.32), dk);
  ctx.beginPath();
  ctx.moveTo(sh.x, sh.y);
  ctx.lineTo(elbow.x, elbow.y);
  ctx.lineTo(wrist.x, wrist.y);
  ctx.lineTo(fingers[0].x, fingers[0].y);
  for (let i = 1; i < 4; i++) {
    const m = mid(fingers[i - 1], fingers[i]);
    const inward = mid(m, wrist, H.skel ? 0.3 : 0.2);
    ctx.quadraticCurveTo(inward.x, inward.y, fingers[i].x, fingers[i].y);
  }
  const mBack = mid(fingers[3], back);
  const inward = mid(mBack, wrist, 0.25);
  ctx.quadraticCurveTo(inward.x, inward.y, back.x, back.y);
  ctx.closePath();
  if (H.skel) {
    // tattered membrane: holes punched with an even-odd fill so nothing beneath is erased
    if (P.detail > 0) {
      for (let i = 0; i < 3; i++) {
        const c = mid(mid(fingers[i], fingers[i + 1], 0.5), wrist, 0.35 + i * 0.08);
        ctx.moveTo(c.x + 3.5 + i, c.y);
        ctx.ellipse(c.x, c.y, 3.5 + i, 2.2, i, 0, TAU);
      }
    }
    ctx.save();
    ctx.globalAlpha = 0.85;
    ctx.fillStyle = litGrad(P, wrist.x, wrist.y, 40, memC, 0.18, -0.35);
    ctx.fill('evenodd');
    ctx.restore();
    stroke(P, ol(memC), 0.8);
  } else {
    const mg = ctx.createLinearGradient(wrist.x, wrist.y, back.x, back.y + 10);
    mg.addColorStop(0, shade(memC, 0.22));
    mg.addColorStop(0.55, memC);
    mg.addColorStop(1, shade(memC, -0.32));
    fillOl(P, memC, mg, 0.9);
    if (P.detail > 0) {
      // leaf-like veins
      for (let i = 0; i < 4; i++) {
        const f = fingers[i];
        for (let v = 1; v <= 3; v++) {
          const p0 = mid(wrist, f, v * 0.24);
          const p1 = mid(p0, mid(fingers[Math.min(3, i + 1)], back, i === 3 ? 0.5 : 0), 0.3);
          ctx.beginPath(); ctx.moveTo(p0.x, p0.y); ctx.lineTo(p1.x, p1.y);
          stroke(P, rgba(shade(memC, -0.35), 0.45), 0.6);
        }
      }
    }
  }
  // bones
  const bc = shade(H.skel ? H.bone : H.scale, dk);
  limb(P, sh, elbow, 6.5, 5, bc);
  limb(P, elbow, wrist, 5, 3.8, bc);
  for (const f of fingers) limb(P, wrist, f, 2.6, 1.2, shade(bc, 0.05), { w: 0.7 });
  ell(P, wrist.x, wrist.y, 3, 3, bc, 0, { w: 0.6 });
  polyShape(P, [add(wrist, -1, -1), along(wrist, a2 - 1.6, 7), add(wrist, 2, -1)], shade(H.horn, dk + 0.1), { w: 0.6 });
  if (H.vines && P.detail > 0) {
    const vpts = sampleCurve([sh, mid(sh, elbow, 0.6), elbow, mid(elbow, wrist, 0.5), wrist], 9).map((p, i) => add(p, Math.sin(i * 1.7) * 2.2, Math.cos(i * 1.7) * 2.2));
    ctx.beginPath(); smoothPath(ctx, vpts, false); stroke(P, ol('#3d7a2a'), 2); ctx.beginPath(); smoothPath(ctx, vpts, false); stroke(P, '#5f9a3a', 1.1);
    leaf(P, vpts[3], a1 + 1.4, 6, '#8cc850', 0.6);
    leaf(P, vpts[7], a2 + 1.6, 5, '#6fb040', 0.6);
  }
  ctx.restore();
}

// ----- body ----------------------------------------------------------------------------------------

function drawTail(P: P, H: Hide, R: DragonRig): void {
  const ctx = P.ctx;
  const s = R.tailSway;
  const ctrl = [pt(-34, -48), pt(-56, -42 + s * 4), pt(-74, -26 + s * 8), pt(-92, -20 + s * 6), pt(-104, -30 + s * 3), pt(-100, -42 + s * 2)].map((p) => toWorld(R, p));
  if (R.dead > 0) ctrl.forEach((p, i) => { p.y += (-2 - p.y) * R.dead * (i / 4); });
  const pts = sampleCurve(ctrl, 14);
  if (H.skel) {
    pts.forEach((p, i) => ell(P, p.x, p.y, 4.2 - i * 0.25, 3.4 - i * 0.2, shade(H.bone, (i % 2) * -0.06), 0, { w: 0.7 }));
    const tip = pts[pts.length - 1];
    const a = Math.atan2(tip.y - pts[pts.length - 2].y, tip.x - pts[pts.length - 2].x);
    polyShape(P, [along(tip, a + 1.6, 3), along(tip, a, 12), along(tip, a - 1.6, 3)], shade(H.bone, 0.05), { w: 0.7 });
    if (H.fire) {
      P.front.push(() => { for (let i = 2; i < pts.length - 2; i += 4) flameTongue(P, pts[i].x, pts[i].y - 2, 9, 5, i, P.art.accent, '#ffcf5a', '#fff6c8', -0.5); });
    }
    return;
  }
  ribbon(P, pts, (u) => 19 * (1 - u) + 2.5, litGrad(P, pts[5].x, pts[5].y, 40, H.scale, 0.25, -0.3), ol(H.scale));
  // belly stripe along the underside
  if (P.detail > 0) {
    ctx.beginPath(); smoothPath(ctx, pts.slice(0, 11).map((p, i) => add(p, 0, (17 * (1 - i / 13) + 2) * 0.32)), false);
    stroke(P, rgba(H.belly, 0.85), 2.4);
    // dorsal spikes
    for (let i = 1; i < 12; i += 2) {
      const p = pts[i], q = pts[i + 1];
      const a = Math.atan2(q.y - p.y, q.x - p.x) - Math.PI / 2;
      const w = (17 * (1 - i / 13) + 2) / 2;
      const b = along(p, a, w - 0.5);
      polyShape(P, [along(b, a + Math.PI / 2, 2), along(b, a, 4.5 - i * 0.2), along(b, a - Math.PI / 2, 2)], shade(H.horn, 0.15), { w: 0.5 });
    }
  }
  const tip = pts[pts.length - 1];
  const ta = Math.atan2(tip.y - pts[pts.length - 2].y, tip.x - pts[pts.length - 2].x);
  if (H.vines) {
    leaf(P, tip, ta, 16, H.belly, 0.9);
    leaf(P, tip, ta + 0.7, 11, shade(H.belly, -0.15), 0.8);
    leaf(P, tip, ta - 0.7, 11, shade(H.scale, 0.1), 0.8);
  }
}

function drawLegs(P: P, H: Hide, R: DragonRig, far: boolean): void {
  const dk = far ? -0.22 : 0;
  const c = shade(H.skel ? H.bone : H.scale, dk);
  const tuck = R.legsTuck;
  const sk = H.skel;
  // hind leg: big haunch, knee forward, hock back, long foot
  const hip = toWorld(R, far ? pt(-20, -44) : pt(-26, -42));
  let foot = far ? pt(-10, -3) : pt(-18, -3);
  if (tuck > 0) foot = add(hip, -16, 22);
  if (R.dead > 0) foot = { x: foot.x + (hip.x - 26 - foot.x) * R.dead, y: foot.y + (-3 - foot.y) * R.dead };
  const hock = add(foot, -9, tuck > 0 ? -6 : -11);
  const j = ik2(hip, hock, 18, 15, pt(1, 0.1));
  if (!sk) blobShape(P, [add(hip, -13, -10), add(hip, 9, -9), add(j.m, 6, -2), add(j.m, 0, 5), add(hip, -12, 8)], c, { radial: true, hi: 0.3 });
  limb(P, hip, j.m, sk ? 5 : 13, sk ? 4 : 9, c);
  limb(P, j.m, hock, sk ? 4 : 8.5, sk ? 3.2 : 6, c);
  limb(P, hock, foot, sk ? 3.2 : 6, sk ? 2.8 : 5, c);
  if (!sk) ell(P, j.m.x, j.m.y, 4.8, 4.4, shade(c, 0.04), 0, { w: 0.7, hi: 0.45 });
  claws(P, foot, c, H);
  // front leg: elbow back, wrist forward
  const sh = toWorld(R, far ? pt(18, -42) : pt(24, -40));
  let paw = far ? pt(30, -3) : pt(36, -3);
  if (tuck > 0) paw = add(sh, 14, 14);
  if (R.lunge > 0) paw = add(paw, 12 * R.lunge, -16 * R.lunge);
  if (R.dead > 0) paw = { x: paw.x + (sh.x + 20 - paw.x) * R.dead, y: paw.y + (-3 - paw.y) * R.dead };
  const f = ik2(sh, paw, 19, 19, pt(-1, 0.25));
  if (!sk) blobShape(P, [add(sh, -8, -8), add(sh, 9, -7), add(f.m, 4, -1), add(f.m, -3, 3), add(sh, -9, 6)], c, { radial: true, hi: 0.3 });
  limb(P, sh, f.m, sk ? 4.5 : 10, sk ? 3.4 : 7, c);
  limb(P, f.m, f.e, sk ? 3.4 : 7, sk ? 2.8 : 5, c);
  claws(P, f.e, c, H);
}

function claws(P: P, p: Pt, c: string, H: Hide): void {
  ell(P, p.x + 2, p.y, 4.6, 2.6, shade(c, -0.05), 0, { w: 0.7 });
  for (let t = 0; t < 3; t++) {
    const cp = pt(p.x + 4.5 + t * 1.2, p.y + 0.5 + t * 0.6);
    polyShape(P, [cp, add(cp, 3.6, 1.4), add(cp, 0.6, 1.8)], H.skel ? shade(H.bone, 0.15) : '#efe6d0', { w: 0.4 });
  }
}

function drawTorso(P: P, H: Hide, R: DragonRig): void {
  const ctx = P.ctx;
  ctx.save();
  ctx.translate(R.pivot.x, R.pivot.y);
  ctx.rotate(R.pitch);
  ctx.translate(-PIVOT.x, -PIVOT.y);
  if (H.skel) {
    // pelvis, spine, ribcage with fire inside
    P.front.push(() => {
      const c = pt(4, -44); // body frame (the closure runs in the torso transform)
      glow(P, c.x, c.y, 26, P.art.accent, 0.42);
      flameTongue(P, c.x - 6, c.y + 10, 16, 10, 2, P.art.accent, '#ffcf5a');
      flameTongue(P, c.x + 6, c.y + 10, 13, 9, 5, P.art.accent, '#ffcf5a');
    });
    blobShape(P, [pt(-40, -50), pt(-26, -56), pt(-22, -44), pt(-32, -38), pt(-42, -42)], H.bone, { w: 0.8 });
    const spine = sampleCurve([pt(-36, -52), pt(-14, -60), pt(10, -62), pt(30, -58)], 12);
    spine.forEach((p) => { ell(P, p.x, p.y, 3.2, 2.6, H.bone, 0, { w: 0.6 }); polyShape(P, [add(p, -1.5, -2), add(p, -2.5, -7), add(p, 1.5, -2)], shade(H.bone, -0.08), { w: 0.5 }); });
    for (let i = 0; i < 7; i++) {
      const x = -14 + i * 6.5;
      const top = -60 + Math.abs(i - 3) * 0.6;
      ctx.beginPath(); ctx.moveTo(x, top); ctx.quadraticCurveTo(x + 8, -44, x + 2, -29 - Math.abs(i - 3.5));
      stroke(P, ol(H.bone), 3.4); ctx.beginPath(); ctx.moveTo(x, top); ctx.quadraticCurveTo(x + 8, -44, x + 2, -29 - Math.abs(i - 3.5)); stroke(P, H.bone, 2);
    }
    ctx.beginPath(); ctx.moveTo(-6, -29); ctx.quadraticCurveTo(14, -27, 34, -40);
    stroke(P, ol(H.bone), 3.2); ctx.beginPath(); ctx.moveTo(-6, -29); ctx.quadraticCurveTo(14, -27, 34, -40); stroke(P, H.bone, 1.8);
    ctx.restore();
    return;
  }
  const body = [pt(38, -55), pt(42, -41), pt(31, -28), pt(10, -23), pt(-12, -24), pt(-31, -30), pt(-42, -44), pt(-38, -58), pt(-18, -66), pt(4, -67), pt(26, -64)];
  blobShape(P, body, H.scale, { radial: true, hi: 0.32, lo: -0.38 });
  // belly plates
  ctx.beginPath(); smoothPath(ctx, [pt(41, -43), pt(31, -28), pt(10, -23), pt(-12, -24), pt(-27, -29), pt(-8, -33), pt(12, -34), pt(31, -41)], true, 0.8);
  fillOl(P, H.belly, vGrad(P, -43, -23, H.belly, 0.2, -0.25), 0.7);
  if (P.detail > 0) {
    for (let i = 0; i < 6; i++) {
      const x = 30 - i * 9;
      ctx.beginPath(); ctx.moveTo(x, -42 + i * 1.2); ctx.quadraticCurveTo(x - 2, -34, x - 3, -28.5);
      stroke(P, rgba(shade(H.belly, -0.4), 0.6), 0.7);
    }
    // scale texture
    ctx.save();
    ctx.beginPath(); smoothPath(ctx, body, true); ctx.clip();
    for (let r = 0; r < 4; r++) for (let i = 0; i < 9; i++) {
      const x = -32 + i * 8 + (r % 2) * 4, y = -60 + r * 6;
      ctx.beginPath(); ctx.arc(x, y, 3.2, 0.2, Math.PI - 0.2);
      stroke(P, rgba(shade(H.scale, -0.4), 0.35), 0.6);
    }
    ctx.restore();
    // dorsal ridge
    for (let i = 0; i < 6; i++) {
      const b = pt(-26 + i * 9, -62 - Math.sin(i / 5 * Math.PI) * 2);
      polyShape(P, [add(b, -3, 1), add(b, -1, -6), add(b, 3, 1)], shade(H.horn, 0.2), { w: 0.5 });
    }
  }
  if (H.vines) {
    const v = sampleCurve([pt(-34, -40), pt(-18, -60), pt(0, -34), pt(16, -62), pt(32, -40)], 16);
    ctx.beginPath(); smoothPath(ctx, v, false); stroke(P, ol('#3d7a2a'), 2.6); ctx.beginPath(); smoothPath(ctx, v, false); stroke(P, '#5f9a3a', 1.5);
    for (let i = 2; i < v.length; i += 3) leaf(P, v[i], -1.2 + i * 0.4, 6, i % 2 ? '#8cc850' : '#6fb040', 0.6);
  }
  ctx.restore();
}

function drawNeckHead(P: P, H: Hide, R: DragonRig): void {
  const ctx = P.ctx;
  const pts = sampleCurve(R.neck.map((p) => toWorld(R, p)), 10);
  if (H.skel) {
    pts.forEach((p, i) => { ell(P, p.x, p.y, 3.6 - i * 0.12, 3, H.bone, 0, { w: 0.6 }); if (i % 2 === 0) polyShape(P, [add(p, -2, -2), add(p, -4, -7), add(p, 1, -2.5)], shade(H.bone, -0.1), { w: 0.4 }); });
  } else {
    ribbon(P, pts, (u) => 25 - u * 11, litGrad(P, pts[5].x, pts[5].y, 20, H.scale, 0.28, -0.3), ol(H.scale));
    if (P.detail > 0) {
      ctx.beginPath(); smoothPath(ctx, pts.map((p, i) => add(p, (25 - (i / 9) * 11) * 0.3, (25 - (i / 9) * 11) * 0.2)), false);
      stroke(P, rgba(H.belly, 0.9), 3);
      for (let i = 1; i < 9; i += 2) {
        const p = pts[i];
        polyShape(P, [add(p, -6, -3), add(p, -10, -8), add(p, -3, -5)], shade(H.horn, 0.2), { w: 0.5 });
      }
    }
    if (H.vines) {
      const v = pts.map((p, i) => add(p, Math.sin(i * 1.3) * 6, Math.cos(i * 1.3) * 4));
      ctx.beginPath(); smoothPath(ctx, v, false); stroke(P, ol('#3d7a2a'), 2.2); ctx.beginPath(); smoothPath(ctx, v, false); stroke(P, '#5f9a3a', 1.2);
      leaf(P, v[4], -0.5, 6, '#8cc850', 0.6);
    }
  }
  const hp = pts[pts.length - 1];
  const neckA = Math.atan2(hp.y - pts[pts.length - 3].y, hp.x - pts[pts.length - 3].x);
  ctx.save();
  ctx.translate(hp.x, hp.y);
  ctx.rotate(R.headA + (neckA + 1.0) * 0.35);
  ctx.scale(1.22, 1.22);
  const jaw = R.jaw;
  const bone = H.skel;
  const c = bone ? H.bone : H.scale;
  // horns (behind)
  const horn = H.horn;
  const hornPts = H.vines ? [pt(-1, -7), pt(-10, -14), pt(-18, -15), pt(-13, -12), pt(-6, -5)] : [pt(-1, -7), pt(-12, -14), pt(-22, -12), pt(-14, -10), pt(-5, -4)];
  blobShape(P, hornPts, horn, { tension: 0.5, w: 0.8 });
  if (H.vines) { leaf(P, pt(-14, -14), -2.4, 6, '#8cc850', 0.6); leaf(P, pt(-9, -12), -1.6, 5, '#6fb040', 0.6); }
  // lower jaw
  ctx.save(); ctx.translate(3, 4); ctx.rotate(jaw);
  blobShape(P, [pt(-4, -1), pt(24, 0), pt(26, 3), pt(6, 6), pt(-4, 4)], shade(c, -0.08), { tension: 0.45, w: 0.8 });
  if (jaw > 0.15) {
    ctx.beginPath(); poly(ctx, [pt(0, -0.6), pt(24, 0), pt(22, 1.5), pt(0, 2)]); ctx.fillStyle = bone ? '#2a1410' : '#8a2a2a'; ctx.fill();
  }
  for (let i = 0; i < 4; i++) polyShape(P, [pt(10 + i * 3.4, 0), pt(11.3 + i * 3.4, -2.6), pt(12.6 + i * 3.4, 0)], '#f4eee0', { w: 0.35 });
  ctx.restore();
  // skull
  blobShape(P, [pt(-6, 2), pt(-4, -7), pt(6, -10), pt(16, -7), pt(28, -3), pt(31, 1), pt(27, 4.5), pt(8, 5), pt(-2, 5)], c, { radial: true, tension: 0.65 });
  for (let i = 0; i < 4; i++) polyShape(P, [pt(13 + i * 3.4, 4.2), pt(14.2 + i * 3.4, 7), pt(15.4 + i * 3.4, 4.2)], '#f4eee0', { w: 0.35 });
  if (bone) {
    ctx.beginPath(); ctx.ellipse(8, -3, 3.8, 3.2, 0, 0, TAU); ctx.fillStyle = '#1a0e0a'; ctx.fill();
    ctx.beginPath(); ctx.ellipse(27, -1, 1.8, 1.2, 0, 0, TAU); ctx.fillStyle = '#2a1810'; ctx.fill();
    eyeGlow(P, 8.4, -3, 1.4, H.eye);
  } else {
    ell(P, 9, -3.4, 2.6, 1.9, H.eye, -0.2, { w: 0.6, hi: 0.5 });
    ell(P, 9.4, -3.4, 0.8, 1.6, '#140c06', 0, { w: 0 });
    ctx.beginPath(); ctx.moveTo(4, -6.5); ctx.lineTo(14, -5.6); stroke(P, shade(c, -0.5), 1.3);
    ell(P, 28, -1.2, 1.3, 0.9, shade(c, -0.6), 0, { w: 0 });
  }
  ctx.restore();
  if (R.breath > 0.02) {
    const mouth = along(hp, R.headA + (neckA + 1.0) * 0.35, 36);
    const a = R.headA + (neckA + 1.0) * 0.35 + 0.15;
    const b = R.breath;
    P.front.push(() => {
      glow(P, mouth.x + 26 * b, mouth.y + 6 * b, 34 * b, P.art.accent, 0.5);
      for (let i = 0; i < 5; i++) {
        const p = along(mouth, a, 10 + i * 12 * b);
        const ctx2 = P.ctx;
        ctx2.save();
        ctx2.translate(p.x, p.y);
        ctx2.rotate(a + Math.PI / 2);
        flameTongue(P, 0, 0, (14 + i * 6) * b, (6 + i * 3) * b, i * 1.3, P.art.accent, '#ffcf5a', '#fff6c8');
        ctx2.restore();
      }
    });
  }
}

// ----- entry -------------------------------------------------------------------------------------

export function paintDragon(P: P): void {
  // dragons are drawn a little smaller in local units so a T7 wyrm stays within ~2 hexes
  // (FX closures capture the current transform when queued, so they inherit this scale.)
  P.ctx.save();
  P.ctx.scale(0.84, 0.84);
  paintDragonScaled(P);
  P.ctx.restore();
}

function paintDragonScaled(P: P): void {
  const H = hideFor(P);
  const R = rig(P);
  if (P.st.pose === 'dead' && H.skel && P.st.k > 0.5) {
    bonePile(P, H, smooth(clamp((P.st.k - 0.5) / 0.4, 0, 1)));
    return;
  }
  drawWing(P, H, R, true);
  drawTail(P, H, R);
  drawLegs(P, H, R, true);
  drawTorso(P, H, R);
  drawLegs(P, H, R, false);
  drawNeckHead(P, H, R);
  drawWing(P, H, R, false);
  if (H.fire && P.st.pose !== 'dead') {
    // embers drifting off the bones
    P.front.push(() => {
      for (let i = 0; i < 6; i++) {
        const ph = (P.st.cyc * 2 + i / 6) % 1;
        const p = toWorld(R, pt(-30 + i * 12, -60 - ph * 30));
        glow(P, p.x + Math.sin(i * 2 + ph * 6) * 4, p.y, 3.5 * (1 - ph), P.art.accent, 0.8 * (1 - ph));
      }
    });
  }
}

function bonePile(P: P, H: Hide, spread: number): void {
  const b = H.bone;
  const ctx = P.ctx;
  // wing membranes lying flat
  ctx.save();
  ctx.globalAlpha = 0.8;
  blobShape(P, [pt(-60, -2), pt(-30, -12), pt(-6, -6), pt(-20, 0)], H.membrane, { tension: 0.4, w: 0.8 });
  blobShape(P, [pt(10, -4), pt(40, -14), pt(66, -4), pt(40, 0)], shade(H.membrane, -0.15), { tension: 0.4, w: 0.8 });
  ctx.restore();
  const bones: [number, number, number, number][] = [[-40, -3, 0.1, 26], [-10, -2, -0.15, 24], [20, -3, 0.2, 26], [-26, -8, 0.6, 20], [8, -9, -0.7, 22], [36, -6, -0.3, 18], [-56, -3, -0.2, 14]];
  for (const [x, y, a, len] of bones) {
    const c = pt(x * (0.75 + 0.25 * spread), y);
    const p0 = along(c, a, -len / 2), p1 = along(c, a, len / 2);
    limb(P, p0, p1, 3.6, 3.6, b, { w: 0.8 });
    ell(P, p0.x, p0.y, 2.8, 2.5, b, 0, { w: 0.6 }); ell(P, p1.x, p1.y, 2.8, 2.5, b, 0, { w: 0.6 });
  }
  for (let i = 0; i < 6; i++) {
    ctx.beginPath(); ctx.arc(-14 + i * 6, -4, 10, Math.PI * 1.05, Math.PI * 1.85);
    stroke(P, ol(b), 3.4); ctx.beginPath(); ctx.arc(-14 + i * 6, -4, 10, Math.PI * 1.05, Math.PI * 1.85); stroke(P, b, 2);
  }
  ctx.save();
  ctx.translate(30 + spread * 6, -10);
  ctx.rotate(0.15);
  blobShape(P, [pt(-12, -10), pt(-24, -14), pt(-14, -8)], H.horn, { w: 0.7 });
  blobShape(P, [pt(-8, 2), pt(-6, -8), pt(6, -11), pt(28, -4), pt(30, 2), pt(8, 5)], b, { radial: true });
  ctx.beginPath(); ctx.ellipse(6, -4, 3.6, 3, 0, 0, TAU); ctx.fillStyle = '#1a0e0a'; ctx.fill();
  if (spread < 0.8) eyeGlow(P, 6, -4, 1.2 * (1 - spread), H.eye);
  ctx.restore();
  if (H.fire && spread < 1) {
    P.front.push(() => { glow(P, -4, -8, 20, P.art.accent, 0.35 * (1 - spread)); });
  }
}

export { mix, osc };
