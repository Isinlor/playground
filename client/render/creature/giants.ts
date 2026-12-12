// Big bipeds: the sun-forged Radiant Colossus (golem) and brutes (Cave Troll, Frost Giant).
// Agent: battle-art.
import { bipedPose, limpPose, solveBiped, type BipedDims, type BipedPoseOpts, type BipedRig } from './biped';
import {
  add, along, blobShape, clamp, crystalShard, ell, eyeGlow, fillOl, glow, has, hash01, limb, litGrad, mid, mix, ol,
  poly, polyShape, pt, radLit, rgba, shade, smooth, smoothPath, stroke, TAU, vGrad, type P, type Pt,
} from './kit';
import { drawWeapon } from './weapons';

// ----- shared helpers ------------------------------------------------------------------------------

function fallTransform(P: P, draw: () => void): void {
  const ctx = P.ctx;
  const e = smooth(clamp(P.st.k / 0.75, 0, 1));
  ctx.save();
  ctx.translate(36 * e, -4 * e);
  ctx.rotate(-1.38 * e);
  draw();
  ctx.restore();
}

// ----- Radiant Colossus ----------------------------------------------------------------------------

const GOLEM: BipedDims = {
  hipY: -39, thigh: 19, shin: 18.5, torso: 33, upper: 18, fore: 17, headR: 7.5,
  shN: pt(-11, -29), shF: pt(14, -31), neck: pt(2, -34), hipN: pt(-7, 0), hipF: pt(7, -1),
  stance: 9, stride: 12, lift: 4, baseLean: 0.03, ankle: 4,
};

export function paintGolem(P: P): void {
  const opts: BipedPoseOpts = {
    restN: { hand: pt(15, -10), ang: -1.0 }, restF: { hand: pt(10, -2), ang: 0 }, melee: 'swing', shoot: null,
    freeF: true, freeN: false, twoHanded: false, mounted: false, heavy: 1,
  };
  let pose = bipedPose(P, GOLEM, opts);
  if (P.st.pose === 'dead') {
    if (P.st.k > 0.55) return golemRubble(P, smooth(clamp((P.st.k - 0.55) / 0.4, 0, 1)));
    pose = limpPose(GOLEM, pose, smooth(clamp(P.st.k / 0.55, 0, 1)));
  }
  const R = solveBiped(GOLEM, pose);
  const metal = P.art.primary, ivory = P.art.secondary, light = P.art.accent;
  const ctx = P.ctx;
  const pulse = 0.8 + 0.2 * Math.sin(P.st.cyc * TAU * 2);
  if (P.st.pose !== 'dead') {
    const c = mid(R.root, R.neckW);
    P.back.push(() => {
      glow(P, c.x, c.y, 62, light, 0.22 * pulse, false);
      // radiant sun rays behind the shoulders
      const ctx2 = P.ctx;
      ctx2.save();
      ctx2.translate(c.x - 2, c.y - 6);
      for (let i = 0; i < 12; i++) {
        const a = (i / 12) * TAU;
        ctx2.beginPath();
        ctx2.moveTo(Math.cos(a - 0.08) * 26, Math.sin(a - 0.08) * 26);
        ctx2.lineTo(Math.cos(a) * (46 + (i % 2) * 10), Math.sin(a) * (46 + (i % 2) * 10));
        ctx2.lineTo(Math.cos(a + 0.08) * 26, Math.sin(a + 0.08) * 26);
        ctx2.fillStyle = rgba(light, 0.13 * pulse);
        ctx2.fill();
      }
      ctx2.restore();
    });
  }
  const dk = (c: string) => shade(c, -0.2);
  // far arm + far leg
  golemArm(P, R.shFw, R.elbF, R.hF, dk(metal), true);
  golemLeg(P, R.hipFw, R.kneeF, R.ankleF, dk(metal));
  golemLeg(P, R.hipNw, R.kneeN, R.ankleN, metal);
  // torso
  ctx.save();
  ctx.translate(R.root.x, R.root.y);
  ctx.rotate(R.lean);
  // plated waist skirt
  for (let i = 0; i < 3; i++) {
    const x = -11 + i * 8;
    blobShape(P, [pt(x, -3), pt(x + 9, -3), pt(x + 8.5, 9), pt(x + 0.5, 9)], shade(metal, -0.08 + i * 0.05), { tension: 0.3, hi: 0.4, w: 0.8 });
  }
  const chest = [pt(-14, -2), pt(-17, -14), pt(-19, -27), pt(-11, -35), pt(4, -37), pt(18, -33), pt(21, -22), pt(16, -10), pt(12, -2)];
  blobShape(P, chest, metal, { radial: true, hi: 0.5, lo: -0.4 });
  if (P.detail > 0) {
    // abdomen segments + engraved trims
    for (let i = 0; i < 3; i++) {
      ctx.beginPath(); ctx.moveTo(-14, -5 - i * 4); ctx.quadraticCurveTo(0, -3 - i * 4, 13, -5.5 - i * 4);
      stroke(P, ol(metal), 0.8);
    }
    ctx.beginPath(); ctx.moveTo(-16, -30); ctx.quadraticCurveTo(2, -36, 19, -30);
    stroke(P, rgba(ivory, 0.9), 1.4);
    ctx.beginPath(); ctx.moveTo(12, -33); ctx.quadraticCurveTo(19, -24, 15, -12);
    stroke(P, rgba('#ffffff', 0.5), 1.4);
    for (const [x, y] of [[-12, -28], [-6, -31], [12, -29], [16, -20]] as const) ell(P, x, y, 1, 1, shade(metal, 0.5), 0, { w: 0 });
  }
  // sun core
  const core = pt(4, -21);
  ell(P, core.x, core.y, 7.5, 7.5, shade(metal, -0.25), 0, { w: 1 });
  ell(P, core.x, core.y, 5.2, 5.2, mix(light, '#ffffff', 0.35), 0, { w: 0.6, hi: 0.6 });
  ctx.restore();
  const coreW = add(R.root, ...rotxy(core, R.lean));
  if (P.st.pose !== 'dead' || P.st.k < 0.4) {
    P.front.push(() => {
      glow(P, coreW.x, coreW.y, 18 * pulse, light, 0.7);
      glow(P, coreW.x, coreW.y, 6, '#ffffff', 0.8);
    });
  }
  golemHead(P, R, metal, ivory, light);
  drawWeapon(P, 'sword', R.hN, R.wN, { style: 'blaze', s: 1.55, metal: mix(ivory, '#ffffff', 0.3), trim: metal, glowColor: light, glow: P.st.pose === 'attack' ? 1 : 0.5 });
  golemArm(P, R.shNw, R.elbN, R.hN, metal, false);
}

function rotxy(p: Pt, a: number): [number, number] {
  const c = Math.cos(a), s = Math.sin(a);
  return [p.x * c - p.y * s, p.x * s + p.y * c];
}

function golemLeg(P: P, hip: Pt, knee: Pt, ankle: Pt, m: string): void {
  limb(P, hip, knee, 14, 12, m, { hi: 0.45 });
  limb(P, knee, ankle, 12, 10, m, { hi: 0.45 });
  ell(P, knee.x + 1, knee.y, 6.5, 6, shade(m, 0.08), 0, { hi: 0.55 });
  blobShape(P, [add(ankle, -6, -4), add(ankle, 5, -4.5), add(ankle, 13, 1), add(ankle, 13, 4), add(ankle, -7, 4)], shade(m, -0.06), { tension: 0.35, hi: 0.45 });
}

function golemArm(P: P, sh: Pt, elb: Pt, hand: Pt, m: string, far: boolean): void {
  limb(P, sh, elb, 12, 10, m, { hi: 0.45 });
  limb(P, elb, hand, 10.5, 9, m, { hi: 0.45 });
  ell(P, elb.x, elb.y, 5.4, 5, shade(m, 0.06), 0, { hi: 0.55 });
  ell(P, hand.x, hand.y, 6, 5.4, shade(m, -0.05), 0, { hi: 0.5 });
  // pauldron dome
  const ctx = P.ctx;
  ctx.beginPath();
  ctx.ellipse(sh.x, sh.y - 1, 11, 9, -0.15, Math.PI * 0.92, Math.PI * 2.12);
  ctx.closePath();
  fillOl(P, m, radLit(P, sh.x, sh.y - 2, 11, shade(m, far ? 0 : 0.05), 0.55, -0.32));
  if (P.detail > 0) {
    ctx.beginPath(); ctx.ellipse(sh.x, sh.y + 1, 10.4, 7, -0.15, Math.PI * 1.0, Math.PI * 2.0);
    stroke(P, rgba(P.art.secondary, 0.9), 1.1);
  }
}

function golemHead(P: P, R: BipedRig, metal: string, ivory: string, light: string): void {
  const ctx = P.ctx;
  const hc = add(R.headC, 1, 4);
  ctx.save();
  ctx.translate(hc.x, hc.y);
  ctx.rotate(R.lean + R.headTilt);
  const r = R.d.headR;
  // crest fin
  blobShape(P, [pt(-r * 0.4, -r * 0.9), pt(r * 0.2, -r * 1.7), pt(-r * 1.4, -r * 1.6), pt(-r * 1.6, -r * 0.6)], ivory, { tension: 0.5, w: 0.8 });
  blobShape(P, [pt(-r, r * 0.9), pt(-r * 1.1, -r * 0.4), pt(-r * 0.4, -r * 1.05), pt(r * 0.6, -r * 0.95), pt(r * 1.1, -r * 0.2), pt(r * 1.05, r * 0.9)], metal, { radial: true, hi: 0.5 });
  // T visor
  ctx.beginPath(); ctx.moveTo(-r * 0.1, -r * 0.15); ctx.lineTo(r * 1.0, -r * 0.2); ctx.moveTo(r * 0.55, -r * 0.2); ctx.lineTo(r * 0.55, r * 0.6);
  stroke(P, '#2a1a08', 2.4);
  ctx.beginPath(); ctx.moveTo(0, -r * 0.15); ctx.lineTo(r * 0.95, -r * 0.2); ctx.moveTo(r * 0.55, -r * 0.15); ctx.lineTo(r * 0.55, r * 0.55);
  stroke(P, mix(light, '#ffffff', 0.4), 1.1);
  ctx.restore();
  P.front.push(() => glow(P, hc.x + r * 0.5, hc.y - r * 0.15, r * 1.6, light, 0.6));
}

function golemRubble(P: P, e: number): void {
  const metal = P.art.primary;
  const pieces: [number, number, number, number, number][] = [
    [-28, -5, 10, 7, 0.3], [-12, -7, 13, 9, -0.2], [8, -6, 12, 8, 0.15], [24, -4, 9, 6, -0.4], [-4, -16, 11, 8, 0.5], [16, -14, 8, 6, -0.6], [-20, -14, 8, 6, 0.2],
  ];
  pieces.forEach(([x, y, w, h, a], i) => {
    const c = pt(x * (0.8 + 0.2 * e), y);
    P.ctx.save();
    P.ctx.translate(c.x, c.y);
    P.ctx.rotate(a);
    blobShape(P, [pt(-w, -h * 0.6), pt(w * 0.8, -h), pt(w, h * 0.5), pt(-w * 0.7, h)], shade(metal, -0.1 + (i % 3) * 0.08), { tension: 0.3, hi: 0.45 });
    P.ctx.restore();
  });
  // the head on top with a dim visor
  ell(P, 4, -24, 7, 6.5, metal, 0, { hi: 0.5 });
  P.ctx.beginPath(); P.ctx.moveTo(0, -25); P.ctx.lineTo(10, -25); stroke(P, '#2a1a08', 2);
  // sword lying in front
  drawWeapon(P, 'sword', pt(-36, -2), -0.05, { style: 'blaze', s: 1.4, metal: mix(P.art.secondary, '#ffffff', 0.3), trim: metal, glowColor: P.art.accent, glow: 0 });
  if (e < 1) P.front.push(() => glow(P, 0, -12, 22, P.art.accent, 0.3 * (1 - e)));
  void hash01;
}

// ----- Brutes ------------------------------------------------------------------------------------------

const BRUTE: BipedDims = {
  hipY: -35, thigh: 17, shin: 16, torso: 33, upper: 21, fore: 21, headR: 11,
  shN: pt(-9, -28), shF: pt(13, -30), neck: pt(9, -31), hipN: pt(-6, 0), hipF: pt(6, -1),
  stance: 8, stride: 12, lift: 4, baseLean: 0.3, ankle: 3,
};

interface BruteLook { skin: string; cloth: string; eye: string; ice: boolean; hair: string; }

export function paintBrute(P: P): void {
  const ice = has(P, 'crystal');
  const L: BruteLook = { skin: P.art.primary, cloth: P.art.secondary, eye: P.art.accent, ice, hair: ice ? '#f2f8ff' : '#3a3020' };
  const axe = P.art.weapon === 'axe';
  const opts: BipedPoseOpts = {
    restN: axe ? { hand: pt(18, -4), ang: -1.25 } : { hand: pt(19, -14), ang: -2.05 },
    restF: axe ? { hand: pt(24, -14), ang: 0 } : { hand: pt(10, 4), ang: 0 },
    melee: 'swing', shoot: null, freeF: !axe, freeN: false, twoHanded: axe, mounted: false, heavy: 1,
  };
  let pose = bipedPose(P, BRUTE, opts);
  if (axe && P.st.pose !== 'attack') pose.handF = along(pose.handN, pose.wN, 14);
  if (P.st.pose === 'dead') pose = limpPose(BRUTE, pose, smooth(clamp(P.st.k / 0.6, 0, 1)));
  const R = solveBiped(BRUTE, pose);
  if (axe) R.hF = along(R.hN, R.wN, 13);
  const draw = () => drawBrute(P, R, L, axe);
  if (P.st.pose === 'dead') fallTransform(P, draw);
  else draw();
}

function drawBrute(P: P, R: BipedRig, L: BruteLook, axe: boolean): void {
  const ctx = P.ctx;
  const skin = L.skin;
  const far = shade(skin, -0.2);
  // far arm (and the axe's second hand)
  bruteArm(P, R.shFw, R.elbF, R.hF, far);
  bruteLeg(P, R.hipFw, R.kneeF, R.ankleF, far);
  bruteLeg(P, R.hipNw, R.kneeN, R.ankleN, skin);
  ctx.save();
  ctx.translate(R.root.x, R.root.y);
  ctx.rotate(R.lean);
  // loincloth / fur kilt
  const cl = L.cloth;
  const kilt = L.ice
    ? [pt(-13, -4), pt(14, -5), pt(16, 8), pt(11, 13), pt(5, 9), pt(0, 14), pt(-6, 9), pt(-12, 13), pt(-15, 7)]
    : [pt(-12, -4), pt(13, -5), pt(12, 6), pt(6, 12), pt(1, 7), pt(-4, 11), pt(-11, 6)];
  ctx.beginPath(); poly(ctx, kilt);
  fillOl(P, cl, vGrad(P, -5, 13, cl, 0.25, -0.35));
  // torso: big barrel chest and belly
  const body = [pt(-12, -2), pt(-16, -14), pt(-15, -26), pt(-8, -34), pt(6, -36), pt(17, -30), pt(21, -18), pt(19, -6), pt(12, 0)];
  blobShape(P, body, skin, { radial: true, hi: 0.3, lo: -0.38 });
  if (P.detail > 0) {
    // pecs, belly and muscle lines
    ctx.beginPath(); ctx.moveTo(4, -28); ctx.quadraticCurveTo(14, -26, 18, -20);
    stroke(P, rgba(shade(skin, -0.45), 0.6), 1);
    ctx.beginPath(); ctx.moveTo(6, -16); ctx.quadraticCurveTo(16, -12, 15, -4);
    stroke(P, rgba(shade(skin, -0.45), 0.5), 0.9);
    if (!L.ice) {
      for (let i = 0; i < 7; i++) {
        const x = -10 + hash01(i * 13) * 24, y = -30 + hash01(i * 13 + 1) * 24;
        ctx.beginPath(); ctx.arc(x, y, 0.9 + hash01(i) * 0.8, 0, TAU);
        ctx.fillStyle = rgba(shade(skin, -0.3), 0.55); ctx.fill();
      }
    } else {
      // frost patterns
      for (let i = 0; i < 3; i++) {
        ctx.beginPath(); ctx.moveTo(-6 + i * 6, -30); ctx.lineTo(-4 + i * 6, -24); ctx.lineTo(-7 + i * 6, -20);
        stroke(P, rgba('#ffffff', 0.45), 0.7);
      }
    }
    // belt rope
    ctx.beginPath(); ctx.moveTo(-12, -4); ctx.quadraticCurveTo(2, -1, 14, -5);
    stroke(P, ol('#5a4a30'), 2.6); ctx.beginPath(); ctx.moveTo(-12, -4); ctx.quadraticCurveTo(2, -1, 14, -5); stroke(P, '#6e5a3a', 1.6);
  }
  if (L.ice) {
    // fur mantle over the shoulders
    blobShape(P, [pt(-17, -22), pt(-12, -36), pt(6, -39), pt(16, -33), pt(10, -27), pt(-2, -26), pt(-10, -18)], L.cloth, { tension: 0.8, hi: 0.2 });
    if (P.detail > 0) for (let i = 0; i < 6; i++) {
      ctx.beginPath(); ctx.moveTo(-14 + i * 4.5, -26 + Math.abs(i - 2) * 1.2); ctx.lineTo(-15 + i * 4.5, -22 + Math.abs(i - 2) * 1.2);
      stroke(P, rgba(shade(L.cloth, -0.35), 0.7), 0.8);
    }
  }
  ctx.restore();
  if (L.ice) {
    // crystal shards growing from the shoulders and back
    const s1 = R.shFw, s2 = R.shNw;
    crystalShard(P, add(s1, -2, -3), -1.9, 16, 6, P.art.accent);
    crystalShard(P, add(s1, 3, -2), -1.3, 11, 5, mix(P.art.accent, '#ffffff', 0.3));
    crystalShard(P, add(s2, -5, -2), -2.3, 18, 7, P.art.accent);
    crystalShard(P, add(s2, 0, -4), -1.75, 13, 5, mix(P.art.accent, '#ffffff', 0.4));
  }
  bruteHead(P, R, L);
  if (axe) drawWeapon(P, 'axe', R.hN, R.wN, { style: 'ice', s: 1.6, metal: mix(P.art.accent, '#ffffff', 0.25), wood: '#5a4636', glowColor: P.art.accent });
  else drawWeapon(P, 'club', R.hN, R.wN, { style: 'log', s: 1.05, wood: '#6b5034' });
  bruteArm(P, R.shNw, R.elbN, R.hN, skin);
}

function bruteLeg(P: P, hip: Pt, knee: Pt, ankle: Pt, c: string): void {
  limb(P, hip, knee, 15, 12, c);
  limb(P, knee, ankle, 12, 9.5, c);
  // big bare foot
  blobShape(P, [add(ankle, -5, -3), add(ankle, 4, -3.5), add(ankle, 11, 0.5), add(ankle, 12, 3), add(ankle, -6, 3)], shade(c, -0.05), { tension: 0.5 });
  if (P.detail > 0) for (let i = 0; i < 3; i++) {
    P.ctx.beginPath(); P.ctx.moveTo(ankle.x + 7 + i * 1.6, ankle.y + 0.5); P.ctx.lineTo(ankle.x + 7.6 + i * 1.6, ankle.y + 3);
    stroke(P, rgba(shade(c, -0.5), 0.7), 0.6);
  }
}

function bruteArm(P: P, sh: Pt, elb: Pt, hand: Pt, c: string): void {
  ell(P, sh.x, sh.y, 8.5, 7.5, c, 0, { w: 0.9 });
  limb(P, sh, elb, 14, 11, c);
  limb(P, elb, hand, 11.5, 9.5, c);
  ell(P, hand.x, hand.y, 6.2, 5.6, shade(c, -0.03), 0, { w: 0.9 });
  if (P.detail > 0) {
    P.ctx.beginPath(); P.ctx.moveTo(hand.x + 1, hand.y - 3); P.ctx.lineTo(hand.x + 4, hand.y + 2);
    stroke(P, rgba(shade(c, -0.5), 0.6), 0.7);
  }
}

function bruteHead(P: P, R: BipedRig, L: BruteLook): void {
  const ctx = P.ctx;
  const hc = add(R.headC, 4, 6);
  const r = R.d.headR;
  ctx.save();
  ctx.translate(hc.x, hc.y);
  ctx.rotate(R.lean * 0.5 + R.headTilt);
  const skin = L.skin;
  if (L.ice) {
    // flowing white hair behind
    blobShape(P, [pt(-r * 1.0, -r * 0.6), pt(-r * 0.2, -r * 1.15), pt(r * 0.5, -r * 0.9), pt(-r * 0.4, -r * 0.4), pt(-r * 1.5, r * 0.9), pt(-r * 1.3, r * 0.2)], L.hair, { tension: 0.8, hi: 0.15 });
  }
  // ear
  if (!L.ice) polyShape(P, [pt(-r * 0.4, -r * 0.2), pt(-r * 1.25, -r * 0.75), pt(-r * 0.5, r * 0.25)], shade(skin, -0.08), { w: 0.8 });
  // head: heavy brow, big jaw
  blobShape(P, [pt(-r * 0.85, r * 0.2), pt(-r * 0.7, -r * 0.75), pt(r * 0.2, -r * 0.95), pt(r * 0.9, -r * 0.5), pt(r * 1.05, r * 0.2), pt(r * 0.95, r * 0.85), pt(r * 0.2, r * 1.05), pt(-r * 0.6, r * 0.8)], skin, { radial: true, hi: 0.3 });
  // brow ridge
  blobShape(P, [pt(r * 0.1, -r * 0.45), pt(r * 0.95, -r * 0.42), pt(r * 1.02, -r * 0.18), pt(r * 0.2, -r * 0.18)], shade(skin, -0.05), { tension: 0.4, w: 0.8 });
  // eye
  eyeGlow(P, r * 0.62, -r * 0.05, r * 0.11, L.eye);
  // nose
  if (L.ice) {
    ctx.beginPath(); ctx.moveTo(r * 0.95, -r * 0.1); ctx.quadraticCurveTo(r * 1.3, r * 0.25, r * 0.95, r * 0.32);
    fillOl(P, skin, shade(skin, 0.05), 0.8);
  } else {
    blobShape(P, [pt(r * 0.85, -r * 0.15), pt(r * 1.45, r * 0.15), pt(r * 1.4, r * 0.5), pt(r * 0.9, r * 0.45)], shade(skin, 0.05), { tension: 0.8 });
  }
  if (L.ice) {
    // great white beard
    blobShape(P, [pt(-r * 0.3, r * 0.15), pt(r * 0.5, r * 0.4), pt(r * 1.05, r * 0.35), pt(r * 1.0, r * 1.0), pt(r * 0.4, r * 1.9), pt(r * 0.05, r * 1.4), pt(-r * 0.35, r * 1.6), pt(-r * 0.5, r * 0.7)], L.hair, { tension: 0.75, hi: 0.15 });
    if (P.detail > 0) for (let i = 0; i < 3; i++) {
      ctx.beginPath(); ctx.moveTo(r * (0.1 + i * 0.3), r * 0.6); ctx.quadraticCurveTo(r * (0.2 + i * 0.25), r * 1.1, r * (0.1 + i * 0.2), r * 1.5);
      stroke(P, rgba('#a8c0d8', 0.7), 0.7);
    }
    // crystal crown
    for (let i = 0; i < 4; i++) crystalShard(P, pt(-r * 0.55 + i * r * 0.42, -r * 0.82 + Math.abs(i - 1.5) * r * 0.08), -1.75 + (i - 1.5) * 0.18, r * (0.8 + (i === 1 || i === 2 ? 0.45 : 0)), r * 0.35, mix(P.art.accent, '#ffffff', 0.35));
  } else {
    // mouth with tusks
    ctx.beginPath(); ctx.moveTo(r * 0.45, r * 0.62); ctx.quadraticCurveTo(r * 0.75, r * 0.72, r * 0.98, r * 0.6);
    stroke(P, shade(skin, -0.55), 1);
    polyShape(P, [pt(r * 0.62, r * 0.66), pt(r * 0.7, r * 0.15), pt(r * 0.82, r * 0.66)], '#efe6cc', { w: 0.6 });
    // hair tuft
    blobShape(P, [pt(-r * 0.6, -r * 0.7), pt(-r * 0.3, -r * 1.25), pt(r * 0.1, -r * 0.9), pt(r * 0.25, -r * 1.2), pt(r * 0.4, -r * 0.8)], L.hair, { tension: 0.6, w: 0.7 });
  }
  ctx.restore();
}

export { along, litGrad, smoothPath };
