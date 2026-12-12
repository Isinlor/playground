// Biped skeleton + pose generation (humanoids, riders, brutes, golems). Agent: battle-art.
// Poses are expressed as hand/foot targets solved with two-bone IK, which keeps weapon
// handling natural (hands stay on shafts, bows are drawn to the cheek, feet stay planted).
import { add, frac, ik2, kf, pt, rot, smooth, TAU, type P, type Pt } from './kit';

export interface BipedDims {
  hipY: number;
  thigh: number;
  shin: number;
  torso: number;
  upper: number;
  fore: number;
  headR: number;
  /** Shoulders / neck in the torso frame (origin = hip center, -y up, rotated by lean). */
  shN: Pt;
  shF: Pt;
  neck: Pt;
  /** Hips relative to the root (not rotated). */
  hipN: Pt;
  hipF: Pt;
  stance: number;
  stride: number;
  lift: number;
  baseLean: number;
  ankle: number;
}

export const HUMAN: BipedDims = {
  hipY: -42, thigh: 20.5, shin: 20, torso: 27, upper: 15, fore: 14.5, headR: 11,
  shN: pt(-4.6, -25.5), shF: pt(6.4, -27), neck: pt(2, -29), hipN: pt(-3, 0), hipF: pt(3.5, -0.8),
  stance: 6.5, stride: 14, lift: 5, baseLean: 0.04, ankle: 3,
};

export interface BipedPose {
  root: Pt;
  lean: number;
  headTilt: number;
  footN: Pt;
  footF: Pt;
  handN: Pt;
  handF: Pt;
  /** Near-hand weapon angle (direction of the weapon tip, canvas radians). */
  wN: number;
  /** Far-hand item angle (bow axis, second weapon, shield tilt). */
  wF: number;
  /** Bow draw 0..1. */
  draw: number;
  /** Magic glow 0..1. */
  glow: number;
  /** Arrow visible on the string. */
  nocked: boolean;
}

export interface BipedRig extends BipedPose {
  d: BipedDims;
  hipNw: Pt; hipFw: Pt; kneeN: Pt; kneeF: Pt; ankleN: Pt; ankleF: Pt;
  shNw: Pt; shFw: Pt; elbN: Pt; elbF: Pt; hN: Pt; hF: Pt;
  neckW: Pt; headC: Pt;
}

/** Torso-frame point -> world. */
export function tf(r: { root: Pt; lean: number }, x: number, y: number): Pt {
  const p = rot(x, y, r.lean);
  return { x: r.root.x + p.x, y: r.root.y + p.y };
}

const KNEE_POLE = pt(1, -0.15);
const ELBOW_POLE = pt(-0.5, 1);

export function solveBiped(d: BipedDims, p: BipedPose): BipedRig {
  const hipNw = add(p.root, ...rotXY(d.hipN, p.lean * 0.3));
  const hipFw = add(p.root, ...rotXY(d.hipF, p.lean * 0.3));
  const legN = ik2(hipNw, p.footN, d.thigh, d.shin, KNEE_POLE);
  const legF = ik2(hipFw, p.footF, d.thigh, d.shin, KNEE_POLE);
  const shNw = tf(p, d.shN.x, d.shN.y);
  const shFw = tf(p, d.shF.x, d.shF.y);
  const armN = ik2(shNw, p.handN, d.upper, d.fore, ELBOW_POLE);
  const armF = ik2(shFw, p.handF, d.upper, d.fore, ELBOW_POLE);
  const neckW = tf(p, d.neck.x, d.neck.y);
  const hc = rot(1.5, -d.headR * 1.02, p.lean + p.headTilt);
  return {
    ...p, d, hipNw, hipFw, kneeN: legN.m, kneeF: legF.m, ankleN: legN.e, ankleF: legF.e,
    shNw, shFw, elbN: armN.m, elbF: armF.m, hN: armN.e, hF: armF.e, neckW, headC: { x: neckW.x + hc.x, y: neckW.y + hc.y },
  };
}

function rotXY(p: Pt, a: number): [number, number] {
  const r = rot(p.x, p.y, a);
  return [r.x, r.y];
}

/** Foot target for a walk cycle phase (stance: foot slides back on the ground; swing: lifts forward). */
export function walkFoot(phase: number, d: BipedDims, baseX: number): Pt {
  const p = frac(phase);
  if (p < 0.5) {
    const s = p / 0.5;
    return pt(baseX + d.stride * (0.5 - s), -d.ankle);
  }
  const s = (p - 0.5) / 0.5;
  return pt(baseX + d.stride * (smooth(s) - 0.5), -d.ankle - d.lift * Math.sin(Math.PI * s));
}

/** Weapon grip style at rest for the near hand, relative to the root. */
export interface Grip { hand: Pt; ang: number; }

export type MeleeStyle = 'thrust' | 'swing' | 'punch';

export interface BipedPoseOpts {
  /** Rest grip of the near hand (relative to root). */
  restN: Grip;
  /** Rest grip of the far hand (relative to root). */
  restF: Grip;
  melee: MeleeStyle;
  /** 'bow' | 'staff' | null: how this creature shoots. */
  shoot: 'bow' | 'staff' | null;
  /** Far arm swings freely when walking. */
  freeF: boolean;
  /** Near arm swings freely when walking. */
  freeN: boolean;
  /** Both hands move together on a two-handed weapon. */
  twoHanded: boolean;
  /** Mounted: legs are not animated (rider). */
  mounted: boolean;
  /** Weight/heaviness 0..1 slows and dampens motion. */
  heavy: number;
}

/** Compute the pose for any biped from the paint state. Positions are in local units. */
export function bipedPose(P: P, d: BipedDims, o: BipedPoseOpts): BipedPose {
  const st = P.st;
  const k = st.k;
  const root = pt(0, d.hipY);
  let lean = d.baseLean;
  let headTilt = 0;
  let footN = pt(-d.stance + 1, -d.ankle);
  let footF = pt(d.stance + 2, -d.ankle);
  let hN = add(root, o.restN.hand.x, o.restN.hand.y);
  let hF = add(root, o.restF.hand.x, o.restF.hand.y);
  let wN = o.restN.ang;
  let wF = o.restF.ang;
  let draw = 0, glow = 0;
  let nocked = false;
  const damp = 1 - o.heavy * 0.45;

  // relative hand offsets so hands follow the torso
  const moveHands = (dx: number, dy: number, both = true) => {
    hN = add(hN, dx, dy);
    if (both) hF = add(hF, dx, dy);
  };

  switch (st.pose) {
    case 'idle': {
      const b = Math.sin(st.cyc * TAU);
      root.y += b * 0.7 * damp;
      lean += Math.sin(st.cyc * TAU + 0.6) * 0.012;
      headTilt = Math.sin(st.cyc * TAU + 1.3) * 0.03;
      moveHands(0, b * 0.6);
      if (o.freeF) hF = add(hF, Math.sin(st.cyc * TAU) * 0.6, 0);
      if (o.shoot === 'staff') glow = 0.35 + 0.15 * Math.sin(st.cyc * TAU * 2);
      break;
    }
    case 'move': {
      const c = st.cyc;
      if (!o.mounted) {
        footN = walkFoot(c, d, -1);
        footF = walkFoot(c + 0.5, d, 3);
        root.y -= 1.0 * Math.sin(c * TAU * 2 + Math.PI / 2) ** 2 * damp;
        root.y += 0.6;
      } else {
        root.y += Math.sin(c * TAU) * 1.8;
        root.x += Math.cos(c * TAU) * 0.8;
      }
      lean += o.mounted ? 0.06 : 0.08;
      const sw = Math.sin(c * TAU) * 7 * damp;
      moveHands(0, root.y - d.hipY);
      if (o.freeF) hF = add(hF, -sw, Math.abs(sw) * -0.12);
      if (o.freeN) hN = add(hN, sw, Math.abs(sw) * -0.12);
      else hN = add(hN, sw * 0.18, Math.sin(c * TAU * 2) * 0.8);
      if (o.twoHanded) hF = add(hF, sw * 0.18, Math.sin(c * TAU * 2) * 0.8);
      break;
    }
    case 'hit': {
      const r = kf(k, [[0, 0], [0.18, 1], [0.45, 0.7], [1, 0]]);
      root.x -= 5 * r;
      root.y += 1.5 * r;
      lean -= 0.28 * r;
      headTilt -= 0.35 * r;
      moveHands(-5 * r, -2 * r);
      hF = add(hF, -3 * r, -4 * r);
      wN -= 0.25 * r;
      if (!o.mounted) footN = add(footN, -3 * r, 0);
      break;
    }
    case 'attack': {
      if (o.melee === 'thrust') {
        const back = kf(k, [[0, 0], [0.35, 1], [0.5, -1], [0.62, -1], [1, 0]]);
        const lunge = Math.max(0, -back);
        const wind = Math.max(0, back);
        root.x += -3 * wind + 7 * lunge;
        lean += -0.08 * wind + 0.22 * lunge;
        hN = add(hN, -9 * wind + 18 * lunge, -2 * wind - 6 * lunge);
        wN = o.restN.ang + (0.0 - o.restN.ang) * Math.min(1, wind * 1.5 + lunge) + 0.06 * lunge;
        if (o.twoHanded) hF = add(hF, -9 * wind + 18 * lunge, -2 * wind - 6 * lunge);
        else hF = add(hF, 3 * lunge, -2 * lunge);
        if (!o.mounted) footN = add(footN, 9 * lunge, 0);
      } else if (o.melee === 'swing') {
        const raise = kf(k, [[0, 0], [0.32, 1], [0.44, 0.6], [0.52, 0], [1, 0]]);
        const strike = kf(k, [[0, 0], [0.34, 0], [0.5, 1], [0.66, 1], [1, 0]]);
        const fol = kf(k, [[0, 0], [0.48, 0], [0.58, 1], [0.72, 0.8], [1, 0]]);
        root.x += -2.5 * raise + 6 * strike;
        root.y += 1.5 * strike;
        lean += -0.12 * raise + 0.26 * strike;
        headTilt += -0.08 * raise + 0.1 * strike;
        const restHand = add(root, o.restN.hand.x, o.restN.hand.y);
        const up = add(root, -4, -d.torso - 22);
        const hit = add(root, 24, -14);
        const thru = add(root, 20, 2);
        let h = restHand;
        h = blend(h, up, raise);
        h = blend(h, hit, strike * (1 - fol));
        h = blend(h, thru, fol);
        hN = h;
        const aRest = o.restN.ang, aUp = -2.5, aHit = 0.25, aThru = 1.15;
        let a = aRest + (aUp - aRest) * raise;
        a = a + (aHit - a) * strike * (1 - fol);
        a = a + (aThru - a) * fol;
        wN = a;
        if (o.twoHanded) hF = add(hN, 4, 3);
        else hF = add(hF, -4 * raise + 2 * strike, -3 * raise);
        if (!o.mounted) footN = add(footN, 8 * strike, 0);
      } else {
        const p = kf(k, [[0, 0], [0.35, -1], [0.5, 1], [0.65, 1], [1, 0]]);
        root.x += 5 * Math.max(0, p) - 2 * Math.max(0, -p);
        lean += 0.2 * Math.max(0, p) - 0.08 * Math.max(0, -p);
        hN = add(hN, 16 * Math.max(0, p) - 6 * Math.max(0, -p), -8 * Math.max(0, p));
        wN += 0.6 * Math.max(0, p);
        if (!o.mounted) footN = add(footN, 7 * Math.max(0, p), 0);
      }
      break;
    }
    case 'shoot':
    case 'cast': {
      const kind = st.pose === 'cast' ? (o.shoot === 'bow' ? 'raise' : 'castStaff') : o.shoot ?? 'raise';
      if (kind === 'bow') {
        const raise = kf(k, [[0, 0], [0.16, 1], [0.8, 1], [1, 0]]);
        draw = kf(k, [[0, 0], [0.16, 0.05], [0.52, 1], [0.56, 1], [0.6, 0], [1, 0]]);
        nocked = k > 0.08 && k < 0.58;
        const release = kf(k, [[0, 0], [0.56, 0], [0.62, 1], [0.8, 0.4], [1, 0]]);
        lean += -0.05 * raise;
        headTilt += -0.04 * raise;
        const bowHand = add(root, 22, -d.torso + 2);
        hF = blend(hF, bowHand, raise);
        wF = o.restF.ang + (-Math.PI / 2 + 0.12 - o.restF.ang) * raise;
        // near hand: from the string to the cheek
        const atString = add(bowHand, -4, 0);
        const cheek = add(root, 3, -d.torso - 3);
        let h = blend(hN, atString, Math.min(1, raise * 1.4));
        h = blend(h, cheek, draw);
        h = add(h, -5 * release, -3 * release);
        hN = h;
        root.x -= 1.5 * draw;
      } else if (kind === 'staff' || kind === 'castStaff') {
        const raise = kf(k, [[0, 0], [0.38, 1], [0.55, 1], [1, 0]]);
        const thrust = kind === 'staff' ? kf(k, [[0, 0], [0.4, 0], [0.52, 1], [0.66, 1], [1, 0]]) : 0;
        glow = kf(k, [[0, 0.35], [0.4, 1], [0.6, 1], [1, 0.35]]);
        lean += -0.1 * raise + 0.18 * thrust;
        headTilt += -0.1 * raise;
        const up = add(root, 10, -d.torso - 14);
        const fwd = add(root, 22, -d.torso + 2);
        hN = blend(blend(hN, up, raise), fwd, thrust);
        wN = o.restN.ang + (-1.45 - o.restN.ang) * raise + 0.75 * thrust;
        // free hand rises in a casting gesture
        hF = blend(hF, add(root, 20, -d.torso - 6), raise * 0.9);
        root.x += 3 * thrust;
      } else {
        // generic raise (cheer / non-caster cast)
        const raise = kf(k, [[0, 0], [0.35, 1], [0.65, 1], [1, 0]]);
        glow = raise;
        lean -= 0.08 * raise;
        hN = blend(hN, add(root, 6, -d.torso - 18), raise);
        wN = o.restN.ang + (-1.4 - o.restN.ang) * raise;
        hF = blend(hF, add(root, 14, -d.torso - 10), raise * 0.8);
      }
      break;
    }
    case 'dead':
      break;
  }
  return { root, lean, headTilt, footN, footF, handN: hN, handF: hF, wN, wF, draw, glow, nocked };
}

export function blend(a: Pt, b: Pt, t: number): Pt {
  return { x: a.x + (b.x - a.x) * t, y: a.y + (b.y - a.y) * t };
}

/** Limp pose used while collapsing (dead). */
export function limpPose(d: BipedDims, base: BipedPose, e: number): BipedPose {
  const r = { ...base };
  r.root = add(base.root, -2 * e, 6 * e);
  r.lean = base.lean - 0.15 * e;
  r.headTilt = base.headTilt - 0.5 * e;
  r.footN = blend(base.footN, pt(8, -8), e);
  r.footF = blend(base.footF, pt(14, -4), e);
  r.handN = blend(base.handN, add(r.root, -14, -d.torso - 4), e);
  r.handF = blend(base.handF, add(r.root, 16, -d.torso - 8), e);
  r.wN = base.wN + (-2.6 - base.wN) * e;
  r.draw = 0;
  r.glow = base.glow * (1 - e);
  r.nocked = false;
  return r;
}
