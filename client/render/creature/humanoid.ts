// Humanoid body plan: foot soldiers, archers, priests, skeletons and the riders of mounts.
// Agent: battle-art. Appearance is derived from CreatureArt hints (traits/colors/weapon) with
// small per-creature refinements so every unit reads distinctly.
import type { CreatureDef } from '../../../shared/types';
import { bipedPose, HUMAN, limpPose, solveBiped, type BipedDims, type BipedPoseOpts, type BipedRig, type Grip } from './biped';
import {
  add, along, blobShape, clamp, ell, boneLimb, eyeGlow, fillOl, fireBand, flameCluster, glow, has, kf, leaf, limb, litGrad, mid, mix, ol,
  osc, poly, polyShape, pt, radLit, rgba, shade, smooth, smoothPath, stroke, TAU, vGrad, type P, type Pt,
} from './kit';
import { drawBow, drawShield, drawWeapon, type WeaponStyle } from './weapons';

export type HeadKind =
  | 'bare' | 'kettle' | 'greathelm' | 'knight' | 'winged' | 'hood' | 'leafhood' | 'bandit' | 'deephood'
  | 'mitre' | 'skull' | 'skullhelm' | 'pyrehelm' | 'antler';

export interface HumanLook {
  skin: string;
  hair: string;
  beard: string | null;
  head: HeadKind;
  torso: 'tunic' | 'leather' | 'plate' | 'robe' | 'bones' | 'bonesplate';
  torsoColor: string;
  tabard: string | null;
  legs: 'trousers' | 'plate' | 'bones' | 'robe';
  legColor: string;
  boot: string;
  arms: 'sleeve' | 'plate' | 'bones' | 'robe';
  armColor: string;
  metal: string;
  trim: string;
  shield: 'round' | 'tower' | null;
  shieldFace: string;
  cape: string | null;
  quiver: boolean;
  twin: boolean;
  recurve: boolean;
  plume: string | null;
  bulk: number;
  eye: string;
  rags: string | null;
  weapon: WeaponStyle;
  bone: string;
}

const SKIN = '#e6b28c';

/** Derive a humanoid look from the art hints, then apply per-creature flavor. */
export function humanLook(def: CreatureDef): HumanLook {
  const a = def.art;
  const t = new Set(a.traits);
  const heavy = t.has('heavy'), skel = t.has('skeletal'), robe = t.has('robe');
  const L: HumanLook = {
    skin: SKIN, hair: '#5a3a22', beard: null,
    head: skel ? (heavy ? 'skullhelm' : 'skull') : heavy ? (a.mount !== 'none' ? 'knight' : 'greathelm') : t.has('hood') ? (robe || t.has('glowing') ? 'deephood' : 'hood') : 'bare',
    torso: skel ? (heavy ? 'bonesplate' : 'bones') : heavy ? 'plate' : robe ? 'robe' : 'tunic',
    torsoColor: robe ? a.primary : a.secondary,
    tabard: heavy && !skel ? a.secondary : null,
    legs: skel ? 'bones' : heavy ? 'plate' : robe ? 'robe' : 'trousers',
    legColor: '#6b4a30', boot: '#4a3020',
    arms: skel ? 'bones' : heavy ? 'plate' : robe ? 'robe' : 'sleeve',
    armColor: robe ? a.primary : a.secondary,
    metal: heavy ? a.primary : '#b8c2cc', trim: a.accent,
    shield: t.has('shield') ? (heavy ? 'tower' : 'round') : null,
    shieldFace: a.secondary,
    cape: null, quiver: a.weapon === 'bow', twin: false, recurve: false, plume: null,
    bulk: heavy ? 1.34 : 1.2, eye: a.accent, rags: skel ? a.secondary : null,
    weapon: { trim: a.accent, cloth: a.secondary },
    bone: a.primary,
  };
  const o = FLAVOR[def.id];
  if (o) Object.assign(L, o(def, L));
  return L;
}

type Flavor = (def: CreatureDef, L: HumanLook) => Partial<HumanLook>;

const FLAVOR: Record<string, Flavor> = {
  militia: (d) => ({ head: 'kettle', metal: d.art.primary, torso: 'tunic', torsoColor: d.art.secondary, legColor: '#7a5434', hair: '#6b4426', shieldFace: '#a8743e', weapon: { trim: d.art.accent } }),
  longbowman: (d) => ({ head: 'hood', torso: 'leather', torsoColor: d.art.primary, armColor: shade(d.art.primary, 0.1), cape: d.art.secondary, legColor: '#4f5a3a', skin: '#dba27c', weapon: {} }),
  shieldwarden: (d) => ({ plume: d.art.secondary, shieldFace: d.art.secondary, cape: shade(d.art.secondary, -0.1) }),
  lancer: (d) => ({ plume: d.art.accent, weapon: { cloth: d.art.secondary, trim: d.art.accent } }),
  sunpriest: (d) => ({ head: 'mitre', beard: '#f0ece0', skin: '#eec09c', trim: d.art.secondary, weapon: { style: 'sun', trim: d.art.secondary, glowColor: d.art.accent } }),
  skyguard: (d) => ({ head: 'winged', tabard: '#2c5aa0', plume: null, weapon: { cloth: '#2c5aa0', trim: d.art.accent }, trim: d.art.accent }),
  briar_archer: (d) => ({ head: 'leafhood', torso: 'leather', torsoColor: d.art.primary, armColor: shade(d.art.primary, 0.08), legColor: d.art.secondary, recurve: true, skin: '#e8c49c', cape: shade(d.art.primary, -0.12), weapon: {} }),
  elk_rider: (d) => ({ head: 'antler', torso: 'leather', torsoColor: d.art.primary, armColor: shade(d.art.primary, 0.05), cape: d.art.secondary, beard: '#6a4a2a', hair: '#6a4a2a', skin: '#d39a70', weapon: { cloth: d.art.secondary, trim: d.art.accent } }),
  thrall: (d) => ({ weapon: { style: 'spiked', wood: '#6b4a2e' }, rags: d.art.secondary, cape: shade(d.art.secondary, -0.08), bulk: 1.3 }),
  hexcaster: (d) => ({ head: 'deephood', torsoColor: d.art.primary, armColor: d.art.primary, trim: d.art.secondary, weapon: { style: 'hex', glowColor: d.art.accent, wood: '#4a3328' } }),
  bone_reaver: (d) => ({ twin: true, metal: '#5b4d66', weapon: { style: 'cleaver', metal: '#6a6470', glowColor: d.art.accent, wood: '#3d2c24' }, rags: d.art.secondary, cape: shade(d.art.secondary, -0.15), bulk: 1.42 }),
  pyre_knight: (d) => ({ head: 'pyrehelm', metal: d.art.primary, tabard: shade(d.art.primary, -0.25), trim: d.art.secondary, eye: d.art.accent, weapon: { cloth: '#2a2430', trim: d.art.secondary, metal: '#6d6470' } }),
  brigand: (d) => ({ head: 'bandit', torso: 'leather', torsoColor: d.art.primary, armColor: shade(d.art.primary, -0.05), cape: d.art.secondary, legColor: '#3e3a36', skin: '#c8926a', weapon: { style: 'sabre', trim: d.art.accent } }),
};

// ---------------------------------------------------------------------------------------------

export interface HumanoidBuild {
  look: HumanLook;
  rig: BipedRig;
  dims: BipedDims;
}

function restGrips(P: P, L: HumanLook, mounted: boolean): { n: Grip; f: Grip; melee: BipedPoseOpts['melee']; two: boolean } {
  const w = P.art.weapon;
  const shieldF: Grip = { hand: pt(11, -17), ang: 0 };
  const relaxedF: Grip = { hand: pt(7, -4), ang: -Math.PI / 2 };
  switch (w) {
    case 'spear':
      return { n: mounted ? { hand: pt(10, -8), ang: -0.55 } : { hand: pt(10, -6), ang: -1.32 }, f: L.shield ? shieldF : mounted ? { hand: pt(12, -12), ang: 0 } : relaxedF, melee: 'thrust', two: false };
    case 'lance':
      return { n: { hand: pt(8, -6), ang: -0.42 }, f: { hand: pt(14, -10), ang: 0 }, melee: 'thrust', two: false };
    case 'sword':
      return { n: { hand: pt(11, -10), ang: -1.05 }, f: L.shield ? shieldF : relaxedF, melee: 'swing', two: false };
    case 'axe':
      return { n: { hand: pt(10, -6), ang: -1.15 }, f: L.twin ? { hand: pt(13, -2), ang: 0.3 } : relaxedF, melee: 'swing', two: false };
    case 'club':
      return { n: { hand: pt(9, -2), ang: P.def.id === 'thrall' ? 0.55 : -1.9 }, f: relaxedF, melee: 'swing', two: false };
    case 'staff':
      return { n: { hand: pt(12, -12), ang: -Math.PI / 2 - 0.05 }, f: { hand: pt(6, -6), ang: 0 }, melee: 'thrust', two: false };
    case 'bow':
      return { n: { hand: pt(1, 1), ang: 0 }, f: { hand: pt(12, -6), ang: -Math.PI / 2 + 0.22 }, melee: 'swing', two: false };
    case 'scythe':
      return { n: { hand: pt(11, -10), ang: -1.4 }, f: { hand: pt(15, -20), ang: 0 }, melee: 'swing', two: true };
    default:
      return { n: { hand: pt(4, -2), ang: 0 }, f: relaxedF, melee: 'punch', two: false };
  }
}

export function buildHumanoid(P: P, mounted: boolean, dims: BipedDims = HUMAN): HumanoidBuild {
  const L = humanLook(P.def);
  const g = restGrips(P, L, mounted);
  const w = P.art.weapon;
  const opts: BipedPoseOpts = {
    restN: g.n, restF: g.f, melee: g.melee,
    shoot: w === 'bow' ? 'bow' : w === 'staff' ? 'staff' : null,
    freeF: !L.shield && w !== 'bow' && !L.twin && !mounted,
    freeN: w === 'none',
    twoHanded: g.two, mounted, heavy: has(P, 'heavy') ? 0.6 : 0,
  };
  let pose = bipedPose(P, dims, opts);
  if (P.st.pose === 'dead') pose = limpPose(dims, pose, smooth(clamp(P.st.k / 0.6, 0, 1)));
  return { look: L, rig: solveBiped(dims, pose), dims };
}

// ----- painting --------------------------------------------------------------------------------

export function paintHumanoid(P: P): void {
  const ctx = P.ctx;
  const B = buildHumanoid(P, false);
  if (P.st.pose === 'dead') {
    if (has(P, 'skeletal')) return paintBoneHeap(P, B);
    const e = smooth(clamp(P.st.k / 0.75, 0, 1));
    ctx.save();
    ctx.translate(34 * e, -4 * e);
    ctx.rotate(-1.42 * e);
    ctx.translate(0, 0);
    paintHumanoidBack(P, B, false);
    paintHumanoidFront(P, B, false);
    ctx.restore();
    return;
  }
  paintHumanoidBack(P, B, false);
  paintHumanoidFront(P, B, false);
}

/** Layers behind the torso (cape, quiver, far arm, far leg). */
export function paintHumanoidBack(P: P, B: HumanoidBuild, mounted: boolean): void {
  const L = B.look, R = B.rig;
  if (has(P, 'glowing') && P.st.pose !== 'dead') {
    const hc = R.headC, ac = P.art.accent, body = mid(R.root, R.neckW);
    const pulse = 0.8 + 0.2 * Math.sin(P.st.cyc * TAU);
    P.back.push(() => {
      glow(P, body.x, body.y, 46, ac, 0.16 * pulse, false);
      glow(P, hc.x - 2, hc.y - 1, R.d.headR * 2.3, ac, 0.42 * pulse, false);
      if (L.head === 'mitre') {
        P.ctx.beginPath(); P.ctx.arc(hc.x - 3, hc.y - 6, R.d.headR * 1.55, 0, TAU);
        stroke(P, rgba(P.art.secondary, 0.75), 1.6);
      }
    });
  }
  if (L.cape) drawCape(P, L, R, mounted);
  if (L.quiver) drawQuiver(P, L, R);
  if (has(P, 'wings') && P.art.mount === 'none') drawBackWings(P, R);
  // far arm and what it holds behind the body
  if (L.twin) drawWeapon(P, P.art.weapon, R.hF, R.wF, L.weapon);
  drawArm(P, L, R.shFw, R.elbF, R.hF, true);
  if (!mounted) drawLeg(P, L, R.hipFw, R.kneeF, R.ankleF, true);
}

/** Layers in front: near leg, torso, head, shield/bow, near arm + weapon. */
export function paintHumanoidFront(P: P, B: HumanoidBuild, mounted: boolean): void {
  const L = B.look, R = B.rig;
  if (!mounted) {
    if (L.legs === 'robe') {
      drawFoot(P, L, R.ankleF, R.kneeF, true);
      drawFoot(P, L, R.ankleN, R.kneeN, false);
      drawRobeSkirt(P, L, R);
    } else {
      drawLeg(P, L, R.hipNw, R.kneeN, R.ankleN, false);
    }
  } else {
    drawRiderLeg(P, L, R);
  }
  drawTorso(P, L, R, mounted);
  drawHead(P, L, R);
  if (L.shield) {
    const c = add(R.hF, 2.5, 1.5);
    drawShield(P, c, R.lean * 0.5 + (R.wF || 0) * 0.15, {
      kind: L.shield, face: L.shieldFace, rim: L.shield === 'tower' ? shade(L.metal, -0.05) : L.metal, boss: L.trim, emblem: L.shield === 'tower' ? L.trim : P.art.secondary,
    }, L.shield === 'tower' ? 1.12 : 1.25);
  }
  if (P.art.weapon === 'bow') {
    drawBow(P, R.hF, R.wF, R.hN, R.draw, R.nocked, {
      recurve: L.recurve, wood: L.recurve ? '#6b4a2a' : '#9a7040', string: 'rgba(240,235,220,0.9)', grip: '#4a3020',
      leaf: L.recurve ? P.art.accent : undefined, fletch: L.recurve ? '#a8c060' : '#e8e0d0',
    });
    drawArm(P, L, R.shNw, R.elbN, R.hN, false);
    return;
  }
  if (!L.twin || P.art.weapon !== 'none') {
    drawWeapon(P, P.art.weapon, R.hN, R.wN, { ...L.weapon, glow: R.glow });
  }
  drawArm(P, L, R.shNw, R.elbN, R.hN, false);
  if (has(P, 'flaming')) {
    P.front.push(() => {
      const hc = R.headC;
      const lean = -0.45 - (P.st.pose === 'move' ? 0.3 : 0);
      fireBand(P, [add(R.shFw, 3, -3), add(R.shFw, -3, -2)], 8, 4, P.art.secondary, P.art.accent, '#fff0b0', lean, 2);
      fireBand(P, [add(R.shNw, 3.5, -3.5), add(R.shNw, -4, -2)], 10, 1, P.art.secondary, P.art.accent, '#fff0b0', lean, 2);
      fireBand(P, [add(hc, 4, -10), add(hc, -2, -10.5), add(hc, -7, -7)], 17, 7, P.art.secondary, P.art.accent, '#fff0b0', lean - 0.1, 3);
    });
  }
}

// ----- limbs ------------------------------------------------------------------------------------

function drawLeg(P: P, L: HumanLook, hip: Pt, knee: Pt, ankle: Pt, far: boolean): void {
  const b = L.bulk;
  const dk = far ? -0.16 : 0;
  if (L.legs === 'bones') {
    const bc = shade(L.bone, dk);
    const s = b / 1.2;
    boneLimb(P, hip, knee, 4.8 * s, bc);
    boneLimb(P, knee, ankle, 4.1 * s, bc);
    ell(P, knee.x + 1.2, knee.y - 0.4, 1.9 * s, 2.1 * s, shade(bc, 0.06), 0, { w: 0.6 }); // kneecap
    // bony foot: heel, arch and splayed toes
    const ctx = P.ctx;
    blobShape(P, [add(ankle, -2.6, -1.2), add(ankle, 1.6, -1.8), add(ankle, 5.4, 0.6), add(ankle, 8.4, 1.6), add(ankle, 8.6, 3.1), add(ankle, -2.8, 3.1)], bc, { tension: 0.4, w: 0.7 });
    if (P.detail > 0) for (let i = 0; i < 3; i++) {
      ctx.beginPath(); ctx.moveTo(ankle.x + 3 + i * 1.6, ankle.y + 0.6); ctx.lineTo(ankle.x + 4.4 + i * 1.6, ankle.y + 3);
      stroke(P, rgba(ol(bc), 0.7), 0.5);
    }
    return;
  }
  if (L.legs === 'plate') {
    const m = shade(L.metal, dk);
    limb(P, hip, knee, 10 * b, 8 * b, m, { hi: 0.45 });
    limb(P, knee, ankle, 8 * b, 6.2 * b, m, { hi: 0.45 });
    ell(P, knee.x + 0.8, knee.y, 4.2 * b, 3.6 * b, shade(m, 0.08), 0, { hi: 0.55 });
    drawBoot(P, ankle, knee, shade(L.metal, dk - 0.1), true, b);
    return;
  }
  const c = shade(L.legColor, dk);
  limb(P, hip, knee, 9.4 * b, 7.4 * b, c);
  limb(P, knee, ankle, 7.4 * b, 5.8 * b, c);
  drawBoot(P, ankle, knee, shade(L.boot, dk), false, b);
}

function drawBoot(P: P, ankle: Pt, knee: Pt, color: string, plate: boolean, b: number): void {
  const ctx = P.ctx;
  const shinA = Math.atan2(ankle.y - knee.y, ankle.x - knee.x) - Math.PI / 2;
  ctx.save();
  ctx.translate(ankle.x, ankle.y);
  ctx.rotate(shinA * 0.35);
  const pts = plate
    ? [pt(-3.4 * b, -4.5), pt(3 * b, -4.5), pt(3.6 * b, -0.5), pt(9.5 * b, 1.4), pt(9.5 * b, 3), pt(-3.6 * b, 3)]
    : [pt(-3.3 * b, -5.5), pt(3 * b, -5.5), pt(3.2 * b, -1.2), pt(8.6 * b, 0.6), pt(9.2 * b, 3), pt(-3.5 * b, 3)];
  blobShape(P, pts, color, { tension: 0.45, hi: plate ? 0.5 : 0.25 });
  if (!plate && P.detail > 0) {
    ctx.beginPath(); ctx.moveTo(-3.4 * b, -3.8); ctx.lineTo(3.2 * b, -3.8);
    stroke(P, rgba(shade(color, 0.35), 0.8), 0.8);
  }
  ctx.restore();
}

function drawFoot(P: P, L: HumanLook, ankle: Pt, knee: Pt, far: boolean): void {
  drawBoot(P, ankle, knee, shade(L.boot, far ? -0.15 : 0), false, 0.9);
}

function drawArm(P: P, L: HumanLook, sh: Pt, elb: Pt, hand: Pt, far: boolean): void {
  const b = L.bulk;
  const dk = far ? -0.16 : 0;
  const skin = shade(L.skin, dk);
  switch (L.arms) {
    case 'bones': {
      const bc = shade(L.bone, dk);
      const s = b / 1.2;
      boneLimb(P, sh, elb, 4.2 * s, bc);
      boneLimb(P, elb, hand, 3.6 * s, bc);
      // knuckly hand: palm plus three finger bones curled around the grip
      ell(P, hand.x, hand.y, 2.9 * s, 2.5 * s, bc, 0, { w: 0.7 });
      if (P.detail > 0) {
        const a = Math.atan2(hand.y - elb.y, hand.x - elb.x);
        for (let i = 0; i < 3; i++) {
          const f0 = along(along(hand, a, 1.6), a + Math.PI / 2, (i - 1) * 1.4);
          limb(P, f0, along(f0, a + 0.9, 2.6), 1.3, 1.1, bc, { w: 0.5 });
        }
      }
      if (P.def.id === 'bone_reaver') drawPauldron(P, L, sh, far, '#5b4d66');
      return;
    }
    case 'plate': {
      const m = shade(L.metal, dk);
      limb(P, sh, elb, 7 * b, 6 * b, m, { hi: 0.45 });
      limb(P, elb, hand, 6 * b, 5.2 * b, m, { hi: 0.45 });
      ell(P, elb.x, elb.y, 3.4 * b, 3 * b, shade(m, 0.06), 0, { hi: 0.55, w: 0.8 });
      ell(P, hand.x, hand.y, 3.5 * b, 3.1 * b, shade(m, -0.08), 0, { hi: 0.5, w: 0.8 });
      drawPauldron(P, L, sh, far, m);
      return;
    }
    case 'robe': {
      const c = shade(L.armColor, dk);
      limb(P, sh, elb, 7, 7, c);
      // bell sleeve
      const a = Math.atan2(hand.y - elb.y, hand.x - elb.x);
      const n = a + Math.PI / 2;
      const w0 = 3.6, w1 = 6;
      const cuff = along(hand, a, -2.5);
      const pts = [along(elb, n, w0), along(cuff, n, w1), along(cuff, n, -w1), along(elb, n, -w0)];
      blobShape(P, pts, c, { tension: 0.4 });
      P.ctx.beginPath(); P.ctx.moveTo(along(cuff, n, w1).x, along(cuff, n, w1).y); P.ctx.lineTo(along(cuff, n, -w1).x, along(cuff, n, -w1).y);
      stroke(P, L.trim, 1.6);
      ell(P, hand.x, hand.y, 3, 2.8, skin, 0, { w: 0.8 });
      return;
    }
    default: {
      const c = shade(L.armColor, dk);
      limb(P, sh, elb, 6.8 * b, 5.6 * b, c);
      limb(P, elb, hand, 5.6 * b, 4.6 * b, L.torso === 'leather' ? shade(L.armColor, dk - 0.12) : c);
      // bracer / cuff
      const a = Math.atan2(hand.y - elb.y, hand.x - elb.x);
      limb(P, along(hand, a, -5), along(hand, a, -2.2), 5.4, 5, shade(L.boot, dk + 0.1), { w: 0.7 });
      ell(P, hand.x, hand.y, 3.1, 2.9, skin, 0, { w: 0.8 });
    }
  }
}

function drawPauldron(P: P, L: HumanLook, sh: Pt, far: boolean, m: string): void {
  const b = L.bulk;
  const ctx = P.ctx;
  const c = shade(m, far ? -0.1 : 0.04);
  ctx.beginPath();
  ctx.ellipse(sh.x, sh.y - 0.5, 6.4 * b, 5 * b, -0.2, Math.PI * 0.95, Math.PI * 2.15);
  ctx.closePath();
  fillOl(P, c, radLit(P, sh.x, sh.y - 1, 6 * b, c, 0.55, -0.3), 0.9);
  if (P.detail > 0) {
    ctx.beginPath();
    ctx.ellipse(sh.x, sh.y + 0.8, 6 * b, 4.2 * b, -0.2, Math.PI * 1.0, Math.PI * 2.0);
    stroke(P, rgba(L.trim, 0.9), 0.9);
  }
}

function drawRiderLeg(P: P, L: HumanLook, R: BipedRig): void {
  // thigh forward along the flank, shin down to the stirrup
  const hip = add(R.root, -1, 1);
  const knee = add(R.root, 11, 9);
  const ankle = add(R.root, 7, 24);
  if (L.legs === 'bones') {
    limb(P, hip, knee, 3.4, 2.8, L.bone);
    limb(P, knee, ankle, 2.8, 2.4, L.bone);
    return;
  }
  const plate = L.legs === 'plate';
  const c = plate ? L.metal : L.legColor;
  limb(P, hip, knee, 10 * L.bulk, 8 * L.bulk, c, { hi: plate ? 0.45 : 0.3 });
  limb(P, knee, ankle, 8 * L.bulk, 6 * L.bulk, c, { hi: plate ? 0.45 : 0.3 });
  if (plate) ell(P, knee.x + 0.5, knee.y, 4 * L.bulk, 3.4 * L.bulk, shade(c, 0.08), 0, { hi: 0.55 });
  drawBoot(P, ankle, knee, plate ? shade(L.metal, -0.1) : L.boot, plate, L.bulk);
  // stirrup
  P.ctx.beginPath(); P.ctx.moveTo(ankle.x - 3, ankle.y + 3.5); P.ctx.lineTo(ankle.x + 5, ankle.y + 3.5);
  stroke(P, '#4a4a52', 1.6);
}

// ----- torso -----------------------------------------------------------------------------------

function drawTorso(P: P, L: HumanLook, R: BipedRig, mounted: boolean): void {
  const ctx = P.ctx;
  const b = L.bulk;
  ctx.save();
  ctx.translate(R.root.x, R.root.y);
  ctx.rotate(R.lean);
  const breath = 0;
  const body = [
    pt(-7.4 * b, 1), pt(-8.8 * b, -11), pt(-8 * b, -22), pt(-4.6 * b, -28.5), pt(2.5 * b, -30 - breath),
    pt(8.6 * b, -26.5), pt(10.2 * b, -16), pt(8.2 * b, -5), pt(7.2 * b, 1),
  ];
  switch (L.torso) {
    case 'bones': drawRibcage(P, L, mounted); break;
    case 'bonesplate': drawRibcage(P, L, mounted); drawDarkPlate(P, L); break;
    case 'plate': {
      // skirt of tassets under the plate
      if (!mounted) drawSkirt(P, L.tabard ?? L.metal, 13, b, L.trim, true);
      blobShape(P, body, L.metal, { hi: 0.5, lo: -0.4, radial: true });
      if (P.detail > 0) {
        ctx.beginPath(); ctx.moveTo(6 * b, -25); ctx.quadraticCurveTo(9.5 * b, -16, 6 * b, -6);
        stroke(P, rgba('#ffffff', 0.55), 1.2);
        for (let i = 0; i < 2; i++) {
          ctx.beginPath(); ctx.moveTo(-8 * b, -3 - i * 3.2); ctx.quadraticCurveTo(0, -1 - i * 3.2, 7.6 * b, -3.5 - i * 3.2);
          stroke(P, ol(L.metal), 0.7);
        }
      }
      if (L.tabard) drawTabard(P, L, b, mounted);
      break;
    }
    case 'robe': {
      blobShape(P, body, L.torsoColor, { hi: 0.3 });
      // stole / trim down the front
      ctx.beginPath(); ctx.moveTo(4.5 * b, -28); ctx.quadraticCurveTo(6.5 * b, -14, 4 * b, 1);
      stroke(P, ol(L.trim), 4.6);
      ctx.beginPath(); ctx.moveTo(4.5 * b, -28); ctx.quadraticCurveTo(6.5 * b, -14, 4 * b, 1);
      stroke(P, L.trim, 3.2);
      if (P.def.id === 'sunpriest' && P.detail > 0) {
        ell(P, 5.6 * b, -17, 2.2, 2.2, P.art.accent, 0, { w: 0.6, hi: 0.6 });
      }
      // rope belt
      ctx.beginPath(); ctx.moveTo(-8 * b, -6); ctx.quadraticCurveTo(0, -3.5, 8.4 * b, -6.5);
      stroke(P, ol(L.trim), 2.6);
      ctx.beginPath(); ctx.moveTo(-8 * b, -6); ctx.quadraticCurveTo(0, -3.5, 8.4 * b, -6.5);
      stroke(P, mix(L.trim, '#ffffff', 0.15), 1.4);
      break;
    }
    case 'leather': {
      if (!mounted) drawSkirt(P, shade(L.torsoColor, -0.08), 11, b, shade(L.torsoColor, -0.4), false);
      blobShape(P, body, L.torsoColor, { hi: 0.28 });
      if (P.detail > 0) {
        // laces and stitching
        ctx.beginPath(); ctx.moveTo(7.6 * b, -24); ctx.quadraticCurveTo(9 * b, -15, 7.2 * b, -6);
        stroke(P, rgba(shade(L.torsoColor, -0.5), 0.8), 0.8);
        for (let i = 0; i < 4; i++) {
          const y = -22 + i * 4.2;
          ctx.beginPath(); ctx.moveTo(6.2 * b, y); ctx.lineTo(8.8 * b, y + 1.2);
          stroke(P, rgba(shade(L.torsoColor, 0.45), 0.9), 0.6);
        }
      }
      drawBelt(P, L, b);
      // strap for quiver / baldric
      if (L.quiver) {
        ctx.beginPath(); ctx.moveTo(-5 * b, -27); ctx.lineTo(7.5 * b, -6);
        stroke(P, ol('#4a3020'), 3.2);
        ctx.beginPath(); ctx.moveTo(-5 * b, -27); ctx.lineTo(7.5 * b, -6);
        stroke(P, '#5e3e26', 2);
      }
      break;
    }
    default: {
      // padded gambeson / tunic
      if (!mounted) drawSkirt(P, L.torsoColor, 12, b, shade(L.torsoColor, -0.35), false);
      blobShape(P, body, L.torsoColor, { hi: 0.3 });
      if (P.detail > 0) {
        for (let i = 0; i < 3; i++) {
          const x = -4 + i * 4.4;
          ctx.beginPath(); ctx.moveTo(x * b, -26 + i); ctx.quadraticCurveTo((x + 1.5) * b, -14, x * b, -3);
          stroke(P, rgba(shade(L.torsoColor, -0.45), 0.55), 0.7);
        }
        // collar
        ctx.beginPath(); ctx.moveTo(-3.5 * b, -28.5); ctx.quadraticCurveTo(2.5 * b, -26, 8 * b, -27);
        stroke(P, rgba(shade(L.torsoColor, 0.4), 0.9), 1.2);
      }
      drawBelt(P, L, b);
    }
  }
  ctx.restore();
}

function drawSkirt(P: P, color: string, len: number, b: number, hem: string, plates: boolean): void {
  const ctx = P.ctx;
  const sway = P.st.pose === 'move' ? Math.sin(P.st.cyc * TAU * 2) * 0.8 : 0;
  const pts = [pt(-8 * b, -3), pt(8 * b, -3), pt(9 * b + sway, len * 0.7), pt(7.5 * b + sway, len), pt(-7.5 * b + sway, len), pt(-9 * b + sway, len * 0.7)];
  ctx.beginPath(); smoothPath(ctx, pts, true, 0.5);
  fillOl(P, color, vGrad(P, -3, len, color, 0.15, -0.4));
  if (P.detail > 0) {
    if (plates) {
      for (const x of [-3.5, 2]) {
        ctx.beginPath(); ctx.moveTo(x * b, 0); ctx.lineTo((x + 0.5) * b + sway, len - 0.5);
        stroke(P, ol(color), 0.6);
      }
    } else {
      ctx.beginPath(); ctx.moveTo(-7.5 * b + sway, len - 1); ctx.lineTo(7.5 * b + sway, len - 1);
      stroke(P, hem, 1);
    }
  }
}

function drawTabard(P: P, L: HumanLook, b: number, mounted: boolean): void {
  const ctx = P.ctx;
  const c = L.tabard!;
  const bottom = mounted ? 4 : 15;
  const sway = P.st.pose === 'move' ? Math.sin(P.st.cyc * TAU * 2) * 1.1 : 0;
  const pts = [pt(-1 * b, -27), pt(6.5 * b, -26.5), pt(8.6 * b, -14), pt(7.8 * b + sway, bottom), pt(0.5 * b + sway, bottom + 1), pt(-0.5 * b, -12)];
  ctx.beginPath(); smoothPath(ctx, pts, true, 0.35);
  fillOl(P, c, vGrad(P, -27, bottom, c, 0.25, -0.38), 0.9);
  ctx.beginPath(); smoothPath(ctx, pts, true, 0.35);
  stroke(P, rgba(L.trim, 0.9), 0.9);
  if (P.detail > 0) {
    // sun emblem
    ell(P, 4.4 * b, -16, 2.6, 2.6, L.trim, 0, { w: 0.6, hi: 0.5 });
  }
  drawBelt(P, L, b);
}

function drawBelt(P: P, L: HumanLook, b: number): void {
  const ctx = P.ctx;
  ctx.beginPath();
  ctx.moveTo(-8.2 * b, -5.5); ctx.quadraticCurveTo(0, -2.5, 8.4 * b, -5.8);
  ctx.lineTo(8.2 * b, -2.6); ctx.quadraticCurveTo(0, 0.6, -7.8 * b, -2.4); ctx.closePath();
  fillOl(P, '#4a3020', vGrad(P, -6, 0, '#5a3a24', 0.25, -0.3), 0.7);
  ell(P, 6.6 * b, -3.9, 1.8, 1.7, L.trim, 0, { w: 0.6, hi: 0.6 });
}

function drawRibcage(P: P, L: HumanLook, mounted: boolean): void {
  const ctx = P.ctx;
  const bone = L.bone;
  const ember = P.art.accent;
  const s = L.bulk / 1.2;
  // rags / tattered loincloth
  if (L.rags && !mounted) {
    const r = L.rags;
    const sway = P.st.pose === 'move' ? Math.sin(P.st.cyc * TAU * 2) * 1.2 : osc(P, 0.4) * 0.4;
    const pts = [pt(-8 * s, -3), pt(8 * s, -3.5), pt(8.6 * s + sway, 6), pt(6 + sway, 14), pt(3.6 + sway, 8.5), pt(1 + sway, 15.5), pt(-1.6 + sway, 9), pt(-4.6 + sway, 13.5), pt(-7.4 * s + sway, 7)];
    ctx.beginPath(); poly(ctx, pts);
    fillOl(P, r, vGrad(P, -3, 15, r, 0.22, -0.4), 0.8);
    if (P.detail > 0) {
      ctx.beginPath(); ctx.moveTo(-2, -1); ctx.lineTo(-1 + sway, 10); ctx.moveTo(4, -1); ctx.lineTo(4.6 + sway, 11);
      stroke(P, rgba(shade(r, -0.5), 0.6), 0.7);
    }
  }
  // dark chest cavity with a smoldering cinder heart, so the ribcage reads as a volume
  const cav = [pt(-5 * s, -28), pt(4 * s, -29), pt(9.2 * s, -24), pt(9.6 * s, -14), pt(5 * s, -8.5), pt(-3.5 * s, -9), pt(-6.2 * s, -16)];
  ctx.beginPath(); smoothPath(ctx, cav, true, 0.9);
  const cg = ctx.createRadialGradient(2 * s, -17, 0.5, 2 * s, -17, 12 * s);
  cg.addColorStop(0, mix(ember, '#fff0c0', 0.35));
  cg.addColorStop(0.28, mix(ember, '#2a0c06', 0.25));
  cg.addColorStop(0.7, mix(bone, '#140a10', 0.84));
  cg.addColorStop(1, mix(bone, '#140a10', 0.9));
  ctx.fillStyle = cg; ctx.fill();
  // pelvis
  blobShape(P, [pt(-6.5 * s, -5), pt(-2, -6.5), pt(6.5 * s, -5.5), pt(7 * s, -0.5), pt(2, 2.6), pt(-1.5, 1.6), pt(-7 * s, -0.5)], bone, { w: 0.8, tension: 0.7 });
  if (P.detail > 0) { ctx.beginPath(); ctx.ellipse(1.6, -2.2, 1.6 * s, 1.3, 0, 0, TAU); ctx.fillStyle = rgba(mix(bone, '#140a10', 0.8), 0.9); ctx.fill(); }
  // spine (segmented)
  ctx.beginPath(); ctx.moveTo(-3, -4); ctx.quadraticCurveTo(-6 * s, -16, -2.5, -29);
  stroke(P, ol(bone), 4.8);
  ctx.beginPath(); ctx.moveTo(-3, -4); ctx.quadraticCurveTo(-6 * s, -16, -2.5, -29);
  stroke(P, bone, 3.2);
  if (P.detail > 0) for (let i = 0; i < 6; i++) {
    const u = (i + 0.5) / 6;
    const x = (1 - u) * (1 - u) * -3 + 2 * (1 - u) * u * (-6 * s) + u * u * -2.5, y = -4 - 25 * u;
    ctx.beginPath(); ctx.moveTo(x - 1.4, y); ctx.lineTo(x + 1.4, y + 0.3);
    stroke(P, rgba(ol(bone), 0.6), 0.5);
  }
  // ribs: thick arcs with a lit upper edge
  for (let i = 0; i < 5; i++) {
    const y = -26 + i * 3.7;
    const w = (8.6 - Math.abs(i - 1.5) * 0.95) * s;
    const path = () => { ctx.beginPath(); ctx.moveTo(-4.6, y); ctx.quadraticCurveTo(w * 0.9, y - 2.6, w, y + 2.4); };
    path(); stroke(P, ol(bone), 3.8);
    path(); stroke(P, bone, 2.4);
    if (P.detail > 0) { ctx.beginPath(); ctx.moveTo(-3, y - 0.7); ctx.quadraticCurveTo(w * 0.8, y - 3.1, w - 0.6, y + 1.2); stroke(P, rgba(shade(bone, 0.4), 0.6), 0.6); }
  }
  // sternum
  ctx.beginPath(); ctx.moveTo(7.2 * s, -26.5); ctx.lineTo(8 * s, -15);
  stroke(P, ol(bone), 3.4); ctx.beginPath(); ctx.moveTo(7.2 * s, -26.5); ctx.lineTo(8 * s, -15); stroke(P, bone, 2);
  // clavicle
  ctx.beginPath(); ctx.moveTo(-5, -28); ctx.lineTo(7.5 * s, -27.5);
  stroke(P, ol(bone), 3.6); ctx.beginPath(); ctx.moveTo(-5, -28); ctx.lineTo(7.5 * s, -27.5); stroke(P, bone, 2.2);
  // cinders: glowing heart, hairline cracks of fire, embers drifting up
  const st = P.st;
  P.front.push(() => {
    const pulse = 0.85 + 0.15 * osc(P, 1.3);
    glow(P, 2 * s, -17, 13 * s, ember, 0.42 * pulse);
    glow(P, 2 * s, -17, 4.5 * s, '#fff0c0', 0.5 * pulse);
    if (P.detail > 0) {
      const c2 = P.ctx;
      c2.save();
      c2.globalCompositeOperation = 'lighter';
      c2.strokeStyle = rgba(ember, 0.75);
      c2.lineWidth = P.lw * 0.8;
      c2.beginPath(); c2.moveTo(-4.2, -21); c2.lineTo(-2.2, -19.4); c2.lineTo(-3, -17.5);
      c2.moveTo(5.5 * s, -12.6); c2.lineTo(7, -11.2);
      c2.stroke();
      c2.restore();
    }
    if (st.pose !== 'dead') for (let i = 0; i < 4; i++) {
      const ph = frac(st.cyc * (st.loop > 0 ? 1 : 0) + st.k * 0.7 + i / 4 + hashf(i) * 0.1);
      const ex = 2 * s + Math.sin(i * 2.4 + ph * 5) * 5 * s - ph * 3, ey = -20 - ph * 34;
      glow(P, ex, ey, 2.2 * (1 - ph) + 0.6, ember, 0.85 * (1 - ph));
    }
  });
}

const hashf = (i: number): number => { const x = Math.sin(i * 127.1 + 311.7) * 43758.5453; return x - Math.floor(x); };
const frac = (v: number): number => v - Math.floor(v);

function drawDarkPlate(P: P, L: HumanLook): void {
  const m = L.metal;
  const ctx = P.ctx;
  // breastplate covering the upper chest only (ribs show below)
  blobShape(P, [pt(-6.5, -29), pt(3, -30.5), pt(9.6, -26), pt(10.4, -18), pt(4, -14.5), pt(-5, -17)], m, { hi: 0.4, radial: true });
  if (P.detail > 0) {
    ctx.beginPath(); ctx.moveTo(6, -27); ctx.quadraticCurveTo(9, -22, 7, -17);
    stroke(P, rgba('#ffffff', 0.35), 1);
    // rivets
    for (const [x, y] of [[-3, -27], [2, -28], [7, -25]] as const) {
      ell(P, x, y, 0.9, 0.9, shade(m, 0.4), 0, { w: 0 });
    }
  }
  // belt with skull buckle
  ctx.beginPath(); ctx.moveTo(-7, -5); ctx.quadraticCurveTo(0, -3, 7.5, -5.5);
  stroke(P, ol('#3a2a2a'), 3.4); ctx.beginPath(); ctx.moveTo(-7, -5); ctx.quadraticCurveTo(0, -3, 7.5, -5.5); stroke(P, '#3a2a2a', 2.2);
}

function drawRobeSkirt(P: P, L: HumanLook, R: BipedRig): void {
  const ctx = P.ctx;
  const c = L.torsoColor;
  const w0 = R.root;
  const waistY = w0.y + 1;
  const fn = R.ankleN, ff = R.ankleF;
  const front = Math.max(fn.x, ff.x) + 8;
  const back = Math.min(fn.x, ff.x) - 9;
  const hem = -2;
  const sway = P.st.pose === 'move' ? Math.sin(P.st.cyc * TAU * 2) * 1.5 : Math.sin(P.st.cyc * TAU) * 0.5;
  const pts = [
    pt(w0.x - 8, waistY - 4), pt(w0.x + 8.5, waistY - 4.5), pt(front - 1 + sway * 0.5, waistY + 22),
    pt(front + 1 + sway, hem - 1), pt(w0.x + sway, hem + 0.6), pt(back - 1 + sway, hem - 1), pt(back + 1, waistY + 20),
  ];
  ctx.beginPath(); smoothPath(ctx, pts, true, 0.55);
  fillOl(P, c, litGrad(P, w0.x, (waistY + hem) / 2, 24, c, 0.3, -0.36));
  if (P.detail > 0) {
    // folds
    for (let i = 0; i < 4; i++) {
      const x = back + 4 + i * ((front - back - 8) / 3);
      ctx.beginPath(); ctx.moveTo(w0.x + (x - w0.x) * 0.3, waistY + 2); ctx.quadraticCurveTo(x - 1, waistY + 18, x + sway * 0.6, hem - 2);
      stroke(P, rgba(shade(c, -0.45), 0.5), 0.9);
    }
    // hem trim
    ctx.beginPath(); ctx.moveTo(back + sway, hem - 1.8); ctx.quadraticCurveTo(w0.x + sway, hem + 0.4, front + sway, hem - 2.2);
    stroke(P, L.trim, 2.2);
  }
}

// ----- capes, quivers, wings ----------------------------------------------------------------------

function drawCape(P: P, L: HumanLook, R: BipedRig, mounted: boolean): void {
  const c = L.cape!;
  const sh = mid(R.shNw, R.shFw);
  const moving = P.st.pose === 'move' ? 1 : 0;
  const flow = moving * 7 + Math.sin(P.st.cyc * TAU) * 1.2;
  const len = mounted ? 34 : 40;
  const top0 = add(sh, -9, -1), top1 = add(sh, 4, -2);
  const bot = add(R.root, -10 - flow, len - 30);
  const tattered = L.torso === 'bones' || L.torso === 'bonesplate';
  if (tattered) {
    // ragged shroud: torn strips along the hem
    const hemL = add(bot, -5, -1), hemR = add(R.root, 0, len - 34);
    const pts: Pt[] = [top1, top0, add(R.root, -13 - flow * 0.6, -8)];
    const n = 5;
    for (let i = 0; i <= n; i++) {
      const u = i / n;
      const p = { x: hemL.x + (hemR.x - hemL.x) * u, y: hemL.y + (hemR.y - hemL.y) * u };
      pts.push(add(p, 0, i % 2 ? -5 - (i % 3) : 1.5 + osc(P, 0.6, i) * 0.8));
    }
    pts.push(add(R.root, -1, -6));
    P.ctx.beginPath(); poly(P.ctx, pts);
    fillOl(P, c, vGrad(P, top0.y, bot.y, shade(c, -0.12), 0.2, -0.45), 0.8);
    return;
  }
  const pts = [top1, top0, add(R.root, -13 - flow * 0.6, -8), add(bot, -4, 0), add(bot, 5, 2), add(R.root, -2, -2)];
  P.ctx.beginPath(); smoothPath(P.ctx, pts, true, 0.7);
  fillOl(P, c, vGrad(P, top0.y, bot.y, shade(c, -0.12), 0.2, -0.4));
  if (P.detail > 0) {
    P.ctx.beginPath(); P.ctx.moveTo(add(sh, -5, 2).x, add(sh, -5, 2).y); P.ctx.quadraticCurveTo(add(R.root, -11 - flow * 0.5, -4).x, add(R.root, -11 - flow * 0.5, -4).y, add(bot, -1, 1).x, add(bot, -1, 1).y);
    stroke(P, rgba(shade(c, -0.5), 0.6), 0.9);
  }
}

function drawQuiver(P: P, L: HumanLook, R: BipedRig): void {
  const ctx = P.ctx;
  ctx.save();
  ctx.translate(R.root.x, R.root.y);
  ctx.rotate(R.lean - 0.55);
  const leather = L.recurve ? '#5e4a2a' : '#6e4a2c';
  const fl = L.recurve ? '#b8d070' : '#e6ddca';
  // arrow shafts + small fletchings peeking over the shoulder
  for (let i = 0; i < 3; i++) {
    const x = -6.5 + i * 2.2;
    const top = -36 - (i === 1 ? 2 : 0);
    ctx.beginPath(); ctx.moveTo(x, -28); ctx.lineTo(x, top);
    stroke(P, '#3a2a1a', 1.3);
    polyShape(P, [pt(x, top - 1), pt(x - 1.6, top + 3.5), pt(x, top + 2.5), pt(x + 1.6, top + 3.5)], i === 1 ? '#c0392b' : fl, { w: 0.5 });
  }
  blobShape(P, [pt(-9.5, -30), pt(-1.5, -30.5), pt(-1, -9), pt(-8.6, -8.5)], leather, { tension: 0.3, hi: 0.3 });
  if (P.detail > 0) {
    ctx.beginPath(); ctx.moveTo(-9.4, -27.5); ctx.lineTo(-1.4, -28);
    stroke(P, L.trim, 1.3);
    ctx.beginPath(); ctx.moveTo(-9, -12); ctx.lineTo(-1.2, -12.4);
    stroke(P, rgba(shade(leather, 0.4), 0.8), 0.8);
  }
  ctx.restore();
}

function drawBackWings(P: P, R: BipedRig): void {
  const c = '#f4f0e6';
  const base = add(mid(R.shNw, R.shFw), -6, 2);
  const flap = Math.sin(P.st.cyc * TAU) * 0.15;
  for (let i = 0; i < 2; i++) {
    const a = -2.2 + i * 0.35 + flap;
    const tip = along(base, a, 34);
    blobShape(P, [base, along(base, a - 0.4, 18), tip, along(tip, a + 2.4, 12), along(base, a + 0.9, 14)], shade(c, -i * 0.15), { tension: 0.6 });
  }
}

// ----- heads -------------------------------------------------------------------------------------

function drawHead(P: P, L: HumanLook, R: BipedRig): void {
  const ctx = P.ctx;
  const r = R.d.headR;
  ctx.save();
  ctx.translate(R.headC.x, R.headC.y);
  ctx.rotate(R.lean + R.headTilt);
  switch (L.head) {
    case 'skull': skull(P, L, r, false); break;
    case 'skullhelm': skull(P, L, r, true); break;
    case 'greathelm': greatHelm(P, L, r); break;
    case 'knight': knightHelm(P, L, r); break;
    case 'pyrehelm': pyreHelm(P, L, r); break;
    case 'deephood': deepHood(P, L, r); break;
    case 'mitre': face(P, L, r); mitre(P, L, r); break;
    case 'kettle': face(P, L, r); hair(P, L, r, true); kettle(P, L, r); break;
    case 'winged': face(P, L, r); wingedHelm(P, L, r); break;
    case 'hood': face(P, L, r); hood(P, L, r, P.art.secondary, false); break;
    case 'leafhood': face(P, L, r); hood(P, L, r, P.art.primary, true); break;
    case 'bandit': face(P, L, r, true); hood(P, L, r, P.art.secondary, false); break;
    case 'antler': face(P, L, r); antlerCap(P, L, r); break;
    default: face(P, L, r); hair(P, L, r, false);
  }
  ctx.restore();
}

function face(P: P, L: HumanLook, r: number, masked = false): void {
  const ctx = P.ctx;
  const skin = L.skin;
  // neck
  limb(P, pt(-1.5, r * 0.6), pt(-1, r * 1.25), 6, 6, shade(skin, -0.12), { w: 0.8 });
  // head shape (slightly egg shaped, jaw toward the front)
  blobShape(P, [pt(-r * 0.92, -r * 0.1), pt(-r * 0.6, -r * 0.82), pt(r * 0.2, -r * 1.0), pt(r * 0.86, -r * 0.5), pt(r * 0.98, r * 0.15), pt(r * 0.7, r * 0.82), pt(r * 0.05, r * 1.0), pt(-r * 0.68, r * 0.65)], skin, { radial: true, hi: 0.3, lo: -0.28 });
  // nose
  ctx.beginPath();
  ctx.moveTo(r * 0.82, -r * 0.18); ctx.quadraticCurveTo(r * 1.18, r * 0.22, r * 0.86, r * 0.34);
  fillOl(P, skin, shade(skin, 0.06), 0.8);
  // ear
  ell(P, -r * 0.16, r * 0.1, r * 0.17, r * 0.25, shade(skin, -0.08), 0, { w: 0.7 });
  // cheek
  if (P.detail > 0) {
    const g = ctx.createRadialGradient(r * 0.45, r * 0.35, 0, r * 0.45, r * 0.35, r * 0.35);
    g.addColorStop(0, 'rgba(225,110,90,0.32)'); g.addColorStop(1, 'rgba(225,110,90,0)');
    ctx.fillStyle = g; ctx.beginPath(); ctx.arc(r * 0.45, r * 0.35, r * 0.35, 0, TAU); ctx.fill();
  }
  // eye + brow
  ell(P, r * 0.52, -r * 0.08, r * 0.12, r * 0.16, '#2a1a12', 0, { w: 0 });
  if (P.detail > 0) { ctx.fillStyle = 'rgba(255,255,255,0.85)'; ctx.beginPath(); ctx.arc(r * 0.55, -r * 0.13, r * 0.045, 0, TAU); ctx.fill(); }
  ctx.beginPath(); ctx.moveTo(r * 0.3, -r * 0.33); ctx.lineTo(r * 0.72, -r * 0.3);
  stroke(P, shade(L.hair, -0.1), 1.1);
  if (masked) {
    // scarf over the lower face
    const sc = '#2e2622';
    blobShape(P, [pt(-r * 0.2, r * 0.1), pt(r * 0.9, r * 0.05), pt(r * 1.08, r * 0.45), pt(r * 0.8, r * 0.95), pt(-r * 0.1, r * 1.05), pt(-r * 0.4, r * 0.6)], sc, { tension: 0.5 });
    ctx.beginPath(); ctx.moveTo(r * 0.2, r * 0.45); ctx.lineTo(r * 0.85, r * 0.42);
    stroke(P, rgba('#000000', 0.25), 0.6);
    return;
  }
  // mouth
  ctx.beginPath(); ctx.moveTo(r * 0.52, r * 0.56); ctx.quadraticCurveTo(r * 0.64, r * 0.6, r * 0.76, r * 0.52);
  stroke(P, shade(skin, -0.45), 0.7);
  if (L.beard) {
    const bc = L.beard;
    blobShape(P, [pt(-r * 0.15, r * 0.25), pt(r * 0.35, r * 0.45), pt(r * 0.82, r * 0.42), pt(r * 0.88, r * 0.9), pt(r * 0.45, r * 1.55), pt(-r * 0.05, r * 1.15)], bc, { tension: 0.7, hi: 0.3 });
    ctx.beginPath(); ctx.moveTo(r * 0.45, r * 0.5); ctx.quadraticCurveTo(r * 0.7, r * 0.42, r * 0.92, r * 0.5);
    stroke(P, shade(bc, -0.25), 1.2);
  }
}

function hair(P: P, L: HumanLook, r: number, short: boolean): void {
  const h = L.hair;
  const pts = short
    ? [pt(-r * 0.95, r * 0.2), pt(-r * 0.9, -r * 0.55), pt(-r * 0.3, -r * 0.95), pt(r * 0.4, -r * 0.92), pt(r * 0.2, -r * 0.55), pt(-r * 0.3, -r * 0.35), pt(-r * 0.5, r * 0.25)]
    : [pt(-r * 1.0, r * 0.5), pt(-r * 1.0, -r * 0.6), pt(-r * 0.2, -r * 1.12), pt(r * 0.75, -r * 0.75), pt(r * 0.55, -r * 0.45), pt(-r * 0.1, -r * 0.45), pt(-r * 0.45, r * 0.05), pt(-r * 0.55, r * 0.6)];
  blobShape(P, pts, h, { tension: 0.8, hi: 0.3 });
}

function kettle(P: P, L: HumanLook, r: number): void {
  const m = L.metal;
  const ctx = P.ctx;
  // brim
  ctx.beginPath(); ctx.ellipse(r * 0.05, -r * 0.3, r * 1.42, r * 0.36, -0.1, 0, TAU);
  fillOl(P, m, litGrad(P, 0, -r * 0.3, r * 1.4, m, 0.45, -0.35));
  // dome
  ctx.beginPath();
  ctx.moveTo(-r * 0.92, -r * 0.3);
  ctx.bezierCurveTo(-r * 0.9, -r * 1.45, r * 0.95, -r * 1.5, r * 0.98, -r * 0.42);
  ctx.quadraticCurveTo(0, -r * 0.18, -r * 0.92, -r * 0.3);
  fillOl(P, m, radLit(P, 0, -r * 0.8, r, m, 0.5, -0.35));
  if (P.detail > 0) {
    ctx.beginPath(); ctx.moveTo(-r * 0.88, -r * 0.5); ctx.quadraticCurveTo(0, -r * 0.33, r * 0.95, -r * 0.6);
    stroke(P, L.trim, 1.2);
    ctx.beginPath(); ctx.arc(-r * 0.25, -r * 0.98, r * 0.18, 0, TAU);
    ctx.fillStyle = rgba('#ffffff', 0.55); ctx.fill();
  }
}

function greatHelm(P: P, L: HumanLook, r: number): void {
  const ctx = P.ctx;
  const m = L.metal;
  limb(P, pt(-1.5, r * 0.6), pt(-1, r * 1.25), 7, 7, shade(m, -0.2), { w: 0.8 });
  if (L.plume) crest(P, r, L.plume, -r * 1.05);
  const pts = [pt(-r * 0.98, r * 0.85), pt(-r * 1.02, -r * 0.6), pt(-r * 0.5, -r * 1.12), pt(r * 0.4, -r * 1.15), pt(r * 1.02, -r * 0.62), pt(r * 1.05, r * 0.85), pt(0, r * 1.05)];
  blobShape(P, pts, m, { tension: 0.45, hi: 0.5, lo: -0.4, radial: true });
  // visor slit + breaths
  ctx.beginPath(); ctx.moveTo(r * 0.1, -r * 0.12); ctx.lineTo(r * 1.0, -r * 0.18);
  stroke(P, '#1a1418', 2.2);
  if (P.detail > 0) {
    for (let i = 0; i < 3; i++) { ctx.fillStyle = '#1a1418'; ctx.beginPath(); ctx.arc(r * (0.55 + i * 0.16), r * 0.38, r * 0.05, 0, TAU); ctx.fill(); }
  }
  // gold cross trim
  ctx.beginPath(); ctx.moveTo(r * 0.62, -r * 1.05); ctx.lineTo(r * 0.66, r * 0.92);
  stroke(P, ol(L.trim), 2.4); ctx.beginPath(); ctx.moveTo(r * 0.62, -r * 1.05); ctx.lineTo(r * 0.66, r * 0.92); stroke(P, L.trim, 1.4);
  ctx.beginPath(); ctx.moveTo(-r * 0.95, -r * 0.35); ctx.quadraticCurveTo(0, -r * 0.42, r * 1.0, -r * 0.4);
  stroke(P, rgba(L.trim, 0.85), 1);
}

/** Flowing horsehair crest sweeping back from the top of a helm. */
function crest(P: P, r: number, color: string, topY: number): void {
  const ctx = P.ctx;
  const sw = osc(P, 0.5) * 0.08 + (P.st.pose === 'move' ? 0.25 : 0);
  ctx.save();
  ctx.translate(r * 0.05, topY);
  ctx.rotate(-sw);
  const pts = [pt(r * 0.35, r * 0.1), pt(r * 0.1, -r * 0.45), pt(-r * 0.7, -r * 0.62), pt(-r * 1.55, -r * 0.25), pt(-r * 2.1, r * 0.55), pt(-r * 1.6, r * 0.35), pt(-r * 0.9, r * 0.12)];
  blobShape(P, pts, color, { tension: 0.8, hi: 0.35 });
  if (P.detail > 0) {
    for (let i = 0; i < 3; i++) {
      ctx.beginPath(); ctx.moveTo(r * 0.05 - i * r * 0.2, -r * 0.3 + i * r * 0.12); ctx.quadraticCurveTo(-r * 0.9, -r * 0.45 + i * r * 0.18, -r * 1.75 + i * r * 0.15, r * 0.35);
      stroke(P, rgba(shade(color, i === 0 ? 0.45 : -0.4), 0.6), 0.7);
    }
  }
  // crest holder
  limb(P, pt(r * 0.25, r * 0.15), pt(-r * 0.25, r * 0.05), 3, 3, '#c9a24a', { w: 0.6 });
  ctx.restore();
}

function knightHelm(P: P, L: HumanLook, r: number): void {
  const ctx = P.ctx;
  const m = L.metal;
  limb(P, pt(-1.5, r * 0.6), pt(-1, r * 1.25), 7, 7, shade(m, -0.2), { w: 0.8 });
  if (L.plume) crest(P, r, L.plume, -r * 1.0);
  // rounded skull with pointed visor
  blobShape(P, [pt(-r * 0.95, r * 0.75), pt(-r * 1.0, -r * 0.5), pt(-r * 0.3, -r * 1.12), pt(r * 0.55, -r * 0.98), pt(r * 0.95, -r * 0.35), pt(r * 1.55, r * 0.15), pt(r * 0.95, r * 0.6), pt(r * 0.6, r * 0.95), pt(-r * 0.2, r * 1.0)], m, { tension: 0.55, hi: 0.5, lo: -0.4, radial: true });
  ctx.beginPath(); ctx.moveTo(r * 0.25, -r * 0.18); ctx.lineTo(r * 1.15, -r * 0.05);
  stroke(P, '#1a1418', 1.8);
  if (P.detail > 0) {
    ctx.beginPath(); ctx.moveTo(r * 0.3, -r * 0.6); ctx.quadraticCurveTo(r * 1.0, -r * 0.3, r * 1.45, r * 0.15);
    stroke(P, rgba('#ffffff', 0.5), 0.9);
    ctx.beginPath(); ctx.moveTo(-r * 0.95, r * 0.2); ctx.quadraticCurveTo(0, r * 0.05, r * 0.85, r * 0.62);
    stroke(P, rgba(L.trim, 0.9), 0.9);
  }
}

function wingedHelm(P: P, L: HumanLook, r: number): void {
  const ctx = P.ctx;
  const m = L.metal;
  // feather wing on the side
  const flap = osc(P, 0.8) * 0.05;
  for (let i = 0; i < 4; i++) {
    const a = -2.35 + i * 0.22 + flap;
    const base = pt(-r * 0.35, -r * 0.45);
    const len = r * (1.9 - i * 0.28);
    const tip = along(base, a, len);
    blobShape(P, [base, along(base, a - 0.22, len * 0.6), tip, along(base, a + 0.2, len * 0.55)], i === 0 ? '#fffaf0' : shade('#f2ead8', -i * 0.06), { tension: 0.6, w: 0.7 });
  }
  blobShape(P, [pt(-r * 0.98, r * 0.45), pt(-r * 0.95, -r * 0.55), pt(-r * 0.2, -r * 1.1), pt(r * 0.7, -r * 0.88), pt(r * 1.02, -r * 0.3), pt(r * 0.8, -r * 0.22), pt(r * 0.2, -r * 0.25), pt(-r * 0.1, r * 0.5)], m, { tension: 0.55, hi: 0.5, radial: true });
  // nasal guard
  limb(P, pt(r * 0.78, -r * 0.35), pt(r * 0.86, r * 0.25), 2.2, 1.6, m, { w: 0.7 });
  ctx.beginPath(); ctx.moveTo(-r * 0.92, -r * 0.3); ctx.quadraticCurveTo(0, -r * 0.4, r * 0.95, -r * 0.3);
  stroke(P, L.trim, 1.3);
}

function pyreHelm(P: P, L: HumanLook, r: number): void {
  const ctx = P.ctx;
  const m = L.metal;
  limb(P, pt(-1.5, r * 0.6), pt(-1, r * 1.25), 7, 7, shade(m, -0.2), { w: 0.8 });
  blobShape(P, [pt(-r * 1.0, r * 0.85), pt(-r * 1.05, -r * 0.55), pt(-r * 0.45, -r * 1.15), pt(r * 0.5, -r * 1.12), pt(r * 1.05, -r * 0.55), pt(r * 1.12, r * 0.4), pt(r * 0.7, r * 1.05), pt(-r * 0.3, r * 1.05)], m, { tension: 0.45, hi: 0.4, lo: -0.45, radial: true });
  // horns / spikes on the crest
  polyShape(P, [pt(-r * 0.4, -r * 1.05), pt(-r * 0.9, -r * 1.75), pt(-r * 0.05, -r * 1.12)], shade(m, 0.15), { w: 0.8 });
  // glowing visor slit
  const ac = L.eye;
  ctx.beginPath(); ctx.moveTo(r * 0.15, -r * 0.15); ctx.lineTo(r * 1.08, -r * 0.2);
  stroke(P, '#1a0f0a', 2.6);
  ctx.beginPath(); ctx.moveTo(r * 0.25, -r * 0.15); ctx.lineTo(r * 1.0, -r * 0.2);
  stroke(P, mix(ac, '#ffffff', 0.3), 1.1);
  const ex = r * 0.6, ey = -r * 0.17;
  P.front.push(() => glow(P, ex, ey, r * 1.2, ac, 0.55));
  if (P.detail > 0) {
    ctx.beginPath(); ctx.moveTo(-r * 1.0, r * 0.3); ctx.quadraticCurveTo(0, r * 0.15, r * 1.08, r * 0.4);
    stroke(P, rgba(L.trim, 0.9), 0.9);
  }
  void ex;
}

function hood(P: P, _L: HumanLook, r: number, color: string, leafy: boolean): void {
  const ctx = P.ctx;
  // shadow cast by the hood on the face
  ctx.save();
  ctx.beginPath(); ctx.ellipse(r * 0.18, -r * 0.05, r * 0.5, r * 1.1, 0.12, 0, TAU);
  const sg = ctx.createLinearGradient(r * 0.05, 0, r * 0.75, 0);
  sg.addColorStop(0, rgba('#1a0c06', 0.5)); sg.addColorStop(1, rgba('#1a0c06', 0));
  ctx.fillStyle = sg; ctx.fill();
  ctx.restore();
  const tip = leafy ? pt(-r * 2.0, -r * 0.05) : pt(-r * 1.6, -r * 0.3);
  const pts = [
    pt(r * 0.55, -r * 1.02), pt(r * 0.66, -r * 0.74), pt(r * 0.3, -r * 0.46), pt(r * 0.12, r * 0.12), pt(r * 0.3, r * 0.72),
    pt(r * 0.66, r * 1.12), pt(r * 0.55, r * 1.58), pt(-r * 0.9, r * 1.62), pt(-r * 1.3, r * 0.6), tip, pt(-r * 0.75, -r * 1.18), pt(r * 0.05, -r * 1.34),
  ];
  ctx.beginPath(); smoothPath(ctx, pts, true, 0.7);
  fillOl(P, color, radLit(P, -r * 0.35, -r * 0.25, r * 1.5, color, 0.3, -0.4));
  if (P.detail > 0) {
    // fold lines
    ctx.beginPath(); ctx.moveTo(-r * 0.2, -r * 1.1); ctx.quadraticCurveTo(-r * 0.75, -r * 0.2, -r * 0.55, r * 1.3);
    stroke(P, rgba(shade(color, -0.5), 0.5), 0.9);
    ctx.beginPath(); ctx.moveTo(-r * 1.1, -r * 0.45); ctx.quadraticCurveTo(-r * 0.9, r * 0.5, -r * 1.0, r * 1.4);
    stroke(P, rgba(shade(color, -0.5), 0.4), 0.8);
  }
  if (leafy && P.detail > 0) {
    const lc = P.art.accent;
    for (let i = 0; i < 6; i++) {
      const u = i / 5;
      const p = pt(-r * 0.9 + u * r * 1.4, r * 1.45 + Math.sin(u * 3) * r * 0.08);
      leaf(P, p, Math.PI / 2 + (u - 0.5) * 0.8, r * 0.55, shade(i % 2 ? color : lc, i % 2 ? 0.15 : -0.15), 0.8);
    }
    leaf(P, tip, Math.PI + 0.3, r * 0.6, shade(color, 0.1), 0.8);
  }
  // opening rim
  ctx.beginPath(); ctx.moveTo(r * 0.55, -r * 1.02); ctx.quadraticCurveTo(r * 0.75, -r * 0.7, r * 0.3, -r * 0.46);
  ctx.quadraticCurveTo(r * 0.02, r * 0.15, r * 0.3, r * 0.72); ctx.quadraticCurveTo(r * 0.5, r * 1.0, r * 0.66, r * 1.12);
  stroke(P, shade(color, 0.32), 1.3);
}

function deepHood(P: P, L: HumanLook, r: number): void {
  const ctx = P.ctx;
  const c = P.art.secondary === L.trim ? P.art.primary : P.art.primary;
  const pts = [pt(r * 0.95, -r * 0.6), pt(r * 1.15, r * 0.2), pt(r * 0.85, r * 1.1), pt(-r * 0.5, r * 1.45), pt(-r * 1.25, r * 0.6), pt(-r * 1.55, -r * 0.6), pt(-r * 0.8, -r * 1.25), pt(r * 0.2, -r * 1.3)];
  blobShape(P, pts, shade(c, 0.15), { tension: 0.8, radial: true });
  // dark void
  ctx.beginPath(); ctx.ellipse(r * 0.45, r * 0.1, r * 0.55, r * 0.85, 0.05, 0, TAU);
  const g = ctx.createRadialGradient(r * 0.5, r * 0.1, 0, r * 0.45, r * 0.1, r * 0.9);
  g.addColorStop(0, '#05030a'); g.addColorStop(1, '#140c1c');
  ctx.fillStyle = g; ctx.fill();
  ctx.beginPath(); ctx.ellipse(r * 0.45, r * 0.1, r * 0.55, r * 0.85, 0.05, -1.6, 1.7);
  stroke(P, shade(c, 0.4), 1);
  eyeGlow(P, r * 0.35, -r * 0.05, r * 0.11, L.eye);
  eyeGlow(P, r * 0.72, -r * 0.08, r * 0.1, L.eye);
}

function mitre(P: P, L: HumanLook, r: number): void {
  const ctx = P.ctx;
  const c = P.art.primary, g = L.trim;
  const pts = [pt(-r * 0.85, -r * 0.4), pt(-r * 0.75, -r * 1.3), pt(-r * 0.1, -r * 2.25), pt(r * 0.7, -r * 1.35), pt(r * 0.9, -r * 0.45)];
  ctx.beginPath(); smoothPath(ctx, pts, false, 0.55); ctx.quadraticCurveTo(0, -r * 0.28, -r * 0.85, -r * 0.4);
  fillOl(P, c, radLit(P, 0, -r * 1.2, r * 1.2, c, 0.3, -0.25));
  ctx.beginPath(); ctx.moveTo(-r * 0.85, -r * 0.55); ctx.quadraticCurveTo(0, -r * 0.42, r * 0.9, -r * 0.62);
  stroke(P, ol(g), 3.4); ctx.beginPath(); ctx.moveTo(-r * 0.85, -r * 0.55); ctx.quadraticCurveTo(0, -r * 0.42, r * 0.9, -r * 0.62); stroke(P, g, 2.2);
  ctx.beginPath(); ctx.moveTo(-r * 0.05, -r * 0.5); ctx.lineTo(-r * 0.1, -r * 2.15);
  stroke(P, g, 1.6);
  const sx = r * 0.3, sy = -r * 1.25;
  ell(P, sx, sy, r * 0.28, r * 0.28, g, 0, { w: 0.6, hi: 0.6 });
  P.front.push(() => glow(P, sx, sy, r * 0.9, P.art.accent, 0.45));
}

function antlerCap(P: P, L: HumanLook, r: number): void {
  const ctx = P.ctx;
  const ac = P.art.accent;
  // antlers
  for (const side of [0, 1]) {
    const base = pt(-r * 0.1 + side * r * 0.5, -r * 0.9);
    const dk = side === 0 ? -0.12 : 0;
    const main = [base, pt(base.x - r * 0.2, base.y - r * 0.8), pt(base.x - r * 0.75, base.y - r * 1.5)];
    ctx.beginPath(); smoothPath(ctx, main, false);
    stroke(P, ol(ac), 2.8); ctx.beginPath(); smoothPath(ctx, main, false); stroke(P, shade(ac, dk), 1.7);
    for (const [u, a] of [[0.45, -1.1], [0.8, -0.4]] as const) {
      const p0 = pt(base.x - r * 0.25 * u * 2, base.y - r * 1.4 * u);
      const p1 = along(p0, a, r * 0.6);
      ctx.beginPath(); ctx.moveTo(p0.x, p0.y); ctx.lineTo(p1.x, p1.y); stroke(P, ol(ac), 2.4);
      ctx.beginPath(); ctx.moveTo(p0.x, p0.y); ctx.lineTo(p1.x, p1.y); stroke(P, shade(ac, dk), 1.4);
    }
  }
  // fur cap
  const cap = '#6a4a30';
  blobShape(P, [pt(-r * 1.0, -r * 0.15), pt(-r * 0.85, -r * 0.85), pt(0, -r * 1.12), pt(r * 0.8, -r * 0.75), pt(r * 0.95, -r * 0.35), pt(0, -r * 0.4)], cap, { tension: 0.7 });
  if (P.detail > 0) {
    ctx.beginPath(); ctx.moveTo(-r * 0.95, -r * 0.3); ctx.quadraticCurveTo(0, -r * 0.5, r * 0.95, -r * 0.42);
    stroke(P, rgba(shade(cap, 0.4), 0.8), 1.2);
  }
  // braid
  limb(P, pt(-r * 0.9, r * 0.1), pt(-r * 1.05, r * 1.2), 3, 2.2, L.hair, { w: 0.7 });
}

function skull(P: P, L: HumanLook, r: number, helm: boolean): void {
  const ctx = P.ctx;
  const bone = L.bone;
  // jaw (slightly open, animated)
  const jaw = P.st.pose === 'attack' ? 0.18 : 0.06 + osc(P, 0.4) * 0.03;
  ctx.save();
  ctx.translate(-r * 0.2, r * 0.3);
  ctx.rotate(jaw);
  blobShape(P, [pt(-r * 0.2, 0), pt(r * 0.95, r * 0.05), pt(r * 0.9, r * 0.6), pt(r * 0.2, r * 0.75), pt(-r * 0.3, r * 0.45)], shade(bone, -0.06), { tension: 0.4, w: 0.8 });
  if (P.detail > 0) for (let i = 0; i < 4; i++) { ctx.beginPath(); ctx.moveTo(r * (0.35 + i * 0.15), r * 0.05); ctx.lineTo(r * (0.35 + i * 0.15), r * 0.22); stroke(P, ol(bone), 0.5); }
  ctx.restore();
  // cranium
  blobShape(P, [pt(-r * 0.95, 0), pt(-r * 0.75, -r * 0.8), pt(r * 0.1, -r * 1.05), pt(r * 0.85, -r * 0.6), pt(r * 1.0, r * 0.05), pt(r * 0.85, r * 0.42), pt(r * 0.2, r * 0.45), pt(-r * 0.5, r * 0.55)], bone, { radial: true, tension: 0.8 });
  // teeth row
  if (P.detail > 0) {
    ctx.beginPath(); ctx.moveTo(r * 0.3, r * 0.4); ctx.lineTo(r * 0.92, r * 0.36);
    stroke(P, ol(bone), 0.6);
    for (let i = 0; i < 4; i++) { ctx.beginPath(); ctx.moveTo(r * (0.38 + i * 0.15), r * 0.26); ctx.lineTo(r * (0.38 + i * 0.15), r * 0.42); stroke(P, ol(bone), 0.45); }
  }
  // eye socket + nasal cavity
  ctx.beginPath(); ctx.ellipse(r * 0.48, -r * 0.18, r * 0.26, r * 0.24, 0, 0, TAU);
  ctx.fillStyle = '#1a0e0a'; ctx.fill();
  ctx.beginPath(); poly(ctx, [pt(r * 0.86, r * 0.0), pt(r * 0.98, r * 0.22), pt(r * 0.8, r * 0.22)]);
  ctx.fillStyle = '#2a1810'; ctx.fill();
  eyeGlow(P, r * 0.5, -r * 0.16, r * 0.09, L.eye);
  if (helm) {
    const m = L.metal;
    blobShape(P, [pt(-r * 1.1, r * 0.1), pt(-r * 0.95, -r * 0.85), pt(-r * 0.1, -r * 1.25), pt(r * 0.8, -r * 0.95), pt(r * 1.05, -r * 0.42), pt(r * 0.6, -r * 0.5), pt(-r * 0.2, -r * 0.45), pt(-r * 0.6, r * 0.4)], m, { tension: 0.55, hi: 0.35, lo: -0.45, radial: true });
    // spikes
    for (let i = 0; i < 3; i++) {
      const bx = -r * 0.7 + i * r * 0.55;
      polyShape(P, [pt(bx - r * 0.18, -r * 1.0 + Math.abs(i - 1) * r * 0.12), pt(bx - r * 0.1, -r * 1.6 + Math.abs(i - 1) * r * 0.25), pt(bx + r * 0.16, -r * 1.05 + Math.abs(i - 1) * r * 0.1)], shade(m, 0.2), { w: 0.7 });
    }
    // cheek guard
    polyShape(P, [pt(-r * 0.2, -r * 0.45), pt(r * 0.25, -r * 0.4), pt(r * 0.05, r * 0.55), pt(-r * 0.45, r * 0.35)], shade(m, -0.05), { w: 0.8 });
  }
}

// ----- skeletal death: a heap of bones -----------------------------------------------------------

export function paintBoneHeap(P: P, B: HumanoidBuild): void {
  const k = P.st.k;
  const L = B.look;
  if (k < 0.35) {
    // crumbling: the skeleton sinks and folds
    const e = smooth(k / 0.35);
    const ctx = P.ctx;
    ctx.save();
    ctx.translate(0, 0);
    ctx.scale(1 + e * 0.15, 1 - e * 0.55);
    ctx.rotate(-0.1 * e);
    paintHumanoidBack(P, B, false);
    paintHumanoidFront(P, B, false);
    ctx.restore();
    return;
  }
  const spread = smooth(clamp((k - 0.35) / 0.5, 0, 1));
  drawBonePile(P, L.bone, 1, spread, L.eye, P.art.weapon, L.weapon, L.rags);
}

/** Pile of bones (skull on top) used for skeletal corpses. size 1 = humanoid. */
export function drawBonePile(P: P, bone: string, s: number, spread: number, eye: string, weapon: string, ws: WeaponStyle, rags: string | null): void {
  const ctx = P.ctx;
  ctx.save();
  ctx.scale(s, s);
  if (weapon !== 'none' && weapon !== 'claws') {
    drawWeapon(P, weapon as never, pt(-18 - spread * 4, -3), -0.08, ws);
  }
  if (rags) blobShape(P, [pt(-10, -1), pt(6, -3), pt(14, 0), pt(4, 1.5), pt(-8, 1.5)], rags, { tension: 0.6, w: 0.8 });
  const bones: [number, number, number, number][] = [
    [-14, -2, 0.15, 13], [2, -1.5, -0.2, 14], [-6, -4.5, 0.6, 12], [8, -4, -0.9, 11], [-2, -7, 0.1, 10], [12, -1.5, 0.3, 9],
  ];
  for (let i = 0; i < bones.length; i++) {
    const [x, y, a, len] = bones[i];
    const xx = x * (0.7 + 0.3 * spread), yy = y;
    const p0 = along(pt(xx, yy), a, -len / 2), p1 = along(pt(xx, yy), a, len / 2);
    limb(P, p0, p1, 2.4, 2.4, shade(bone, -0.05 * (i % 3)), { w: 0.7 });
    ell(P, p0.x, p0.y, 1.9, 1.7, bone, 0, { w: 0.6 });
    ell(P, p1.x, p1.y, 1.9, 1.7, bone, 0, { w: 0.6 });
  }
  // ribcage fragment
  for (let i = 0; i < 3; i++) {
    ctx.beginPath(); ctx.arc(-3 + i * 3.2, -3, 4.5, Math.PI * 1.05, Math.PI * 1.9);
    stroke(P, ol(bone), 2.6); ctx.beginPath(); ctx.arc(-3 + i * 3.2, -3, 4.5, Math.PI * 1.05, Math.PI * 1.9); stroke(P, bone, 1.4);
  }
  // skull on top
  const sx = 4 + spread * 3, sy = -9 + spread * 1.5;
  ctx.save();
  ctx.translate(sx, sy);
  ctx.rotate(0.35);
  blobShape(P, [pt(-6, 1), pt(-5, -5), pt(1, -7), pt(6, -4), pt(6.5, 1), pt(4, 4), pt(-3, 4)], bone, { radial: true });
  ctx.beginPath(); ctx.ellipse(2.8, -1, 1.8, 1.7, 0, 0, TAU); ctx.fillStyle = '#1a0e0a'; ctx.fill();
  const fade = 1 - spread * 0.6;
  if (fade > 0.3) eyeGlow(P, 2.8, -1, 0.6 * fade, eye);
  ctx.restore();
  ctx.restore();
}

// ----- riders --------------------------------------------------------------------------------------

/** Build a rider seated at `seat` (local coords) on a mount. */
export function buildRider(P: P, seat: Pt, mountLean: number): HumanoidBuild {
  const dims: BipedDims = { ...HUMAN, hipY: 0 };
  const B = buildHumanoid(P, true, dims);
  // shift the whole rig so the hip sits on the saddle
  const shift = (p: Pt): Pt => {
    const r = rotAround(p, pt(0, 0), mountLean * 0.6);
    return { x: r.x + seat.x, y: r.y + seat.y };
  };
  const R = B.rig as unknown as Record<string, unknown>;
  for (const key of Object.keys(R)) {
    const v = R[key] as Pt;
    if (v && typeof v === 'object' && 'x' in v && 'y' in v) R[key] = shift(v);
  }
  B.rig.lean += mountLean * 0.6;
  B.rig.wN += mountLean * 0.6;
  B.rig.wF += mountLean * 0.6;
  return B;
}

function rotAround(p: Pt, c: Pt, a: number): Pt {
  const dx = p.x - c.x, dy = p.y - c.y;
  const cs = Math.cos(a), sn = Math.sin(a);
  return { x: c.x + dx * cs - dy * sn, y: c.y + dx * sn + dy * cs };
}

export { kf };
