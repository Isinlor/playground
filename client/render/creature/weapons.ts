// Weapon, bow and shield painters for creatures (agent: battle-art).
// All functions draw in the creature's local unit space; `ang` = direction of the weapon tip.
import type { CreatureWeapon } from '../../../shared/types';
import {
  add, along, blobShape, ell, fillOl, glow, limb, litGrad, mid, mix, ol, osc, poly, polyShape, pt, rgba, shade,
  smoothPath, stroke, TAU, type P, type Pt,
} from './kit';

export interface WeaponStyle {
  /** Variant: sabre | cleaver | ice | log | spiked | sun | hex | blaze | bone | pennant */
  style?: string;
  /** Length multiplier. */
  s?: number;
  metal?: string;
  wood?: string;
  cloth?: string;
  trim?: string;
  glowColor?: string;
  glow?: number;
}

const STEEL = '#cfd8e2';
const WOOD = '#8a6440';

export function drawWeapon(P: P, kind: CreatureWeapon, grip: Pt, ang: number, o: WeaponStyle = {}): void {
  switch (kind) {
    case 'spear': return spear(P, grip, ang, o);
    case 'lance': return lance(P, grip, ang, o);
    case 'sword': return sword(P, grip, ang, o);
    case 'axe': return axe(P, grip, ang, o);
    case 'club': return club(P, grip, ang, o);
    case 'staff': return staff(P, grip, ang, o);
    case 'scythe': return scythe(P, grip, ang, o);
    default: return;
  }
}

const perp = (a: number) => a + Math.PI / 2;

function spear(P: P, g: Pt, a: number, o: WeaponStyle): void {
  const s = o.s ?? 1;
  const metal = o.metal ?? STEEL, wood = o.wood ?? WOOD;
  const butt = along(g, a, -30 * s), sock = along(g, a, 44 * s), tip = along(sock, a, 13 * s);
  limb(P, butt, sock, 2.7 * s, 2.4 * s, wood, { w: 0.8 });
  if (o.cloth) pennant(P, along(sock, a, -3 * s), a, 15 * s, 8 * s, o.cloth, o.trim ?? '#f5f0e1');
  limb(P, along(sock, a, -3 * s), sock, 3.4 * s, 3.2 * s, shade(metal, -0.25), { w: 0.7 });
  const b1 = along(along(sock, a, 3.5 * s), perp(a), 3.4 * s), b2 = along(along(sock, a, 3.5 * s), perp(a), -3.4 * s);
  P.ctx.beginPath();
  P.ctx.moveTo(sock.x, sock.y);
  P.ctx.quadraticCurveTo(b1.x, b1.y, tip.x, tip.y);
  P.ctx.quadraticCurveTo(b2.x, b2.y, sock.x, sock.y);
  fillOl(P, metal, litGrad(P, mid(sock, tip).x, mid(sock, tip).y, 6 * s, metal, 0.45, -0.3), 0.8);
  P.ctx.beginPath(); P.ctx.moveTo(sock.x, sock.y); P.ctx.lineTo(along(tip, a, -2 * s).x, along(tip, a, -2 * s).y);
  stroke(P, rgba('#ffffff', 0.65), 0.6);
}

function pennant(P: P, at: Pt, a: number, len: number, wid: number, cloth: string, trim: string): void {
  const ctx = P.ctx;
  const wv = osc(P, 1.4) * 0.18;
  // flag hangs back (opposite the tip) and slightly down
  const back = a + Math.PI;
  const p0 = at, p1 = along(at, back, wid * 0.15);
  const dn = a + Math.PI / 2;
  const tipA = along(along(at, back, len), dn, wid * (0.6 + wv));
  const tipB = along(along(at, back, len * 0.82), dn, wid * (1.05 + wv));
  const lower = along(p1, dn, wid);
  ctx.beginPath();
  ctx.moveTo(p0.x, p0.y);
  const c1 = along(along(at, back, len * 0.5), dn, wid * (0.15 + wv * 2));
  ctx.quadraticCurveTo(c1.x, c1.y, tipA.x, tipA.y);
  ctx.lineTo(along(along(at, back, len * 0.62), dn, wid * 0.82).x, along(along(at, back, len * 0.62), dn, wid * 0.82).y);
  ctx.lineTo(tipB.x, tipB.y);
  const c2 = along(along(at, back, len * 0.45), dn, wid * (1.1 + wv * 2));
  ctx.quadraticCurveTo(c2.x, c2.y, lower.x, lower.y);
  ctx.closePath();
  fillOl(P, cloth, litGrad(P, c1.x, c1.y, len * 0.5, cloth, 0.3, -0.3), 0.8);
  ctx.beginPath(); ctx.moveTo(p0.x, p0.y); ctx.quadraticCurveTo(c1.x, c1.y, tipA.x, tipA.y);
  stroke(P, trim, 0.9);
}

function lance(P: P, g: Pt, a: number, o: WeaponStyle): void {
  const s = o.s ?? 1;
  const metal = o.metal ?? STEEL;
  const cloth = o.cloth ?? '#2c5aa0', trim = o.trim ?? '#f5f0e1';
  const butt = along(g, a, -20 * s), tip = along(g, a, 104 * s);
  limb(P, butt, along(g, a, 4 * s), 3.6 * s, 4 * s, shade(o.wood ?? WOOD, -0.1), { w: 0.8 });
  // tapered painted shaft
  const s0 = along(g, a, 6 * s);
  const n = perp(a);
  const pts = [along(s0, n, 3.2 * s), along(tip, n, 0.6 * s), tip, along(tip, n, -0.6 * s), along(s0, n, -3.2 * s)];
  P.ctx.beginPath(); poly(P.ctx, pts);
  fillOl(P, cloth, litGrad(P, mid(s0, tip).x, mid(s0, tip).y, 4 * s, cloth, 0.35, -0.35), 0.8);
  if (P.detail > 0) {
    // spiral stripes
    P.ctx.save();
    P.ctx.beginPath(); poly(P.ctx, pts); P.ctx.clip();
    for (let i = 1; i < 9; i++) {
      const c = along(s0, a, i * 11 * s);
      const w = 3.4 * s * (1 - i / 10);
      P.ctx.beginPath();
      P.ctx.moveTo(along(c, n, w).x, along(c, n, w).y);
      const c2 = along(c, a, 4 * s);
      P.ctx.lineTo(along(c2, n, -w).x, along(c2, n, -w).y);
      stroke(P, trim, 2.2 * s);
    }
    P.ctx.restore();
  }
  pennant(P, along(tip, a, -16 * s), a, 18 * s, 8 * s, cloth, trim);
  // vamplate (cone hand guard)
  const v0 = along(g, a, -1 * s), v1 = along(g, a, 9 * s);
  P.ctx.beginPath();
  poly(P.ctx, [along(v0, n, 6.2 * s), along(v1, n, 2.6 * s), along(v1, n, -2.6 * s), along(v0, n, -6.2 * s)]);
  fillOl(P, metal, litGrad(P, mid(v0, v1).x, mid(v0, v1).y, 6 * s, metal, 0.5, -0.35), 0.8);
}

function sword(P: P, g: Pt, a: number, o: WeaponStyle): void {
  const s = o.s ?? 1;
  const metal = o.metal ?? STEEL, trim = o.trim ?? '#e8c547';
  const n = perp(a);
  const b0 = along(g, a, 4 * s);
  const len = (o.style === 'sabre' ? 28 : 33) * s;
  const tip = along(b0, a, len);
  const w = (o.style === 'blaze' ? 3.4 : 2.3) * s;
  if (o.style === 'blaze') {
    P.back.push(() => glow(P, mid(b0, tip).x, mid(b0, tip).y, len * 0.75, o.glowColor ?? '#fff3a0', 0.35 + 0.25 * (o.glow ?? 0), false));
  }
  P.ctx.beginPath();
  if (o.style === 'sabre') {
    // single-edged curved blade sweeping back toward the tip
    const c1 = along(along(b0, a, len * 0.55), n, -w * 1.9);
    const c2 = along(along(b0, a, len * 0.6), n, w * 0.2);
    P.ctx.moveTo(along(b0, n, -w).x, along(b0, n, -w).y);
    P.ctx.quadraticCurveTo(c1.x, c1.y, along(tip, n, w * 1.2).x, along(tip, n, w * 1.2).y);
    P.ctx.quadraticCurveTo(c2.x, c2.y, along(b0, n, w).x, along(b0, n, w).y);
    P.ctx.closePath();
  } else {
    poly(P.ctx, [along(b0, n, -w), along(along(tip, a, -w * 2.2), n, -w * 0.9), tip, along(along(tip, a, -w * 2.2), n, w * 0.9), along(b0, n, w)]);
  }
  fillOl(P, metal, litGrad(P, mid(b0, tip).x, mid(b0, tip).y, len * 0.25, metal, 0.5, -0.32), 0.8);
  if (P.detail > 0) {
    P.ctx.beginPath(); P.ctx.moveTo(b0.x, b0.y); const fl = along(tip, a, -len * 0.18); P.ctx.lineTo(fl.x, fl.y);
    stroke(P, rgba('#ffffff', 0.6), o.style === 'blaze' ? 1.2 : 0.7);
  }
  if (o.style === 'blaze') {
    P.front.push(() => {
      glow(P, mid(b0, tip).x, mid(b0, tip).y, len * 0.42, o.glowColor ?? '#fff3a0', 0.35 + 0.3 * (o.glow ?? 0));
      glow(P, tip.x, tip.y, 7 * s, '#ffffff', 0.5);
    });
  }
  // crossguard, grip, pommel
  const cg = along(g, a, 3 * s);
  const gw = (o.style === 'blaze' ? 8 : 6) * s;
  limb(P, along(cg, n, -gw), along(cg, n, gw), 2.4 * s, 2.4 * s, trim, { w: 0.8 });
  limb(P, along(g, a, -3.5 * s), along(g, a, 2 * s), 2.6 * s, 2.6 * s, '#5a3b22', { w: 0.7 });
  ell(P, along(g, a, -4.5 * s).x, along(g, a, -4.5 * s).y, 1.9 * s, 1.9 * s, trim, 0, { w: 0.7 });
}

function axe(P: P, g: Pt, a: number, o: WeaponStyle): void {
  const s = o.s ?? 1;
  const n = perp(a);
  const metal = o.metal ?? STEEL, wood = o.wood ?? WOOD;
  const top = along(g, a, 34 * s);
  limb(P, along(g, a, -10 * s), top, 3 * s, 2.8 * s, wood, { w: 0.8 });
  const h = along(g, a, 28 * s);
  if (o.style === 'ice') {
    // crystal blade, faceted
    const pts = [along(h, a, 7 * s), along(along(h, a, 13 * s), n, 13 * s), along(along(h, a, 2 * s), n, 17 * s), along(along(h, a, -10 * s), n, 12 * s), along(h, a, -4 * s)];
    P.ctx.beginPath(); poly(P.ctx, pts);
    fillOl(P, metal, litGrad(P, along(h, n, 9 * s).x, along(h, n, 9 * s).y, 12 * s, metal, 0.55, -0.3), 0.9);
    P.ctx.beginPath(); P.ctx.moveTo(along(h, a, 1 * s).x, along(h, a, 1 * s).y); P.ctx.lineTo(pts[2].x, pts[2].y);
    stroke(P, rgba('#ffffff', 0.7), 0.8);
    P.ctx.beginPath(); poly(P.ctx, [along(h, a, 5 * s), along(along(h, a, 6 * s), n, -7 * s), along(h, a, -1 * s)]);
    fillOl(P, metal, shade(metal, 0.1), 0.8);
    P.front.push(() => glow(P, along(h, n, 10 * s).x, along(h, n, 10 * s).y, 16 * s, o.glowColor ?? '#5fd3ff', 0.32));
    return;
  }
  if (o.style === 'cleaver') {
    const pts = [along(h, a, 6 * s), along(along(h, a, 9 * s), n, 12 * s), along(along(h, a, -9 * s), n, 13 * s), along(h, a, -6 * s)];
    P.ctx.beginPath(); poly(P.ctx, pts);
    fillOl(P, metal, litGrad(P, along(h, n, 6 * s).x, along(h, n, 6 * s).y, 10 * s, metal, 0.35, -0.35), 0.9);
    const e0 = pts[1], e1 = pts[2];
    P.ctx.beginPath(); P.ctx.moveTo(e0.x, e0.y); P.ctx.lineTo(e1.x, e1.y);
    stroke(P, o.glowColor ?? '#ff7a2e', 1.3);
    P.front.push(() => glow(P, mid(e0, e1).x, mid(e0, e1).y, 9 * s, o.glowColor ?? '#ff7a2e', 0.4));
    if (P.detail > 0) { ell(P, along(h, n, 3 * s).x, along(h, n, 3 * s).y, 1.3 * s, 1.3 * s, shade(metal, 0.3), 0, { w: 0.5 }); }
    return;
  }
  // crescent bearded axe
  const ctx = P.ctx;
  const u = along(h, a, 5 * s), d = along(h, a, -5 * s);
  const eu = along(along(h, a, 10 * s), n, 11 * s), ed = along(along(h, a, -10 * s), n, 11 * s);
  const cm = along(h, n, 15 * s);
  ctx.beginPath();
  ctx.moveTo(u.x, u.y);
  ctx.quadraticCurveTo(along(along(h, a, 6 * s), n, 6 * s).x, along(along(h, a, 6 * s), n, 6 * s).y, eu.x, eu.y);
  ctx.quadraticCurveTo(cm.x, cm.y, ed.x, ed.y);
  ctx.quadraticCurveTo(along(along(h, a, -6 * s), n, 6 * s).x, along(along(h, a, -6 * s), n, 6 * s).y, d.x, d.y);
  ctx.closePath();
  fillOl(P, metal, litGrad(P, along(h, n, 8 * s).x, along(h, n, 8 * s).y, 10 * s, metal, 0.45, -0.32), 0.9);
  ctx.beginPath(); ctx.moveTo(eu.x, eu.y); ctx.quadraticCurveTo(cm.x, cm.y, ed.x, ed.y);
  stroke(P, rgba('#ffffff', 0.7), 0.8);
  // back spike
  polyShape(P, [along(h, a, 3 * s), along(h, n, -7 * s), along(h, a, -3 * s)], shade(metal, -0.1), { w: 0.8 });
}

function club(P: P, g: Pt, a: number, o: WeaponStyle): void {
  const s = o.s ?? 1;
  const wood = o.wood ?? '#7a5636';
  if (o.style === 'log') {
    const b = along(g, a, -9 * s), e = along(g, a, 46 * s);
    limb(P, b, e, 5.5 * s, 14 * s, wood, { w: 1 });
    const n = perp(a);
    // branch stub and knots
    const st = along(along(g, a, 26 * s), n, -5 * s);
    limb(P, st, along(st, a - 0.9, 7 * s), 3.2 * s, 2.4 * s, shade(wood, -0.05), { w: 0.8 });
    if (P.detail > 0) {
      for (let i = 0; i < 4; i++) {
        const c = along(along(g, a, (12 + i * 9) * s), n, (i % 2 ? 2.5 : -2) * s);
        P.ctx.beginPath(); P.ctx.ellipse(c.x, c.y, 1.6 * s, 1.0 * s, a, 0, TAU);
        stroke(P, rgba(shade(wood, -0.6), 0.8), 0.6);
      }
      P.ctx.beginPath(); P.ctx.moveTo(along(along(g, a, 4 * s), n, 1 * s).x, along(along(g, a, 4 * s), n, 1 * s).y);
      P.ctx.lineTo(along(along(g, a, 40 * s), n, 3 * s).x, along(along(g, a, 40 * s), n, 3 * s).y);
      stroke(P, rgba(shade(wood, -0.55), 0.6), 0.6);
    }
    ell(P, e.x, e.y, 6.6 * s, 6.6 * s, shade(wood, 0.05), 0, { w: 0.9 });
    if (P.detail > 0) { P.ctx.beginPath(); P.ctx.arc(e.x, e.y, 3.6 * s, 0, TAU); stroke(P, rgba(shade(wood, -0.5), 0.7), 0.6); }
    return;
  }
  const b = along(g, a, -6 * s), e = along(g, a, 30 * s);
  limb(P, b, e, 3.2 * s, 8 * s, wood, { w: 0.9 });
  if (o.style === 'spiked') {
    const n = perp(a);
    for (let i = 0; i < 5; i++) {
      const c = along(g, a, (18 + i * 2.6) * s);
      const side = i % 2 ? 1 : -1;
      const base = along(c, n, side * 3.4 * s);
      polyShape(P, [along(base, a, -1 * s), along(base, n, side * 2.6 * s), along(base, a, 1 * s)], o.metal ?? '#9a9aa2', { w: 0.6 });
    }
    limb(P, along(g, a, 8 * s), along(g, a, 10 * s), 5.2 * s, 5.4 * s, shade(o.metal ?? '#77777f', -0.2), { w: 0.6 });
  }
}

function staff(P: P, g: Pt, a: number, o: WeaponStyle): void {
  const s = o.s ?? 1;
  const wood = o.wood ?? '#7b5a3a';
  const top = along(g, a, 44 * s);
  limb(P, along(g, a, -50 * s), top, 2.4 * s, 2.8 * s, wood, { w: 0.8 });
  const gc = o.glowColor ?? '#fff3a0';
  const gl = o.glow ?? 0.4;
  if (o.style === 'hex') {
    // twisted crook holding an orb
    const n = perp(a);
    const c1 = along(top, a, 6 * s), c2 = along(along(top, a, 9 * s), n, 6 * s), c3 = along(along(top, a, 4 * s), n, 9 * s);
    P.ctx.beginPath(); P.ctx.moveTo(top.x, top.y); P.ctx.bezierCurveTo(c1.x, c1.y, c2.x, c2.y, c3.x, c3.y);
    stroke(P, ol(wood), 4.2 * s / P.lw * 0.62);
    P.ctx.beginPath(); P.ctx.moveTo(top.x, top.y); P.ctx.bezierCurveTo(c1.x, c1.y, c2.x, c2.y, c3.x, c3.y);
    stroke(P, wood, 2.6 * s / P.lw * 0.62);
    const orb = along(along(top, a, 3 * s), n, 4.2 * s);
    P.back.push(() => glow(P, orb.x, orb.y, (12 + 14 * gl) * s, gc, 0.25 + 0.35 * gl, false));
    ell(P, orb.x, orb.y, 3.4 * s, 3.4 * s, mix(gc, '#ffffff', 0.25), 0, { w: 0.6 });
    P.front.push(() => {
      glow(P, orb.x, orb.y, (8 + 10 * gl) * s, gc, 0.45 + 0.4 * gl);
      glow(P, orb.x, orb.y, 3 * s, '#ffffff', 0.6);
    });
    return;
  }
  // sun disc
  const c = along(top, a, 5.5 * s);
  P.back.push(() => glow(P, c.x, c.y, (14 + 16 * gl) * s, gc, 0.25 + 0.4 * gl, false));
  const trim = o.trim ?? '#e8c547';
  const ctx = P.ctx;
  ctx.save();
  ctx.translate(c.x, c.y);
  for (let i = 0; i < 12; i++) {
    const ra = (i / 12) * TAU;
    const len = (i % 2 ? 7.5 : 9.5) * s;
    ctx.beginPath();
    poly(ctx, [rotp(ra - 0.16, 4.6 * s), rotp(ra, len), rotp(ra + 0.16, 4.6 * s)]);
    fillOl(P, trim, shade(trim, i % 2 ? -0.05 : 0.15), 0.6);
  }
  ctx.restore();
  ell(P, c.x, c.y, 4.8 * s, 4.8 * s, trim, 0, { w: 0.8 });
  ell(P, c.x, c.y, 2.8 * s, 2.8 * s, mix(gc, '#ffffff', 0.4), 0, { w: 0 });
  P.front.push(() => {
    glow(P, c.x, c.y, (9 + 12 * gl) * s, gc, 0.4 + 0.45 * gl);
    glow(P, c.x, c.y, 3.5 * s, '#ffffff', 0.55 + 0.3 * gl);
  });
}

function rotp(a: number, r: number): Pt {
  return pt(Math.cos(a) * r, Math.sin(a) * r);
}

function scythe(P: P, g: Pt, a: number, o: WeaponStyle): void {
  const s = o.s ?? 1;
  const wood = o.wood ?? '#3b2b26';
  const metal = o.metal ?? '#4a4550';
  const top = along(g, a, 50 * s);
  limb(P, along(g, a, -36 * s), top, 2.6 * s, 2.4 * s, wood, { w: 0.8 });
  // small grip handle
  const hg = along(g, a, 20 * s);
  limb(P, hg, along(hg, a - Math.PI / 2, 5 * s), 1.8 * s, 1.6 * s, wood, { w: 0.6 });
  // blade sweeping forward and down
  const fw = a + Math.PI / 2, dn = a + Math.PI;
  const tip = along(along(top, fw, 30 * s), dn, 10 * s);
  const ctx = P.ctx;
  const back = along(top, fw, -3 * s);
  const c1 = along(along(top, fw, 16 * s), a, 6 * s);
  const c2 = along(along(top, fw, 15 * s), a, -1 * s);
  ctx.beginPath();
  ctx.moveTo(back.x, back.y);
  ctx.quadraticCurveTo(c1.x, c1.y, tip.x, tip.y);
  ctx.quadraticCurveTo(c2.x, c2.y, along(top, dn, 4 * s).x, along(top, dn, 4 * s).y);
  ctx.closePath();
  fillOl(P, metal, litGrad(P, c1.x, c1.y, 14 * s, metal, 0.35, -0.35), 0.9);
  // glowing cutting edge (inner curve)
  const gc = o.glowColor;
  ctx.beginPath(); ctx.moveTo(along(top, dn, 4 * s).x, along(top, dn, 4 * s).y); ctx.quadraticCurveTo(c2.x, c2.y, tip.x, tip.y);
  stroke(P, gc ?? rgba('#ffffff', 0.7), gc ? 1.3 : 0.8);
  if (gc) P.front.push(() => glow(P, c2.x, c2.y, 12 * s, gc, 0.4));
  limb(P, along(top, dn, 2 * s), along(top, a, 2 * s), 3.6 * s, 3.6 * s, shade(metal, -0.2), { w: 0.6 });
}

// ----- bows ----------------------------------------------------------------------------------

export interface BowStyle { recurve: boolean; wood: string; string: string; grip: string; leaf?: string; fletch: string; }

/** Bow held at `grip` with its upper limb pointing along `ang`; string pulled to `pull` when draw > 0. */
export function drawBow(P: P, grip: Pt, ang: number, pull: Pt, draw: number, nocked: boolean, b: BowStyle): void {
  const ctx = P.ctx;
  const half = b.recurve ? 30 : 41;
  const fwd = ang + Math.PI / 2; // shooting direction
  const bend = (b.recurve ? 7 : 6) + draw * 4;
  const pts: Pt[] = [];
  const N = 12;
  for (let i = 0; i <= N; i++) {
    const u = (i / N) * 2 - 1; // -1 (bottom) .. 1 (top)
    let f = -bend * u * u;
    if (b.recurve && Math.abs(u) > 0.78) f += (Math.abs(u) - 0.78) * 22;
    const p = along(along(grip, ang, u * half), fwd, f + bend * 0.25);
    pts.push(p);
  }
  const tipTop = pts[N], tipBot = pts[0];
  // string
  const sMid = draw > 0.02 || nocked ? pull : mid(tipTop, tipBot);
  ctx.beginPath(); ctx.moveTo(tipTop.x, tipTop.y); ctx.lineTo(sMid.x, sMid.y); ctx.lineTo(tipBot.x, tipBot.y);
  stroke(P, b.string, 0.6);
  // stave as a tapered ribbon
  const left: Pt[] = [], right: Pt[] = [];
  for (let i = 0; i <= N; i++) {
    const u = Math.abs((i / N) * 2 - 1);
    const w = 1.9 - u * 1.15;
    const a2 = i === N ? angleBetween(pts[i - 1], pts[i]) : angleBetween(pts[i], pts[i + 1]);
    left.push(along(pts[i], a2 - Math.PI / 2, w));
    right.push(along(pts[i], a2 + Math.PI / 2, w));
  }
  ctx.beginPath();
  smoothPath(ctx, left.concat(right.reverse()), true, 0.8);
  fillOl(P, b.wood, litGrad(P, grip.x, grip.y, half, b.wood, 0.35, -0.3), 0.8);
  limb(P, along(grip, ang, -4), along(grip, ang, 4), 3.2, 3.2, b.grip, { w: 0.6 });
  if (b.leaf && P.detail > 0) {
    for (const tp of [pts[N - 1], pts[1]]) {
      const lp = add(tp, 0, 0);
      leafTiny(P, lp, fwd - 0.6, 5, b.leaf);
    }
  }
  if (nocked) drawArrow(P, sMid, fwd + (draw > 0.1 ? 0 : 0), 36, b.fletch);
}

function angleBetween(a: Pt, b: Pt): number {
  return Math.atan2(b.y - a.y, b.x - a.x);
}

function leafTiny(P: P, p: Pt, a: number, len: number, color: string): void {
  const tip = along(p, a, len);
  const m = along(p, a, len / 2);
  P.ctx.beginPath();
  P.ctx.moveTo(p.x, p.y);
  P.ctx.quadraticCurveTo(along(m, a - 1.4, len * 0.35).x, along(m, a - 1.4, len * 0.35).y, tip.x, tip.y);
  P.ctx.quadraticCurveTo(along(m, a + 1.4, len * 0.35).x, along(m, a + 1.4, len * 0.35).y, p.x, p.y);
  fillOl(P, color, color, 0.6);
}

/** Arrow from nock point `p` along angle `a`. */
export function drawArrow(P: P, p: Pt, a: number, len: number, fletch: string): void {
  const tip = along(p, a, len);
  P.ctx.beginPath(); P.ctx.moveTo(p.x, p.y); P.ctx.lineTo(tip.x, tip.y);
  stroke(P, '#3a2a1a', 1.9);
  P.ctx.beginPath(); P.ctx.moveTo(p.x, p.y); P.ctx.lineTo(tip.x, tip.y);
  stroke(P, '#c9a77a', 0.9);
  const n = a + Math.PI / 2;
  polyShape(P, [along(tip, a, 4), along(tip, n, 1.8), along(tip, n, -1.8)], '#d7dde4', { w: 0.6 });
  const f0 = along(p, a, 1), f1 = along(p, a, 7);
  polyShape(P, [f0, along(f0, n, 2.4), along(f1, n, 1.1), f1], fletch, { w: 0.5 });
  polyShape(P, [f0, along(f0, n, -2.4), along(f1, n, -1.1), f1], shade(fletch, -0.2), { w: 0.5 });
}

// ----- shields -------------------------------------------------------------------------------

export interface ShieldStyle { kind: 'round' | 'tower' | 'kite'; face: string; rim: string; boss: string; emblem: string; }

/** Shield centered at c, facing forward (+x), seen at a 3/4 angle. */
export function drawShield(P: P, c: Pt, tilt: number, sh: ShieldStyle, scale = 1): void {
  const ctx = P.ctx;
  ctx.save();
  ctx.translate(c.x, c.y);
  ctx.rotate(tilt);
  ctx.scale(scale, scale);
  if (sh.kind === 'round') {
    ctx.beginPath(); ctx.ellipse(0, 0, 8.2, 13, 0, 0, TAU);
    fillOl(P, sh.rim, litGrad(P, 0, 0, 13, sh.rim, 0.45, -0.35), 1);
    ctx.beginPath(); ctx.ellipse(0.4, 0, 6.6, 11.2, 0, 0, TAU);
    fillOl(P, sh.face, litGrad(P, 0, 0, 11, sh.face, 0.3, -0.35), 0.6);
    if (P.detail > 0) {
      // painted quarters
      ctx.save();
      ctx.beginPath(); ctx.ellipse(0.4, 0, 6.6, 11.2, 0, 0, TAU); ctx.clip();
      ctx.fillStyle = rgba(sh.emblem, 0.85);
      ctx.beginPath(); poly(ctx, [pt(0.4, -11.2), pt(7, -11.2), pt(7, 0), pt(0.4, 0)]); ctx.fill();
      ctx.beginPath(); poly(ctx, [pt(0.4, 0), pt(-7, 0), pt(-7, 11.2), pt(0.4, 11.2)]); ctx.fill();
      ctx.restore();
      ctx.beginPath(); ctx.ellipse(0.4, 0, 6.6, 11.2, 0, 0, TAU);
      stroke(P, ol(sh.face), 0.6);
    }
    ell(P, 1.4, 0, 2.6, 3.6, sh.boss, 0, { w: 0.7, hi: 0.6 });
  } else if (sh.kind === 'tower') {
    const pts = [pt(-6.5, -16), pt(0, -18.5), pt(7.5, -16.5), pt(8, 14), pt(0.5, 19), pt(-6.8, 14.5)];
    ctx.beginPath(); smoothPath(ctx, pts, true, 0.35);
    fillOl(P, sh.rim, litGrad(P, 0, 0, 18, sh.rim, 0.45, -0.35), 1.1);
    const inner = [pt(-5, -14.2), pt(0.2, -16.3), pt(6, -14.6), pt(6.4, 12.6), pt(0.5, 16.8), pt(-5.3, 13)];
    ctx.beginPath(); smoothPath(ctx, inner, true, 0.35);
    fillOl(P, sh.face, litGrad(P, 0, 0, 16, sh.face, 0.3, -0.38), 0.6);
    // emblem: sun with cross
    ctx.beginPath(); ctx.moveTo(0.6, -12); ctx.lineTo(0.6, 13); ctx.moveTo(-4.4, -2); ctx.lineTo(5.6, -2);
    stroke(P, sh.emblem, 1.6);
    ell(P, 0.6, -2, 3.2, 3.6, sh.emblem, 0, { w: 0.6, hi: 0.5 });
    if (P.detail > 0) {
      ctx.beginPath(); smoothPath(ctx, inner, true, 0.35);
      stroke(P, rgba(sh.emblem, 0.8), 0.8);
    }
  } else {
    const pts = [pt(-6, -12), pt(1, -14), pt(7, -12), pt(6.5, 2), pt(0.8, 15), pt(-5, 2)];
    blobShape(P, pts, sh.face, { tension: 0.6 });
    ell(P, 1, -3, 2.5, 3, sh.boss, 0, { w: 0.6 });
  }
  ctx.restore();
}
