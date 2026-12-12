// Spirits: the Glimmer Wisp (a darting mote of forest light) and the Ember Wraith (a burning,
// hooded shade with a scythe). Agent: battle-art.
import {
  add, along, blobShape, clamp, ell, eyeGlow, fillOl, flameRow, flameTongue, glow, has, ik2, kf, limb, litGrad, mid, mix, ol,
  osc, poly, pt, rgba, ribbon, sampleCurve, shade, smooth, smoothPath, stroke, TAU, vGrad, type P, type Pt,
} from './kit';
import { drawWeapon } from './weapons';

export function paintSpirit(P: P): void {
  if (P.art.weapon === 'none' && !has(P, 'hood')) paintWisp(P);
  else paintWraith(P);
}

// ----- wisp ----------------------------------------------------------------------------------------

function paintWisp(P: P): void {
  const st = P.st, k = st.k;
  const core = P.art.primary, edge = P.art.secondary, hot = P.art.accent;
  let c = pt(0, -60);
  let stretch = 0, dim = 1, r = 24;
  switch (st.pose) {
    case 'idle': c = add(c, Math.sin(st.cyc * TAU * 2) * 1.5, Math.sin(st.cyc * TAU) * 5); break;
    case 'move': c = add(c, 0, Math.sin(st.cyc * TAU) * 3 - 4); stretch = 0.35; break;
    case 'attack': {
      const d = kf(k, [[0, 0], [0.3, -0.4], [0.5, 1], [0.65, 1], [1, 0]]);
      c = add(c, 22 * Math.max(0, d) - 6 * Math.max(0, -d), 0);
      stretch = Math.max(0, d) * 0.6;
      dim = 1 + 0.4 * Math.max(0, d);
      break;
    }
    case 'hit': {
      const h = kf(k, [[0, 0], [0.2, 1], [1, 0]]);
      c = add(c, -7 * h, -2 * h);
      dim = 1 - 0.45 * h;
      break;
    }
    case 'shoot':
    case 'cast': {
      const h = kf(k, [[0, 0], [0.4, 1], [0.7, 1], [1, 0]]);
      dim = 1 + 0.5 * h;
      r = 24 + 4 * h;
      break;
    }
    case 'dead': {
      const e = smooth(clamp(k, 0, 1));
      c = { x: c.x, y: c.y + (-6 - c.y) * e };
      r = 24 * (1 - 0.72 * e);
      dim = 1 - 0.6 * e;
      break;
    }
  }
  const t = st.t;
  const tail: Pt[][] = [];
  for (let i = 0; i < 3; i++) {
    const sw = osc(P, 0.8, i * 2.1) * 4;
    const len = (st.pose === 'dead' ? 12 : 46 + stretch * 34) * (1 - i * 0.16);
    tail.push(sampleCurve([add(c, -5, 3), add(c, -len * 0.4, 10 + sw + i * 4), add(c, -len * 0.75, 16 - sw + i * 6), add(c, -len, 24 + sw * 0.5 + i * 7)], 9));
  }
  const flutter = st.pose === 'dead' ? 0 : osc(P, 3, 0.3);
  P.back.push(() => {
    glow(P, c.x, c.y, r * 3.4, core, 0.34 * dim, false);
    glow(P, c.x, c.y, r * 2, hot, 0.25 * dim, false);
    // gossamer wings of light
    const ctx = P.ctx;
    ctx.save();
    ctx.globalCompositeOperation = 'lighter';
    for (const [a, len, wd] of [[-2.2, 1.9, 0.55], [-1.75, 1.6, 0.45], [-2.65, 1.2, 0.4]] as const) {
      const aa = a + flutter * 0.18;
      const tip = along(c, aa, r * len * (st.pose === 'dead' ? 0.4 : 1));
      const n = aa + Math.PI / 2;
      const m = mid(c, tip, 0.55);
      const g = ctx.createLinearGradient(c.x, c.y, tip.x, tip.y);
      g.addColorStop(0, rgba(core, 0.5 * dim));
      g.addColorStop(1, rgba(edge, 0.08 * dim));
      ctx.fillStyle = g;
      ctx.beginPath();
      ctx.moveTo(c.x, c.y);
      ctx.quadraticCurveTo(m.x + Math.cos(n) * r * wd, m.y + Math.sin(n) * r * wd, tip.x, tip.y);
      ctx.quadraticCurveTo(m.x - Math.cos(n) * r * wd * 0.6, m.y - Math.sin(n) * r * wd * 0.6, c.x, c.y);
      ctx.fill();
      ctx.strokeStyle = rgba('#ffffff', 0.35 * dim);
      ctx.lineWidth = P.lw * 0.7;
      ctx.stroke();
    }
    ctx.restore();
  });
  P.front.push(() => {
    const ctx = P.ctx;
    ctx.save();
    ctx.globalCompositeOperation = 'lighter';
    // trailing tendrils
    tail.forEach((pts, i) => {
      const g = ctx.createLinearGradient(pts[0].x, pts[0].y, pts[pts.length - 1].x, pts[pts.length - 1].y);
      g.addColorStop(0, rgba(core, 0.75 * dim));
      g.addColorStop(1, rgba(edge, 0));
      ribbon(P, pts, (u) => (r * 0.9 - i * 2) * (1 - u) + 0.5, g, null);
    });
    // orb (stretched when darting)
    ctx.save();
    ctx.translate(c.x, c.y);
    ctx.scale(1 + stretch, 1 - stretch * 0.35);
    const og = ctx.createRadialGradient(-r * 0.25, -r * 0.3, 0, 0, 0, r);
    og.addColorStop(0, rgba('#ffffff', Math.min(1, 0.95 * dim)));
    og.addColorStop(0.35, rgba(mix(core, '#ffffff', 0.4), 0.92 * dim));
    og.addColorStop(0.72, rgba(core, 0.8 * dim));
    og.addColorStop(0.9, rgba(edge, 0.45 * dim));
    og.addColorStop(1, rgba(edge, 0));
    ctx.fillStyle = og;
    ctx.beginPath(); ctx.arc(0, 0, r, 0, TAU); ctx.fill();
    // inner swirl
    ctx.strokeStyle = rgba('#ffffff', 0.45 * dim);
    ctx.lineWidth = P.lw * 1.2;
    ctx.beginPath(); ctx.arc(0, 0, r * 0.55, t * 2, t * 2 + 2.2); ctx.stroke();
    ctx.beginPath(); ctx.arc(0, 0, r * 0.75, t * 2 + 3, t * 2 + 4.6); ctx.stroke();
    ctx.restore();
    // motes orbiting
    for (let i = 0; i < 6; i++) {
      const a = st.cyc * TAU * (i % 2 ? 1 : -1) + i * 1.05;
      const rr = r * (1.5 + (i % 3) * 0.3);
      const p = pt(c.x + Math.cos(a) * rr, c.y + Math.sin(a) * rr * 0.45);
      const s = 1.2 + (i % 2) * 0.8;
      glow(P, p.x, p.y, s * 3, i % 2 ? hot : core, 0.8 * dim, false);
    }
    ctx.restore();
    // face: two dark eyes and a tiny smile (drawn normally over the light)
    if (st.pose !== 'dead') {
      const ex = c.x + r * 0.15 + stretch * 4, ey = c.y - r * 0.1;
      ctx.fillStyle = rgba(shade(edge, -0.55), 0.85);
      ctx.beginPath(); ctx.ellipse(ex, ey, r * 0.1, r * 0.16, 0, 0, TAU); ctx.fill();
      ctx.beginPath(); ctx.ellipse(ex + r * 0.42, ey - r * 0.02, r * 0.09, r * 0.15, 0, 0, TAU); ctx.fill();
      ctx.strokeStyle = rgba(shade(edge, -0.55), 0.7);
      ctx.lineWidth = P.lw * 0.9;
      ctx.beginPath(); ctx.arc(ex + r * 0.22, ey + r * 0.22, r * 0.14, 0.4, Math.PI - 0.4); ctx.stroke();
    }
  });
}

// ----- ember wraith ----------------------------------------------------------------------------------

function paintWraith(P: P): void {
  const ctx = P.ctx;
  const st = P.st, k = st.k;
  const cloak = P.art.primary, fire = P.art.secondary, hot = P.art.accent;
  const bone = '#d8cfb8';
  let base = pt(0, -26), lean = 0, flow = 0, hemSway = osc(P, 0.42) * 2;
  let gripN = pt(12, -52), ang = -1.2;
  let collapse = 0;
  switch (st.pose) {
    case 'idle':
      base = add(base, 0, Math.sin(st.cyc * TAU) * 3);
      ang = -1.2 + Math.sin(st.cyc * TAU) * 0.04;
      break;
    case 'move':
      base = add(base, 0, Math.sin(st.cyc * TAU) * 2 - 3);
      lean = 0.16; flow = 1;
      break;
    case 'attack': {
      const raise = kf(k, [[0, 0], [0.32, 1], [0.46, 0.4], [0.54, 0], [1, 0]]);
      const strike = kf(k, [[0, 0], [0.36, 0], [0.52, 1], [0.68, 1], [1, 0]]);
      base = add(base, -3 * raise + 10 * strike, -2 * raise);
      lean = -0.12 * raise + 0.25 * strike;
      gripN = add(gripN, -10 * raise + 14 * strike, -18 * raise + 12 * strike);
      ang = -1.2 + (-1.4) * raise + 2.3 * strike;
      flow = 0.6 * strike;
      break;
    }
    case 'hit': {
      const h = kf(k, [[0, 0], [0.2, 1], [1, 0]]);
      base = add(base, -6 * h, -2 * h); lean = -0.22 * h; ang -= 0.3 * h;
      break;
    }
    case 'shoot':
    case 'cast': {
      const h = kf(k, [[0, 0], [0.4, 1], [0.7, 1], [1, 0]]);
      gripN = add(gripN, -2 * h, -16 * h); ang = -1.2 - 0.3 * h; lean = -0.1 * h;
      break;
    }
    case 'dead':
      collapse = smooth(clamp(k / 0.85, 0, 1));
      break;
  }
  if (collapse > 0) return paintWraithHeap(P, collapse);
  ctx.save();
  ctx.translate(base.x, base.y);
  ctx.rotate(lean);
  ctx.translate(-base.x, -base.y);
  const by = base.y;
  // hem points (tattered), streaming back when moving
  const hem: Pt[] = [];
  const n = 7;
  for (let i = 0; i <= n; i++) {
    const u = i / n;
    const x = 20 - u * 46 - flow * u * 14;
    const y = by + (i % 2 ? -7 : 0) + Math.sin(u * 5 + hemSway) * 2 - flow * u * 6;
    hem.push(pt(x, y));
  }
  // far sleeve + far bony hand on the snath
  const gripF = along(gripN, ang, 17);
  const shN = pt(base.x - 8, by - 54), shF = pt(base.x + 10, by - 56);
  sleeve(P, shF, gripF, shade(cloak, -0.15));
  hand(P, gripF, shade(bone, -0.15));
  // cloak body
  const body: Pt[] = [pt(base.x + 3, by - 76), pt(base.x + 15, by - 60), pt(base.x + 18, by - 36), ...hem, pt(base.x - 22, by - 38), pt(base.x - 15, by - 60)];
  ctx.beginPath(); smoothPath(ctx, body, true, 0.55);
  const g = ctx.createLinearGradient(0, by - 76, 0, by);
  g.addColorStop(0, shade(cloak, 0.25));
  g.addColorStop(0.6, cloak);
  g.addColorStop(1, mix(cloak, fire, 0.45));
  fillOl(P, cloak, g);
  if (P.detail > 0) {
    for (let i = 0; i < 3; i++) {
      ctx.beginPath(); ctx.moveTo(base.x - 6 + i * 7, by - 58); ctx.quadraticCurveTo(base.x - 8 + i * 8 - flow * 4, by - 30, hem[2 + i * 2].x, hem[2 + i * 2].y - 2);
      stroke(P, rgba(shade(cloak, -0.6), 0.6), 0.9);
    }
  }
  // hood
  const hc = pt(base.x + 4, by - 78);
  blobShape(P, [add(hc, 11, -3), add(hc, 12, 8), add(hc, 4, 14), add(hc, -9, 12), add(hc, -14, 0), add(hc, -9, -12), add(hc, 2, -15), add(hc, 9, -10)], shade(cloak, 0.12), { radial: true, tension: 0.8 });
  ctx.beginPath(); ctx.ellipse(hc.x + 5, hc.y + 1, 5.6, 8.5, 0.05, 0, TAU);
  const vg = ctx.createRadialGradient(hc.x + 5, hc.y + 1, 0, hc.x + 5, hc.y + 1, 9);
  vg.addColorStop(0, '#040205'); vg.addColorStop(1, '#170e1c');
  ctx.fillStyle = vg; ctx.fill();
  eyeGlow(P, hc.x + 3.6, hc.y - 0.5, 1.15, hot);
  eyeGlow(P, hc.x + 8, hc.y - 1, 1.05, hot);
  // scythe and near sleeve + hand
  drawWeapon(P, 'scythe', gripN, ang, { glowColor: fire, metal: '#3e3842', wood: '#2e221e' });
  sleeve(P, shN, gripN, cloak);
  hand(P, gripN, bone);
  ctx.restore();
  // flames: hem, shoulders and hood
  P.front.push(() => {
    const c2 = P.ctx;
    c2.save();
    c2.translate(base.x, base.y);
    c2.rotate(lean);
    c2.translate(-base.x, -base.y);
    glow(P, base.x - 4, by - 4, 30, fire, 0.35);
    flameRow(P, hem.map((p, i) => ({ x: p.x, y: p.y + 3, h: 15 + (i % 3) * 5, w: 10, seed: i * 1.7, lean: flow * -0.5 - 0.1 })), fire, hot);
    flameRow(P, [
      { x: hc.x - 5, y: hc.y - 9, h: 17, w: 10, seed: 9, lean: -0.15 },
      { x: hc.x + 2, y: hc.y - 11, h: 12, w: 8, seed: 4 },
      { x: shF.x + 2, y: shF.y - 1, h: 10, w: 8, seed: 3 },
      { x: shN.x - 3, y: shN.y + 1, h: 11, w: 8, seed: 6, lean: -0.2 },
    ], fire, hot);
    // rising embers
    for (let i = 0; i < 5; i++) {
      const ph = (st.cyc * 2 + i / 5) % 1;
      glow(P, base.x - 16 + i * 8 + Math.sin(i * 3 + ph * 7) * 3, by - 10 - ph * 70, 2.6 * (1 - ph) + 0.5, hot, 0.9 * (1 - ph));
    }
    c2.restore();
  });
}

function sleeve(P: P, sh: Pt, hand: Pt, c: string): void {
  const elbow = ik2(sh, hand, 15, 15, pt(-0.3, 1)).m;
  limb(P, sh, elbow, 9, 8, c);
  const a = Math.atan2(hand.y - elbow.y, hand.x - elbow.x);
  const n = a + Math.PI / 2;
  const cuff = along(hand, a, -2.5);
  blobShape(P, [along(elbow, n, 4.5), along(cuff, n, 6.5), along(cuff, n, -6.5), along(elbow, n, -4.5)], c, { tension: 0.4 });
}

function hand(P: P, p: Pt, bone: string): void {
  ell(P, p.x, p.y, 2.8, 2.4, bone, 0, { w: 0.7 });
  if (P.detail > 0) for (let i = 0; i < 3; i++) limb(P, add(p, 0.5, -1 + i * 1.1), add(p, 4, -1.6 + i * 1.6), 1.2, 1, bone, { w: 0.5 });
}

function paintWraithHeap(P: P, e: number): void {
  const cloak = P.art.primary, fire = P.art.secondary;
  // the cloak sinks and spreads into an empty heap
  const h = 60 * (1 - e) + 9;
  const w = 22 + 12 * e;
  blobShape(P, [pt(-w, 0), pt(-w * 0.6, -h * 0.5), pt(-4, -h), pt(w * 0.6, -h * 0.55), pt(w, 0), pt(0, 2)], shade(cloak, 0.05), { tension: 0.6 });
  if (e > 0.5) drawWeapon(P, 'scythe', pt(-6, -3), -0.06, { metal: '#3e3842', wood: '#2e221e' });
  const fade = 1 - e;
  P.front.push(() => {
    glow(P, 0, -4, 22, fire, 0.35 * fade + 0.05);
    for (let i = 0; i < 4; i++) {
      const ph = (P.st.k * 2 + i / 4) % 1;
      glow(P, -12 + i * 8, -4 - ph * 20, 2 * (1 - ph) + 0.4, P.art.accent, (0.8 - 0.6 * e) * (1 - ph));
    }
    if (fade > 0.1) flameTongue(P, 0, -2, 12 * fade, 8, 1, fire, P.art.accent);
  });
  void ol; void poly; void litGrad; void vGrad; void mid; void stroke;
}
