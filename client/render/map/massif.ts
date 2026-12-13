// Height-field mountain massifs (agent: map-art; restructured for speed by art-polish).
// Each sprite is a small procedural height field (union of ridged peaks inside an elliptical footprint)
// rendered front-to-back in a 3/4 projection, voxel-span style. Per-sample normals give lit left faces
// and shadowed right faces; ridges get coloured edge lines where a nearer crest overlaps a farther slope.
// Rendered at 2x and downsampled for soft edges. Results are cached by the caller.
// Speed: the per-sample loops are methods of one reusable job object (V8 optimizes them as whole
// functions after a few rows, instead of on-stack-replacing one huge function on every cold call), the
// peak profiles use sqrt identities instead of Math.pow, samples outside the footprint are skipped and
// the 2x image is box-filtered in JS (no 2x canvas). Same pixels as before up to rounding.
import { makeCanvas } from '../paint';
import { PNoise, Prng, smoothstep } from './noise';

export type RGB = [number, number, number];

export interface MassifStyle {
  /** Rock ramp, dark to light (5 stops). */
  ramp: RGB[];
  outline: RGB;
  /** Snow line as a fraction of the tallest peak (>= 1: no snow). */
  snow: number;
  /** Ground colour the foot blends into. */
  foot: RGB;
  strata?: boolean;
  lava?: boolean;
  moss?: boolean;
  mesa?: boolean;
}

export type MassifKind = 'main' | 'hump' | 'saddle';

interface Peak { x: number; z: number; r: number; h: number; sharp: boolean; mesa: boolean }

// light: from the upper left, a little towards the viewer (x right, y up, z towards the viewer)
const L = (() => {
  const v = [-0.72, 0.6, 0.24];
  const n = Math.hypot(v[0], v[1], v[2]);
  return [v[0] / n, v[1] / n, v[2] / n];
})();

const FOOT_RX = 44; // footprint half width (base units, 48 = one tile)
const FOOT_Z = 30; // footprint half depth (true depth; projected at 0.5)

const SS = 2; // supersampling factor of the voxel render

/** Reusable buffers and per-call parameters; the loops are methods so they are optimized once. */
class MassifJob {
  st!: MassifStyle;
  k = 1; ax = 0; ay = 0; w = 0; h = 0;
  GW = 0; GZ = 0; W2 = 0; H2 = 0;
  hmax = 1;
  np = 0;
  readonly pX = new Float64Array(4);
  readonly pZ = new Float64Array(4);
  readonly pR = new Float64Array(4);
  readonly pH = new Float64Array(4);
  readonly pT = new Int32Array(4); // 0 mesa, 1 sharp, 2 rounded
  n1!: PNoise; n2!: PNoise; nf!: PNoise;
  Hg = new Float32Array(0);
  Rg = new Float32Array(0); // ridge value (crest = 1) for colouring
  Cg = new Uint8ClampedArray(0);
  jLo = new Int32Array(0);
  jHi = new Int32Array(0);
  px = new Uint8ClampedArray(0); // 2x RGBA (straight alpha)
  A = new Uint8Array(0); // 2x opaque mask for the outline
  readonly ramp = new Float64Array(15);
  edgeJ = 4;
  oc0 = 0; oc1 = 0; oc2 = 0;

  setup(st: MassifStyle, k: number, w: number, h: number, ax: number, ay: number): void {
    this.st = st; this.k = k; this.w = w; this.h = h; this.ax = ax; this.ay = ay;
    const GW = (this.GW = w);
    const GZ = (this.GZ = Math.ceil(FOOT_Z * 2 * k) + 1);
    const n = GW * GZ;
    if (this.Hg.length < n) {
      this.Hg = new Float32Array(n);
      this.Rg = new Float32Array(n);
      this.Cg = new Uint8ClampedArray(n * 3);
    } else {
      this.Hg.fill(0, 0, n);
      this.Rg.fill(0, 0, n);
      this.Cg.fill(0, 0, n * 3);
    }
    if (this.jLo.length < GW) {
      this.jLo = new Int32Array(GW);
      this.jHi = new Int32Array(GW);
    }
    this.jLo.fill(GZ, 0, GW);
    this.jHi.fill(-1, 0, GW);
    const W2 = (this.W2 = w * SS), H2 = (this.H2 = h * SS);
    if (this.A.length < W2 * H2) {
      this.px = new Uint8ClampedArray(W2 * H2 * 4);
      this.A = new Uint8Array(W2 * H2);
    } else this.px.fill(0, 0, W2 * H2 * 4);
    for (let i = 0; i < 5; i++) {
      const c = st.ramp[Math.min(i, st.ramp.length - 1)];
      this.ramp[i * 3] = c[0]; this.ramp[i * 3 + 1] = c[1]; this.ramp[i * 3 + 2] = c[2];
    }
    this.edgeJ = Math.max(4, 10 * k * SS / 2);
    this.oc0 = st.outline[0]; this.oc1 = st.outline[1]; this.oc2 = st.outline[2];
  }

  /** Height grid row j: one sample per output px horizontally, per 1/k base unit of true depth. */
  heightRow(j: number): void {
    const { GW, k, ax, np, pX, pZ, pR, pH, pT, n1, n2, nf, Hg, Rg } = this;
    const z = FOOT_Z - j / k;
    const ez = (z * z) / (FOOT_Z * FOOT_Z);
    if (ez >= 1) return;
    const xr = FOOT_RX * Math.sqrt(1 - ez);
    const iA = Math.max(0, Math.floor(ax - 0.5 - xr * k) - 1), iB = Math.min(GW - 1, Math.ceil(ax - 0.5 + xr * k) + 1);
    let lo = -1, hi = -1;
    for (let i = iA; i <= iB; i++) {
      const x = (i + 0.5 - ax) / k;
      const e = (x * x) / (FOOT_RX * FOOT_RX) + ez;
      if (e >= 1) continue;
      let H = 0, R = 0.5;
      for (let q = 0; q < np; q++) {
        const dx = x - pX[q], dz = z - pZ[q];
        const t = Math.sqrt(dx * dx + dz * dz) / pR[q];
        if (t >= 1) continue;
        const u = (Math.atan2(dz, dx) / (Math.PI * 2) + 0.5) * 16;
        const v = t * 4 + pX[q] * 0.1;
        const rn = 0.6 * n1.at(u, v) + 0.4 * n2.at(u * 2.5, v * 2);
        const ridge = 1 - Math.abs(2 * rn - 1);
        const ty = pT[q];
        let prof: number, amp = 0.62;
        if (ty === 0) {
          prof = Math.min(1, (1 - t) * 2.6);
          amp = 0.22;
        } else if (ty === 1) {
          const s = 1 - t; // (1 - t)^1.25
          prof = s * Math.sqrt(Math.sqrt(s));
        } else {
          const s = 1 - t * Math.sqrt(t); // (1 - t^1.5)^1.5
          prof = s * Math.sqrt(s);
        }
        const hh = pH[q] * prof * (1 + amp * (ridge - 0.6) * Math.min(1, t * 3.5));
        if (hh > H) {
          H = hh;
          R = ridge;
        }
      }
      if (H <= 0) continue;
      H += (nf.at(x / 5, z / 5) - 0.5) * 3 * Math.min(1, H / 8);
      H *= smoothstep(1, 0.6, e);
      if (H > 0) {
        Hg[j * GW + i] = H;
        if (lo < 0) lo = i;
        hi = i;
      }
      Rg[j * GW + i] = R;
    }
    for (let i = lo; i <= hi && lo >= 0; i++) {
      if (j < this.jLo[i]) this.jLo[i] = j;
      if (j > this.jHi[i]) this.jHi[i] = j;
    }
  }

  /** Colour grid row j: lit/shaded rock ramp plus style details. */
  colourRow(j: number): void {
    const { GW, GZ, k, ax, st, nf, Hg, Rg, Cg, ramp, hmax } = this;
    const step = 2 / k;
    const snowLine = st.snow * hmax;
    const z = FOOT_Z - j / k;
    for (let i = 0; i < GW; i++) {
      const gi = j * GW + i;
      const H = Hg[gi];
      if (H <= 0) continue;
      const hl = i > 0 ? Hg[gi - 1] : H, hr = i < GW - 1 ? Hg[gi + 1] : H;
      const hf = j > 0 ? Hg[gi - GW] : H, hb = j < GZ - 1 ? Hg[gi + GW] : H;
      const dhdx = (hr - hl) / step;
      const dhdz = (hf - hb) / step;
      const nl = Math.sqrt(dhdx * dhdx + 1 + dhdz * dhdz);
      const nx = -dhdx / nl, ny = 1 / nl, nz = -dhdz / nl;
      const d = nx * L[0] + ny * L[1] + nz * L[2];
      const x = (i + 0.5 - ax) / k;
      const grain = nf.at(x / 2.2 + 40, z / 2.2) - 0.5;
      let lum = 0.08 + 1.02 * Math.max(0, d) + 0.08 * (H / hmax) + grain * 0.12 - (0.55 - Rg[gi]) * 0.3;
      lum = Math.max(0, Math.min(1, lum));
      const f = Math.min(0.999, lum) * 4;
      const a = Math.floor(f), m = f - a, ra = a * 3;
      let cr = ramp[ra] + (ramp[ra + 3] - ramp[ra]) * m;
      let cg = ramp[ra + 1] + (ramp[ra + 4] - ramp[ra + 1]) * m;
      let cb = ramp[ra + 2] + (ramp[ra + 5] - ramp[ra + 2]) * m;
      if (st.strata) {
        // horizontal sediment bands
        const band = (H / 13 + grain * 0.4 + 10) % 1;
        if (band < 0.45) { cr *= 0.9; cg *= 0.84; cb *= 0.8; }
        else if (band < 0.5) { cr = cr * 0.88 + 255 * 0.12; cg = cg * 0.88 + 228 * 0.12; cb = cb * 0.88 + 186 * 0.12; }
      }
      if (st.moss) {
        const mm = smoothstep(0.62, 0.95, ny) * smoothstep(0.55, 0.3, H / hmax) * (0.5 + grain);
        cr += (86 - cr) * mm * 0.7; cg += (110 - cg) * mm * 0.7; cb += (52 - cb) * mm * 0.7;
      }
      if (snowLine < hmax && H > snowLine + grain * 10 && ny > 0.5) {
        const s = Math.max(0, Math.min(1, lum * 1.15));
        const sr = 142 + (255 - 142) * s, sg = 162 + (255 - 162) * s, sb = 196 + (255 - 196) * s;
        const sa = smoothstep(0.5, 0.62, ny);
        cr += (sr - cr) * sa; cg += (sg - cg) * sa; cb += (sb - cb) * sa;
      }
      if (st.lava) {
        // embers glowing in the gullies of the lower slopes
        const g = smoothstep(0.42, 0.12, Rg[gi]) * smoothstep(0.8, 0.2, H / hmax) * (0.6 + grain * 1.2);
        cr += 255 * g * 0.9; cg += 110 * g * 0.9; cb += 20 * g * 0.9;
      }
      if (H < 7) {
        const ff = (1 - H / 7) * 0.55;
        cr += (st.foot[0] - cr) * ff; cg += (st.foot[1] - cg) * ff; cb += (st.foot[2] - cb) * ff;
      }
      Cg[gi * 3] = cr;
      Cg[gi * 3 + 1] = cg;
      Cg[gi * 3 + 2] = cb;
    }
  }

  /** Voxel-span render of 2x column I, front to back. */
  column(I: number): void {
    const { GW, GZ, W2, H2, k, ay, Hg, Cg, px, jLo, jHi, edgeJ } = this;
    const gx = (I + 0.5) / SS - 0.5;
    const i0 = Math.max(0, Math.min(GW - 2, Math.floor(gx)));
    const fx = Math.max(0, Math.min(1, gx - i0));
    const jl = Math.min(jLo[i0], jLo[i0 + 1]), jh = Math.max(jHi[i0], jHi[i0 + 1]);
    if (jh < 0) return;
    const JN = (GZ - 1) * SS;
    // rows whose four interpolation corners are all empty cannot draw
    const Ja = Math.max(0, (jl - 1) * SS), Jb = Math.min(JN, (jh + 1) * SS);
    let ybuf = H2;
    let lastJ = -1;
    for (let J = Ja; J < Jb; J++) {
      const gz = J / SS;
      const j0 = Math.min(GZ - 2, Math.floor(gz));
      const fz = gz - j0;
      const a = j0 * GW + i0;
      const h00 = Hg[a], h10 = Hg[a + 1], h01 = Hg[a + GW], h11 = Hg[a + GW + 1];
      const H = (h00 * (1 - fx) + h10 * fx) * (1 - fz) + (h01 * (1 - fx) + h11 * fx) * fz;
      if (H <= 0.15) continue;
      const sy = Math.floor(SS * (ay - gz / 2 - H * k));
      if (sy >= ybuf) continue;
      const ni = (fz < 0.5 ? j0 : j0 + 1) * GW + (fx < 0.5 ? i0 : i0 + 1);
      let cr = Cg[ni * 3], cg = Cg[ni * 3 + 1], cb = Cg[ni * 3 + 2];
      if (cr + cg + cb === 0) {
        cr = Cg[a * 3]; cg = Cg[a * 3 + 1]; cb = Cg[a * 3 + 2];
      }
      const alpha = H < 3 ? Math.round(255 * smoothstep(0.15, 3, H)) : 255;
      const y0 = Math.max(0, sy);
      for (let y = y0, o = (y0 * W2 + I) * 4; y < ybuf; y++, o += W2 * 4) {
        px[o] = cr; px[o + 1] = cg; px[o + 2] = cb; px[o + 3] = alpha;
      }
      if (lastJ >= 0 && J - lastJ > edgeJ && ybuf < H2) {
        // a nearer crest overlaps this farther slope: coloured ridge line along the crest
        for (let y = ybuf - 1; y >= Math.max(y0, ybuf - 2); y--) {
          const o = (y * W2 + I) * 4;
          px[o] = (px[o] + this.oc0 * 2) / 3; px[o + 1] = (px[o + 1] + this.oc1 * 2) / 3; px[o + 2] = (px[o + 2] + this.oc2 * 2) / 3;
        }
      }
      ybuf = y0;
      lastJ = J;
    }
  }

  /** Outline on the left, right and top of the silhouette (the foot stays soft), 2x row y. */
  outlineRow(y: number): void {
    const { W2, H2, A, px, oc0, oc1, oc2 } = this;
    const row = y * W2;
    const dn1 = y < H2 - 1, dn2 = y < H2 - 2;
    for (let x = 0; x < W2; x++) {
      const p = row + x;
      if (A[p]) continue;
      const hit =
        (x > 0 && A[p - 1]) || (x < W2 - 1 && A[p + 1]) || (x > 1 && A[p - 2]) || (x < W2 - 2 && A[p + 2]) ||
        (dn1 && A[p + W2]) || (dn2 && A[p + W2 * 2]);
      if (!hit) continue;
      const o = p * 4;
      const a0 = px[o + 3] / 255;
      px[o] = oc0 * (1 - a0) + px[o] * a0;
      px[o + 1] = oc1 * (1 - a0) + px[o + 1] * a0;
      px[o + 2] = oc2 * (1 - a0) + px[o + 2] * a0;
      px[o + 3] = 255;
    }
  }

  /** 2x2 box filter (premultiplied) of the 2x image into the output pixels, row y. */
  downRow(y: number, out: Uint8ClampedArray): void {
    const { w, W2, px } = this;
    const r0 = y * 2 * W2 * 4, r1 = r0 + W2 * 4;
    for (let x = 0, o = y * w * 4; x < w; x++, o += 4) {
      const p0 = r0 + x * 8, p1 = r1 + x * 8;
      const a0 = px[p0 + 3], a1 = px[p0 + 7], a2 = px[p1 + 3], a3 = px[p1 + 7];
      const as = a0 + a1 + a2 + a3;
      if (as === 0) continue;
      const inv = 1 / as;
      out[o] = (px[p0] * a0 + px[p0 + 4] * a1 + px[p1] * a2 + px[p1 + 4] * a3) * inv;
      out[o + 1] = (px[p0 + 1] * a0 + px[p0 + 5] * a1 + px[p1 + 1] * a2 + px[p1 + 5] * a3) * inv;
      out[o + 2] = (px[p0 + 2] * a0 + px[p0 + 6] * a1 + px[p1 + 2] * a2 + px[p1 + 6] * a3) * inv;
      out[o + 3] = as * 0.25;
    }
  }
}

const job = new MassifJob();

/**
 * Draw a massif into a new canvas of w x h px whose anchor (centre of the footprint's front edge) is at
 * (ax, ay). k = tile / 48.
 */
export function renderMassif(st: MassifStyle, seed: number, k: number, kind: MassifKind, w: number, h: number, ax: number, ay: number): HTMLCanvasElement {
  const r = new Prng(seed);
  const peaks: Peak[] = [];
  const mesa = !!st.mesa && kind === 'hump' && r.chance(0.6);
  if (kind === 'main') {
    peaks.push({ x: r.range(-6, 6), z: r.range(-8, -1), r: r.range(34, 40), h: mesa ? r.range(36, 44) : r.range(56, 66), sharp: true, mesa });
    const side = r.chance(0.5) ? -1 : 1;
    peaks.push({ x: side * r.range(18, 24), z: r.range(-2, 8), r: r.range(22, 28), h: r.range(30, 40), sharp: true, mesa: false });
    if (r.chance(0.6)) peaks.push({ x: -side * r.range(16, 22), z: r.range(0, 10), r: r.range(18, 23), h: r.range(22, 30), sharp: true, mesa: false });
  } else if (kind === 'hump') {
    peaks.push({ x: r.range(-5, 5), z: r.range(-6, 0), r: r.range(36, 42), h: mesa ? r.range(30, 36) : r.range(38, 47), sharp: false, mesa });
    const side = r.chance(0.5) ? -1 : 1;
    peaks.push({ x: side * r.range(14, 20), z: r.range(0, 8), r: r.range(20, 26), h: r.range(22, 30), sharp: true, mesa: false });
  } else {
    peaks.push({ x: r.range(-5, 5), z: r.range(-6, 2), r: r.range(30, 36), h: r.range(24, 32), sharp: false, mesa: false });
    if (r.chance(0.6)) peaks.push({ x: r.range(-14, 14), z: r.range(0, 8), r: r.range(16, 20), h: r.range(16, 22), sharp: true, mesa: false });
  }
  const J = job;
  J.setup(st, k, w, h, ax, ay);
  J.np = peaks.length;
  peaks.forEach((p, i) => {
    J.pX[i] = p.x; J.pZ[i] = p.z; J.pR[i] = p.r; J.pH[i] = p.h;
    J.pT[i] = p.mesa ? 0 : p.sharp ? 1 : 2;
  });
  J.hmax = Math.max(...peaks.map((p) => p.h));
  J.n1 = new PNoise(16, seed ^ 0x51ed);
  J.n2 = new PNoise(32, seed ^ 0x2a7b);
  J.nf = new PNoise(16, seed ^ 0x7c3);

  for (let j = 0; j < J.GZ; j++) J.heightRow(j);
  for (let j = 0; j < J.GZ; j++) J.colourRow(j);
  for (let I = 0; I < J.W2; I++) J.column(I);
  const n2 = J.W2 * J.H2, px = J.px, A = J.A;
  for (let p = 0, o = 3; p < n2; p++, o += 4) A[p] = px[o] > 140 ? 1 : 0;
  for (let y = 0; y < J.H2; y++) J.outlineRow(y);

  const [c, ctx] = makeCanvas(w, h);
  const img = ctx.createImageData(w, h);
  for (let y = 0; y < h; y++) J.downRow(y, img.data);
  ctx.putImageData(img, 0, 0);
  return c;
}
