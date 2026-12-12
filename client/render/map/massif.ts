// Height-field mountain massifs (agent: map-art).
// Each sprite is a small procedural height field (union of ridged peaks inside an elliptical footprint)
// rendered front-to-back in a 3/4 projection, voxel-span style. Per-sample normals give lit left faces
// and shadowed right faces; ridges get coloured edge lines where a nearer crest overlaps a farther slope.
// Rendered at 2x and downsampled for soft edges. Results are cached by the caller.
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
  const hmax = Math.max(...peaks.map((p) => p.h));
  const n1 = new PNoise(16, seed ^ 0x51ed);
  const n2 = new PNoise(32, seed ^ 0x2a7b);
  const nf = new PNoise(16, seed ^ 0x7c3);

  // ---- height grid: one sample per output px horizontally, per 1/k base unit of true depth
  const GW = w;
  const GZ = Math.ceil(FOOT_Z * 2 * k) + 1;
  const Hg = new Float32Array(GW * GZ);
  const Rg = new Float32Array(GW * GZ); // ridge value (crest = 1) for colouring
  for (let j = 0; j < GZ; j++) {
    const z = FOOT_Z - j / k;
    for (let i = 0; i < GW; i++) {
      const x = (i + 0.5 - ax) / k;
      const e = (x * x) / (FOOT_RX * FOOT_RX) + (z * z) / (FOOT_Z * FOOT_Z);
      if (e >= 1) continue;
      let H = 0, R = 0.5;
      for (const p of peaks) {
        const dx = x - p.x, dz = z - p.z;
        const d = Math.sqrt(dx * dx + dz * dz);
        const t = d / p.r;
        if (t >= 1) continue;
        const u = (Math.atan2(dz, dx) / (Math.PI * 2) + 0.5) * 16;
        const v = t * 4 + p.x * 0.1;
        const rn = 0.6 * n1.at(u, v) + 0.4 * n2.at(u * 2.5, v * 2);
        const ridge = 1 - Math.abs(2 * rn - 1);
        let prof: number;
        if (p.mesa) prof = Math.min(1, (1 - t) * 2.6);
        else if (p.sharp) prof = Math.pow(1 - t, 1.25);
        else prof = Math.pow(1 - Math.pow(t, 1.5), 1.5);
        const amp = p.mesa ? 0.22 : 0.62;
        const hh = p.h * prof * (1 + amp * (ridge - 0.6) * Math.min(1, t * 3.5));
        if (hh > H) {
          H = hh;
          R = ridge;
        }
      }
      if (H <= 0) continue;
      H += (nf.at(x / 5, z / 5) - 0.5) * 3 * Math.min(1, H / 8);
      H *= smoothstep(1, 0.6, e);
      Hg[j * GW + i] = Math.max(0, H);
      Rg[j * GW + i] = R;
    }
  }

  // ---- colour grid
  const Cg = new Uint8ClampedArray(GW * GZ * 3);
  const ramp = st.ramp;
  const rampAt = (t: number, out: number[]) => {
    const f = Math.max(0, Math.min(0.999, t)) * (ramp.length - 1);
    const a = Math.floor(f), b = a + 1, m = f - a;
    out[0] = ramp[a][0] + (ramp[b][0] - ramp[a][0]) * m;
    out[1] = ramp[a][1] + (ramp[b][1] - ramp[a][1]) * m;
    out[2] = ramp[a][2] + (ramp[b][2] - ramp[a][2]) * m;
  };
  const col = [0, 0, 0];
  const snowLine = st.snow * hmax;
  const step = 2 / k;
  for (let j = 0; j < GZ; j++) {
    for (let i = 0; i < GW; i++) {
      const gi = j * GW + i;
      const H = Hg[gi];
      if (H <= 0) continue;
      const hl = i > 0 ? Hg[gi - 1] : H, hr = i < GW - 1 ? Hg[gi + 1] : H;
      const hf = j > 0 ? Hg[gi - GW] : H, hb = j < GZ - 1 ? Hg[gi + GW] : H;
      const dhdx = (hr - hl) / step;
      const dhdz = (hf - hb) / step;
      const nl = Math.hypot(dhdx, 1, dhdz);
      const nx = -dhdx / nl, ny = 1 / nl, nz = -dhdz / nl;
      const d = nx * L[0] + ny * L[1] + nz * L[2];
      const x = (i + 0.5 - ax) / k, z = FOOT_Z - j / k;
      const grain = nf.at(x / 2.2 + 40, z / 2.2) - 0.5;
      let lum = 0.08 + 1.02 * Math.max(0, d) + 0.08 * (H / hmax) + grain * 0.12 - (0.55 - Rg[gi]) * 0.3;
      lum = Math.max(0, Math.min(1, lum));
      rampAt(lum, col);
      let cr = col[0], cg = col[1], cb = col[2];
      if (st.strata) {
        // horizontal sediment bands
        const band = (H / 13 + grain * 0.4 + 10) % 1;
        if (band < 0.45) { cr *= 0.9; cg *= 0.84; cb *= 0.8; }
        else if (band < 0.5) { cr = cr * 0.88 + 255 * 0.12; cg = cg * 0.88 + 228 * 0.12; cb = cb * 0.88 + 186 * 0.12; }
      }
      if (st.moss) {
        const m = smoothstep(0.62, 0.95, ny) * smoothstep(0.55, 0.3, H / hmax) * (0.5 + grain);
        cr += (86 - cr) * m * 0.7; cg += (110 - cg) * m * 0.7; cb += (52 - cb) * m * 0.7;
      }
      if (snowLine < hmax && H > snowLine + grain * 10 && ny > 0.5) {
        const s = Math.max(0, Math.min(1, lum * 1.15));
        const sr = 142 + (255 - 142) * s, sg = 162 + (255 - 162) * s, sb = 196 + (255 - 196) * s;
        const a = smoothstep(0.5, 0.62, ny);
        cr += (sr - cr) * a; cg += (sg - cg) * a; cb += (sb - cb) * a;
      }
      if (st.lava) {
        // embers glowing in the gullies of the lower slopes
        const g = smoothstep(0.42, 0.12, Rg[gi]) * smoothstep(0.8, 0.2, H / hmax) * (0.6 + grain * 1.2);
        cr += 255 * g * 0.9; cg += 110 * g * 0.9; cb += 20 * g * 0.9;
      }
      if (H < 7) {
        const f = (1 - H / 7) * 0.55;
        cr += (st.foot[0] - cr) * f; cg += (st.foot[1] - cg) * f; cb += (st.foot[2] - cb) * f;
      }
      Cg[gi * 3] = cr;
      Cg[gi * 3 + 1] = cg;
      Cg[gi * 3 + 2] = cb;
    }
  }

  // ---- voxel-span render at 2x, front to back
  const SS = 2;
  const W2 = w * SS, H2 = h * SS;
  const [hc, hctx] = makeCanvas(W2, H2);
  const img = hctx.createImageData(W2, H2);
  const px = img.data;
  const edgeJ = Math.max(4, 10 * k * SS / 2);
  const oc = st.outline;
  for (let I = 0; I < W2; I++) {
    const gx = (I + 0.5) / SS - 0.5;
    const i0 = Math.max(0, Math.min(GW - 2, Math.floor(gx)));
    const fx = Math.max(0, Math.min(1, gx - i0));
    let ybuf = H2;
    let lastJ = -1;
    const JN = (GZ - 1) * SS;
    for (let J = 0; J < JN; J++) {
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
      for (let y = y0; y < ybuf; y++) {
        const o = (y * W2 + I) * 4;
        px[o] = cr; px[o + 1] = cg; px[o + 2] = cb; px[o + 3] = alpha;
      }
      if (lastJ >= 0 && J - lastJ > edgeJ && ybuf < H2) {
        // a nearer crest overlaps this farther slope: coloured ridge line along the crest
        for (let y = ybuf - 1; y >= Math.max(y0, ybuf - 2); y--) {
          const o = (y * W2 + I) * 4;
          px[o] = (px[o] + oc[0] * 2) / 3; px[o + 1] = (px[o + 1] + oc[1] * 2) / 3; px[o + 2] = (px[o + 2] + oc[2] * 2) / 3;
        }
      }
      ybuf = y0;
      lastJ = J;
    }
  }
  // outline on the left, right and top of the silhouette (the foot stays soft)
  const A = new Uint8Array(W2 * H2);
  for (let p = 0; p < W2 * H2; p++) A[p] = px[p * 4 + 3] > 140 ? 1 : 0;
  for (let y = 0; y < H2; y++) {
    for (let x = 0; x < W2; x++) {
      const p = y * W2 + x;
      if (A[p]) continue;
      const hit =
        (x > 0 && A[p - 1]) || (x < W2 - 1 && A[p + 1]) || (x > 1 && A[p - 2]) || (x < W2 - 2 && A[p + 2]) ||
        (y < H2 - 1 && A[p + W2]) || (y < H2 - 2 && A[p + W2 * 2]);
      if (!hit) continue;
      const o = p * 4;
      const a0 = px[o + 3] / 255;
      px[o] = oc[0] * (1 - a0) + px[o] * a0;
      px[o + 1] = oc[1] * (1 - a0) + px[o + 1] * a0;
      px[o + 2] = oc[2] * (1 - a0) + px[o + 2] * a0;
      px[o + 3] = 255;
    }
  }
  hctx.putImageData(img, 0, 0);
  const [c, ctx] = makeCanvas(w, h);
  ctx.imageSmoothingEnabled = true;
  ctx.imageSmoothingQuality = 'high';
  ctx.drawImage(hc, 0, 0, w, h);
  return c;
}
