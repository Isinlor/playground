// Adventure-map object sprites (agent: map-art).
// Every object kind has an original procedural sprite, baked once per (variant, tile size) into a cached
// canvas; only cheap overlays (waving flags, flames, pulsing glows, portal swirl, sparkles, the artifact's
// bob) are drawn per frame. Sprites are anchored on the object's visit tile and cover its footprint
// (OBJECT_FOOTPRINTS): towns 3x2 with the gate on the bottom-centre visit tile; mines and dwellings 2x2
// with the entrance on the bottom-right visit tile; everything else 1x1.
import { NEUTRAL_COLOR, type PlayerColor } from '../../shared/constants';
import type { TownObj, WorldObject } from '../../shared/types';
import { ARTIFACTS } from '../../shared/data/artifacts';
import { SPELLS } from '../../shared/data/spells';
import { getCreature } from '../../shared/data/creatures';
import { makeCanvas } from './paint';
import { drawCreature, creatureSprite } from './creatures';
import { drawFlag, drawFlame, drawGlow } from './map/kit';
import { townArt } from './map/towns';
import {
  artifactItem, chestArt, dwellingArt, hexRgb, mineArt, pedestalArt, portalArt, portalFront, portalSwirl,
  resourceArt, shrineArt, statueArt, wellArt, type SiteArt,
} from './map/sites';

type Ctx = CanvasRenderingContext2D;

/** Fort level 0..3 of a town from its buildings. */
function fortLevel(t: TownObj): number {
  const b = t.buildings;
  return b.includes('fort3') ? 3 : b.includes('fort2') ? 2 : b.includes('fort1') ? 1 : 0;
}

const starCache = new Map<number, HTMLCanvasElement>();

/** Cached four-point twinkle star. */
function starSprite(T: number): HTMLCanvasElement {
  const key = Math.round(T);
  let c = starCache.get(key);
  if (!c) {
    const k = T / 48;
    const S = Math.ceil(9 * k) | 1;
    const [cv, ctx] = makeCanvas(S, S);
    const m = S / 2;
    const g = ctx.createRadialGradient(m, m, 0, m, m, m);
    g.addColorStop(0, 'rgba(255,255,230,0.9)');
    g.addColorStop(0.3, 'rgba(255,240,170,0.35)');
    g.addColorStop(1, 'rgba(255,230,150,0)');
    ctx.fillStyle = g;
    ctx.fillRect(0, 0, S, S);
    ctx.fillStyle = 'rgba(255,255,240,0.95)';
    ctx.beginPath();
    ctx.moveTo(m, 0);
    ctx.lineTo(m + 0.7 * k, m - 0.7 * k);
    ctx.lineTo(S, m);
    ctx.lineTo(m + 0.7 * k, m + 0.7 * k);
    ctx.lineTo(m, S);
    ctx.lineTo(m - 0.7 * k, m + 0.7 * k);
    ctx.lineTo(0, m);
    ctx.lineTo(m - 0.7 * k, m - 0.7 * k);
    ctx.closePath();
    ctx.fill();
    starCache.set(key, cv);
    c = cv;
  }
  return c;
}

const natHeight = new Map<string, number>();

/** Nominal draw size for a map monster: about one tile tall, big creatures up to ~1.4 tiles. */
function monsterSize(id: string, T: number): number {
  let h = natHeight.get(id);
  if (h === undefined) {
    // measure the idle sprite once: opaque height per unit of nominal size
    const ref = 64;
    const c = creatureSprite(id, ref, -1);
    const cx = c.getContext('2d');
    h = 1;
    if (cx) {
      const d = cx.getImageData(0, 0, c.width, c.height).data;
      let top = c.height;
      for (let i = 3; i < d.length; i += 4) if (d[i] > 100) { top = Math.floor((i >> 2) / c.width); break; }
      h = Math.max(0.3, (c.height - top) / ref);
    }
    natHeight.set(id, h);
  }
  const target = Math.min(1.4, Math.max(0.95, h * 0.95)) * T;
  return target / h;
}

function blit(ctx: Ctx, a: SiteArt, x: number, y: number): void {
  const s = a.sprite;
  ctx.drawImage(s.c, Math.round(x - s.ax), Math.round(y - s.ay));
}

/** Per-frame overlays of a site: glows (pulsing), sparkles (twinkling), flames and the owner flag. */
function overlays(ctx: Ctx, a: SiteArt, x: number, y: number, k: number, t: number, ph: number, flag: PlayerColor | null, T: number): void {
  for (let i = 0; i < a.glows.length; i++) {
    const g = a.glows[i];
    drawGlow(ctx, x + g.x, y + g.y, g.r, g.color, 0.5 + 0.25 * Math.sin(t * 2.2 + i * 1.9 + ph));
  }
  if (a.sparkles.length) {
    const st = starSprite(T);
    const prevA = ctx.globalAlpha;
    for (let i = 0; i < a.sparkles.length; i++) {
      const [sx, sy, sz] = a.sparkles[i];
      const v = Math.sin(t * 2.6 + i * 2.39 + ph);
      if (v <= 0.55) continue;
      const al = (v - 0.55) / 0.45;
      ctx.globalAlpha = prevA * al;
      const w = st.width * sz * (0.6 + 0.4 * al);
      ctx.drawImage(st, x + sx - w / 2, y + sy - w / 2, w, w);
    }
    ctx.globalAlpha = prevA;
  }
  for (let i = 0; i < a.fires.length; i++) {
    const f = a.fires[i];
    drawFlame(ctx, k, x + f.x, y + f.y, f.s, t, ph + i * 2.3);
  }
  if (flag && a.flag) {
    const f = a.flag;
    drawFlag(ctx, k, x + f.x, y + f.y, f.h, flag, t, ph, f.dir, f.s);
  }
}

/** Draw a map object. (px,py) = top-left pixel of the object's VISIT tile; tile = tile size in px; t = time in seconds.
 *  The sprite may extend over its footprint tiles (left/up, see OBJECT_FOOTPRINTS) and above. */
export function drawMapObject(ctx: CanvasRenderingContext2D, obj: WorldObject, px: number, py: number, tile: number, t: number, ownerColor: PlayerColor | null): void {
  const T = tile;
  const k = T / 48;
  const owner = ownerColor ?? NEUTRAL_COLOR;
  const ph = ((obj.x * 7 + obj.y * 13) % 17) * 0.37; // per-object animation phase
  switch (obj.kind) {
    case 'town': {
      const art = townArt(obj.faction, fortLevel(obj), T);
      const x = px + T / 2, y = py + T;
      const s = art.sprite;
      ctx.drawImage(s.c, Math.round(x - s.ax), Math.round(y - s.ay));
      for (let i = 0; i < art.glows.length; i++) {
        const g = art.glows[i];
        drawGlow(ctx, x + g.x, y + g.y, g.r, g.color, 0.55 + 0.25 * Math.sin(t * 2.1 + i * 1.7 + ph));
      }
      for (let i = 0; i < art.fires.length; i++) {
        const f = art.fires[i];
        drawFlame(ctx, k, x + f.x, y + f.y, f.s, t, ph + i * 2.3);
      }
      for (let i = 0; i < art.flags.length; i++) {
        const f = art.flags[i];
        drawFlag(ctx, k, x + f.x, y + f.y, f.h, owner, t, ph + i * 1.3, f.dir, f.s);
      }
      return;
    }
    case 'mine': {
      const a = mineArt(obj.resource, T);
      const x = px, y = py + T; // bottom-centre of the 2x2 footprint
      blit(ctx, a, x, y);
      overlays(ctx, a, x, y, k, t, ph, owner, T);
      return;
    }
    case 'dwelling': {
      const def = getCreature(obj.creature);
      const a = dwellingArt(def, T);
      const x = px, y = py + T;
      blit(ctx, a, x, y);
      // a small figure of the resident creature by the entrance
      const size = Math.round(T * 0.42);
      const cs = creatureSprite(obj.creature, size, -1);
      ctx.drawImage(cs, Math.round(x + T * 0.78 - cs.width / 2), Math.round(y - T * 0.06 - cs.height));
      overlays(ctx, a, x, y, k, t, ph, owner, T);
      return;
    }
    case 'resource': {
      const a = resourceArt(obj.resource, T * 1.4);
      const x = px + T / 2, y = py + T * 0.88;
      blit(ctx, a, x, y);
      overlays(ctx, a, x, y, k, t, ph, null, T);
      return;
    }
    case 'chest': {
      const a = chestArt(T * 1.35);
      const x = px + T / 2, y = py + T * 0.86;
      blit(ctx, a, x, y);
      overlays(ctx, a, x, y, k, t, ph, null, T);
      return;
    }
    case 'artifact': {
      const def = ARTIFACTS[obj.artifact];
      const color = def?.icon.color ?? '#e8c547';
      const a = pedestalArt(T * 1.25);
      const x = px + T / 2, y = py + T * 0.88;
      blit(ctx, a, x, y);
      const bob = Math.sin(t * 2 + ph) * 1.6 * k;
      const iy = y - 27 * k + bob;
      drawGlow(ctx, x, iy, 17 * k, hexRgb(color), 0.55 + 0.25 * Math.sin(t * 3 + ph));
      const item = artifactItem(def?.icon.shape ?? 'orb', color, T * 1.3);
      ctx.drawImage(item, Math.round(x - item.width / 2), Math.round(iy - item.height / 2));
      // twinkles circling the item
      const st = starSprite(T);
      for (let i = 0; i < 3; i++) {
        const ang = t * 1.6 + (i / 3) * Math.PI * 2 + ph;
        const v = 0.5 + 0.5 * Math.sin(t * 3.1 + i * 2);
        const prevA = ctx.globalAlpha;
        ctx.globalAlpha = prevA * v;
        ctx.drawImage(st, x + Math.cos(ang) * 11 * k - st.width / 2, iy + Math.sin(ang) * 4 * k - st.height / 2);
        ctx.globalAlpha = prevA;
      }
      return;
    }
    case 'monster': {
      const x = px + T / 2, y = py + T * 0.86;
      drawCreature(ctx, obj.creature, x, y, monsterSize(obj.creature, T), { facing: -1, pose: 'idle', t: t + ph });
      return;
    }
    case 'shrine': {
      const color = SPELLS[obj.spell]?.icon.color ?? '#b48cff';
      const a = shrineArt(color, T);
      const x = px + T / 2, y = py + T * 0.88;
      blit(ctx, a, x, y);
      overlays(ctx, a, x, y, k, t, ph, null, T);
      // floating mote of the spell's colour under the dome
      const my = y - 15 * k + Math.sin(t * 2.4 + ph) * 1.4 * k;
      drawGlow(ctx, x, my, 7 * k, hexRgb(color), 0.9);
      return;
    }
    case 'statue': {
      const a = statueArt(obj.stat, T);
      const x = px + T / 2, y = py + T * 0.88;
      blit(ctx, a, x, y);
      overlays(ctx, a, x, y, k, t, ph, null, T);
      return;
    }
    case 'well': {
      const a = wellArt(T);
      const x = px + T / 2, y = py + T * 0.88;
      blit(ctx, a, x, y);
      return;
    }
    case 'portal': {
      const back = portalArt(T), front = portalFront(T);
      const x = px + T / 2, y = py + T * 0.88;
      blit(ctx, back, x, y);
      const sw = portalSwirl(T);
      const cy = y - 22 * k;
      ctx.save();
      ctx.translate(x, cy);
      ctx.rotate(t * 1.3);
      ctx.drawImage(sw, -sw.width / 2, -sw.height / 2);
      ctx.restore();
      blit(ctx, front, x, y);
      drawGlow(ctx, x, cy, 22 * k, '150,120,255', 0.4 + 0.2 * Math.sin(t * 2.5 + ph));
      return;
    }
  }
}
