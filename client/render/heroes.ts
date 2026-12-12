// Heroes on the adventure map and hero portraits (agent: map-art).
// drawHeroOnMap: a barded horse with a caped rider (faction helmet or hood, class weapon), a banner
// pole with a waving flag in the player's colour, a trot cycle with a bob while moving and a soft
// ground shadow. The horse+rider frames are baked once per (faction, class kind, colour, facing,
// frame, tile size); a frame costs one shadow blit, one sprite blit, the flag and (casters) a glow.
// heroPortrait: a seeded procedural bust in a faction frame (client/render/map/portrait.ts), cached.
import type { PlayerColor } from '../../shared/constants';
import type { FactionId, HeroClassId, HeroPublic } from '../../shared/types';
import { HERO_CLASSES } from '../../shared/data/factions';
import { makeCanvas } from './paint';
import { drawFlag, drawGlow } from './map/kit';
import { riderFrame } from './map/rider';
import { renderPortrait } from './map/portrait';

function classKind(heroClass: string): 'might' | 'magic' {
  return HERO_CLASSES[heroClass as HeroClassId]?.kind === 'magic' ? 'magic' : 'might';
}

const ORB_RGB: Record<FactionId, string> = {
  dominion: '255,236,150',
  sylvan: '170,255,140',
  covenant: '190,140,255',
};

const shadowCache = new Map<number, HTMLCanvasElement>();

/** Cached soft ground shadow for a mounted hero (an ellipse 0.84T x 0.26T). */
function heroShadow(T: number): HTMLCanvasElement {
  const key = Math.round(T);
  let c = shadowCache.get(key);
  if (!c) {
    const w = Math.ceil(T * 0.9), h = Math.ceil(T * 0.3);
    const [cv, ctx] = makeCanvas(w, h);
    const g = ctx.createRadialGradient(0, 0, 0, 0, 0, w / 2);
    g.addColorStop(0, 'rgba(10,16,6,0.42)');
    g.addColorStop(0.55, 'rgba(10,16,6,0.26)');
    g.addColorStop(1, 'rgba(10,16,6,0)');
    ctx.translate(w / 2, h / 2);
    ctx.scale(1, h / w);
    ctx.fillStyle = g;
    ctx.beginPath();
    ctx.arc(0, 0, w / 2, 0, Math.PI * 2);
    ctx.fill();
    shadowCache.set(key, cv);
    c = cv;
  }
  return c;
}

/** Draw a mounted hero with a banner in the player's color. (px,py) = top-left of the hero's tile. */
export function drawHeroOnMap(ctx: CanvasRenderingContext2D, hero: HeroPublic, px: number, py: number, tile: number, color: PlayerColor, t: number, moving: boolean): void {
  const T = tile, k = T / 48;
  const facing: 1 | -1 = hero.facing < 0 ? -1 : 1;
  const kind = classKind(hero.heroClass);
  // trot: 4 frames at 8 fps (a two-beat gait, so the body bobs twice per stride)
  const frame = moving ? 1 + (Math.floor(t * 8) % 4) : 0;
  const bob = moving ? -Math.abs(Math.sin(t * Math.PI * 4)) * 1.5 * k : 0;
  const gx = px + T / 2, gy = py + T * 0.86;
  const sh = heroShadow(T);
  ctx.drawImage(sh, gx - sh.width / 2 + 1.5 * k, gy - sh.height / 2);
  const f = riderFrame(hero.faction, kind, color, facing, frame, T);
  const x0 = Math.round(gx - f.ax), y0 = Math.round(gy - f.ay + bob);
  ctx.drawImage(f.c, x0, y0);
  const bx = x0 + f.ax, by = y0 + f.ay;
  // a little per-hero phase so neighbouring banners do not wave in lockstep
  const ph = (hero.portrait % 97) * 0.37;
  drawFlag(ctx, k, bx + f.pole[0], by + f.pole[1], 0, color, t * (moving ? 1.5 : 1), ph, facing > 0 ? -1 : 1, 1.05);
  if (f.orb) {
    const pulse = 0.55 + 0.25 * Math.sin(t * 3.1 + ph);
    drawGlow(ctx, bx + f.orb[0], by + f.orb[1], 8 * k, ORB_RGB[hero.faction] ?? ORB_RGB.dominion, pulse);
  }
}

const cache = new Map<string, HTMLCanvasElement>();

/** Cached procedural hero portrait (square canvas of `size` px). */
export function heroPortrait(hero: { portrait: number; faction: FactionId; heroClass: string }, size: number): HTMLCanvasElement {
  const s = Math.max(8, Math.round(size));
  const key = `${hero.portrait}|${hero.faction}|${hero.heroClass}|${s}`;
  let c = cache.get(key);
  if (!c) {
    c = renderPortrait(hero.portrait, hero.faction, classKind(hero.heroClass), s);
    if (cache.size > 400) cache.clear();
    cache.set(key, c);
  }
  return c;
}
