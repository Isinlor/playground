// Animated unit sprites of the battle view (agent: client-battle). A sprite is the display-model record of
// a unit (model.ts UnitInfo: hex, count, alive, effects) plus its animation state. Positions are in grid
// units (1 = hex radius) relative to the grid origin; (x, y) is the hex center the unit stands on.
import type { CreaturePose } from '../../render/creatures';
import { getCreature } from '../../../shared/data/creatures';
import { hexUnit } from './layout';
import type { UnitInfo } from './model';

/** Nominal creature height (drawCreature `size`) in hex radii for art scale 1. Classic proportions: a
 *  foot soldier stands about two rows tall, big creatures overlap the neighbouring hexes. */
export const UNIT_SIZE = 2.9;
/** The creature's art scale is compressed (drawn height ~ scale^0.65) so the largest creatures do not
 *  swallow half the field while small ones stay readable. */
const SCALE_EXPONENT = -0.35;

/** drawCreature `size` (grid units) of a creature with the given art scale (the art scale is applied on top). */
export function unitSize(artScale: number): number {
  return UNIT_SIZE * Math.pow(Math.max(0.3, artScale), SCALE_EXPONENT);
}
/** Feet sit this far below the hex center (grid units). */
export const FEET_OFFSET = 0.48;

export interface Sprite extends UnitInfo {
  x: number;
  y: number;
  /** Transient offsets (lunges, recoils), grid units. */
  dx: number;
  dy: number;
  /** Flight height above the ground, grid units. */
  lift: number;
  facing: 1 | -1;
  /** Pose forced by the running animation step, null = automatic (idle / hit / dead). */
  pose: CreaturePose | null;
  poseT: number;
  /** Battle-clock time of the last hit (hit pose + flash), -1 = never. */
  hitAt: number;
  flashColor: string;
  flashAt: number;
  /** Battle-clock time of death, -1 = alive, or a corpse from before this message. */
  deathAt: number;
  /** 1 = fully visible; fleeing units fade to 0. */
  fade: number;
  artScale: number;
  /** drawCreature `size` in grid units (see unitSize). */
  size: number;
}

export function defaultFacing(side: 0 | 1): 1 | -1 {
  return side === 0 ? 1 : -1;
}

export function createSprite(info: UnitInfo): Sprite {
  const p = hexUnit(info.c, info.r);
  return {
    ...info,
    effects: [...info.effects],
    x: p.x,
    y: p.y,
    dx: 0,
    dy: 0,
    lift: 0,
    facing: defaultFacing(info.side),
    pose: null,
    poseT: 0,
    hitAt: -1,
    flashColor: '#ff4030',
    flashAt: -1,
    deathAt: -1,
    fade: 1,
    artScale: getCreature(info.creature).art.scale,
    size: unitSize(getCreature(info.creature).art.scale),
  };
}

/** Copies the logical fields of a display record into a sprite and snaps it onto its hex. */
export function assignInfo(s: Sprite, info: UnitInfo, snap: boolean): void {
  s.c = info.c;
  s.r = info.r;
  s.count = info.count;
  s.startCount = info.startCount;
  s.alive = info.alive;
  s.effects = [...info.effects];
  s.defending = info.defending;
  s.waited = info.waited;
  if (snap) placeSprite(s);
}

/** Puts the sprite back on its hex at rest. */
export function placeSprite(s: Sprite): void {
  const p = hexUnit(s.c, s.r);
  s.x = p.x;
  s.y = p.y;
  s.dx = 0;
  s.dy = 0;
  s.lift = 0;
  s.pose = null;
  s.facing = defaultFacing(s.side);
}

/** Ground point under the feet (grid units). */
export function feetPoint(s: Sprite): { x: number; y: number } {
  return { x: s.x + s.dx, y: s.y + s.dy + FEET_OFFSET };
}

/** Drawn figure height in grid units (approximately: the frame's height above the feet). */
export function figureHeight(s: Sprite): number {
  return s.size * s.artScale;
}

/** Roughly the middle of the body (projectile targets, impact bursts). */
export function bodyPoint(s: Sprite): { x: number; y: number } {
  const f = feetPoint(s);
  return { x: f.x, y: f.y - s.lift - figureHeight(s) * 0.5 };
}

/** Above the head (floating text, icons). */
export function headPoint(s: Sprite): { x: number; y: number } {
  const f = feetPoint(s);
  return { x: f.x, y: f.y - s.lift - figureHeight(s) * 1.05 };
}

/** Where a shooter's missile starts (in front of the chest). */
export function launchPoint(s: Sprite): { x: number; y: number } {
  const b = bodyPoint(s);
  return { x: b.x + s.facing * 0.32, y: b.y - 0.12 };
}
