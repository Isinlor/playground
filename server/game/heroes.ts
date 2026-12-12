// =============================================================================
// Heroes (agent: server-core). SPEC 2.5: experience and levels, artifacts, dismissal, defeat/respawn,
// adventure spells (Farsight, Waygate).
// =============================================================================
import type { C2S } from '../../shared/protocol';
import type { PrimaryStat } from '../../shared/types';
import { ARTIFACT_SLOTS } from '../../shared/types';
import { BACKPACK_MAX } from '../../shared/constants';
import { ARTIFACTS } from '../../shared/data/artifacts';
import { FARSIGHT_RADIUS, SPELLS, WAYGATE_MOVE_COST } from '../../shared/data/spells';
import { applyLevelUpChoice, emptyArmy, isArtifactId, isSkillId, isSpellId, processLevelUps } from '../../shared/rules';
import { compareObjectIds } from '../../shared/pathfinding';
import type { CoreContext } from '../context';
import { emitEvent, notice } from './events';
import { freeSpotNear, placeHero, randomSafeTile } from './position';
import { heroesOf, requireIdleHero, requireOwnHero, townUnderSiege, townsOf } from './queries';
import { enterTownIfOnGate } from './towns';
import { dist2, fail, getOwn, requireInt } from './util';

type Msg<T extends C2S['t']> = Extract<C2S, { t: T }>;

const STAT_NAMES: Record<PrimaryStat, string> = { attack: 'Attack', defense: 'Defense', power: 'Power', knowledge: 'Knowledge' };
/** Experience is capped far above the max level requirement (keeps the arithmetic exact). */
const MAX_XP = 1_000_000_000;

/** Adds experience; every level gained queues a LevelUpChoice and emits a `levelUp` event. */
export function grantXp(ctx: CoreContext, heroId: string, xp: number): void {
  const hero = getOwn(ctx.world.heroes, heroId);
  if (!hero || typeof xp !== 'number' || !Number.isFinite(xp) || xp <= 0) return;
  hero.xp = Math.min(MAX_XP, hero.xp + Math.floor(xp));
  const choices = processLevelUps(hero, ctx.rng);
  for (const c of choices) {
    emitEvent(ctx, hero.owner, {
      type: 'levelUp', text: `${hero.name} reached level ${c.level}! (+1 ${STAT_NAMES[c.stat]})`, heroId: hero.id,
    });
  }
  ctx.markDirty();
}

/**
 * A defeated (or retreating, `keepArmy`) hero (SPEC 2.5): army emptied unless keepArmy, inBattle cleared,
 * movement 0, mana/level/skills kept; moved to the gate (or nearest free tile) of the owner's town
 * nearest to where it stood (home town first on ties; besieged towns are skipped), else to a random
 * free tile with no monster within 3 tiles. Never back onto the tile where it was beaten: a hero beaten
 * on its own town gate goes to a free tile next to the town instead, so the winner can enter the town
 * (it would otherwise keep blocking the gate it just lost).
 */
export function respawnDefeatedHero(ctx: CoreContext, heroId: string, keepArmy = false): void {
  const hero = getOwn(ctx.world.heroes, heroId);
  if (!hero) return;
  const origin = { x: hero.x, y: hero.y };
  hero.inBattle = null;
  if (!keepArmy) hero.army = emptyArmy();
  hero.movement = 0;
  const home = getOwn(ctx.world.players, hero.owner)?.homeTownId ?? null;
  const towns = townsOf(ctx.world, hero.owner).filter((t) => !townUnderSiege(ctx.world, t.id));
  towns.sort((a, b) => {
    const d = dist2(a.x, a.y, origin.x, origin.y) - dist2(b.x, b.y, origin.x, origin.y);
    if (d !== 0) return d;
    if (a.id === home) return -1;
    if (b.id === home) return 1;
    return compareObjectIds(a.id, b.id);
  });
  for (const t of towns) {
    let spot = freeSpotNear(ctx, hero, t.x, t.y, 3);
    // Without `self` the hero's own tile counts as occupied, so the search skips it.
    if (spot && spot.x === origin.x && spot.y === origin.y) spot = freeSpotNear(ctx, null, t.x, t.y, 3);
    if (spot) {
      placeHero(ctx, hero, spot.x, spot.y);
      return;
    }
  }
  const tile = randomSafeTile(ctx, hero);
  if (tile) placeHero(ctx, hero, tile.x, tile.y);
  ctx.markDirty();
}

// ----- Intents ---------------------------------------------------------------------------------------

export function handleLevelUp(ctx: CoreContext, playerId: string, msg: Msg<'levelUp'>): void {
  const hero = requireOwnHero(ctx, playerId, msg.heroId);
  if (msg.skill !== null && !isSkillId(msg.skill)) fail('Unknown skill');
  if (hero.levelUps.length === 0) fail(`${hero.name} has no pending level-up`);
  const err = applyLevelUpChoice(hero, msg.skill);
  if (err) fail(err);
  ctx.markDirty();
}

export function handleEquip(ctx: CoreContext, playerId: string, msg: Msg<'equip'>): void {
  const hero = requireIdleHero(ctx, playerId, msg.heroId);
  if (hero.backpack.length === 0) fail('The backpack is empty');
  const i = requireInt(msg.backpackIndex, 0, hero.backpack.length - 1, 'backpack slot');
  const art = hero.backpack[i];
  if (!isArtifactId(art)) fail('Unknown artifact');
  const slot = ARTIFACTS[art].slot;
  const current = hero.artifacts[slot];
  hero.artifacts[slot] = art;
  if (current) hero.backpack[i] = current;
  else hero.backpack.splice(i, 1);
  ctx.markDirty();
}

export function handleUnequip(ctx: CoreContext, playerId: string, msg: Msg<'unequip'>): void {
  const hero = requireIdleHero(ctx, playerId, msg.heroId);
  const slot = msg.slot;
  if (!(ARTIFACT_SLOTS as readonly string[]).includes(slot)) fail('Unknown artifact slot');
  const art = hero.artifacts[slot];
  if (!art) fail('Nothing is equipped in that slot');
  if (hero.backpack.length >= BACKPACK_MAX) fail('The backpack is full');
  delete hero.artifacts[slot];
  hero.backpack.push(art);
  ctx.markDirty();
}

export function handleDismissHero(ctx: CoreContext, playerId: string, msg: Msg<'dismissHero'>): void {
  const hero = requireIdleHero(ctx, playerId, msg.heroId);
  if (heroesOf(ctx.world, playerId).length <= 1 && townsOf(ctx.world, playerId).length === 0) {
    fail('You must keep at least one hero while you own no town');
  }
  delete ctx.world.heroes[hero.id];
  notice(ctx, playerId, `${hero.name} has left your service.`, 'info');
  ctx.markDirty();
}

export function handleCastAdventure(ctx: CoreContext, playerId: string, msg: Msg<'castAdventure'>): void {
  const hero = requireIdleHero(ctx, playerId, msg.heroId);
  if (!isSpellId(msg.spell)) fail('Unknown spell');
  const spell = msg.spell;
  const def = SPELLS[spell];
  if (def.target !== 'adventure') fail(`${def.name} can only be cast in battle`);
  if (!hero.spells.includes(spell)) fail(`${hero.name} does not know ${def.name}`);
  if (hero.mana < def.mana) fail('Not enough mana');

  if (spell === 'farsight') {
    hero.mana -= def.mana;
    const revealed = ctx.core.explored.reveal(playerId, hero.x, hero.y, FARSIGHT_RADIUS);
    notice(ctx, playerId, `${hero.name} casts ${def.name}: ${revealed} new tiles revealed.`, 'good');
    ctx.markDirty();
    return;
  }

  if (spell === 'waygate') {
    if (hero.movement < WAYGATE_MOVE_COST) fail(`${def.name} needs ${WAYGATE_MOVE_COST} movement points`);
    const towns = townsOf(ctx.world, playerId)
      .filter((t) => !(t.x === hero.x && t.y === hero.y) && !townUnderSiege(ctx.world, t.id))
      .sort((a, b) => dist2(a.x, a.y, hero.x, hero.y) - dist2(b.x, b.y, hero.x, hero.y) || compareObjectIds(a.id, b.id));
    if (towns.length === 0) fail('You have no other town to travel to');
    for (const t of towns) {
      const spot = freeSpotNear(ctx, hero, t.x, t.y, 2);
      if (!spot) continue;
      hero.mana -= def.mana;
      hero.movement -= WAYGATE_MOVE_COST;
      placeHero(ctx, hero, spot.x, spot.y);
      notice(ctx, playerId, `${hero.name} steps through a ${def.name} to ${t.name}.`, 'good');
      enterTownIfOnGate(ctx, hero);
      ctx.markDirty();
      return;
    }
    fail('Every town gate is blocked');
  }

  fail(`${def.name} cannot be cast on the adventure map`);
}
