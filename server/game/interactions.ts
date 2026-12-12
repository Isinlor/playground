// =============================================================================
// Object interactions (agent: server-core). SPEC 2.3 "Interactions" table.
//
// interact() runs the effect of the object whose visit tile a hero just entered. It is used by the move
// handler and (through GameApi.interact) by the battle manager after a hero won a fight on a guarded
// visit tile. startBattle() is the single place where the adventure layer starts battles.
// =============================================================================
import type { Hero, PortalObj, WorldObject } from '../../shared/types';
import type { BattleDefender } from '../types';
import { BACKPACK_MAX, MINE_NAMES, RESOURCE_NAMES } from '../../shared/constants';
import { ARTIFACTS } from '../../shared/data/artifacts';
import { SPELLS } from '../../shared/data/spells';
import { getCreature } from '../../shared/data/creatures';
import { addResources, armyIsEmpty, canLearnSpell, heroMaxMana, isArtifactId, isSpellId } from '../../shared/rules';
import { nearestFreeTile } from '../../shared/pathfinding';
import type { CoreContext } from '../context';
import { emitEvent, notice } from './events';
import { grantXp } from './heroes';
import { placeHero } from './position';
import {
  heroAt, isProtected, monsterInBattle, navFor, playerName, townUnderSiege, visitObjectAt,
} from './queries';
import { captureTown, visitOwnTown } from './towns';
import { areAllied } from './vision';
import { fail, getOwn } from './util';

const STAT_LABEL = { attack: 'Attack', defense: 'Defense', power: 'Power', knowledge: 'Knowledge' } as const;

/**
 * Starts a battle through the battle manager. `paid` movement points are deducted first and refunded if
 * the battle cannot start. Returns true when the battle started. Exceptions from the battle manager are
 * contained (logged, treated as "could not start").
 */
export function startBattle(ctx: CoreContext, hero: Hero, defender: BattleDefender, paid: number): boolean {
  hero.movement = Math.max(0, hero.movement - paid);
  let battleId: string | null = null;
  try {
    battleId = ctx.battles.start({ attackerHeroId: hero.id, defender });
  } catch (e) {
    ctx.core.log.error('battles.start failed', e);
    battleId = null;
  }
  if (battleId === null) {
    const h = getOwn(ctx.world.heroes, hero.id);
    if (h && h.inBattle === null) h.movement += paid;
  }
  ctx.markDirty();
  return battleId !== null;
}

/** Runs the interaction of the object whose visit tile the hero stands on (no-op if none). */
export function interactAtHero(ctx: CoreContext, heroId: string): void {
  const hero = getOwn(ctx.world.heroes, heroId);
  if (!hero || hero.inBattle !== null) return;
  const obj = visitObjectAt(ctx.world, hero.x, hero.y);
  if (obj) interact(ctx, hero, obj);
}

/** The hero entered `obj`'s visit tile: apply the object's effect (SPEC 2.3). */
export function interact(ctx: CoreContext, hero: Hero, obj: WorldObject): void {
  const player = getOwn(ctx.world.players, hero.owner);
  if (!player) return;
  const pid = player.id;
  switch (obj.kind) {
    case 'resource': {
      addResources(player.resources, { [obj.resource]: obj.amount });
      removeObject(ctx, obj.id);
      emitEvent(ctx, pid, {
        type: 'pickup', text: `${hero.name} found ${obj.amount} ${RESOURCE_NAMES[obj.resource]}.`, heroId: hero.id,
        resources: { [obj.resource]: obj.amount },
      });
      ctx.markPlayerDirty(pid);
      break;
    }
    case 'chest': {
      player.resources.gold += obj.gold;
      removeObject(ctx, obj.id);
      emitEvent(ctx, pid, {
        type: 'pickup', text: `${hero.name} opened a chest: ${obj.gold} gold and ${obj.xp} experience.`, heroId: hero.id,
        resources: { gold: obj.gold }, xp: obj.xp,
      });
      grantXp(ctx, hero.id, obj.xp);
      ctx.markPlayerDirty(pid);
      break;
    }
    case 'artifact': {
      if (!isArtifactId(obj.artifact)) {
        removeObject(ctx, obj.id);
        break;
      }
      const def = ARTIFACTS[obj.artifact];
      if (!hero.artifacts[def.slot]) hero.artifacts[def.slot] = obj.artifact;
      else if (hero.backpack.length < BACKPACK_MAX) hero.backpack.push(obj.artifact);
      else {
        ctx.hub.sendTo(pid, { t: 'error', error: `${hero.name}'s backpack is full; the ${def.name} stays here.` });
        break;
      }
      removeObject(ctx, obj.id);
      emitEvent(ctx, pid, { type: 'pickup', text: `${hero.name} found the ${def.name}.`, heroId: hero.id, artifact: obj.artifact });
      break;
    }
    case 'mine': {
      if (obj.owner === pid) break;
      if (obj.owner !== null && areAllied(ctx.world, obj.owner, pid)) {
        notice(ctx, pid, `This ${MINE_NAMES[obj.resource]} belongs to an ally.`, 'info');
        break;
      }
      const prev = obj.owner;
      obj.owner = pid;
      emitEvent(ctx, pid, { type: 'mineCaptured', text: `${hero.name} claimed the ${MINE_NAMES[obj.resource]}.`, mineId: obj.id, by: pid });
      if (prev !== null) {
        emitEvent(ctx, prev, { type: 'mineCaptured', text: `${player.name} seized your ${MINE_NAMES[obj.resource]}!`, mineId: obj.id, by: pid });
      }
      break;
    }
    case 'dwelling': {
      if (obj.owner !== null && obj.owner !== pid && areAllied(ctx.world, obj.owner, pid)) {
        notice(ctx, pid, 'This dwelling belongs to an ally.', 'info');
        break;
      }
      obj.owner = pid;
      emitEvent(ctx, pid, {
        type: 'dwelling', text: `${hero.name} visits a dwelling of ${getCreature(obj.creature).plural}.`, heroId: hero.id, objId: obj.id,
      });
      break;
    }
    case 'shrine': {
      const spell = obj.spell;
      let text: string;
      if (!isSpellId(spell)) text = 'The shrine is silent.';
      else if (hero.spells.includes(spell)) text = `${hero.name} already knows ${SPELLS[spell].name}.`;
      else if (!canLearnSpell(hero, spell)) text = `${SPELLS[spell].name} is too advanced: ${hero.name} needs the Wisdom skill.`;
      else {
        hero.spells.push(spell);
        text = `${hero.name} learned ${SPELLS[spell].name}.`;
      }
      emitEvent(ctx, pid, { type: 'visit', text, heroId: hero.id, objId: obj.id });
      break;
    }
    case 'statue': {
      let text: string;
      if (obj.visitedBy.includes(hero.id)) text = `${hero.name} has already been blessed by this statue.`;
      else {
        hero[obj.stat] += 1;
        obj.visitedBy.push(hero.id);
        text = `${hero.name} gains +1 ${STAT_LABEL[obj.stat]}.`;
      }
      emitEvent(ctx, pid, { type: 'visit', text, heroId: hero.id, objId: obj.id });
      break;
    }
    case 'well': {
      let text: string;
      if (obj.visitedToday.includes(hero.id)) text = `${hero.name} already drank from this well today.`;
      else {
        obj.visitedToday.push(hero.id);
        hero.mana = Math.max(hero.mana, heroMaxMana(hero));
        text = `${hero.name} drinks from the well: mana restored.`;
      }
      emitEvent(ctx, pid, { type: 'visit', text, heroId: hero.id, objId: obj.id });
      break;
    }
    case 'portal':
      usePortal(ctx, hero, obj);
      break;
    case 'town': {
      if (obj.owner === pid) {
        visitOwnTown(ctx, hero, obj, true);
        break;
      }
      if (obj.owner !== null && areAllied(ctx.world, obj.owner, pid)) {
        notice(ctx, pid, 'You cannot enter an allied town.', 'info');
        break;
      }
      if (obj.owner === null && obj.startSite) {
        notice(ctx, pid, 'This town is reserved for new players.', 'info');
        break;
      }
      // The walk checks these before entering; this path is reached after a guard fight on the gate.
      if (isProtected(ctx, obj.owner)) {
        notice(ctx, pid, `${playerName(ctx.world, obj.owner)} is still under newcomer protection.`, 'bad');
        break;
      }
      if (!armyIsEmpty(obj.garrison)) {
        // Only reachable after winning a guard fight on the gate: now face the garrison.
        if (armyIsEmpty(hero.army) || townUnderSiege(ctx.world, obj.id)) {
          notice(ctx, pid, `The garrison of ${obj.name} holds the gate.`, 'bad');
          break;
        }
        startBattle(ctx, hero, { type: 'garrison', townId: obj.id, playerId: obj.owner }, 0);
        break;
      }
      captureTown(ctx, obj.id, pid, hero.id);
      if (hero.x === obj.x && hero.y === obj.y) {
        emitEvent(ctx, pid, { type: 'townEntered', text: `${hero.name} takes possession of ${obj.name}.`, heroId: hero.id, townId: obj.id });
      }
      break;
    }
    case 'monster':
      // Monsters are fought before their tile is entered; never reached in normal play.
      if (!armyIsEmpty(hero.army) && !monsterInBattle(ctx.world, obj.id)) {
        startBattle(ctx, hero, { type: 'monster', objId: obj.id }, 0);
      }
      break;
  }
  ctx.markDirty();
}

/** Teleports the hero to the paired portal (or the nearest free tile next to it). */
function usePortal(ctx: CoreContext, hero: Hero, portal: PortalObj): void {
  const target = getOwn(ctx.world.objects, portal.target);
  if (!target || target.kind !== 'portal' || target.id === portal.id) {
    notice(ctx, hero.owner, 'The portal is dormant.', 'info');
    return;
  }
  let dest: { x: number; y: number } | null = null;
  if (!heroAt(ctx.world, target.x, target.y, hero.id)) dest = { x: target.x, y: target.y };
  else dest = nearestFreeTile(navFor(ctx, hero), target.x, target.y, 3);
  if (!dest) {
    notice(ctx, hero.owner, 'The far side of the portal is blocked.', 'bad');
    return;
  }
  placeHero(ctx, hero, dest.x, dest.y);
  emitEvent(ctx, hero.owner, { type: 'visit', text: `${hero.name} steps through the portal.`, heroId: hero.id, objId: portal.id });
}

/** Deletes a world object (picked up, defeated). */
export function removeObject(ctx: CoreContext, objId: string): void {
  if (getOwn(ctx.world.objects, objId)) delete ctx.world.objects[objId];
  ctx.markDirty();
}

/** `move` onto the hero's own tile: re-opens the town / dwelling the hero stands in. */
export function revisit(ctx: CoreContext, hero: Hero): void {
  const obj = visitObjectAt(ctx.world, hero.x, hero.y);
  if (obj && obj.kind === 'town' && obj.owner === hero.owner) {
    visitOwnTown(ctx, hero, obj, true);
    return;
  }
  if (obj && obj.kind === 'dwelling' && obj.owner === hero.owner) {
    emitEvent(ctx, hero.owner, {
      type: 'dwelling', text: `${hero.name} visits a dwelling of ${getCreature(obj.creature).plural}.`, heroId: hero.id, objId: obj.id,
    });
    return;
  }
  fail(`${hero.name} is already there`);
}

