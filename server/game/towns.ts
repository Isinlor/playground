// =============================================================================
// Towns (agent: server-core). SPEC 2.3 (own town interaction), 2.5 (hiring), 2.6.
// =============================================================================
import type { Army, Hero, SpellId, TownObj } from '../../shared/types';
import type { C2S } from '../../shared/protocol';
import { RESOURCE_NAMES } from '../../shared/constants';
import { BUILDINGS, buildingName } from '../../shared/data/buildings';
import { HERO_CLASSES } from '../../shared/data/factions';
import { SPELLS } from '../../shared/data/spells';
import { getCreature } from '../../shared/data/creatures';
import {
  addToArmy, applyBuilding, canBuild, canLearnSpell, hasResources, heroMaxMana, hireArmy, isBuildingId, isCreatureId,
  isResourceId, isSpellId, newHero, normalizeArmy, npcTradeAmount, pickHeroName, recruitCost, rollGuildSpells,
  rollTavernOffers, subtractResources, townLevel,
} from '../../shared/rules';
import type { CoreContext } from '../context';
import { announce, emitEvent, notice } from './events';
import { freeSpotNear, placeHero, revealAround } from './position';
import {
  heroInTown, heroesOf, playerName, requireOwnTown, requirePlayer, townUnderSiege, townsOf, usedHeroNames,
} from './queries';
import { fail, getOwn, hasOwn, requireInt } from './util';

type Msg<T extends C2S['t']> = Extract<C2S, { t: T }>;

/**
 * A hero stands in its own town (SPEC 2.3): learns every guild spell it can (level <= built guild level,
 * canLearnSpell), and mana is restored to max when the town has a mage guild. Emits `townEntered` when
 * `withEvent`. Returns the spells learned.
 */
export function visitOwnTown(ctx: CoreContext, hero: Hero, town: TownObj, withEvent: boolean): SpellId[] {
  const guild = townLevel(town, 'guild');
  const learned: SpellId[] = [];
  for (const s of town.guildSpells) {
    if (!isSpellId(s) || SPELLS[s].level > guild || hero.spells.includes(s) || !canLearnSpell(hero, s)) continue;
    hero.spells.push(s);
    learned.push(s);
  }
  let restored = false;
  if (guild >= 1) {
    const max = heroMaxMana(hero);
    if (hero.mana < max) {
      hero.mana = max;
      restored = true;
    }
  }
  if (withEvent) {
    let text = `${hero.name} entered ${town.name}.`;
    if (learned.length > 0) text += ` Learned ${learned.map((s) => SPELLS[s].name).join(', ')}.`;
    if (restored) text += ' Mana restored.';
    emitEvent(ctx, hero.owner, { type: 'townEntered', text, heroId: hero.id, townId: town.id });
  }
  ctx.markDirty();
  return learned;
}

/** Makes sure a town has guild spells and (if it has a tavern) tavern offers. */
function ensureTownRolls(ctx: CoreContext, town: TownObj): void {
  if (!Array.isArray(town.guildSpells) || town.guildSpells.length === 0) town.guildSpells = rollGuildSpells(ctx.rng);
  if (town.buildings.includes('tavern') && (!Array.isArray(town.tavernOffers) || town.tavernOffers.length === 0)) {
    town.tavernOffers = rollTavernOffers(ctx.rng, town.faction, usedHeroNames(ctx.world));
  }
}

/**
 * Transfers town ownership (garrison already resolved by the caller). The capturing hero (if any) moves
 * onto the gate (or the nearest free tile) and gets the own-town effects (spells, mana) without a
 * `townEntered` event. Increments the capturer's stats.townsCaptured, sends `townCaptured` events to the
 * new and the previous owner and announces the capture to the world.
 */
export function captureTown(ctx: CoreContext, townId: string, playerId: string, heroId: string | null): void {
  const town = getOwn(ctx.world.objects, townId);
  const player = getOwn(ctx.world.players, playerId);
  if (!town || town.kind !== 'town' || !player) return;
  const prev = town.owner;
  town.owner = playerId;
  town.builtToday = false;
  ensureTownRolls(ctx, town);
  if (prev !== playerId) player.stats.townsCaptured += 1;
  if (heroId !== null) {
    const hero = getOwn(ctx.world.heroes, heroId);
    if (hero && hero.owner === playerId) {
      const spot = freeSpotNear(ctx, hero, town.x, town.y, 3);
      if (spot) placeHero(ctx, hero, spot.x, spot.y);
      if (hero.x === town.x && hero.y === town.y) visitOwnTown(ctx, hero, town, false);
    }
  }
  if (prev !== playerId) {
    const prevName = playerName(ctx.world, prev);
    emitEvent(ctx, playerId, {
      type: 'townCaptured', text: `You captured ${town.name}!`, townId: town.id, by: playerId, from: prev,
    });
    if (prev !== null) {
      emitEvent(ctx, prev, {
        type: 'townCaptured', text: `${player.name} captured your town ${town.name}!`, townId: town.id, by: playerId, from: prev,
      });
      ctx.markPlayerDirty(prev);
    }
    announce(ctx, prev !== null ? `${player.name} captured ${town.name} from ${prevName}.` : `${player.name} captured ${town.name}.`);
  }
  ctx.markPlayerDirty(playerId);
  ctx.markDirty();
}

// ----- Intents ------------------------------------------------------------------------------------

export function handleBuild(ctx: CoreContext, playerId: string, msg: Msg<'build'>): void {
  const town = requireOwnTown(ctx, playerId, msg.townId);
  if (!isBuildingId(msg.building)) fail('Unknown building');
  const building = msg.building;
  const player = requirePlayer(ctx, playerId);
  const err = canBuild(town, building, player.resources);
  if (err) fail(err);
  subtractResources(player.resources, BUILDINGS[building].cost);
  applyBuilding(town, building);
  ensureTownRolls(ctx, town);
  if (BUILDINGS[building].kind === 'guild') {
    // A hero visiting the town learns the new spells right away.
    const visitor = heroInTown(ctx.world, town);
    if (visitor && visitor.owner === playerId && visitor.inBattle === null) visitOwnTown(ctx, visitor, town, false);
  }
  notice(ctx, playerId, `${buildingName(town.faction, building)} built in ${town.name}.`, 'good');
  ctx.markPlayerDirty(playerId);
  ctx.markDirty();
}

export function handleRecruit(ctx: CoreContext, playerId: string, msg: Msg<'recruit'>): void {
  const town = requireOwnTown(ctx, playerId, msg.townId);
  if (!isCreatureId(msg.creature)) fail('Unknown creature');
  const creature = msg.creature;
  const count = requireInt(msg.count, 1, 1_000_000, 'count');
  const available = hasOwn(town.available, creature) ? town.available[creature] : 0;
  if (!(available > 0)) fail(`${getCreature(creature).plural} cannot be recruited here`);
  if (count > available) fail(`Only ${available} ${getCreature(creature).plural} are available`);
  const player = requirePlayer(ctx, playerId);
  const cost = recruitCost(creature, count);
  if (!hasResources(player.resources, cost)) fail('Not enough resources');
  let hero: Hero | null = null;
  let army: Army;
  if (msg.toHero === true) {
    const visitor = heroInTown(ctx.world, town);
    if (!visitor || visitor.owner !== playerId) fail('None of your heroes is visiting this town');
    if (visitor.inBattle !== null) fail(`${visitor.name} is in battle`);
    hero = visitor;
    army = normalizeArmy(visitor.army);
  } else {
    if (townUnderSiege(ctx.world, town.id)) fail('The town is under siege');
    army = normalizeArmy(town.garrison);
  }
  if (!addToArmy(army, creature, count)) fail('There is no free slot in that army');
  if (hero) hero.army = army;
  else town.garrison = army;
  subtractResources(player.resources, cost);
  town.available[creature] = available - count;
  ctx.markPlayerDirty(playerId);
  ctx.markDirty();
}

export function handleHireHero(ctx: CoreContext, playerId: string, msg: Msg<'hireHero'>): void {
  const town = requireOwnTown(ctx, playerId, msg.townId);
  if (!town.buildings.includes('tavern')) fail('This town has no tavern');
  if (townUnderSiege(ctx.world, town.id)) fail('The town is under siege');
  const idx = requireInt(msg.offer, 0, town.tavernOffers.length - 1, 'offer');
  const offer = town.tavernOffers[idx];
  if (!offer || !hasOwn(HERO_CLASSES, offer.heroClass)) fail('That hero is no longer available');
  const max = ctx.config.maxHeroes;
  if (heroesOf(ctx.world, playerId).length >= max) fail(`You cannot lead more than ${max} heroes`);
  const player = requirePlayer(ctx, playerId);
  if (!(player.resources.gold >= ctx.config.heroCost)) fail(`Hiring a hero costs ${ctx.config.heroCost} gold`);
  const spot = freeSpotNear(ctx, null, town.x, town.y, 2);
  if (!spot) fail('There is no room around the town gate');

  const heroClass = HERO_CLASSES[offer.heroClass];
  const nameTaken = Object.values(ctx.world.heroes).some((h) => h.name === offer.name);
  const used = usedHeroNames(ctx.world);
  const name = nameTaken ? pickHeroName(heroClass.faction, used, ctx.rng) : offer.name;
  const hero = newHero({
    id: ctx.newId('h'), owner: playerId, name, heroClass: heroClass.id, portrait: offer.portrait,
    x: spot.x, y: spot.y, army: hireArmy(heroClass.faction, ctx.rng),
  });
  ctx.world.heroes[hero.id] = hero;
  player.resources.gold -= ctx.config.heroCost;
  // Replace the hired offer (slot 0 = town faction, slot 1 = any faction).
  used.add(name);
  const fresh = rollTavernOffers(ctx.rng, town.faction, used);
  town.tavernOffers[idx] = fresh[idx] ?? fresh[0];
  revealAround(ctx, hero);
  if (hero.x === town.x && hero.y === town.y) visitOwnTown(ctx, hero, town, false);
  notice(ctx, playerId, `${hero.name} joins your cause in ${town.name}.`, 'good');
  ctx.markPlayerDirty(playerId);
  ctx.markDirty();
}

export function handleTrade(ctx: CoreContext, playerId: string, msg: Msg<'trade'>): void {
  const town = requireOwnTown(ctx, playerId, msg.townId);
  if (!town.buildings.includes('market')) fail('This town has no marketplace');
  if (!isResourceId(msg.give) || !isResourceId(msg.get)) fail('Unknown resource');
  const give = msg.give;
  const get = msg.get;
  if (give === get) fail('Choose two different resources');
  const amount = requireInt(msg.amount, 1, 1_000_000_000, 'amount');
  const player = requirePlayer(ctx, playerId);
  if (!(player.resources[give] >= amount)) fail(`Not enough ${RESOURCE_NAMES[give]}`);
  const markets = townsOf(ctx.world, playerId).filter((t) => t.buildings.includes('market')).length;
  const received = npcTradeAmount(give, get, amount, markets);
  if (received < 1) fail('That amount is too small to trade');
  player.resources[give] -= amount;
  player.resources[get] += received;
  notice(ctx, playerId, `Traded ${amount} ${RESOURCE_NAMES[give]} for ${received} ${RESOURCE_NAMES[get]}.`, 'good');
  ctx.markPlayerDirty(playerId);
}

/** Used by castAdventure (waygate) to re-check a hero after teleporting into a town. */
export function enterTownIfOnGate(ctx: CoreContext, hero: Hero): void {
  for (const t of townsOf(ctx.world, hero.owner)) {
    if (t.x === hero.x && t.y === hero.y) {
      visitOwnTown(ctx, hero, t, true);
      return;
    }
  }
}

