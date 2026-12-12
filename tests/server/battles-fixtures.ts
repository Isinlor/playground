// =============================================================================
// Fixtures for the battle manager tests (agent: server-battles), built on tests/server/helpers.ts.
//
//   joinPlayer(srv, faction?)        connect + register a fresh player -> { c, auth, pid, hero }
//   prepareArena(srv, w, h)          findArenaSite + paintArena: a plain-grass w x h rectangle (top-left)
//   addMonster(srv, x, y, creature, count)
//   addTown(srv, gateX, gateY, garrison, extra?)   a (neutral by default) town whose gate is (gateX, gateY)
//   nextBattle(c, pred?, ms?)        next {t:'battle'} message (optionally matching pred)
//   battleOver(c, ms?)               next {t:'battleOver'} summary
//   act(c, battleId, action)         sends a battleAction and waits until the server handled it
//   fightOnAuto(c, battleId)         switches the player's side to auto and returns the battleOver summary
// =============================================================================
import type { BattleAction, BattleSummary, CreatureId, FactionId, Hero, MonsterObj, TownObj } from '../../shared/types';
import { emptyArmy } from '../../shared/rules';
import {
  TestClient, addObject, findArenaSite, firstHero, paintArena, uniqueName, type AuthResult, type S2COf, type TestServer,
} from './helpers';

export interface Joined {
  c: TestClient;
  auth: AuthResult;
  pid: string;
  hero: Hero;
}

export async function joinPlayer(srv: TestServer, faction: FactionId = 'dominion', prefix = 'bat'): Promise<Joined> {
  const c = await TestClient.connect(srv.url);
  const auth = await c.register(uniqueName(prefix), faction);
  return { c, auth, pid: auth.playerId, hero: firstHero(srv.ctx, auth.playerId) };
}

/** A plain-grass rectangle without objects nearby; returns its top-left corner. */
export function prepareArena(srv: TestServer, w = 8, h = 5): { x: number; y: number } {
  const site = findArenaSite(srv.ctx, w, h, Math.floor(srv.ctx.world.map.width / 2), Math.floor(srv.ctx.world.map.height / 2));
  paintArena(srv.ctx, site.x, site.y, w, h);
  return site;
}

export function addMonster(srv: TestServer, x: number, y: number, creature: CreatureId, count: number): MonsterObj {
  return addObject<MonsterObj>(srv.ctx, { kind: 'monster', x, y, creature, count });
}

/** A town (3x2 footprint above/around the gate) at gate (gateX, gateY); neutral unless `extra.owner`. */
export function addTown(srv: TestServer, gateX: number, gateY: number, garrison: [CreatureId, number][], extra: Partial<TownObj> = {}): TownObj {
  const army = emptyArmy();
  garrison.forEach(([creature, count], i) => {
    army[i] = { creature, count };
  });
  return addObject<TownObj>(srv.ctx, {
    kind: 'town', x: gateX, y: gateY, name: 'Testhold', faction: 'sylvan', owner: null, buildings: ['hall1', 'fort1'],
    builtToday: false, garrison: army, available: {}, guildSpells: [], tavernOffers: [], startSite: false, ...extra,
  });
}

export function nextBattle(c: TestClient, pred?: (m: S2COf<'battle'>) => boolean, ms = 5000): Promise<S2COf<'battle'>> {
  return c.next('battle', pred, ms);
}

export async function battleOver(c: TestClient, ms = 10_000): Promise<BattleSummary> {
  return (await c.next('battleOver', undefined, ms)).summary;
}

export async function act(c: TestClient, battleId: string, action: BattleAction | Record<string, unknown>): Promise<void> {
  await c.act({ t: 'battleAction', battleId, action });
}

export async function fightOnAuto(c: TestClient, battleId: string): Promise<BattleSummary> {
  c.send({ t: 'battleAction', battleId, action: { type: 'auto', on: true } });
  return battleOver(c);
}
