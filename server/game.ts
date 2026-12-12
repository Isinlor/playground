// =============================================================================
// Adventure-map / town / hero logic: GameApi implementation (agent: server-core). SPEC 2.1-2.7, 2.9.
//
// The logic lives in server/game/*.ts:
//   movement.ts      move intent (walk, stopping rules, battle triggers, heroPath)
//   interactions.ts  object interactions, battle start, removeObject
//   towns.ts         build / recruit / hire / NPC trade, own-town visits, captureTown
//   heroes.ts        level-up / equip / unequip / dismiss / adventure spells, grantXp, respawn
//   army.ts          transfer, recruitDwelling
//   players.ts       createPlayer, restartPlayer
//   time.ts          day / week rollover
//   queries.ts, position.ts, vision.ts, events.ts, util.ts   shared helpers
//
// Every intent validates all of its input (types, ranges, own-property id lookups, ownership,
// positions, battle state) BEFORE mutating anything; a rejected intent answers {t:'error', error}.
// Every mutation marks the world dirty (view sync) and resource changes mark the player dirty.
// =============================================================================
import type { C2S, ClientConfig } from '../shared/protocol';
import { PROTOCOL_VERSION } from '../shared/protocol';
import type { FactionId, GameEvent } from '../shared/types';
import type { GameApi, PlayerState } from './types';
import type { CoreContext } from './context';
import { handleTransfer, handleRecruitDwelling } from './game/army';
import { announce, emitEvent } from './game/events';
import {
  grantXp, handleCastAdventure, handleDismissHero, handleEquip, handleLevelUp, handleUnequip, respawnDefeatedHero,
} from './game/heroes';
import { interactAtHero, removeObject } from './game/interactions';
import { handleMove } from './game/movement';
import { createPlayer, restartPlayer } from './game/players';
import { requirePlayer } from './game/queries';
import { tick, timeInfo } from './game/time';
import { captureTown, handleBuild, handleHireHero, handleRecruit, handleTrade } from './game/towns';
import { GameError, fail, getOwn } from './game/util';

export function clientConfig(ctx: CoreContext): ClientConfig {
  return {
    dayLengthMs: ctx.config.dayLengthMs,
    maxHeroes: ctx.config.maxHeroes,
    heroCost: ctx.config.heroCost,
    turnTimeMs: ctx.config.turnTimeMs,
    version: PROTOCOL_VERSION,
  };
}

/** init (you, map, explored, time, config) + full sync + you + time for a freshly authenticated player. */
function sendInitialState(ctx: CoreContext, playerId: string): void {
  const conn = ctx.core.hub.connectionOf(playerId);
  const player = getOwn(ctx.world.players, playerId);
  if (!conn || !player) return;
  const sync = ctx.core.sync;
  sync.refreshExplored(playerId);
  const init =
    `{"t":"init","you":${JSON.stringify(sync.playerPrivate(player))},"map":${sync.mapJson()}` +
    `,"explored":${JSON.stringify(ctx.core.explored.toBase64(playerId))}` +
    `,"time":${JSON.stringify(timeInfo(ctx))},"config":${JSON.stringify(clientConfig(ctx))}}`;
  ctx.core.hub.sendRaw(conn, init);
  sync.sendFullState(playerId); // sync with every visible entity, then `you`
  ctx.hub.sendTo(playerId, { t: 'time', time: timeInfo(ctx) });
}

function dispatch(ctx: CoreContext, playerId: string, msg: C2S): void {
  requirePlayer(ctx, playerId);
  switch (msg.t) {
    case 'move': return handleMove(ctx, playerId, msg);
    case 'castAdventure': return handleCastAdventure(ctx, playerId, msg);
    case 'levelUp': return handleLevelUp(ctx, playerId, msg);
    case 'equip': return handleEquip(ctx, playerId, msg);
    case 'unequip': return handleUnequip(ctx, playerId, msg);
    case 'dismissHero': return handleDismissHero(ctx, playerId, msg);
    case 'build': return handleBuild(ctx, playerId, msg);
    case 'recruit': return handleRecruit(ctx, playerId, msg);
    case 'hireHero': return handleHireHero(ctx, playerId, msg);
    case 'trade': return handleTrade(ctx, playerId, msg);
    case 'transfer': return handleTransfer(ctx, playerId, msg);
    case 'recruitDwelling': return handleRecruitDwelling(ctx, playerId, msg);
    case 'restart': {
      const err = restartPlayer(ctx, playerId, msg.faction as FactionId);
      if (err) fail(err);
      sendInitialState(ctx, playerId);
      return;
    }
    default:
      fail('This request is not handled by the game');
  }
}

export function createGame(ctx: CoreContext): GameApi {
  return {
    handle(playerId: string, msg: C2S): void {
      try {
        dispatch(ctx, playerId, msg);
      } catch (e) {
        if (e instanceof GameError) {
          ctx.hub.sendTo(playerId, { t: 'error', error: e.message });
          return;
        }
        ctx.markDirty();
        throw e;
      }
    },
    tick(now: number): void {
      tick(ctx, now);
    },
    createPlayer(accountId: string, name: string, faction: FactionId): { player: PlayerState } | { error: string } {
      return createPlayer(ctx, accountId, name, faction);
    },
    restartPlayer(playerId: string, faction: FactionId): string | null {
      return restartPlayer(ctx, playerId, faction);
    },
    sendInitialState(playerId: string): void {
      sendInitialState(ctx, playerId);
    },
    grantXp(heroId: string, xp: number): void {
      grantXp(ctx, heroId, xp);
    },
    respawnDefeatedHero(heroId: string, keepArmy?: boolean): void {
      respawnDefeatedHero(ctx, heroId, keepArmy === true);
    },
    captureTown(townId: string, playerId: string, heroId: string | null): void {
      captureTown(ctx, townId, playerId, heroId);
    },
    removeObject(objId: string): void {
      removeObject(ctx, objId);
    },
    emitEvent(playerId: string, event: GameEvent): void {
      emitEvent(ctx, playerId, event);
    },
    announce(text: string): void {
      announce(ctx, text);
    },
    interact(heroId: string): void {
      interactAtHero(ctx, heroId);
    },
  };
}
