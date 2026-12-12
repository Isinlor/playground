// STUB (agent "server-battles" replaces the implementation; keep the factory signature).
import type { C2S } from '../shared/protocol';
import type { BattleApi, ServerContext, StartBattleParams } from './types';

export function createBattles(ctx: ServerContext): BattleApi {
  return {
    start(p: StartBattleParams): string | null {
      const hero = ctx.world.heroes[p.attackerHeroId];
      if (hero) ctx.hub.sendTo(hero.owner, { t: 'notice', text: 'Battles are not available yet.', kind: 'bad' });
      return null;
    },
    handle(_playerId: string, _msg: Extract<C2S, { t: 'battleAction' }>): void {},
    tick(_now: number): void {},
    sendStateTo(_playerId: string): void {},
    battleOf(_playerId: string): string | null {
      return null;
    },
  };
}
