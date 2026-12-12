// STUB (agent "server-social" replaces the implementation; keep the factory signature).
import type { C2S } from '../shared/protocol';
import type { MarketApi, ServerContext } from './types';

export function createMarket(ctx: ServerContext): MarketApi {
  return {
    handle(playerId: string, _msg: C2S): void {
      ctx.hub.sendTo(playerId, { t: 'error', error: 'The trading post is not available yet.' });
    },
    sendInitial(_playerId: string): void {},
    tick(_now: number): void {},
  };
}
