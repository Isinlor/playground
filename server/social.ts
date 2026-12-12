// STUB (agent "server-social" replaces the implementation; keep the factory signature).
import type { C2S } from '../shared/protocol';
import type { ServerContext, SocialApi } from './types';

export function createSocial(ctx: ServerContext): SocialApi {
  return {
    handle(playerId: string, _msg: C2S): void {
      ctx.hub.sendTo(playerId, { t: 'error', error: 'Social features are not available yet.' });
    },
    sendInitial(_playerId: string): void {},
    systemMessage(_text: string): void {},
    onPresence(_playerId: string, _online: boolean): void {},
  };
}
