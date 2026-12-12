// =============================================================================
// Player feedback helpers (agent: server-core).
//
//  - emitEvent: structured GameEvent, queued and delivered right after the next sync flush (so the
//    client already has the state the event refers to). Offline players do not get events.
//  - notice / sendError: immediate one-line feedback.
//  - announce: world-wide announcement = chat 'system' line (social module) + 'world' event to all.
// =============================================================================
import type { GameEvent } from '../../shared/types';
import type { CoreContext } from '../context';

export function emitEvent(ctx: CoreContext, playerId: string, event: GameEvent): void {
  ctx.core.sync.queueEvent(playerId, event);
}

export function notice(ctx: CoreContext, playerId: string, text: string, kind: 'info' | 'good' | 'bad' = 'info'): void {
  ctx.hub.sendTo(playerId, { t: 'notice', text, kind });
}

export function sendError(ctx: CoreContext, playerId: string, error: string): void {
  ctx.hub.sendTo(playerId, { t: 'error', error });
}

export function announce(ctx: CoreContext, text: string): void {
  try {
    ctx.social.systemMessage(text);
  } catch (e) {
    ctx.core.log.error('social.systemMessage failed', e);
  }
  ctx.core.sync.queueEventAll({ type: 'world', text });
}
