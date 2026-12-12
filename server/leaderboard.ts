// STUB (agent "server-social" replaces the implementation; keep the factory signature).
import type { LeaderboardEntry } from '../shared/types';
import type { LeaderboardApi, ServerContext } from './types';

export function createLeaderboard(_ctx: ServerContext): LeaderboardApi {
  return {
    compute(): LeaderboardEntry[] {
      return [];
    },
    sendTo(_playerId: string): void {},
    tick(_now: number): void {},
  };
}
