import type { ModuleHooks } from '../../core/hooks.ts'
import { destroyOffers } from './service.ts'

export const hooks: ModuleHooks = {
  /** Po zwykłym restarcie postaci oferty zostają na targowisku; przepadają dopiero z całym kontem. */
  async resetPlayer(tx, playerId, hard) {
    if (hard) await destroyOffers(tx, playerId)
  },
}
