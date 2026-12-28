import type { ModuleHooks } from '../../core/hooks.ts'
import { withRngScope } from '../../core/rng.ts'
import { tryFate } from './chance.ts'
import { passReset } from './realm-events.ts'

/** Pod tą nazwą testy ustalają rzuty decydujące o zdarzeniach. */
export const FATE = 'world-events'

export const hooks: ModuleHooks = {
  every: passReset,
  daily: (tx) => withRngScope(FATE, () => tryFate(tx)),
}
