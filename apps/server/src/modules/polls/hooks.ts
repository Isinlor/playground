import type { ModuleHooks } from '../../core/hooks.ts'
import { passDay } from './service.ts'

export const hooks: ModuleHooks = { daily: passDay }
