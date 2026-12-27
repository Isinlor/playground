import { router } from '../../core/trpc.ts'
import { spellbookRouter } from './spellbook.ts'
import { towerRouter } from './tower.ts'

export const magicRouter = router({ spellbook: spellbookRouter, tower: towerRouter })
