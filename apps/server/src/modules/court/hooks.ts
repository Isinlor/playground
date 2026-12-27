import type { ModuleHooks } from '../../core/hooks.ts'
import { content } from '../../core/seed.ts'
import { courtTexts } from './schema.ts'

export const hooks: ModuleHooks = {
  async seed(tx) {
    const rules = await content<{ title: string; body: string }>('court-texts')
    await tx.insert(courtTexts).values(rules.map((rule) => ({ ...rule, kind: 'rule' as const })))
  },
}
