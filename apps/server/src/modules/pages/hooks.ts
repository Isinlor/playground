import type { ModuleHooks } from '../../core/hooks.ts'
import { content } from '../../core/seed.ts'
import { markNew } from '../../core/visits.ts'
import { donators, famousHeroes, famousTribes, valars } from './schema.ts'
import { TOPLISTS } from './toplists.ts'

/** W dawnej tabeli `heroId` klanu to liczba jego członków. */
interface Fame {
  name: string
  description: string
  type: 'H' | 'T'
  era: number
  heroId: number
}

export const hooks: ModuleHooks = {
  async seed(tx) {
    const fame = await content<Fame>('hall-of-fame')
    await tx
      .insert(famousHeroes)
      .values(
        fame
          .filter((row) => row.type === 'H')
          .map(({ name, description, era, heroId }) => ({ name, fame: description, era, formerId: heroId })),
      )
    await tx
      .insert(famousTribes)
      .values(
        fame
          .filter((row) => row.type === 'T')
          .map(({ name, era, heroId }) => ({ name, era, members: heroId })),
      )
    // Dawne numery należały do graczy sprzed przenosin, więc zostają same imiona.
    await tx
      .insert(donators)
      .values((await content<{ name: string }>('donators')).map(({ name }) => ({ name })))
  },
  /** Od północy znów można zagłosować na każdej topliście. */
  async daily(tx) {
    for (const { kind } of TOPLISTS) await markNew(tx, kind)
  },
  /** Valary przepadają; zostaje tylko pamięć o tym, ile ich gracz zebrał we wszystkich erach. */
  async newEra(tx) {
    await tx.update(valars).set({ balance: 0, era: 0 })
  },
}
