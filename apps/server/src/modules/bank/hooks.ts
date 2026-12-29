import { formatNumber } from '@orodlin/shared'
import { eq, lte, sql } from 'drizzle-orm'
import { giveGold } from '../../core/actor.ts'
import type { ModuleHooks } from '../../core/hooks.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import { type BankDeposit, bankDeposits, bankSafes } from './schema.ts'
import { depositPayout } from './service.ts'

/** Wynik inwestycji krasnoludów: 1 na 40 tracą połowę wkładu, 3 na 40 wychodzą na zero. */
function settle(deposit: BankDeposit): { payout: number; comment: string } {
  const { amount } = deposit
  const roll = rng.int(1, 40)
  if (roll === 1) {
    return {
      payout: Math.floor(amount / 2),
      comment: 'Niestety! Inwestycje krasnali nie były trafione - tracisz połowę swojego wkładu!',
    }
  }
  if (roll <= 4) {
    return {
      payout: amount,
      comment: 'Niestety! Inwestycje krasnali nie były trafione - nie zarobiłeś ani sztuki złota!',
    }
  }
  return {
    payout: depositPayout(deposit),
    comment: 'Inwestycje krasnali były bardzo dobre! Procent zysku wynosił tyle, ile obiecali.',
  }
}

export const hooks: ModuleHooks = {
  async every(tx) {
    await tx.update(bankDeposits).set({ resetsLeft: sql`${bankDeposits.resetsLeft} - 1` })
    const matured = await tx.delete(bankDeposits).where(lte(bankDeposits.resetsLeft, 0)).returning()
    for (const deposit of matured) {
      const { payout, comment } = settle(deposit)
      await giveGold(tx, deposit.playerId, payout)
      await addLog(
        tx,
        deposit.playerId,
        `Zakończył się termin lokaty, jaką założono w Skarbcu Krasnoludów. ${comment} ` +
          `Na twoje konto w banku przekazano: ${formatNumber(payout)} złota.`,
        'treasury',
      )
    }
  },
  async resetPlayer(tx, playerId) {
    await tx.delete(bankDeposits).where(eq(bankDeposits.playerId, playerId))
  },
  async newEra(tx) {
    for (const table of [bankDeposits, bankSafes]) await tx.delete(table)
  },
}
