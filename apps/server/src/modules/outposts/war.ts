import {
  escapeBBCode,
  formatDecimal,
  formatNumber,
  isWorthyTarget,
  OUTPOST_ATTACKS_PER_RESET,
  OUTPOST_FATIGUE_LIMIT,
  OUTPOST_UNITS,
  type OutpostUnit,
  playerTag,
  plural,
} from '@orodlin/shared'
import { eq, inArray } from 'drizzle-orm'
import { type Actor, lockPlayer, tribeOf } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import { tribeMembers } from '../../core/schema.ts'
import type { Tx } from '../../db/client.ts'
import { removeCores } from '../cores/service.ts'
import { type Casualties, fightRound, type RoundResult } from './battle.ts'
import { outpostBeasts, outpostVeterans } from './schema.ts'
import { forceOf, learnLeadership, lockOutpost, updateOutpost } from './service.ts'

async function bury(tx: Tx, { beasts, veterans }: Casualties): Promise<void> {
  if (beasts.length) {
    await tx.delete(outpostBeasts).where(
      inArray(
        outpostBeasts.id,
        beasts.map((beast) => beast.id),
      ),
    )
    await removeCores(
      tx,
      beasts.map((beast) => beast.coreId),
    )
  }
  if (veterans.length) {
    await tx.delete(outpostVeterans).where(
      inArray(
        outpostVeterans.id,
        veterans.map((veteran) => veteran.id),
      ),
    )
  }
}

function describeLosses({ units, beasts, veterans }: Casualties, withBarricades: boolean): string {
  const rows = (Object.keys(OUTPOST_UNITS) as OutpostUnit[])
    .filter((unit) => withBarricades || unit !== 'barricades')
    .map((unit) => `${formatNumber(units[unit])} ${OUTPOST_UNITS[unit].label}`)
  const names = (list: { name: string }[]) => list.map(({ name }) => escapeBBCode(name)).join(', ')
  if (beasts.length) rows.push(`bestie: ${names(beasts)}`)
  if (veterans.length) rows.push(`weterani: ${names(veterans)}`)
  return rows.join(', ')
}

type Role = 'attacker' | 'defender'
/** Relacja z bitwy widziana oczami jednej ze stron. */
function report(role: Role, opening: string, rounds: readonly RoundResult[], ending = ''): string {
  const enemy: Role = role === 'attacker' ? 'defender' : 'attacker'
  const lines = [opening]
  rounds.forEach((round, index) => {
    const won = round.attackerWon === (role === 'attacker')
    lines.push(
      `[b]${index + 1}.[/b] Statystyki: ${formatNumber(round.attack)} ataku kontra ${formatNumber(round.defence)} obrony. Wynik potyczki: [b]${won ? 'Wygrałeś!' : 'Przegrałeś!'}[/b]`,
      `Twoja armia traci: ${describeLosses(round[role].lost, role === 'defender')}.`,
      `Straty przeciwnika: ${describeLosses(round[enemy].lost, enemy === 'defender')}.`,
    )
  })
  const gold = rounds.reduce((sum, round) => sum + round[role].gold, 0)
  const leadership = rounds.reduce((sum, round) => sum + round[role].leadership, 0)
  if (ending) lines.push(ending)
  if (gold) lines.push(`${gold > 0 ? 'Zdobyte' : 'Stracone'} złoto: ${formatNumber(Math.abs(gold))}.`)
  lines.push(`Twoja umiejętność dowodzenia rośnie o ${formatDecimal(leadership)}.`)
  return lines.join('\n')
}

/** Klanu nie wolno atakować, a kandydata chroni już samo podanie. */
async function isProtectedBy(tx: Tx, tribeId: number | null, playerId: number): Promise<boolean> {
  if (tribeId === null) return false
  const [member] = await tx.select().from(tribeMembers).where(eq(tribeMembers.playerId, playerId))
  return member?.tribeId === tribeId
}

/** Wyprawa na cudzą strażnicę: do trzech starć, dopóki starcza sił i wolno atakować. */
export async function raid(tx: Tx, actor: Actor, targetId: number, times: number) {
  const mine = await lockOutpost(tx, actor.id)
  if (mine.fatigue >= OUTPOST_FATIGUE_LIMIT) fail('Twoja armia jest zbyt zmęczona, by atakować!')
  if (mine.turns < times) fail('Nie masz wystarczającej ilości Punktów Akcji.')
  if (targetId === actor.id) fail('Nie możesz zaatakować własnej strażnicy.')
  const enemy = await lockPlayer(tx, targetId, 'Nie ma takiego gracza!')
  const theirs = await lockOutpost(tx, targetId, 'Ten gracz nie posiada strażnicy.')
  if (await isProtectedBy(tx, await tribeOf(tx, actor.id), targetId))
    fail('Nie możesz atakować strażnicy sojusznika!')
  if (theirs.attacks >= OUTPOST_ATTACKS_PER_RESET) {
    fail(`Jedna strażnica może być zaatakowana tylko ${OUTPOST_ATTACKS_PER_RESET} razy na reset!`)
  }
  if (!isWorthyTarget(mine.size, theirs.size)) {
    fail('Nie możesz atakować tej strażnicy, gdyż jest zdecydowanie mniejsza od twojej!')
  }

  let attacker = await forceOf(tx, mine)
  let defender = await forceOf(tx, theirs)
  const rounds: RoundResult[] = []
  let ending = ''
  while (rounds.length < times && !ending) {
    const round = fightRound(attacker, defender, rng.int)
    rounds.push(round)
    attacker = round.attacker.force
    defender = round.defender.force
    await bury(tx, round.attacker.lost)
    await bury(tx, round.defender.lost)
    if (attacker.fatigue >= OUTPOST_FATIGUE_LIMIT) {
      ending = 'Twoja armia jest zbyt zmęczona, aby mogła atakować dalej!'
    } else if (theirs.attacks + rounds.length >= OUTPOST_ATTACKS_PER_RESET) {
      ending = 'Nie możesz więcej atakować tej strażnicy! Musisz poczekać do kolejnego resetu.'
    }
  }

  const state = ({ warriors, archers, catapults, barricades, gold, morale, fatigue }: typeof attacker) => ({
    warriors,
    archers,
    catapults,
    barricades,
    gold,
    morale,
    fatigue,
  })
  const fought = rounds.length
  await updateOutpost(tx, actor.id, { ...state(attacker), turns: mine.turns - fought })
  await updateOutpost(tx, targetId, { ...state(defender), attacks: theirs.attacks + fought })
  const learned = (role: Role) => rounds.reduce((sum, round) => sum + round[role].leadership, 0)
  await learnLeadership(actor, learned('attacker'))
  await learnLeadership(enemy, learned('defender'))

  const often = `${fought} ${plural(fought, 'raz', 'razy', 'razy')}`
  await addLog(
    tx,
    targetId,
    report(
      'defender',
      `Twoja strażnica została zaatakowana przez wojska gracza ${playerTag(actor)} ${often}.`,
      rounds,
    ),
    'fight',
  )
  const opening = `Zaatakowałeś strażnicę gracza ${playerTag(enemy)} ${often}.`
  const victories = rounds.filter((round) => round.attackerWon).length
  return {
    message: `${opening} Wygrane starcia: ${victories}.`,
    tone: victories ? ('success' as const) : ('danger' as const),
    report: report('attacker', opening, rounds, ending),
  }
}
