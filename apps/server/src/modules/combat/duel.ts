import { formatNumber, playerTag } from '@orodlin/shared'
import { type Actor, lockPlayer, tribeOf } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import { getSetting } from '../../core/settings.ts'
import type { Executor } from '../../db/client.ts'
import { sleepingPlayers } from '../houses/service.ts'
import {
  type Aftermath,
  addWear,
  applyGains,
  applyReward,
  applyRingWear,
  applyStatLoss,
  describeAftermath,
  describeLostStats,
  newAftermath,
} from './aftermath.ts'
import { DEFAULT_RULES, type Fighter, fightOut } from './engine.ts'
import { hpWithoutBlessing, loadFighter, saveFighter, takeBlessing } from './fighter.ts'
import type { Outcome } from './quick-fight.ts'
import { type FightWinner, fightLogs } from './schema.ts'
import { isBusyFighting } from './turn-fight.ts'

/** Wiek (w dniach), od którego można atakować innych i być atakowanym. */
export const DUEL_MIN_AGE = 3
/** Część złota pokonanego, którą zabiera zwycięzca. */
const LOOT_PART = 0.1
/** Raz na tyle zwycięstw pokonany gubi fragment mapy skarbu. */
const MAP_LOOT_CHANCE = 20

export const duelEnergy = (defenderLevel: number): number => 1 + defenderLevel / 10

/** Zaraz po resecie wszyscy dochodzą do siebie i nikogo nie wolno zaatakować. */
export async function checkTruce(tx: Executor): Promise<void> {
  const truceUntil = await getSetting(tx, 'truceUntil')
  if (!truceUntil || Date.now() >= Date.parse(truceUntil)) return
  const time = new Date(truceUntil).toLocaleTimeString('pl-PL', {
    hour: 'numeric',
    minute: '2-digit',
    timeZone: 'Europe/Warsaw',
  })
  fail(
    'Minęło zbyt mało czasu od ostatniego resetu. Daj innym żyć choć trochę ;). ' +
      `Możesz zaatakować po ${time}.`,
  )
}

async function checkDuel(actor: Actor, defender: Actor): Promise<void> {
  const { row: me } = actor
  const { row: foe } = defender
  if (!defender.alive) fail(`${playerTag(foe)} jest teraz bez życia.`)
  actor.requireAlive('Nie możesz walczyć, ponieważ jesteś martwy!')
  if (me.energy < duelEnergy(foe.level)) fail('Nie masz wystarczająco dużo energii.')
  const [mine, theirs] = [await tribeOf(actor.tx, me.id), await tribeOf(actor.tx, foe.id)]
  if (mine !== null && mine === theirs) fail('Nie atakuj członków swojego klanu!')
  if (me.age < DUEL_MIN_AGE) {
    fail(
      'Nie możesz atakować innych, tak samo jak inni nie mogą atakować ciebie, ponieważ jesteś młodym graczem.',
    )
  }
  if (foe.age < DUEL_MIN_AGE) fail('Nie możesz atakować młodych graczy!')
  if (!foe.class || !foe.race) fail('Nie możesz atakować gracza, który nie wybrał jeszcze profesji!')
  if (foe.level < me.level) fail('Nie możesz zaatakować gracza na niższym poziomie.')
  if (me.immune) fail('Nie możesz walczyć, ponieważ masz immunitet!')
  if (foe.immune) fail('Nie możesz zaatakować gracza z immunitetem!')
  if (foe.location !== me.location) {
    fail('Nie możesz zaatakować tego gracza, ponieważ nie przebywa on w tym samym miejscu co ty!')
  }
  if ((await sleepingPlayers(actor.tx, [foe.id])).has(foe.id)) {
    fail('Nie możesz zaatakować tego gracza, ponieważ teraz odpoczywa!')
  }
  if (await isBusyFighting(actor.tx, foe.id)) {
    fail('Nie możesz zaatakować tego gracza, ponieważ właśnie walczy z potworem.')
  }
  if (foe.frozenDays > 0) fail('Nie możesz zaatakować tego gracza, ponieważ jego konto jest zamrożone.')
}

/** Do pojedynku staje się z jednym, gotowym do użycia rodzajem broni. */
function checkWeapon({ gear, spells, mana }: Fighter): void {
  if (gear.bow && !gear.arrows) fail('Nie możesz walczyć łukiem, ponieważ nie masz strzał w kołczanie!')
  if ((gear.weapon || gear.bow) && spells.battle) {
    fail('Nie możesz jednocześnie walczyć bronią i czarem. Wybierz jeden rodzaj walki!')
  }
  if (spells.battle && mana <= 0) {
    fail('Nie możesz atakować przy pomocy czaru, ponieważ nie masz punktów magii!')
  }
}

export interface DuelResult {
  outcome: Outcome
  /** Przebieg walki cios po ciosie (BBCode). */
  report: string[]
  summary: string[]
}

/** Walczący wraz ze skutkami walki, które ponosi. */
interface Duelist {
  actor: Actor
  fighter: Fighter
  aftermath: Aftermath
}

async function enter(
  actor: Actor,
): Promise<Duelist & { blessing: Awaited<ReturnType<typeof takeBlessing>> }> {
  const blessing = await takeBlessing(actor)
  const fighter = await loadFighter(actor.tx, actor.row, { blessing })
  return { actor, fighter, aftermath: newAftermath(), blessing }
}

/** Zwycięzca bierze część złota, doświadczenie, a czasem fragment mapy skarbu. */
async function plunder(winner: Duelist, loser: Duelist): Promise<{ map: boolean }> {
  const { level, gold, mapPieces } = loser.actor.row
  const loot = Math.floor(Math.max(0, gold) * LOOT_PART)
  const exp = Math.ceil(rng.int(5, 10) * level * (1 + level / 10))
  const map = rng.int(1, MAP_LOOT_CHANCE) === MAP_LOOT_CHANCE && mapPieces > 0
  await applyReward(winner.actor, winner.aftermath, { gold: loot, exp })
  await winner.actor.update({
    wins: winner.actor.row.wins + 1,
    lastKilledId: loser.actor.id,
    lastKilledName: loser.actor.name,
    ...(map && { mapPieces: winner.actor.row.mapPieces + 1 }),
  })
  await loser.actor.update({
    gold: gold - loot,
    losses: loser.actor.row.losses + 1,
    lastKilledById: winner.actor.id,
    lastKilledByName: winner.actor.name,
    ...(map && { mapPieces: mapPieces - 1 }),
  })
  await applyStatLoss(loser.actor, loser.aftermath)
  return { map }
}

function victoryLog(winner: Duelist, loser: Duelist, attacked: boolean, map: boolean): string {
  const { actor, aftermath } = winner
  const begun = attacked
    ? actor.gendered('Zaatakowałeś', 'Zaatakowałaś')
    : actor.gendered('Zostałeś zaatakowany', 'Zostałaś zaatakowana')
  return (
    `${begun} i ${actor.gendered('pokonałeś', 'pokonałaś')} ${playerTag(loser.actor)}. ` +
    `${actor.gendered('Zdobyłeś', 'Zdobyłaś')} [b]${formatNumber(aftermath.exp)}[/b] PD oraz ` +
    `[b]${formatNumber(aftermath.gold)}[/b] sztuk złota${map ? ' i 1 fragment mapy skarbu' : ''}.`
  )
}
function defeatLog(loser: Duelist, winner: Duelist, attacked: boolean, map: boolean): string {
  const { actor, aftermath } = loser
  const begun = attacked ? actor.gendered('Zaatakowałeś', 'Zaatakowałaś') : `Zaatakowano cię`
  const level = attacked ? '' : ` (poziom atakującego: ${winner.actor.row.level})`
  const lost = [
    `[b]${formatNumber(winner.aftermath.gold)}[/b] sztuk złota`,
    ...describeLostStats(aftermath.lostStats),
    ...(map ? ['1 fragment mapy skarbu'] : []),
  ]
  return (
    `${begun} i ${actor.gendered('zostałeś pokonany', 'zostałaś pokonana')} przez ` +
    `${playerTag(winner.actor)}${level}. ${actor.gendered('Straciłeś', 'Straciłaś')} ${lost.join(' oraz ')}.`
  )
}
function drawLog({ actor }: Duelist, other: Duelist, attacked: boolean): string {
  const begun = attacked
    ? `${actor.gendered('Zaatakowałeś', 'Zaatakowałaś')} ${playerTag(other.actor)}`
    : `${playerTag(other.actor)} ${other.actor.gendered('zaatakował', 'zaatakowała')} cię`
  return `${begun}, ale walka pozostała nierozstrzygnięta.`
}

/** Dopisuje walkę do historii i dziennika gracza; szczegóły tylko, gdy sobie tego życzy. */
async function record(
  { actor }: Duelist,
  fight: { attackerId: number; defenderId: number; winner: FightWinner },
  body: string,
  report: string[] | null,
): Promise<void> {
  const [entry] = await actor.tx
    .insert(fightLogs)
    .values({ ownerId: actor.id, ...fight, report })
    .returning({ id: fightLogs.id })
  const details = report ? ` [url=/historia-walk/raport/${entry!.id}]Przebieg walki[/url]` : ''
  await actor.log(body + details, 'fight')
}

/**
 * Pojedynek z innym graczem. Zmienia obu, więc akcja, która go wywołuje, powinna mieć
 * `meta.locks` wskazujące pole z numerem przeciwnika.
 */
export async function duel(actor: Actor, defenderId: number): Promise<DuelResult> {
  await checkTruce(actor.tx)
  if (defenderId === actor.id) fail('Nie możesz atakować samego siebie!')
  const opponent = await lockPlayer(actor.tx, defenderId, 'Nie ma takiego gracza!')
  await checkDuel(actor, opponent)
  checkWeapon(await loadFighter(actor.tx, actor.row, { staffRolls: { attack: 1, defence: 1 } }))
  await actor.spendEnergy(duelEnergy(opponent.row.level), 'Nie masz wystarczająco dużo energii.')

  const attacker = await enter(actor)
  const defender = await enter(opponent)
  const report: string[] = []
  fightOut([attacker.fighter], [defender.fighter], DEFAULT_RULES, (line) => report.push(line))
  const winner: FightWinner =
    defender.fighter.hp <= 0 ? 'attacker' : attacker.fighter.hp <= 0 ? 'defender' : 'none'
  for (const one of [attacker, defender]) {
    one.fighter.hp = hpWithoutBlessing(one.fighter.hp, one.blessing)
    addWear(one.aftermath, await saveFighter(one.actor, one.fighter))
    await applyGains(one.actor, one.aftermath, one.fighter)
    await applyRingWear(one.actor, one.aftermath)
  }

  const fight = { attackerId: actor.id, defenderId, winner }
  const attackerReport = actor.preferences.logAttacks ? report : null
  const defenderReport = opponent.preferences.logDefences ? report : null
  const met = `${actor.gendered('Zaatakowałeś', 'Zaatakowałaś')} ${playerTag(opponent)}`
  if (winner === 'none') {
    await record(attacker, fight, drawLog(attacker, defender, true), attackerReport)
    await record(defender, fight, drawLog(defender, attacker, false), defenderReport)
    const summary = `${met}, jednak walka pozostała nierozstrzygnięta.`
    return { outcome: 'draw', report, summary: [summary, ...describeAftermath(actor, attacker.aftermath)] }
  }
  const won = winner === 'attacker'
  const [victor, loser] = won ? [attacker, defender] : [defender, attacker]
  const { map } = await plunder(victor, loser)
  await record(victor, fight, victoryLog(victor, loser, won, map), won ? attackerReport : defenderReport)
  await record(loser, fight, defeatLog(loser, victor, !won, map), won ? defenderReport : attackerReport)
  const ending = won
    ? `i ${actor.gendered('zwyciężyłeś', 'zwyciężyłaś')}!`
    : `i niestety ${actor.gendered('przegrałeś', 'przegrałaś')}.`
  const summary = [`${met} ${ending}`, ...describeAftermath(actor, attacker.aftermath)]
  if (!won)
    summary.push(
      `${playerTag(opponent)} zabiera ci [b]${formatNumber(defender.aftermath.gold)}[/b] sztuk złota.`,
    )
  if (map) summary.push(won ? 'Zdobywasz fragment mapy skarbu!' : 'Tracisz fragment mapy skarbu!')
  return { outcome: won ? 'victory' : 'defeat', report, summary }
}
