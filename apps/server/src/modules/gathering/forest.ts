import { formatDecimal, formatNumber, plural, RESOURCE_GENITIVE, RESOURCE_GROUPS } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { useSkill } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import type { Tone } from '../../core/trpc.ts'
import { type ActiveEvent, activeEvent } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { lumberLicence } from '../crafting/service.ts'
import { accidentDamage, fatalAccident, healthShield } from './accidents.ts'

export const WOODS = RESOURCE_GROUPS.woods
export type Wood = (typeof WOODS)[number]
/** Twardość drewna: im większa, tym mniej kłód z jednego drzewa. */
const HARDNESS: Record<Wood, number> = { pine: 0.75, hazel: 2, yew: 3, elm: 4 }
const SKILL_PER_TREE = 0.1

export const FOREST_ON_FIRE = 'Las płonie. Nie możesz teraz rąbać drzew.'
export const NO_LICENCE =
  'Nie masz licencji na wyrąb drewna w lesie! Wróć do Meredith i zakup ją w [url=/tartak]Tartaku[/url].'

/** Zdarzenie, które zmienia teraz urobek: pogorzelisko albo wiatrołomy. */
export async function forestEvent(tx: Executor): Promise<ActiveEvent | null> {
  const fire = await activeEvent(tx, 'fire_in_forest')
  return fire ?? (await activeEvent(tx, 'trees_on_ground'))
}
export const forestOnFire = async (tx: Executor): Promise<boolean> =>
  (await activeEvent(tx, 'fire_in_forest'))?.main ?? false

/** Wyrąb: każdy punkt energii to jedna próba, której wynik zależy od rzutu kością ośmiościenną. */
export async function chopWood(
  actor: Actor,
  kind: Wood,
  energy: number,
): Promise<{ message: string; tone: Tone }> {
  const { tx } = actor
  actor.requireAlive('Nie możesz wyrąbywać drewna, ponieważ jesteś martwy!')
  if (await forestOnFire(tx)) fail(FOREST_ON_FIRE)
  const licence = await lumberLicence(tx, actor.id)
  if (!licence) fail(NO_LICENCE)
  const hardest = WOODS.indexOf(kind)
  if (hardest >= licence) fail('Twoja licencja nie pozwala na wyrąb tego gatunku drzew.')
  if (actor.row.energy < energy) fail('Nie masz tyle energii!')

  const skill = await useSkill(actor, 'lumberjacking')
  const shield = await healthShield(actor)
  const endurance = actor.row.hp + shield
  const logs = WOODS.map(() => 0)
  let [spent, gold, gain, exp, lost, trees] = [0, 0, 0, 0, 0, 0]
  while (spent < energy && lost < endurance) {
    spent++
    const roll = rng.int(1, 8)
    if (roll === 5 || roll === 6) {
      const index = rng.int(0, hardest)
      const hardness = HARDNESS[WOODS[index]!]
      const cut = Math.ceil((rng.int(1, 20) / hardness) * (1 + (skill + gain) / 20) - hardness)
      logs[index]! += Math.max(1, cut)
      gain += SKILL_PER_TREE
      exp += actor.row.level + skill / 50
    } else if (roll === 7) {
      gold += rng.int(1, 100 + Math.round(skill))
    } else if (roll === 8) {
      trees++
      lost += accidentDamage()
    }
  }

  const event = await forestEvent(tx)
  const loot = WOODS.map((wood, i) => ({
    wood,
    amount: event ? Math.floor(logs[i]! * event.strength) : logs[i]!,
  })).filter(({ amount }) => amount > 0)
  gain = Math.round(gain * 10) / 10
  exp = Math.floor(exp)
  await actor.spendEnergy(spent)
  await actor.earn(gold)
  for (const { wood, amount } of loot) await actor.give(wood, amount)
  await actor.raise('lumberjacking', gain)
  const levels = await actor.gainExp(exp)
  const dead = lost >= endurance
  await actor.damage(Math.max(0, lost - shield))

  const pieces = (n: number) => `${formatNumber(n)} ${plural(n, 'sztukę', 'sztuki', 'sztuk')}`
  const found = loot.map(({ wood, amount }) => `${pieces(amount)} ${RESOURCE_GENITIVE[wood]}`)
  if (gold) found.push(`${pieces(gold)} złota`)
  if (gain) {
    found.push(
      `${formatDecimal(gain)} do umiejętności drwalnictwo oraz ${formatNumber(exp)} ` +
        `${plural(exp, 'punkt', 'punkty', 'punktów')} doświadczenia`,
    )
  }
  const report = [
    `Przeznaczyłeś na wyrąb lasu ${formatNumber(spent)} energii.`,
    found.length ? `Zdobyłeś: ${found.join(', ')}.` : 'Niestety nic nie znalazłeś.',
  ]
  if (levels) report.push(levels)
  if (dead) {
    report.push(await fatalAccident('forest'))
  } else if (lost) {
    report.push(
      'Podczas wyrębu przewróciło się na Ciebie drzewo. Niestety nie udało Ci się go uniknąć. ' +
        `Spadając, zadało Ci ${formatNumber(lost)} obrażeń.`,
    )
  } else if (trees) {
    report.push(
      'Podczas wyrębu przewróciło się na Ciebie drzewo. Na szczęście zdążyłeś uniknąć przygniecenia, ' +
        'jednak przerwało to na moment Twoją pracę.',
    )
  }
  return { message: report.join('\n'), tone: dead ? 'danger' : 'success' }
}
