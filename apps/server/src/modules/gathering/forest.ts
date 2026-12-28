import {
  formatDecimal,
  formatNumber,
  phpRound,
  plural,
  RESOURCE_GENITIVE,
  RESOURCE_GROUPS,
} from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { useSkill } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import type { Tone } from '../../core/trpc.ts'
import { activeEvent } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { lumberLicence } from '../crafting/service.ts'
import { accidentDamage, fatalAccident, useHealthBlessing } from './accidents.ts'

export const WOODS = RESOURCE_GROUPS.woods
export type Wood = (typeof WOODS)[number]
/** Twardość drewna: im większa, tym mniej kłód z jednego drzewa. */
const HARDNESS: Record<Wood, number> = { pine: 0.75, hazel: 2, yew: 3, elm: 4 }
const SKILL_PER_TREE = 0.1

export const FOREST_ON_FIRE = 'Las płonie. Nie możesz teraz rąbać drzew.'
export const NO_LICENCE =
  'Nie masz licencji na wyrąb drewna w lesie! Wróć do Meredith i zakup ją w [url=/tartak]Tartaku[/url].'

/** Mnożnik urobku: pogorzelisko go zmniejsza, a jeśli las nie płonął, zwiększają go wiatrołomy. */
async function woodMultiplier(tx: Executor): Promise<number> {
  for (const name of ['fire_in_forest', 'trees_on_ground'] as const) {
    const event = await activeEvent(tx, name)
    if (event?.after) return event.strength
  }
  return 1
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
  const { hp } = actor.row
  const blessing = await useHealthBlessing(actor)
  const logs = WOODS.map(() => 0)
  let [spent, gold, gain, exp, hurt, trees] = [0, 0, 0, 0, 0, 0]
  for (; spent < energy; spent++) {
    const roll = rng.int(1, 8)
    if (roll === 5 || roll === 6) {
      const index = rng.int(0, hardest)
      const hardness = HARDNESS[WOODS[index]!]
      const cut = Math.ceil((rng.int(1, 20) / hardness) * (1 + (skill + gain) / 20) - hardness)
      logs[index]! += Math.max(1, cut)
      gain += SKILL_PER_TREE
      exp += actor.row.level + skill / 50
    } else if (roll === 7) {
      gold += rng.int(1, 100 + phpRound(skill))
    } else if (roll === 8) {
      trees++
      hurt += accidentDamage()
      // Próba, której gracz nie przeżył, nie kosztuje energii.
      if (hurt >= hp) break
    }
  }

  const dead = hurt >= hp
  // Błogosławieństwo zdrowia tu szkodzi: zabiera tyle życia, ile jest warte, chyba że wypadki zabrały więcej.
  const lost = Math.max(hurt, blessing)
  const multiplier = await woodMultiplier(tx)
  const loot = WOODS.map((wood, i) => ({ wood, amount: Math.floor(logs[i]! * multiplier) })).filter(
    ({ amount }) => amount > 0,
  )
  exp = Math.trunc(exp)
  await actor.spendEnergy(spent)
  await actor.earn(gold)
  for (const { wood, amount } of loot) await actor.give(wood, amount)
  await actor.raise('lumberjacking', gain)
  const levels = await actor.gainExp(exp)
  await actor.damage(lost)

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
  } else if (hurt) {
    report.push(
      'Podczas wyrębu przewróciło się na Ciebie drzewo. Niestety nie udało Ci się go uniknąć. ' +
        `Spadając, zadało Ci ${formatNumber(hurt)} obrażeń.`,
    )
  } else if (trees) {
    report.push(
      'Podczas wyrębu przewróciło się na Ciebie drzewo. Na szczęście zdążyłeś uniknąć przygniecenia, ' +
        'jednak przerwało to na moment Twoją pracę.',
    )
  }
  if (!dead && lost > hurt) {
    const taken = lost - hurt
    report.push(
      `Błogosławieństwo zdrowia opuszcza Cię i zabiera Ci jeszcze ${formatNumber(taken)} ` +
        `${plural(taken, 'punkt', 'punkty', 'punktów')} życia.`,
    )
  }
  return { message: report.join('\n'), tone: actor.alive ? 'success' : 'danger' }
}
