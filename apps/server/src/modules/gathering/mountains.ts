import { formatDecimal, formatNumber, plural, RESOURCE_GENITIVE } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { useSkill } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import type { Tone } from '../../core/trpc.ts'
import { accidentDamage, fatalAccident, healthShield } from './accidents.ts'

const SKILL_PER_FIND = 0.1
/** Co kryje się pod wynikami rzutu k10; pozostałe to pusta skała, a 10 - zawalenie się stropu. */
const FINDS: Record<number, { find: 'crystal' | 'adamantium' | 'mithril'; rarity: number } | 'gold'> = {
  5: { find: 'crystal', rarity: 8 },
  6: { find: 'adamantium', rarity: 5 },
  7: { find: 'mithril', rarity: 3 },
  8: { find: 'mithril', rarity: 3 },
  9: 'gold',
}
const COLLAPSE = 10

/** Poszukiwanie minerałów w kopalni Gór Migotliwych: punkt energii za każdą próbę. */
export async function prospect(actor: Actor, wanted: number): Promise<{ message: string; tone: Tone }> {
  actor.requireAlive('Nie możesz pracować w kopalni, ponieważ jesteś martwy!')
  const tries = Math.min(Math.floor(actor.row.energy), wanted)
  if (tries < 1) fail('Nie masz tyle energii!')

  const skill = await useSkill(actor, 'mining')
  const shield = await healthShield(actor)
  const endurance = actor.row.hp + shield
  const loot = { crystal: 0, adamantium: 0, mithril: 0, gold: 0 }
  let [spent, finds, lost, collapses] = [0, 0, 0, 0]
  while (spent < tries && lost < endurance) {
    spent++
    const roll = rng.int(1, 10)
    const vein = FINDS[roll]
    if (vein) {
      finds++
      const talent = 1 + (skill + finds * SKILL_PER_FIND) / 20
      if (vein === 'gold') loot.gold += Math.ceil(rng.int(50, 200) * talent)
      else loot[vein.find] += Math.ceil(Math.ceil(rng.int(1, 20) * talent) / vein.rarity)
    } else if (roll === COLLAPSE) {
      collapses++
      lost += accidentDamage()
    }
  }

  const gain = Math.round(finds * SKILL_PER_FIND * 10) / 10
  const exp = finds * Math.ceil(actor.row.level / 3)
  await actor.spendEnergy(spent)
  const found: string[] = []
  for (const resource of ['crystal', 'adamantium', 'mithril'] as const) {
    if (!loot[resource]) continue
    await actor.give(resource, loot[resource])
    found.push(`${pieces(loot[resource])} ${RESOURCE_GENITIVE[resource]}`)
  }
  if (loot.gold) {
    await actor.earn(loot.gold)
    found.push(`${pieces(loot.gold)} złota`)
  }
  await actor.raise('mining', gain)
  const levels = await actor.gainExp(exp)
  const dead = lost >= endurance
  await actor.damage(Math.max(0, lost - shield))

  const report = [
    `Wybrałeś się na poszukiwanie minerałów ${formatNumber(spent)} ${plural(spent, 'raz', 'razy', 'razy')}.`,
    found.length
      ? `Zdobyłeś: ${found.join(', ')}, ${formatDecimal(gain)} do umiejętności górnictwo oraz ` +
        `${formatNumber(exp)} ${plural(exp, 'punkt', 'punkty', 'punktów')} doświadczenia.`
      : 'Niestety nic nie znalazłeś.',
  ]
  if (levels) report.push(levels)
  if (dead) report.push(await fatalAccident('mountains'))
  else if (lost) {
    report.push(
      'Nagle poczułeś, jak całe wyrobisko powoli zaczyna się rozpadać. Najszybciej jak potrafisz, próbowałeś ' +
        'biec w kierunku wyjścia. Niestety, tym razem żywioł okazał się szybszy od Ciebie. Potężna lawina ' +
        `kamieni spadła na Ciebie, tracisz ${formatNumber(lost)} punktów życia.`,
    )
  } else if (collapses) {
    report.push('Strop zatrzeszczał i posypały się kamienie, ale w porę odskoczyłeś.')
  }
  return { message: report.join('\n'), tone: dead ? 'danger' : 'success' }
}

const pieces = (n: number) => `${formatNumber(n)} ${plural(n, 'sztukę', 'sztuki', 'sztuk')}`
