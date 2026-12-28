import { formatDecimal, formatNumber, phpRound, plural, RESOURCE_GENITIVE } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { useSkill } from '../../core/bonuses.ts'
import { rng } from '../../core/rng.ts'
import type { Tone } from '../../core/trpc.ts'
import { accidentDamage, fatalAccident, useHealthBlessing } from './accidents.ts'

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

/**
 * Poszukiwanie minerałów w kopalni Gór Migotliwych: punkt energii za każdą próbę. Błogosławieństwo
 * zdrowia dodaje życia na stałe i przepada nawet wtedy, gdy nie starcza energii na ani jedną próbę.
 */
export async function prospect(actor: Actor, wanted: number): Promise<{ message: string; tone: Tone }> {
  actor.requireAlive('Nie możesz pracować w kopalni, ponieważ jesteś martwy!')
  const tries = Math.min(Math.floor(actor.row.energy), wanted)
  const skill = await useSkill(actor, 'mining')
  let hp = actor.row.hp + (await useHealthBlessing(actor))
  const loot = { crystal: 0, adamantium: 0, mithril: 0, gold: 0 }
  let trained = skill
  let [spent, finds, lost, collapses] = [0, 0, 0, 0]
  for (; spent < tries; spent++) {
    const roll = rng.int(1, 10)
    const vein = FINDS[roll]
    if (vein) {
      finds++
      trained += SKILL_PER_FIND
      const talent = 1 + trained / 20
      if (vein === 'gold') loot.gold += Math.ceil(rng.int(50, 200) * talent)
      else loot[vein.find] += Math.ceil(Math.ceil(rng.int(1, 20) * talent) / vein.rarity)
    } else if (roll === COLLAPSE) {
      collapses++
      const damage = accidentDamage()
      lost += damage
      hp = Math.max(0, hp - damage)
      // Próba, której gracz nie przeżył, nie kosztuje energii.
      if (!hp) break
    }
  }

  const gain = phpRound(trained - skill, 2)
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
  await actor.update({ hp })

  const report = [
    `Wybrałeś się na poszukiwanie minerałów ${formatNumber(spent)} ${plural(spent, 'raz', 'razy', 'razy')}.`,
    found.length
      ? `Zdobyłeś: ${found.join(', ')}, ${formatDecimal(gain)} do umiejętności górnictwo oraz ` +
        `${formatNumber(exp)} ${plural(exp, 'punkt', 'punkty', 'punktów')} doświadczenia.`
      : 'Niestety nic nie znalazłeś.',
  ]
  if (levels) report.push(levels)
  if (!hp) report.push(await fatalAccident('mountains'))
  else if (lost) {
    report.push(
      'Nagle poczułeś, jak całe wyrobisko powoli zaczyna się rozpadać. Najszybciej jak potrafisz, próbowałeś ' +
        'biec w kierunku wyjścia. Niestety, tym razem żywioł okazał się szybszy od Ciebie. Potężna lawina ' +
        `kamieni spadła na Ciebie, tracisz ${formatNumber(lost)} punktów życia.`,
    )
  } else if (collapses) {
    report.push('Strop zatrzeszczał i posypały się kamienie, ale w porę odskoczyłeś.')
  }
  return { message: report.join('\n'), tone: hp ? 'success' : 'danger' }
}

const pieces = (n: number) => `${formatNumber(n)} ${plural(n, 'sztukę', 'sztuki', 'sztuk')}`
