import { escapeBBCode, formatNumber, phpRound, RESOURCE_LABELS, RESOURCES } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { tribeStock } from '../tribes/service.ts'
import { firstRefusal } from './common.ts'
import { commitEspionage, cunning, factsLearned, learnSome, MAX_ESPIONAGES } from './espionage.ts'
import { approachTribe, guardedEnergy, type TribeScene, tribeRefusal } from './tribe-scene.ts'

/** Wywiad w siedzibie klanu: ile czego leży w skarbcu i magazynach. */

const CHANCE = { min: 5, max: 95 }
const SENTENCE = { levelsPerReset: 5, max: 20 }
const BAIL_PER_LEVEL = 500
const EXP_PER_LEVEL = 7

export const tribeEspionageEnergy = ({ confidants }: Pick<TribeScene, 'confidants'>): number =>
  guardedEnergy(0, confidants)

export function tribeEspionageChance({
  rogue,
  rogueStats,
  confidants,
  members,
  weather,
}: TribeScene): number {
  const caution = (confidants.intelligence + confidants.willpower) / 5
  const chance = cunning(rogueStats) / confidants.level - caution + rogue.espionage
  const max = CHANCE.max - Math.ceil(2 * Math.sqrt(members))
  return phpRound(phpRound(Math.max(CHANCE.min, Math.min(chance, max))) * weather.eclipse)
}

export const tribeEspionageRefusal = (scene: TribeScene): string | null =>
  tribeRefusal(scene, tribeEspionageEnergy(scene), 'Nie możesz szpiegować własnego klanu!') ??
  firstRefusal([
    scene.espionages >= MAX_ESPIONAGES,
    `Nie możesz szpiegować klanu więcej niż ${MAX_ESPIONAGES} razy na reset.`,
  ])

/** Majątek klanu, o którym można się czegoś dowiedzieć. */
async function tribeFacts(actor: Actor, tribeId: number): Promise<string[]> {
  const stock = await tribeStock(actor.tx, tribeId)
  return [
    ...RESOURCES.map((resource) => `${RESOURCE_LABELS[resource]}: ${formatNumber(stock[resource])}`),
    `Sztuki złota: ${formatNumber(stock.gold)}`,
  ]
}

export async function spyOnTribe(actor: Actor, tribeId: number) {
  const scene = await approachTribe(actor, tribeId)
  const refusal = tribeEspionageRefusal(scene)
  if (refusal) fail(refusal)
  const { tribe, confidants } = scene
  const { level, espionage } = actor.row
  return commitEspionage(actor, {
    energy: tribeEspionageEnergy(scene),
    chance: tribeEspionageChance(scene),
    offence: { kind: 'tribe_espionage', targetId: tribeId },
    investigate: async () => {
      const facts = await tribeFacts(actor, tribeId)
      const count = factsLearned(
        espionage / confidants.level,
        [
          [2, facts.length],
          [1, 14],
          [0.5, 7],
        ],
        1,
      )
      return {
        report: [`Nazwa klanu: ${escapeBBCode(tribe.name)}`, ...learnSome(facts, count)].join('\n'),
        exp: EXP_PER_LEVEL * confidants.level,
        gain: confidants.level / 100,
      }
    },
    failure: {
      victimId: tribe.ownerId,
      duration: Math.min(Math.ceil(level / SENTENCE.levelsPerReset), SENTENCE.max),
      bail: BAIL_PER_LEVEL * confidants.level,
      gain: confidants.level / 1000,
      message:
        'Kiedy próbowałeś dowiedzieć się czegoś więcej na temat jednego z klanów, członkowie zorientowali się co do Twoich intencji i wezwali strażników. Próbowałeś uciec, niestety wylądowałeś w lochach!',
      notice: (rogue) =>
        `Członkowie klanu donieśli Ci, że ktoś starał się dowiedzieć rzeczy, których nie powinien wiedzieć na temat klanu. To ${rogue}. Wezwani strażnicy pochwycili osobnika i wtrącili go do lochów za szpiegostwo.`,
    },
  })
}
