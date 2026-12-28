import {
  escapeBBCode,
  formatDecimal,
  formatNumber,
  itemBonuses,
  playerTag,
  RESOURCE_LABELS,
  RESOURCES,
  SKILL_LABELS,
  SKILLS,
  STAT_LABELS,
  STATS,
} from '@orodlin/shared'
import { and, asc, eq, inArray } from 'drizzle-orm'
import { type Actor, resourcesOf } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import { type Item, items, type Player } from '../../core/schema.ts'
import type { Tx } from '../../db/client.ts'
import { firstRefusal } from './common.ts'
import { commitEspionage, factsLearned, learnSome, MAX_ESPIONAGES } from './espionage.ts'
import { approach, type Scene, victimRefusal } from './scene.ts'

/** Wywiad na temat innego gracza: cechy, umiejętności, zasoby albo ekwipunek. */

const CHANCE = { min: 5, max: 90 }
const IMMUNITY_PER_LEVEL = 25
const SLEEPER_FACTOR = 2
/** Od takiej przewagi szpiegostwa nad poziomem ofiary szpieg sam wybiera, czego chce się dowiedzieć. */
const CHOICE_ADVANTAGE = 20
const SENTENCE = { levelsPerReset: 10, max: 10 }
const EXP_PER_LEVEL = 5

export const playerEspionageEnergy = (victimLevel: number): number => 1 + victimLevel / 20
export const espionageBail = (level: number, victimLevel: number): number => 500 * (level + victimLevel)
/** Spryt szpiega, od którego zaczyna się każdy wzór na szansę wywiadu. */
export const cunning = ({ intelligence, willpower }: { intelligence: number; willpower: number }): number =>
  10 + 2 * (intelligence ** 2 * willpower) ** (1 / 4)

export function playerEspionageChance(scene: Scene): number {
  const { rogue, victim, rogueStats, victimStats, asleep, weather } = scene
  const caution = victimStats.intelligence + victimStats.willpower + victim.espionage
  const insight = cunning(rogueStats) / (1 + victim.level / 5) - caution + rogue.espionage
  const chance =
    (asleep ? SLEEPER_FACTOR : 1) * insight - (victim.immune ? IMMUNITY_PER_LEVEL * victim.level : 0)
  return Math.round(Math.round(Math.max(CHANCE.min, Math.min(chance, CHANCE.max))) * weather.eclipse)
}

/** Przeszkody wspólne dla szpiegowania gracza i jego strażnicy, bo obie próby pamięta ta sama ofiara. */
export const espionageRefusal = (scene: Scene, energy: number): string | null =>
  victimRefusal(scene, 'szpiegować', energy) ??
  firstRefusal(
    [scene.rogue.location === 'jail', 'Nie możesz szpiegować, kiedy siedzisz za kratkami!'],
    [
      scene.espionages >= MAX_ESPIONAGES,
      `Nie możesz szpiegować tego samego mieszkańca więcej niż ${MAX_ESPIONAGES} razy na reset.`,
    ],
  )

export const canChooseTopic = ({ rogue, victim }: Pick<Scene, 'rogue' | 'victim'>): boolean =>
  rogue.espionage / victim.level > CHOICE_ADVANTAGE

// --- raport -------------------------------------------------------------------------
/** Ile faktów każdego rodzaju poznaje szpieg o przewadze powyżej 50, 30 i 15 oraz każdy słabszy. */
const learned = (advantage: number, [all, much, some, little]: readonly [number, number, number, number]) =>
  factsLearned(
    advantage,
    [
      [50, all],
      [30, much],
      [15, some],
    ],
    little,
  )

type Informant = (tx: Tx, victim: Player, advantage: number) => Promise<string[]>

const abilities: Informant = async (_tx, victim, advantage) =>
  learnSome(STATS, learned(advantage, [STATS.length, 3, 2, 1])).map(
    (stat) => `${STAT_LABELS[stat]}: ${formatDecimal(victim[stat])}`,
  )
const skills: Informant = async (_tx, victim, advantage) =>
  learnSome(SKILLS, learned(advantage, [SKILLS.length, 8, 4, 1])).map(
    (skill) => `${SKILL_LABELS[skill]}: ${formatDecimal(victim[skill])}`,
  )
const resources: Informant = async (tx, victim, advantage) => {
  const stock = await resourcesOf(tx, victim.id)
  const facts = [
    ...RESOURCES.map((resource) => [RESOURCE_LABELS[resource], stock[resource]] as const),
    ['Sztuki złota', victim.gold] as const,
    ['Sztuki złota w skarbcu', victim.bank] as const,
    ['Fragmenty map', victim.mapPieces] as const,
  ]
  return learnSome(facts, learned(advantage, [facts.length, 15, 8, 1])).map(
    ([label, amount]) => `${label}: ${formatNumber(amount)}`,
  )
}

const describeItem = (item: Item): string => {
  const bonuses = itemBonuses(item).join(', ')
  return `${escapeBBCode(item.name)}${bonuses ? ` (${bonuses})` : ''}${item.amount > 1 ? ` × ${formatNumber(item.amount)}` : ''}`
}
/** Nowicjusz dostrzeże jedną rzecz, którą ofiara ma na sobie, a mistrz zajrzy nawet do jej szafy. */
const equipment: Informant = async (tx, victim, advantage) => {
  const places = [
    ['equipped'],
    ['equipped'],
    ['equipped', 'backpack', 'market'],
    ['equipped', 'backpack', 'market', 'house'],
  ] as const
  const depth = learned(advantage, [3, 2, 1, 0])
  const found = await tx
    .select()
    .from(items)
    .where(and(eq(items.ownerId, victim.id), inArray(items.place, [...places[depth]!])))
    .orderBy(asc(items.type), asc(items.id))
  if (!found.length) return ['Brak przedmiotów w ekwipunku']
  return (depth ? found : learnSome(found, 1)).map(describeItem)
}

const INFORMANTS = { abilities, skills, resources, equipment } as const satisfies Record<string, Informant>
export type EspionageTopic = keyof typeof INFORMANTS
export const ESPIONAGE_TOPICS = Object.keys(INFORMANTS) as [EspionageTopic, ...EspionageTopic[]]

export const MIRROR =
  'Przez pewien czas obserwowałeś zakapturzoną postać i próbowałeś dowiedzieć się na jej temat czegoś więcej. Przemieszczając się, zauważyłeś, że osoba ta robi dokładnie to samo co Ty! Uświadamiasz sobie, że przez parę godzin wpatrywałeś się w lustro!'

export async function spyOnPlayer(actor: Actor, victimId: number, topic: EspionageTopic | null) {
  const scene = await approach(actor, victimId, MIRROR)
  const { victim } = scene
  const energy = playerEspionageEnergy(victim.level)
  const refusal = espionageRefusal(scene, energy)
  if (refusal) fail(refusal)
  if (topic && !canChooseTopic(scene))
    fail('Za słabo znasz się na szpiegostwie, by wybierać, czego się dowiesz.')
  const { level, espionage } = actor.row
  return commitEspionage(actor, {
    energy,
    chance: playerEspionageChance(scene),
    offence: { kind: 'player_espionage', targetId: victimId },
    investigate: async () => {
      const facts = await INFORMANTS[topic ?? rng.pick(ESPIONAGE_TOPICS)](
        actor.tx,
        victim,
        espionage / victim.level,
      )
      return {
        report: [`Mieszkaniec: ${playerTag(victim)}`, ...facts].join('\n'),
        exp: EXP_PER_LEVEL * victim.level,
        gain: victim.level / 100,
      }
    },
    failure: {
      victimId,
      duration: Math.min(Math.ceil(level / SENTENCE.levelsPerReset), SENTENCE.max),
      bail: espionageBail(level, victim.level),
      gain: victim.level / 1000,
      message:
        'Kiedy próbowałeś dowiedzieć się czegoś więcej na temat jednego z mieszkańców, ten zorientował się co do Twoich intencji i wezwał strażników. Próbowałeś uciec, niestety wylądowałeś w lochach!',
      notice: (rogue) =>
        `Kiedy stałeś sobie spokojnie, poczułeś, że ktoś stara się dowiedzieć rzeczy, których nie powinien wiedzieć. To ${rogue}. Szybko wezwałeś strażników, by pochwycili osobnika i wtrącili go do lochów za szpiegostwo.`,
    },
  })
}
