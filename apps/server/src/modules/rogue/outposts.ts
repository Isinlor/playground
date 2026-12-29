import {
  escapeBBCode,
  formatDecimal,
  formatNumber,
  OUTPOST_BONUSES,
  type OutpostBonus,
  phpRound,
  playerTag,
} from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import type { ActionResult } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { type Outpost, outpostBeasts } from '../outposts/schema.ts'
import { beastsOf, findOutpost, loseBeast, veteransOf } from '../outposts/service.ts'
import { arrestRogue, beatUpRogue } from './arrest.ts'
import { rewardAssassin } from './assassination.ts'
import { crimeRefusal, drainEnergy, firstRefusal } from './common.ts'
import { coreCrimeChance, coreCrimeEnergy } from './core-crimes.ts'
import { commitEspionage, cunning, factsLearned, learnSome } from './espionage.ts'
import { espionageRefusal, MIRROR } from './player-espionage.ts'
import { approach, type Scene } from './scene.ts'
import { rogueKnownBeasts } from './schema.ts'

/** Wywiad w cudzej strażnicy i skrytobójstwo wypatrzonych tam bestii. */

const CHANCE = { min: 5, max: 90 }
const SENTENCE = { levelsPerReset: 10, max: 10 }
const ESPIONAGE_BAIL_PER_LEVEL = 1000
const NO_OUTPOST = 'Ten mieszkaniec nie ma strażnicy.'

export const outpostEspionageEnergy = (size: number): number => size / 20
/** Im liczniejsza załoga, tym trudniej podejść niepostrzeżenie. */
export function outpostEspionageChance(
  { rogue, rogueStats, weather }: Pick<Scene, 'rogue' | 'rogueStats' | 'weather'>,
  soldiers: number,
): number {
  const chance = (100 * cunning(rogueStats)) / Math.max(1, soldiers) + rogue.espionage
  return phpRound(phpRound(Math.max(CHANCE.min, Math.min(chance, CHANCE.max))) * weather.eclipse)
}
export const outpostEspionageExp = (soldiers: number, size: number): number =>
  Math.ceil(soldiers ** 2 / (800 + 3 * soldiers) + size)

const soldiersOf = ({ warriors, archers }: Outpost): number => warriors + archers

/** Czego można się dowiedzieć o strażnicy, w kolejności raportu. */
const FACTS = {
  gold: 'Sztuk złota',
  morale: 'Morale armii',
  fatigue: 'Zmęczenie armii',
  turns: 'Punktów Akcji',
  warriors: 'Wojowników',
  archers: 'Łuczników',
  catapults: 'Katapult',
  barricades: 'Barykad',
  bonuses: 'Premie dowódcy',
  veterans: 'Weterani',
  beasts: 'Bestie',
} as const
type Fact = keyof typeof FACTS

const outpostFacts = (espionage: number, size: number): Fact[] => {
  const all = Object.keys(FACTS) as Fact[]
  return learnSome(
    all,
    factsLearned(
      espionage / size,
      [
        [1, all.length],
        [0.5, 6],
        [0.2, 3],
      ],
      1,
    ),
  )
}

const list = (label: string, entries: string[]): string =>
  entries.length ? [`${label}:`, ...entries.map((entry) => `- ${entry}`)].join('\n') : `${label}: brak`

async function describeFact(actor: Actor, outpost: Outpost, fact: Fact): Promise<string> {
  const label = FACTS[fact]
  switch (fact) {
    case 'bonuses':
      return list(
        label,
        (Object.keys(OUTPOST_BONUSES) as OutpostBonus[]).map(
          (bonus) => `${OUTPOST_BONUSES[bonus]}: ${outpost[`${bonus}Bonus`]}%`,
        ),
      )
    case 'veterans':
      return list(
        label,
        (await veteransOf(actor.tx, outpost.playerId)).map(
          ({ name, attack, defence }) => `${escapeBBCode(name)} (atak: ${attack}, obrona: ${defence})`,
        ),
      )
    case 'beasts': {
      const beasts = await beastsOf(actor.tx, outpost.playerId)
      await rememberBeasts(actor, beasts)
      return list(
        label,
        beasts.map(
          ({ name, attack, defence, morale }) =>
            `${escapeBBCode(name)} (atak: ${attack}, obrona: ${defence}, modyfikator morale: ${morale})`,
        ),
      )
    }
    default:
      return `${label}: ${formatDecimal(outpost[fact])}`
  }
}

export async function spyOnOutpost(actor: Actor, victimId: number) {
  const scene = await approach(actor, victimId, MIRROR)
  const outpost = must(await findOutpost(actor.tx, victimId), NO_OUTPOST)
  const energy = outpostEspionageEnergy(outpost.size)
  const refusal = espionageRefusal(scene, energy)
  if (refusal) fail(refusal)
  const { level, espionage } = actor.row
  return commitEspionage(actor, {
    energy,
    chance: outpostEspionageChance(scene, soldiersOf(outpost)),
    offence: { kind: 'player_espionage', targetId: victimId },
    investigate: async () => {
      const report = [
        '[b]Informacje o strażnicy[/b]',
        `Dowódca: ${playerTag(scene.victim)}`,
        `Liczba ziem: ${formatNumber(outpost.size)}`,
      ]
      for (const fact of outpostFacts(espionage, outpost.size)) {
        report.push(await describeFact(actor, outpost, fact))
      }
      const exp = outpostEspionageExp(soldiersOf(outpost), outpost.size)
      return { report: report.join('\n'), exp, gain: exp / 1000 }
    },
    failure: {
      victimId,
      duration: Math.min(Math.ceil(level / SENTENCE.levelsPerReset), SENTENCE.max),
      bail: ESPIONAGE_BAIL_PER_LEVEL * level,
      gain: outpost.size * 0.00075,
      message:
        'Kiedy próbowałeś dowiedzieć się czegoś więcej na temat strażnicy, wartownicy zorientowali się co do Twoich intencji. Próbowałeś uciec, niestety wylądowałeś w lochach!',
      notice: (rogue) =>
        `Kiedy zajmowałeś się swoimi sprawami, dowódca strażnicy doniósł Ci, że ktoś starał się dowiedzieć rzeczy, których nie powinien wiedzieć. To ${rogue}. Wartownicy pochwycili osobnika i wtrącili go do lochów za szpiegostwo.`,
    },
  })
}

// --- bestie -------------------------------------------------------------------------
type Beast = typeof outpostBeasts.$inferSelect

async function rememberBeasts(actor: Actor, beasts: readonly Beast[]): Promise<void> {
  if (!beasts.length) return
  await actor.tx
    .insert(rogueKnownBeasts)
    .values(beasts.map(({ id }) => ({ rogueId: actor.id, beastId: id })))
    .onConflictDoNothing()
}
/** Bestie gracza, które łotrzyk zdołał wypatrzyć. */
export async function knownBeasts(tx: Executor, rogueId: number, ownerId: number): Promise<Beast[]> {
  const rows = await tx
    .select({ beast: outpostBeasts })
    .from(rogueKnownBeasts)
    .innerJoin(outpostBeasts, eq(outpostBeasts.id, rogueKnownBeasts.beastId))
    .where(and(eq(rogueKnownBeasts.rogueId, rogueId), eq(outpostBeasts.playerId, ownerId)))
    .orderBy(asc(outpostBeasts.id))
  return rows.map(({ beast }) => beast)
}

/** Bestia obniża morale przeciwnika o trzy punkty na każdy stopień swojego gatunku. */
const MORALE_PER_SPECIES = 3
const BEAST_BAIL_PER_SPECIES = 50_000
const BEAST_EXP_PER_SPECIES = 100
/** Służba w strażnicy hartuje: każda z trzech cech bestii liczy się jak 4/3 jej ataku i obrony. */
const HARDENING = 4 / 3

const speciesOf = ({ morale }: Pick<Beast, 'morale'>): number => morale / MORALE_PER_SPECIES
export const beastAssassinationEnergy = (beast: Beast): number =>
  coreCrimeEnergy('assassination', speciesOf(beast))
export function beastAssassinationChance(scene: Scene, beast: Beast): number {
  const { rogue, rogueStats, weather } = scene
  const vigour = (beast.attack + beast.defence) * HARDENING
  return coreCrimeChance(
    'assassination',
    { stats: rogueStats, level: rogue.level, espionage: rogue.espionage },
    { speciesId: speciesOf(beast), attack: vigour, defence: vigour, speed: vigour },
    weather.eclipse,
  )
}
export const beastRefusal = ({ rogue, sameTribe }: Scene, beast: Beast): string | null =>
  crimeRefusal(rogue, beastAssassinationEnergy(beast)) ??
  firstRefusal([sameTribe, 'Nie możesz zabijać bestii w strażnicach członków swojego klanu!'])

export async function assassinateBeast(
  actor: Actor,
  ownerId: number,
  beastId: number,
): Promise<ActionResult> {
  const scene = await approach(actor, ownerId, 'Nie możesz zabić własnej bestii w strażnicy!')
  const beast = must(
    (await knownBeasts(actor.tx, actor.id, ownerId)).find(({ id }) => id === beastId),
    'Nie wiesz o takiej bestii w tej strażnicy.',
  )
  const refusal = beastRefusal(scene, beast)
  if (refusal) fail(refusal)
  const energy = beastAssassinationEnergy(beast)
  await drainEnergy(actor, energy)
  if (rng.int(1, 100) > beastAssassinationChance(scene, beast)) {
    if (actor.row.location === 'jail') return beatUpRogue(actor, ownerId)
    return arrestRogue(actor, {
      verdict: 'Próba skrytobójstwa bestii',
      charge: 'próbę skrytobójstwa',
      duration: Math.min(Math.ceil(actor.row.level / SENTENCE.levelsPerReset), SENTENCE.max),
      bail: BEAST_BAIL_PER_SPECIES * speciesOf(beast),
      victimId: ownerId,
      message:
        'Kiedy próbowałeś z zaskoczenia zabić bestię ze strażnicy, straż zauważyła Twój ruch. Szybko złapali Cię i znalazłeś się w lochach!',
      notice: (rogue) =>
        `Kiedy zajmowałeś się swoimi sprawami, dowódca strażnicy doniósł Ci, że ktoś próbował zabić jedną z Twoich bestii. Był to ${rogue}, który został wtrącony do lochów za skrytobójstwo.`,
    })
  }
  // Droga powrotna męczy tak samo jak skradanie się, ale o niej nikt nie uprzedza.
  await drainEnergy(actor, energy)
  await loseBeast(actor.tx, beast)
  await addLog(
    actor.tx,
    ownerId,
    `Ze strażnicy doszły Cię niepokojące wieści. Ktoś niezauważenie i bezpowrotnie zabił Twoją bestię [b]${escapeBBCode(beast.name)}[/b]. To wielka strata dla dowódcy, który nawet się z nią zaprzyjaźnił.`,
    'rogue',
  )
  return rewardAssassin(
    actor,
    'Skradając się do strażnicy, podszedłeś niezauważenie do bestii i szybkim ruchem podciąłeś jej gardło. Szybko opuszczasz miejsce zbrodni, ciesząc się z wykonanego zadania!',
    { energy: 2 * energy, exp: BEAST_EXP_PER_SPECIES * speciesOf(beast) },
  )
}
