import { ASTRAL, LOCATION_PATHS, PLACES } from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { equippedItems } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { addAstral, takeAstralPlan } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { astralPlans } from '../../core/schema.ts'
import { bumpStatistic } from '../../core/statistics.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { type Encounter, endEncounter, getEncounter, saveEncounter } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { type FightEnd, type MonsterSpec, onFightEnd, startTurnFight } from '../combat/service.ts'

/** Przebieg: gracz stoi na astralnym planie, a jego strażnik już szarżuje. */
export const ASTRAL_PLANE = 'astral-plane'

interface Plane {
  monster: string
  level: number
  /** Siła, zręczność, szybkość i wytrzymałość strażnika są równe. */
  power: number
  hp: number
  exp: [min: number, max: number]
  /** Procent szans na magiczny składnik z ciała strażnika. */
  componentChance: number
  skillGain: number
}
/** Plany w kolejności map z `ASTRAL.M`. */
export const PLANES: readonly Plane[] = [
  {
    monster: 'Glabrezu',
    level: 40,
    power: 7000,
    hp: 15000,
    exp: [750, 1000],
    componentChance: 90,
    skillGain: 1,
  },
  {
    monster: 'Barlog',
    level: 60,
    power: 8000,
    hp: 20000,
    exp: [1000, 1500],
    componentChance: 85,
    skillGain: 1.5,
  },
  {
    monster: 'Zgłębiczart',
    level: 80,
    power: 9000,
    hp: 25000,
    exp: [1500, 2000],
    componentChance: 80,
    skillGain: 2,
  },
  {
    monster: 'Pustynna Skorpendra',
    level: 100,
    power: 10500,
    hp: 30000,
    exp: [2000, 2500],
    componentChance: 75,
    skillGain: 2.5,
  },
  {
    monster: 'Podwodny Kraken',
    level: 150,
    power: 12000,
    hp: 40000,
    exp: [2500, 3000],
    componentChance: 70,
    skillGain: 3,
  },
  {
    monster: 'Niebiański Tytan',
    level: 200,
    power: 15000,
    hp: 50000,
    exp: [3000, 3500],
    componentChance: 65,
    skillGain: 3.5,
  },
  {
    monster: 'Szkarłatny Lich',
    level: 250,
    power: 19000,
    hp: 60000,
    exp: [3500, 4500],
    componentChance: 60,
    skillGain: 4,
  },
]
export const PLANE_COUNT = PLANES.length
const ENTRY_ENERGY = 1
const fightEnergy = ({ level }: Plane): number => 1 + level / 5
const planeAt = (tier: number): Plane => PLANES[tier]!

export const guardianOf = ({ monster, level, power, hp, exp }: Plane): MonsterSpec => ({
  id: null,
  name: monster,
  level,
  hp,
  strength: power,
  agility: power,
  speed: power,
  endurance: power,
  expMin: exp[0],
  expMax: exp[1],
  goldMin: 0,
  goldMax: 0,
  exact: true,
})

/** Portale w stajni otwierają się dla każdej skompletowanej mapy astralnej. */
export async function openPlanes(tx: Executor, playerId: number) {
  const plans = await tx
    .select({ tier: astralPlans.tier, amount: astralPlans.amount })
    .from(astralPlans)
    .where(and(eq(astralPlans.ownerId, playerId), eq(astralPlans.kind, 'M')))
    .orderBy(asc(astralPlans.tier))
  return plans.map(({ tier, amount }) => ({ tier, amount, name: ASTRAL.M.names[tier]! }))
}

/** Mapa rozsypuje się przy przejściu: każda wyprawa kończy się walką, więc i tak byłaby zużyta. */
export async function enterPlane(actor: Actor, tier: number): Promise<ActionResult> {
  actor.requireAlive('Nie możesz podróżować, ponieważ jesteś martwy!')
  if (actor.row.energy < ENTRY_ENERGY) fail('Nie masz energii, aby podróżować!')
  if (!(await takeAstralPlan(actor.tx, { ownerId: actor.id }, { kind: 'M', tier }))) {
    fail('Nie masz mapy do tego planu!')
  }
  await actor.update({ location: 'astral_plane' })
  await saveEncounter(actor.tx, actor.id, {
    kind: ASTRAL_PLANE,
    path: PLACES.astralPlane.path,
    state: { tier },
  })
  return done('Przekraczasz portal.', { tone: 'info', goto: PLACES.astralPlane.path })
}

const tierOf = (encounter: Encounter): number => (encounter.state as { tier: number }).tier

export function describePlane(encounter: Encounter | null) {
  if (encounter?.kind !== ASTRAL_PLANE) return null
  const tier = tierOf(encounter)
  const plane = planeAt(tier)
  return { name: ASTRAL.M.names[tier]!, monster: plane.monster, energy: fightEnergy(plane) }
}

export async function fightGuardian(actor: Actor): Promise<ActionResult> {
  const encounter = (await getEncounter(actor.tx, actor.id)) ?? fail('Nikt tu na ciebie nie czeka.')
  const tier = tierOf(encounter)
  if (!actor.alive) {
    // Gracza zabił ktoś inny, zanim ten ruszył do walki.
    await endEncounter(actor.tx, actor.id)
    return done('', await leavePlane(actor, { outcome: 'defeat', data: { tier } }))
  }
  const goto = await startTurnFight(actor, [guardianOf(planeAt(tier))], {
    returnTo: LOCATION_PATHS.altara,
    origin: ASTRAL_PLANE,
    data: { tier },
  })
  return done('Rozpoczyna się walka!', { tone: 'info', goto })
}

/** Rozwija się ta umiejętność, którą gracz walczy: bronią, łukiem albo czarami. */
async function trainedSkill(actor: Actor): Promise<'attack' | 'shooting' | 'magic'> {
  const worn = new Set((await equippedItems(actor.tx, actor.id)).map(({ type }) => type))
  return worn.has('weapon') ? 'attack' : worn.has('bow') ? 'shooting' : 'magic'
}
async function searchBody(actor: Actor, tier: number): Promise<string> {
  const { componentChance, skillGain } = planeAt(tier)
  await bumpStatistic(actor.tx, actor.id, 'astralMonstersKilled')
  await actor.raise(await trainedSkill(actor), skillGain)
  const back =
    'Do rzeczywistości przywraca cię gwar głosów. Zdziwiony rozglądasz się i widzisz, że znajdujesz się w jednym ' +
    'z zaułków Meredith, prowadzącym do głównej ulicy miasta. Po chwili dochodzisz do siebie, wstajesz i wchodzisz ' +
    'w miejską krzątaninę.'
  const victory =
    'Jeszcze tylko jeden cios i bestia pada martwa przed tobą. Przez chwilę stoisz i odpoczywasz po walce. ' +
    'Następnie bierzesz się do przeszukiwania zwłok potwora w poszukiwaniu skarbów.\n\n'
  if (rng.int(1, 100) > componentChance) {
    return (
      `${victory}Po pewnym czasie stwierdzasz, że to bezsensowne, ta poczwara nic przy sobie nie miała! ` +
      `Zrezygnowany siadasz na ziemi. Przez chwilę siedzisz tak, zatopiony w myślach. ${back}`
    )
  }
  await addAstral(actor.tx, { ownerId: actor.id }, { kind: 'C', tier, piece: 0 })
  return (
    `${victory}Krzywiąc się lekko z powodu nieprzyjemnego zapachu martwej bestii, przeszukujesz jej zwłoki. ` +
    'Okazuje się, że twoje poświęcenie nie poszło na marne. Z cielska wyciągasz astralny komponent: ' +
    `[b]${ASTRAL.C.names[tier]}[/b]! Przez chwilę spoglądasz na bezcenny skarb. ${back}`
  )
}

const RETREATS = {
  defeat:
    'Ostatnią rzeczą, jaką widzisz, jest spadające na ciebie uderzenie potwora. Potem otacza cię już tylko ' +
    'nieprzenikniona ciemność oraz najgłębsza cisza. Po pewnym czasie budzisz się w szpitalu w Meredith.',
  draw:
    'Walka trwa długo i ani ty, ani bestia nie możecie zyskać przewagi. W pewnym momencie kątem oka dostrzegasz, ' +
    'że portal, który cię tu zawiódł, zaczyna się zamykać. Zdajesz sobie sprawę, że nie zdołacie rozstrzygnąć tej ' +
    'walki. Udajesz się do portalu, a bestia odprowadza cię spokojnie wzrokiem.',
  escape:
    'Przerażony rzucasz się do ucieczki. Biegnąc ile sił w nogach, odwracasz głowę, aby spojrzeć za siebie. Widzisz, ' +
    'że bestia nadal cię goni. Szybko odwracasz się do przodu... i wpadasz na zdumionego przechodnia, przewracając ' +
    'go. Widzisz, że znów jesteś na ulicach Meredith. Po chwili dochodzisz do siebie, wstajesz i wchodzisz w ' +
    'miejską krzątaninę.',
} as const

async function leavePlane(
  actor: Actor,
  { outcome, data }: Pick<FightEnd, 'outcome' | 'data'>,
): Promise<Partial<ActionResult>> {
  const { tier } = data as { tier: number }
  // Kto wyruszył bez zapasu sił, ten wraca z długiem energii, który spłaci dopiero odpoczynek.
  const energy = Math.round((actor.row.energy - fightEnergy(planeAt(tier))) * 100) / 100
  await actor.update({ location: 'altara', energy })
  if (!actor.alive) return { message: RETREATS.defeat, tone: 'danger', goto: PLACES.hospital.path }
  if (outcome === 'victory') return { message: await searchBody(actor, tier) }
  return { message: RETREATS[outcome], tone: 'info' }
}
onFightEnd(ASTRAL_PLANE, leavePlane)
