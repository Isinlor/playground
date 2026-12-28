import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import type { ActionResult } from '../../core/trpc.ts'
import { arrestRogue } from './arrest.ts'
import { commitTheft, fading, type Loot, repeatedTheftChance, theftExp } from './theft.ts'
import { approachTribe, guardedEnergy, type TribeScene, tribeRefusal } from './tribe-scene.ts'
import { grabAstral, pieceLesson } from './vault.ts'

/** Włamania do skarbca i magazynów klanu. */

const MAX_STORE_CHANCE = 95
/** Szansa włamania do magazynów przy kolejnych poziomach klanowego sejfu. */
const SAFE_FACTORS = [1, 0.6, 0.4, 0.2] as const
/** Od takiej przewagi złodziejstwa nad poziomem strażników włamywacz sam wybiera magazyn. */
const CHOICE_ADVANTAGE = 5
const SENTENCE = { levelsPerReset: 5, max: 20 }
export const treasuryBail = (level: number): number => 200 * level ** 2 + 10_000
export const storeBail = (level: number): number => 140 * level ** 2 + 7000

export const tribeTheftEnergy = ({ watchmen }: Pick<TribeScene, 'watchmen'>): number =>
  guardedEnergy(1, watchmen)

export function treasuryChance({
  rogue,
  rogueStats: mine,
  watchmen,
  members,
  thefts,
  weather,
}: TribeScene): number {
  const talent = 10 + 3 * (mine.intelligence * mine.speed * mine.agility ** 2) ** (1 / 5)
  const vigilance = watchmen.intelligence + watchmen.speed + 3 * watchmen.agility
  const chance = talent / (watchmen.level / 5) - vigilance + rogue.robbery
  const crowd = Math.ceil(2 * Math.sqrt(members))
  return repeatedTheftChance(chance / 2 ** thefts, thefts, 100 - fading(crowd, thefts), weather)
}
export function storeChance({ rogue, rogueStats, safeLevel, thefts, weather }: TribeScene): number {
  const finesse = (rogueStats.agility * rogueStats.intelligence) ** (1 / 3)
  const chance = ((10 + finesse + rogue.robbery) / rogue.level) * SAFE_FACTORS[safeLevel]!
  return repeatedTheftChance(chance / 2 ** thefts, thefts, fading(MAX_STORE_CHANCE, thefts), weather)
}

export const canChooseStore = ({ rogue, watchmen }: Pick<TribeScene, 'rogue' | 'watchmen'>): boolean =>
  rogue.robbery > CHOICE_ADVANTAGE * watchmen.level

export const tribeTheftRefusal = (scene: TribeScene): string | null =>
  tribeRefusal(scene, tribeTheftEnergy(scene), 'Nie możesz się włamać do własnego klanu!')

const BROKEN_LOCK =
  'Przechadzając się po klanowych budynkach, zauważyłeś w drzwiach rozwalony zamek. Ktoś się włamał. Sprawdziłeś stan magazynowy i odkryłeś, że niczego nie brakuje.'
const EMPTY_CRATE =
  'Kiedy włamałeś się do klanowego budynku, szybko pochwyciłeś leżącą z brzegu skrzynkę i uciekłeś. Kiedy oddaliłeś się w bezpieczne miejsce, rozprułeś pojemnik i popukałeś się po głowie. Pech mnie prześladuje – pomyślałeś, spoglądając na pustą skrzynkę!'

type Burglar = (actor: Actor, scene: TribeScene) => Promise<Loot>

/**
 * Z klanowego skarbca, składu i zielarni nikt niczego nie wyniesie: część zapasu, którą łotrzyk
 * zdołałby unieść, jest tak mała, że zaokrągla się do zera. Zostaje mu nauka i rozbity zamek.
 */
const emptyHanded: Burglar = async ({ row: { level } }) => ({
  message: EMPTY_CRATE,
  notice: BROKEN_LOCK,
  exp: level,
  robbery: level / 200,
})
const lootAstral: Burglar = async (actor, scene) => {
  const { level } = actor.row
  const piece = await grabAstral(actor, { tribeId: scene.tribe.id })
  if (!piece) return emptyHanded(actor, scene)
  return {
    message: `Ostrożnie zakradłeś się do klanowego skarbca, otworzyłeś zamek i zabrałeś stamtąd ${piece}. Jak gdyby nigdy nic, oddaliłeś się w bezpieczne miejsce, uśmiechając się pod nosem.`,
    notice: `Podczas inwentaryzacji zasobów klanowych spostrzegłeś, że coś jest nie tak. Po drobnych obliczeniach doszedłeś do wniosku, że zniknął ${piece}.`,
    exp: theftExp(level),
    robbery: pieceLesson(level),
  }
}

const STORE_BURGLARS = {
  warehouse: emptyHanded,
  herbarium: emptyHanded,
  astral: lootAstral,
} as const satisfies Record<string, Burglar>
export type TribeStore = keyof typeof STORE_BURGLARS
export const TRIBE_STORES = Object.keys(STORE_BURGLARS) as [TribeStore, ...TribeStore[]]

interface Plan {
  chance: number
  bail: number
  /** Nauka z nieudanej próby. */
  lesson: number
  burglar: () => Burglar
}
async function breakIn(actor: Actor, scene: TribeScene, { chance, bail, lesson, burglar }: Plan) {
  const { tribe } = scene
  return commitTheft(actor, {
    energy: tribeTheftEnergy(scene),
    chance,
    victimId: tribe.ownerId,
    category: 'tribe',
    offence: { kind: 'tribe_theft', targetId: tribe.id },
    loot: () => burglar()(actor, scene),
    failure: {
      robbery: lesson,
      caught: () =>
        arrestRogue(actor, {
          verdict: 'Próba włamania do klanu',
          charge: 'próbę kradzieży z włamaniem',
          duration: Math.min(Math.ceil(actor.row.level / SENTENCE.levelsPerReset), SENTENCE.max),
          bail,
          victimId: tribe.ownerId,
          message:
            'Kiedy próbowałeś zakraść się do siedziby klanu, zauważyli Cię strażnicy. Błyskawicznie otoczyli i zmusili do poddania. Tak oto znalazłeś się w lochach.',
          notice: (rogue) =>
            `Mieszkaniec ${rogue} próbował okraść siedzibę Twojego klanu. Na szczęście został pojmany przez strażników.`,
        }),
    },
  })
}

export async function robTreasury(actor: Actor, tribeId: number): Promise<ActionResult> {
  const scene = await approachTribe(actor, tribeId)
  const refusal = tribeTheftRefusal(scene)
  if (refusal) fail(refusal)
  return breakIn(actor, scene, {
    chance: treasuryChance(scene),
    bail: treasuryBail(actor.row.level),
    lesson: scene.watchmen.level / 125,
    burglar: () => emptyHanded,
  })
}

/** Włamanie do magazynów; `store` wybiera tylko mistrz, inni trafiają do przypadkowego. */
export async function robStore(
  actor: Actor,
  tribeId: number,
  store: TribeStore | null,
): Promise<ActionResult> {
  const scene = await approachTribe(actor, tribeId)
  const refusal = tribeTheftRefusal(scene)
  if (refusal) fail(refusal)
  return breakIn(actor, scene, {
    chance: storeChance(scene),
    bail: storeBail(actor.row.level),
    lesson: Math.ceil(scene.watchmen.level / 5) / 1000,
    burglar: () => STORE_BURGLARS[(canChooseStore(scene) && store) || rng.pick(TRIBE_STORES)],
  })
}
