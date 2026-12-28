import { isTown, playerTag } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { arrestRogue } from './arrest.ts'
import { firstRefusal } from './common.ts'
import { BURGLARS, BURGLARY_GOODS, type BurglaryGoods, lootPurse } from './player-loot.ts'
import { approach, type Scene, victimRefusal } from './scene.ts'
import { commitTheft, repeatedTheftChance } from './theft.ts'

/** Kradzież kieszonkowa i włamania do skrytek innych graczy. */

const MAX_CHANCE = 95
/** Od takiej przewagi złodziejstwa nad poziomem ofiary włamywacz sam wybiera, co wyniesie. */
const CHOICE_ADVANTAGE = 50
/** Szansa włamania przy kolejnych poziomach zabezpieczeń skrytki. */
const SAFE_FACTORS = [1, 0.7, 0.5, 0.2, 0.1, 0.05, 0.03] as const
const SLEEPER_FACTOR = 2
const DEAD_FACTOR = 1.25
const IMMUNITY_PER_LEVEL = 25

export const pickpocketEnergy = (victimLevel: number): number => 1 + victimLevel * 0.3
export const burglaryEnergy = (victimLevel: number): number => 1 + victimLevel * 0.5

export function pickpocketChance(scene: Scene): number {
  const { rogue, victim, rogueStats: mine, victimStats: theirs, asleep, thefts, weather } = scene
  const talent =
    Math.max(5, 52 - 2 * victim.level) + 3 * (mine.intelligence * mine.speed * mine.agility ** 2) ** (1 / 5)
  const alertness = theirs.intelligence + theirs.speed + theirs.agility + victim.robbery
  let chance = talent / (1 + victim.level / 5) - alertness + rogue.robbery
  chance = ((asleep ? SLEEPER_FACTOR : 1) * chance) / 2 ** thefts
  if (victim.immune) chance -= IMMUNITY_PER_LEVEL * victim.level
  if (victim.hp <= 0) chance *= DEAD_FACTOR
  return repeatedTheftChance(chance, thefts, MAX_CHANCE, weather)
}

export function burglaryChance({ rogue, rogueStats, safeLevel, thefts, weather }: Scene): number {
  const finesse = 2 * (rogueStats.agility * rogueStats.intelligence) ** (1 / 3)
  const chance = ((10 + finesse + 1.2 * rogue.robbery) / rogue.level) * SAFE_FACTORS[safeLevel]!
  return repeatedTheftChance(chance / 2 ** thefts, thefts, MAX_CHANCE, weather)
}

export const canChooseLoot = ({ rogue, victim }: Pick<Scene, 'rogue' | 'victim'>): boolean =>
  rogue.robbery / victim.level > CHOICE_ADVANTAGE

export const pickpocketRefusal = (scene: Scene): string | null =>
  victimRefusal(scene, 'okradać', pickpocketEnergy(scene.victim.level)) ??
  firstRefusal([
    scene.rogue.location !== scene.victim.location,
    'Nie możesz okradać gracza, który nie jest w tej samej lokacji co Ty!',
  ])
export const burglaryRefusal = (scene: Scene): string | null =>
  victimRefusal(scene, 'okradać', burglaryEnergy(scene.victim.level)) ??
  firstRefusal([!isTown(scene.rogue.location), 'Do cudzej skrytki włamiesz się tylko w mieście.'])

const PICKPOCKET_SENTENCE = { levelsPerReset: 10, max: 10 }
const BURGLARY_SENTENCE = { levelsPerReset: 5, max: 20 }
export const pickpocketBail = (level: number, victimLevel: number): number =>
  2000 * (level + Math.max(0, level - victimLevel))
export const burglaryBail = (level: number): number => 100 * level ** 2 + 5000
const CELLMATE_LESSON = 0.001

const MIRROR = {
  pickpocket:
    'Kiedy sięgałeś do sakiewki mieszkańca, poczułeś mocny chwyt na przegubie dłoni. To Twoja druga ręka złapała Cię za pierwszą! Przez chwilę walczyłeś sam ze sobą. Jedna część Ciebie musiała wyciągnąć te pieniądze z sakiewki. Druga część robiła wszystko, by one tam pozostały. Szargany mieszanymi uczuciami, musiałeś polec. Twa dłoń mocno ściskała przegub drugiej, a nogi, choć z trudem, prowadziły Cię w kierunku strażników miejskich. Gdy podszedłeś do uzbrojonych gwardzistów, by oddać się pod decyzję sądu, ci wybuchnęli śmiechem. Speszony, oddaliłeś się szybko z urażoną dumą i postanowieniem dokonania straszliwej zemsty!',
  burglary:
    'Po długotrwałych przygotowaniach podkradłeś się pod skarbiec. Niepostrzeżenie, niczym cień, minąłeś 4 strażników grających w brydża. Po kilku minutach czołgania się pod ścianą dotarłeś do właściwej skrytki. Wyjąłeś swój zestaw wytrychów i rozpocząłeś prace nad zamkiem. Był on bardzo skomplikowany i już wydawało Ci się, że musisz dać za wygraną, gdy ku swemu zdziwieniu odkryłeś, że jeden z Twoich kluczy idealnie do niego pasuje. Przekręciłeś klucz, zajrzałeś do środka i zobaczyłeś zwinięty rulonik papieru. Przy nikłym świetle świecy rozszyfrowałeś zapiski: [i]kupić mleko, oddać hełm do naprawy, nie włamywać się do własnej skrytki[/i]. W zadumie zamknąłeś drzwi i rozważałeś mądrości, które tam znalazłeś.',
}

/** Kieszonkowiec przyłapany w celi dostaje łomot, w pirackiej wiosce nikt się nim nie przejmuje, a w innych miejscach trafia do lochów. */
async function caughtPickpocket(actor: Actor, { victim }: Scene): Promise<ActionResult> {
  const { level, location } = actor.row
  if (location === 'jail') {
    await actor.update({ hp: 0 })
    await addLog(
      actor.tx,
      victim.id,
      `Kiedy siedziałeś sobie spokojnie w celi, poczułeś nagle, że Twój współokator grzebie Ci przy sakiewce. To ${playerTag(actor)}!`,
      'rogue',
    )
    return done(
      'Próbowałeś okraść współwięźnia, ale niestety nie udało Ci się. Dostałeś za to porządny łomot.',
      {
        tone: 'danger',
      },
    )
  }
  if (location === 'town3') {
    return done(
      'Zostałeś złapany, lecz żaden strażnik nie zainteresował się tym faktem. Jedyną karą, jaką dostałeś, jest wstyd za brak profesjonalizmu.',
      { tone: 'danger' },
    )
  }
  return arrestRogue(actor, {
    verdict: 'Próba okradzenia mieszkańca Orodlinu',
    charge: 'próbę okradzenia gracza',
    duration: Math.min(Math.ceil(level / PICKPOCKET_SENTENCE.levelsPerReset), PICKPOCKET_SENTENCE.max),
    bail: pickpocketBail(level, victim.level),
    victimId: victim.id,
    message:
      'Kiedy sięgałeś do sakiewki mieszkańca, ten zauważył Twój ruch. Szybko złapał Cię za nadgarstek i wezwał straż. Obrót spraw tak Cię zaskoczył, iż zapomniałeś zareagować w jakikolwiek sposób. I tak oto znalazłeś się w lochach!',
    notice: (rogue) =>
      `Kiedy wędrowałeś sobie spokojnie, poczułeś nagle, że ktoś grzebie Ci przy sakiewce. To ${rogue}. Szybko pochwyciłeś jego rękę i przekazałeś go strażnikom.`,
  })
}

export async function pickpocket(actor: Actor, victimId: number): Promise<ActionResult> {
  const scene = await approach(actor, victimId, MIRROR.pickpocket)
  const refusal = pickpocketRefusal(scene)
  if (refusal) fail(refusal)
  const { level } = scene.victim
  return commitTheft(actor, {
    energy: pickpocketEnergy(level),
    chance: pickpocketChance(scene),
    victimId,
    offence: { kind: 'player_theft', targetId: victimId },
    loot: () => lootPurse(actor, scene),
    failure: {
      robbery: scene.rogue.location === 'jail' ? CELLMATE_LESSON : Math.ceil(level / 5) / 100,
      caught: () => caughtPickpocket(actor, scene),
    },
  })
}

/** Włamanie do skrytki; `goods` wybiera tylko mistrz, inni biorą, co wpadnie im w ręce. */
export async function burgle(
  actor: Actor,
  victimId: number,
  goods: BurglaryGoods | null,
): Promise<ActionResult> {
  const scene = await approach(actor, victimId, MIRROR.burglary)
  const refusal = burglaryRefusal(scene)
  if (refusal) fail(refusal)
  if (goods && !canChooseLoot(scene)) fail('Za słabo znasz się na złodziejskim fachu, by wybierać sobie łup.')
  const { victim } = scene
  const { level } = actor.row
  return commitTheft(actor, {
    energy: burglaryEnergy(victim.level),
    chance: burglaryChance(scene),
    victimId,
    offence: { kind: 'player_theft', targetId: victimId },
    loot: () => BURGLARS[goods ?? rng.pick(BURGLARY_GOODS)](actor, scene),
    failure: {
      robbery: victim.level / 250,
      caught: () =>
        arrestRogue(actor, {
          verdict: 'Próba kradzieży z włamaniem',
          charge: 'próbę kradzieży z włamaniem',
          duration: Math.min(Math.ceil(level / BURGLARY_SENTENCE.levelsPerReset), BURGLARY_SENTENCE.max),
          bail: burglaryBail(level),
          victimId,
          message:
            'Kiedy próbowałeś dostać się do skarbca ofiary, zauważyli Cię strażnicy. Błyskawicznie otoczyli i zmusili do poddania. I tak oto znalazłeś się w lochach.',
          notice: (rogue) =>
            `Mieszkaniec ${rogue} próbował okraść Twoją skrytkę. Na szczęście został pojmany przez strażników.`,
        }),
    },
  })
}
