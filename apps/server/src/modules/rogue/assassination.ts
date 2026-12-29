import {
  formatDecimal,
  formatNumber,
  phpRound,
  playerTag,
  SKILL_LABELS,
  SKILLS,
  STAT_GENITIVE,
  STATS,
} from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import { type Actor, lockPlayer } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import type { Player } from '../../core/schema.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import type { Executor } from '../../db/client.ts'
import { arrestRogue } from './arrest.ts'
import { countOffence, crimeRefusal, drainEnergy, firstRefusal, spendCrimeBlessing } from './common.ts'
import { approach, type Scene, victimRefusal } from './scene.ts'
import { rogueOffences } from './schema.ts'

/** Skrytobójstwo na innym graczu. Udanego zamachu nie cofnie żaden uzdrowiciel aż do resetu. */

const CHANCE = { min: 5, max: 60 }
const IMMUNITY_PER_LEVEL = 50
/** Cel z immunitetem wymaga dwa razy dłuższych przygotowań. */
const IMMUNITY_ENERGY_FACTOR = 2
const SENTENCE = { levelsPerReset: 5, max: 20 }
const BAIL_PER_LEVEL = 1_000_000
const EXP_PER_LEVEL = 100
const MIN_STAT = 3
const MIN_SKILL = 0.01

export const assassinationEnergy = ({ level, immune }: Pick<Player, 'level' | 'immune'>): number =>
  (1 + level / 2) * (immune ? IMMUNITY_ENERGY_FACTOR : 1)

export function assassinationChance(scene: Scene): number {
  const { rogue, victim, rogueStats: mine, victimStats: theirs, weather } = scene
  // Zamach ostatkiem sił nigdy się nie udaje.
  if (rogue.energy === assassinationEnergy(victim)) return 0
  const reflexes = theirs.intelligence + theirs.speed + theirs.agility
  const protection = victim.immune ? IMMUNITY_PER_LEVEL * victim.level : 0
  const chance = (mine.intelligence + mine.speed + mine.agility) / victim.level - reflexes - protection
  return phpRound(phpRound(Math.max(CHANCE.min, Math.min(chance, CHANCE.max))) * weather.eclipse)
}

/** Najniższy poziom ofiary, na którą godzi się podnieść rękę zawodowiec. */
const worthyLevel = (level: number): number => Math.floor(1 + level / 2)

export const assassinationRefusal = (scene: Scene): string | null => {
  const { rogue, victim, asleep } = scene
  return (
    crimeRefusal(rogue, assassinationEnergy(victim)) ??
    victimRefusal(scene, 'zabijać') ??
    firstRefusal(
      [
        rogue.location !== victim.location || asleep || rogue.location === 'jail',
        'Nie możesz zabić gracza, który śpi, nie jest w tej samej lokacji co Ty lub przebywa w lochach!',
      ],
      [victim.hp <= 0, 'Nie możesz zabić martwego!'],
      [victim.level < worthyLevel(rogue.level), 'Nie możesz zabijać niedoświadczonych mieszkańców.'],
    )
  )
}

/** Odejmuje punkty; kto miał mniej niż `min`, zyskuje. */
const weaken = (value: number, by: number, min: number): number =>
  Math.max(min, Math.round((value - by) * 1000) / 1000)

/** Zabija ofiarę: traci ona część losowej cechy, a czasem także najlepszej umiejętności. Zwraca opis strat. */
async function killPlayer(actor: Actor, victim: Player): Promise<string> {
  const dying = await lockPlayer(actor.tx, victim.id)
  const stat = rng.pick(STATS)
  const lostStat = victim.level / 20
  const losses = [`${formatDecimal(lostStat)} ${STAT_GENITIVE[stat]}`]
  await dying.update({ hp: 0, [stat]: weaken(victim[stat], lostStat, MIN_STAT) })
  if (rng.int(1, 5) <= 2) {
    const skill = SKILLS.reduce((best, next) => (victim[next] > victim[best] ? next : best))
    const lostSkill = victim.level / 100
    losses.push(`${formatDecimal(lostSkill)} umiejętności „${SKILL_LABELS[skill]}”`)
    await dying.update({ [skill]: weaken(victim[skill], lostSkill, MIN_SKILL) })
  }
  return losses.join(' oraz ')
}

const MIRROR = 'Nie możesz zabić samego siebie, jesteś skrytobójcą, nie samobójcą!'

export async function assassinate(actor: Actor, victimId: number): Promise<ActionResult> {
  const scene = await approach(actor, victimId, MIRROR)
  const refusal = assassinationRefusal(scene)
  if (refusal) fail(refusal)
  const { victim } = scene
  const { level } = actor.row
  const energy = assassinationEnergy(victim)
  await drainEnergy(actor, energy)
  if (rng.int(1, 100) > assassinationChance(scene)) {
    return arrestRogue(actor, {
      verdict: 'Próba skrytobójstwa',
      charge: 'próbę skrytobójstwa',
      duration: Math.min(Math.ceil(level / SENTENCE.levelsPerReset), SENTENCE.max),
      bail: BAIL_PER_LEVEL * victim.level,
      victimId,
      message:
        'Kiedy próbowałeś z zaskoczenia zabić mieszkańca, ten zauważył Twój ruch. Szybko złapał Cię za nadgarstek i wezwał straż. Obrót spraw tak Cię zaskoczył, iż zapomniałeś zareagować w jakikolwiek sposób. I tak oto znalazłeś się w lochach!',
      notice: (rogue) =>
        `Kiedy stałeś sobie spokojnie, poczułeś nagle, że ktoś czai się za Tobą i próbuje wbić Ci nóż w plecy. To ${rogue}. Szybko pochwyciłeś jego rękę i przekazałeś go strażnikom.`,
    })
  }
  const losses = await killPlayer(actor, victim)
  await countOffence(actor.tx, actor.id, 'player_assassination', victimId)
  await addLog(
    actor.tx,
    victimId,
    `Idąc alejką, poczułeś, jak coś zimnego zagłębia się w Twoje ciało! Uzmysławiasz sobie, że to nóż. Jeszcze kilka oddechów i z wolna osuwasz się w rynsztok, serce przestaje bić, a dusza odrywa się od ciała! Straciłeś ${losses}. Aż do resetu nikt nie zdoła Cię wskrzesić.`,
    'fight',
  )
  return rewardAssassin(
    actor,
    `Podążając za upatrzonym celem, znalazłeś się w wąskiej alejce! Przeczucie podpowiedziało Ci, że jest to odpowiednie miejsce. Szybko chwyciłeś nóż w dłoń i zwinnym ruchem podciąłeś ofierze gardło. Niezauważony opuszczasz miejsce zbrodni, ciesząc się z wykonanego zadania! ${playerTag(victim)} ${victim.gender === 'female' ? 'straciła' : 'stracił'} ${losses}.`,
    { energy, exp: EXP_PER_LEVEL * victim.level },
  )
}

/** Koniec każdego udanego skrytobójstwa: nauka i podsumowanie. */
export async function rewardAssassin(
  actor: Actor,
  message: string,
  { energy, exp }: { energy: number; exp: number },
): Promise<ActionResult> {
  await spendCrimeBlessing(actor)
  const promotion = await actor.gainExp(exp)
  const summary = `Na skrytobójstwo ${actor.gendered('zużyłeś', 'zużyłaś')} energii: ${formatDecimal(energy)} i ${actor.gendered('otrzymałeś', 'otrzymałaś')} ${formatNumber(exp)} PD.`
  return done([message, summary, promotion].filter(Boolean).join('\n'))
}

/** Czy na graczu dokonano udanego zamachu: do najbliższego resetu nikt nie zdoła go wskrzesić. */
export async function isAssassinated(tx: Executor, playerId: number): Promise<boolean> {
  const [crime] = await tx
    .select({ rogueId: rogueOffences.rogueId })
    .from(rogueOffences)
    .where(and(eq(rogueOffences.kind, 'player_assassination'), eq(rogueOffences.targetId, playerId)))
    .limit(1)
  return crime !== undefined
}
