import { LOCATION_PATHS, PLACES } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { type Encounter, endEncounter, getEncounter, saveEncounter } from '../../core/world.ts'
import {
  escapeBeforeFight,
  findMonster,
  isBusyFighting,
  type MonsterSpec,
  onFightEnd,
  quickFight,
  startTurnFight,
} from '../combat/service.ts'
import { tire } from './finds.ts'

/** Przebieg: na drodze stanął potwór i trzeba zdecydować, co dalej. */
export const MEETING = 'meeting'
const EXPEDITION_FIGHT = 'expedition'

export type HuntingGround = 'forest' | 'mountains' | 'beach' | 'cave'
interface Meeting {
  ground: HuntingGround | 'shaft'
  foe: MonsterSpec
  /** Więcej niż jeden bywa tylko piratów. */
  count: number
}

const FIGHT_ENERGY = 1
/**
 * W szybie walka rozstrzygnięta bez decyzji gracza (szybka albo turowa, która skończyła się,
 * zanim zdążył coś zrobić) męczy tym bardziej, im silniejszy jest potwór.
 */
const extraEnergyOf = ({ ground, foe }: Meeting): number => (ground === 'shaft' ? foe.level / 5 : 0)
const pathOf = ({ ground }: Meeting): string => PLACES[ground === 'shaft' ? 'shaft' : 'expedition'].path
/** Tu budzi się dusza poległego: u pustelnika w dziczy albo pod drzwiami miejskiego uzdrowiciela. */
const graveOf = ({ ground }: Meeting): string =>
  ground === 'shaft' ? PLACES.hospital.path : LOCATION_PATHS[ground]

/** Każdy pirat z bandy ma inne cechy, ale życia tyle, co cała banda razem. */
async function foesOf(actor: Actor, { foe, count }: Meeting): Promise<MonsterSpec[]> {
  if (count === 1) return [foe]
  const band: MonsterSpec[] = []
  while (band.length < count) {
    band.push({ ...(await findMonster(actor.tx, foe.id!, actor.row)), hp: foe.hp * count })
  }
  return band
}
/**
 * Przed bandą ucieka się jak przed jednym przeciwnikiem: tym szybszym, im jest liczniejsza,
 * i wartym tyle doświadczenia, ile wszyscy razem. W szybie ucieczka zawsze daje najmniej.
 */
const pursuerOf = ({ ground, foe, count }: Meeting): MonsterSpec => ({
  ...foe,
  speed: foe.speed * (count > 5 ? 3 : count > 3 ? 1.5 : 1),
  level: ground === 'shaft' ? 1 : Math.ceil(foe.level / 10) * 10 * count,
})
const listFoes = ({ foe, count }: Meeting): string => `[b]${count > 1 ? `${count} × ` : ''}${foe.name}[/b]`

export async function meet(actor: Actor, meeting: Meeting): Promise<string> {
  await saveEncounter(actor.tx, actor.id, { kind: MEETING, path: pathOf(meeting), state: meeting })
  return `${actor.gendered('Napotkałeś', 'Napotkałaś')}: ${listFoes(meeting)}. Czy chcesz spróbować walki?`
}

export function describeMeeting(encounter: Encounter | null) {
  if (encounter?.kind !== MEETING) return null
  const meeting = encounter.state as Meeting
  return {
    name: meeting.foe.name,
    level: meeting.foe.level,
    count: meeting.count,
    energy: { turns: FIGHT_ENERGY, quick: FIGHT_ENERGY + extraEnergyOf(meeting) },
    /** W górach nikt nie proponuje szybkiej walki. */
    quickFight: meeting.ground !== 'mountains',
  }
}

/** `during: MEETING` przepuszcza też graczy, którzy na nikogo nie trafili. */
async function current(actor: Actor): Promise<Meeting> {
  const encounter = await getEncounter(actor.tx, actor.id)
  return (encounter?.state as Meeting | undefined) ?? fail('Nie ma tu nikogo, z kim można by walczyć.')
}

export async function fightTurnByTurn(actor: Actor): Promise<ActionResult> {
  return done('Rozpoczyna się walka!', { tone: 'info', goto: await standGround(actor, await current(actor)) })
}
async function standGround(actor: Actor, meeting: Meeting): Promise<string> {
  const goto = await startTurnFight(actor, await foesOf(actor, meeting), {
    returnTo: pathOf(meeting),
    origin: EXPEDITION_FIGHT,
    data: meeting,
  })
  if (!(await isBusyFighting(actor.tx, actor.id))) await tire(actor, extraEnergyOf(meeting))
  return goto
}
onFightEnd(EXPEDITION_FIGHT, async (actor, { data }) => {
  const meeting = data as Meeting
  await tire(actor, FIGHT_ENERGY)
  return { goto: actor.alive ? pathOf(meeting) : graveOf(meeting) }
})

export async function fightAtOnce(actor: Actor) {
  const meeting = await current(actor)
  // Z bandy piratów do szybkiej walki staje zawsze tylko jeden.
  const { outcome, report, summary } = await quickFight(actor, [meeting.foe])
  await tire(actor, FIGHT_ENERGY + extraEnergyOf(meeting))
  await endEncounter(actor.tx, actor.id)
  const tone = outcome === 'victory' ? 'success' : outcome === 'defeat' ? 'danger' : 'info'
  return done(summary[0]!, { tone, report, summary })
}

export async function runAway(actor: Actor): Promise<ActionResult> {
  const meeting = await current(actor)
  if (!actor.alive) {
    // Gracza zabił ktoś inny, zanim zdecydował, co zrobić.
    await endEncounter(actor.tx, actor.id)
    return done('Potwór obwąchuje twoje ciało i odchodzi.', { tone: 'info', goto: graveOf(meeting) })
  }
  const { escaped, message } = await escapeBeforeFight(actor, [pursuerOf(meeting)])
  if (!escaped) {
    const caught = `Nie udało ci się uciec przed: ${listFoes(meeting)}. Rozpoczyna się walka!`
    return done(caught, { tone: 'danger', goto: await standGround(actor, meeting) })
  }
  await endEncounter(actor.tx, actor.id)
  return done(message)
}
