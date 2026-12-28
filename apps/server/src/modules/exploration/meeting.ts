import { LOCATION_PATHS, PLACES } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { type Encounter, endEncounter, getEncounter, saveEncounter } from '../../core/world.ts'
import {
  escapeBeforeFight,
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
  count: number
}

/** Walka w szybie męczy tym bardziej, im silniejszy jest potwór. */
const energyOf = ({ ground, foe }: Meeting): number => (ground === 'shaft' ? 1 + foe.level / 5 : 1)
const pathOf = ({ ground }: Meeting): string => PLACES[ground === 'shaft' ? 'shaft' : 'expedition'].path
/** Tu budzi się dusza poległego: u pustelnika w dziczy albo pod drzwiami miejskiego uzdrowiciela. */
const graveOf = ({ ground }: Meeting): string =>
  ground === 'shaft' ? PLACES.hospital.path : LOCATION_PATHS[ground]
/** Ten sam obiekt dla całej gromady, bo tak silnik walki rozpoznaje stado. */
const foesOf = ({ foe, count }: Meeting): MonsterSpec[] => Array.from({ length: count }, () => foe)

export async function meet(actor: Actor, meeting: Meeting): Promise<string> {
  await saveEncounter(actor.tx, actor.id, { kind: MEETING, path: pathOf(meeting), state: meeting })
  const herd = meeting.count > 1 ? `${meeting.count} × ` : ''
  return `${actor.gendered('Napotkałeś', 'Napotkałaś')}: [b]${herd}${meeting.foe.name}[/b]. Czy chcesz spróbować walki?`
}

export function describeMeeting(encounter: Encounter | null) {
  if (encounter?.kind !== MEETING) return null
  const meeting = encounter.state as Meeting
  return {
    name: meeting.foe.name,
    level: meeting.foe.level,
    count: meeting.count,
    energy: energyOf(meeting),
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
const standGround = (actor: Actor, meeting: Meeting): Promise<string> =>
  startTurnFight(actor, foesOf(meeting), {
    returnTo: pathOf(meeting),
    origin: EXPEDITION_FIGHT,
    data: meeting,
  })
onFightEnd(EXPEDITION_FIGHT, async (actor, { data }) => {
  const meeting = data as Meeting
  await tire(actor, energyOf(meeting))
  return { goto: actor.alive ? pathOf(meeting) : graveOf(meeting) }
})

export async function fightAtOnce(actor: Actor) {
  const meeting = await current(actor)
  const { outcome, report, summary } = await quickFight(actor, foesOf(meeting))
  await tire(actor, energyOf(meeting))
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
  const { escaped, message } = await escapeBeforeFight(actor, foesOf(meeting))
  if (!escaped) return done(message, { tone: 'danger', goto: await standGround(actor, meeting) })
  await endEncounter(actor.tx, actor.id)
  return done(message)
}
