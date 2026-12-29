import { formatDecimal } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { findAstral } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { activeEvent } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { findMonster, type MonsterSpec, pickMonsters } from '../combat/service.ts'
import { startRandomQuest } from '../quests/service.ts'
import { reachBridge } from './bridge.ts'
import { exhaust, findMapPiece, Knapsack, type Loot } from './finds.ts'
import { type HuntingGround, meet } from './meeting.ts'

/** Tyle energii kosztuje jedno zwiedzanie. */
export const STEP_ENERGY = 0.5
/** Szansa 1/2, że trop prowadzi do elementu astralnego. */
const ASTRAL_CHANCE = 2
/** Na Most Śmierci trafia tylko co piętnasty, kto znajdzie ścieżkę nad przepaść. */
const BRIDGE_CHANCE = 15
const PIRATE = 131

type Find =
  | { kind: 'gold' | 'energy'; max: number }
  | { kind: 'resource'; resource: Loot; max: number }
  /** `sides` to liczba ścianek kości, na której najwyższy wynik oznacza rzadkiego potwora. */
  | { kind: 'monster'; sides: number; common: number[]; rare: number[] }
  | { kind: 'map' | 'astral' | 'bridge' | 'pirates' }
interface Ground {
  /** Co z niepełnym zwiedzaniem: w górach szkoda na nie sił, gdzie indziej kosztuje tyle, co całe. */
  steps: (halves: number) => number
  /** Rzut decydujący o znalezisku; wyniki spoza `finds` nic nie dają. */
  sides: number
  finds: { from: number; to: number; find: Find }[]
  /** „na zwiedzanie …”, „po …” */
  genitive: string
  locative: string
}

const at = (from: number, find: Find, to = from) => ({ from, to, find })
const herb = (resource: Loot, max: number): Find => ({ kind: 'resource', resource, max })

export const GROUNDS: Record<HuntingGround, Ground> = {
  forest: {
    steps: Math.ceil,
    sides: 19,
    genitive: 'lasu',
    locative: 'lesie',
    finds: [
      at(
        6,
        {
          kind: 'monster',
          sides: 5,
          common: [2, 4, 8, 10, 15, 19, 22, 25],
          rare: [35, 40, 46, 55],
        },
        8,
      ),
      at(9, { kind: 'gold', max: 1000 }),
      at(10, { kind: 'energy', max: 2 }),
      at(11, herb('illani', 10), 13),
      at(14, herb('illanias', 10), 15),
      at(16, herb('nutari', 10)),
      at(17, herb('dynallca', 10)),
      at(18, { kind: 'map' }),
      at(19, { kind: 'astral' }),
    ],
  },
  mountains: {
    steps: Math.floor,
    sides: 20,
    genitive: 'gór',
    locative: 'górach',
    finds: [
      at(11, { kind: 'gold', max: 1000 }),
      at(12, { kind: 'resource', resource: 'meteor', max: 15 }),
      at(13, herb('illani', 5)),
      at(14, herb('illanias', 10)),
      at(15, herb('nutari', 5)),
      at(16, herb('dynallca', 10)),
      at(17, { kind: 'map' }),
      at(18, { kind: 'astral' }),
      at(19, {
        kind: 'monster',
        sides: 5,
        common: [65, 67, 69, 71, 73, 74, 75, 77, 82],
        rare: [88, 92, 99, 114],
      }),
      at(20, { kind: 'bridge' }),
    ],
  },
  beach: {
    steps: Math.ceil,
    sides: 20,
    genitive: 'plaży',
    locative: 'plaży',
    finds: [
      at(1, { kind: 'gold', max: 1000 }, 2),
      at(3, { kind: 'energy', max: 2 }, 4),
      at(5, { kind: 'gold', max: 500 }, 6),
      at(7, { kind: 'map' }),
      at(8, { kind: 'astral' }),
      at(9, { kind: 'monster', sides: 4, common: [2, 4, 66, 127], rare: [31, 41, 51] }, 12),
    ],
  },
  cave: {
    steps: Math.ceil,
    sides: 30,
    genitive: 'jaskini',
    locative: 'jaskini',
    finds: [
      at(1, { kind: 'resource', resource: 'mithril', max: 5 }, 2),
      at(3, { kind: 'resource', resource: 'crystal', max: 5 }),
      at(4, { kind: 'resource', resource: 'adamantium', max: 5 }),
      at(5, { kind: 'map' }),
      at(6, { kind: 'astral' }),
      at(7, { kind: 'pirates' }, 8),
    ],
  },
}
export const HUNTING_GROUNDS = Object.keys(GROUNDS) as HuntingGround[]

/** Pożar zamyka las, dopóki trwa jego główna faza. */
export const forestOnFire = async (tx: Executor): Promise<boolean> =>
  (await activeEvent(tx, 'fire_in_forest'))?.main ?? false

/** Piraci zwykle chodzą samotnie, ale można trafić i na całą bandę. */
function countPirates(): number {
  const roll = rng.int(1, 20)
  if (roll <= 5) return rng.int(1, 2)
  if (roll === 6) return rng.int(2, 4)
  if (roll === 7) return rng.int(4, 7)
  return 1
}
async function pickFoe(actor: Actor, { sides, common, rare }: Extract<Find, { kind: 'monster' }>) {
  const ids = rng.int(1, sides) < sides ? common : rare
  const [foe] = await pickMonsters(actor.tx, actor.row, { ids })
  return foe!
}

type Interruption = { foe: MonsterSpec; count: number } | 'bridge'

/** Jedno zwiedzanie. Zwraca to, co przerywa wędrówkę. */
async function takeStep(actor: Actor, ground: Ground, knapsack: Knapsack): Promise<Interruption | null> {
  const roll = rng.int(1, ground.sides)
  const find = ground.finds.find(({ from, to }) => roll >= from && roll <= to)?.find
  switch (find?.kind) {
    case 'gold':
    case 'energy':
      knapsack[find.kind] += rng.int(1, find.max)
      return null
    case 'resource':
      knapsack.add(find.resource, rng.int(1, find.max))
      return null
    case 'map':
      if (await findMapPiece(actor)) knapsack.maps++
      return null
    case 'astral': {
      const label = await findAstral(actor.tx, actor.id, ASTRAL_CHANCE)
      if (label) knapsack.astral.push(label)
      return null
    }
    case 'monster':
      return { foe: await pickFoe(actor, find), count: actor.row.packSize }
    case 'pirates': {
      const count = countPirates()
      return { foe: await findMonster(actor.tx, PIRATE, actor.row), count }
    }
    case 'bridge':
      return rng.int(1, BRIDGE_CHANCE) === 1 ? 'bridge' : null
    case undefined:
      return null
  }
}

/**
 * Wędrówka za wybraną ilość energii. Spotkanie przerywa ją, a niewykorzystana energia zostaje.
 * Rozpoczęte zwiedzanie kosztuje zawsze tyle samo, więc ostatnie może wpędzić gracza w dług.
 */
export async function wander(actor: Actor, energy: number): Promise<ActionResult> {
  const place = actor.row.location as HuntingGround
  const ground = GROUNDS[place]
  actor.requireAlive(`Nie możesz wędrować po ${ground.locative}, ponieważ jesteś martwy.`)
  if (place === 'forest' && (await forestOnFire(actor.tx))) fail('Las płonie! Nie możesz go zwiedzać.')
  if (energy > actor.row.energy) fail('Nie masz tyle energii.')
  const quest = await startRandomQuest(actor, place)
  if (quest) return done('', { goto: quest })

  const knapsack = new Knapsack()
  let interruption: Interruption | null = null
  const planned = ground.steps(energy / STEP_ENERGY)
  let taken = 0
  while (taken < planned && !interruption) {
    taken++
    interruption = await takeStep(actor, ground, knapsack)
  }
  const spent = taken * STEP_ENERGY
  await exhaust(actor, spent)
  await knapsack.unpack(actor)

  const finds = knapsack.describe()
  const paid = `${actor.gendered('Przeznaczyłeś', 'Przeznaczyłaś')} na zwiedzanie ${ground.genitive} [b]${formatDecimal(spent)}[/b] energii.`
  const found = finds.length
    ? `${actor.gendered('Zdobyłeś', 'Zdobyłaś')}: ${finds.join(', ')}.`
    : `Niestety nic ciekawego nie ${actor.gendered('znalazłeś', 'znalazłaś')}.`
  if (!interruption) return done(`${paid} ${found}`, { tone: finds.length ? 'success' : 'info' })
  const met =
    interruption === 'bridge'
      ? await reachBridge(actor)
      : await meet(actor, { ground: place, ...interruption })
  return done([paid, finds.length ? found : '', met].filter(Boolean).join(' '), { tone: 'info' })
}
