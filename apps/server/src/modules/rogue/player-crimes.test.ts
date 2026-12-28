import type { Stat } from '@orodlin/shared'
import { expect, test } from 'vitest'
import type { Player } from '../../core/schema.ts'
import { assassinationChance, assassinationEnergy } from './assassination.ts'
import { escapeChance } from './escape.ts'
import { factsLearned, learnSome } from './espionage.ts'
import { playerEspionageChance } from './player-espionage.ts'
import { burglaryChance, canChooseLoot, pickpocketBail, pickpocketChance } from './player-theft.ts'
import type { Scene } from './scene.ts'
import { fading, repeatedTheftChance } from './theft.ts'

const stats = (value: number): Record<Stat, number> => ({
  strength: value,
  agility: value,
  intelligence: value,
  willpower: value,
  speed: value,
  endurance: value,
})
const CALM = { patrols: 1, eclipse: 1 }
type Setup = Partial<Omit<Scene, 'rogue' | 'victim'>> & { rogue?: Partial<Player>; victim?: Partial<Player> }
/** Łotrzyk o cechach 32 i umiejętnościach 20 naprzeciw przytomnej ofiary na 5. poziomie. */
const scene = ({ rogue, victim, ...rest }: Setup = {}): Scene => ({
  rogue: { level: 10, robbery: 20, espionage: 20, ...rogue } as Player,
  victim: { level: 5, hp: 10, immune: false, robbery: 0, espionage: 0, ...victim } as Player,
  rogueStats: stats(32),
  victimStats: stats(3),
  asleep: false,
  sameTribe: false,
  safeLevel: 0,
  weather: CALM,
  thefts: 0,
  espionages: 0,
  ...rest,
})

test('kradzież kieszonkowa: czujność ofiary, sen, śmierć i immunitet', () => {
  // (42 + 3 * 16) / 2 - 9 + 20 = 56
  expect(pickpocketChance(scene())).toBe(56)
  expect(pickpocketChance(scene({ victim: { robbery: 30 } }))).toBe(26)
  expect(pickpocketChance(scene({ victim: { robbery: 30 }, asleep: true }))).toBe(52)
  expect(pickpocketChance(scene({ victim: { hp: 0 } }))).toBe(70)
  expect(pickpocketChance(scene({ asleep: true }))).toBe(95)
  expect(pickpocketChance(scene({ victim: { immune: true } }))).toBe(5)
  // Druga próba: połowa z 56, a pułap spada do 2/3 z 95.
  expect(pickpocketChance(scene({ thefts: 1 }))).toBe(28)
})

test('włamanie: zabezpieczenia skrytki prawie nie chronią, a lepsze nie pomagają bardziej', () => {
  const master = { rogue: { level: 1, robbery: 20 } }
  // 10 + 2 * 10,08 + 24 = 54,16
  expect(burglaryChance(scene(master))).toBe(54)
  const levels = [0, 1, 2, 3, 4, 5, 6].map((safeLevel) => burglaryChance(scene({ ...master, safeLevel })))
  expect(levels).toEqual([54, 50, 50, 51, 51, 51, 51])
  expect(burglaryChance(scene({ rogue: { level: 10 } }))).toBe(5)
})

test('łup wybiera tylko łotrzyk, który pięćdziesiąt razy przerasta ofiarę', () => {
  expect(canChooseLoot(scene({ rogue: { robbery: 250 } }))).toBe(false)
  expect(canChooseLoot(scene({ rogue: { robbery: 251 } }))).toBe(true)
})

test('powtarzane kradzieże: granice, patrole i zaćmienie', () => {
  expect(repeatedTheftChance(200, 0, 95, CALM)).toBe(95)
  expect(repeatedTheftChance(200, 2, fading(95, 2), CALM)).toBe(42)
  expect(repeatedTheftChance(-10, 0, 95, CALM)).toBe(5)
  expect(repeatedTheftChance(-10, 7, 95, CALM)).toBe(0)
  expect(repeatedTheftChance(40, 0, 95, { patrols: 0.5, eclipse: 1 })).toBe(20)
  expect(repeatedTheftChance(40, 0, 95, { patrols: 1, eclipse: 2 })).toBe(80)
})

test('kaucja kieszonkowca rośnie, gdy okrada słabszych', () => {
  expect(pickpocketBail(20, 30)).toBe(40_000)
  expect(pickpocketBail(20, 10)).toBe(60_000)
})

test('wywiad: ostrożność ofiary, sen i immunitet', () => {
  // (10 + 2 * 13,45) / 2 - 6 + 20 = 32,45
  expect(playerEspionageChance(scene())).toBe(32)
  expect(playerEspionageChance(scene({ asleep: true }))).toBe(65)
  expect(playerEspionageChance(scene({ victim: { espionage: 100 } }))).toBe(5)
  expect(playerEspionageChance(scene({ rogue: { espionage: 500 } }))).toBe(90)
  expect(playerEspionageChance(scene({ rogue: { espionage: 100 }, victim: { immune: true } }))).toBe(5)
  expect(playerEspionageChance(scene({ weather: { patrols: 0.5, eclipse: 2 } }))).toBe(64)
})

test('skrytobójstwo: refleks ofiary i immunitet', () => {
  // 96 / 5 - 9 = 10,2
  expect(assassinationChance(scene())).toBe(10)
  expect(assassinationChance(scene({ rogueStats: stats(500) }))).toBe(60)
  expect(assassinationChance(scene({ rogueStats: stats(500), victim: { immune: true } }))).toBe(41)
  expect(assassinationChance(scene({ victimStats: stats(50) }))).toBe(5)
  expect(assassinationEnergy({ level: 10, immune: false })).toBe(6)
  expect(assassinationEnergy({ level: 10, immune: true })).toBe(12)
})

test('ucieczka: talent przeciw poziomowi i złej sławie', () => {
  const rogue = { stats: stats(50), level: 5, robbery: 15, espionage: 15 }
  const fresh = { attempts: 0, successes: 0 }
  // 30 + 10 - 15 = 25
  expect(escapeChance(rogue, fresh)).toBe(25)
  expect(escapeChance(rogue, { attempts: 4, successes: 0 })).toBe(13)
  expect(escapeChance(rogue, { attempts: 4, successes: 2 })).toBe(19)
  expect(escapeChance(rogue, fresh, 2)).toBe(50)
  expect(escapeChance({ ...rogue, level: 40 }, fresh)).toBe(0)
  expect(escapeChance({ ...rogue, stats: stats(300) }, fresh)).toBe(50)
})

test('wywiad ujawnia tyle faktów, na ile pozwala przewaga szpiega', () => {
  const steps = [
    [50, 4],
    [30, 3],
  ] as const
  expect([51, 50, 30].map((advantage) => factsLearned(advantage, steps, 1))).toEqual([4, 3, 1])
  expect(learnSome(['a', 'b'], 2)).toEqual(['a', 'b'])
  expect(new Set(learnSome(['a', 'b', 'c'], 2)).size).toBe(2)
})
