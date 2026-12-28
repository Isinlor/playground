import { describe, expect, it } from 'vitest'
import { type Force, fightRound, forceStrength, moralePercent } from './battle.ts'
import { dismissUnpaid, extraTurns } from './hooks.ts'

const force = (patch: Partial<Force> = {}): Force => ({
  size: 1,
  gold: 0,
  morale: 0,
  fatigue: 0,
  attackBonus: 0,
  defenceBonus: 0,
  lossesBonus: 0,
  warriors: 0,
  archers: 0,
  catapults: 0,
  barricades: 0,
  beasts: [],
  veterans: [],
  ...patch,
})
/** Kolejne wyniki rzutów; każdy musi mieścić się w żądanym przedziale. */
const rolls = (...values: number[]) => {
  const queue = [...values]
  return (min: number, max: number) => {
    const value = queue.shift()
    if (value === undefined) return min
    expect(value).toBeGreaterThanOrEqual(min)
    expect(value).toBeLessThanOrEqual(max)
    return value
  }
}
const beast = (id: number, morale = 0) => ({
  id,
  coreId: id,
  name: `Bestia ${id}`,
  attack: 10,
  defence: 5,
  morale,
})
const veteran = (id: number) => ({ id, name: `Weteran ${id}`, attack: 4, defence: 8 })

describe('forceStrength', () => {
  it('sumuje jednostki, bestie i weteranów, a rzut i premie działają procentowo', () => {
    const army = force({
      warriors: 10,
      archers: 10,
      catapults: 10,
      barricades: 10,
      beasts: [beast(1)],
      veterans: [veteran(1)],
      attackBonus: 5,
      defenceBonus: 15,
    })
    const { attack, defence } = forceStrength(army, rolls(5))
    expect(attack).toBeCloseTo((10 + 60 + 14) * 1.1)
    expect(defence).toBeCloseTo((10 + 60 + 13) * 1.2)
  })
})

describe('moralePercent', () => {
  it('rośnie dzięki weteranom i po śmierci bestii wroga, a żywe bestie nie straszą', () => {
    expect(moralePercent(force(), force())).toBe(0)
    expect(moralePercent(force({ morale: 10 }), force())).toBe(1)
    expect(moralePercent(force({ veterans: [veteran(1), veteran(2)] }), force())).toBe(4)
    expect(moralePercent(force(), force({ beasts: [beast(1, 30)] }))).toBe(0)
    expect(moralePercent(force(), force({ relief: 30 }))).toBe(3)
  })
  it('ma granice, a zmęczenie zawsze osłabia', () => {
    expect(moralePercent(force({ morale: 5000 }), force())).toBe(80)
    expect(moralePercent(force({ morale: -5000 }), force())).toBe(-75)
    expect(moralePercent(force({ fatigue: 100 }), force())).toBe(-50)
  })
})

describe('fightRound', () => {
  it('zwycięzca zabiera dziesiątą część złota i nagrodę za poległych', () => {
    const attacker = force({ warriors: 100, gold: 50 })
    const defender = force({ archers: 10, barricades: 10, gold: 1000 })
    const round = fightRound(attacker, defender, rolls(0, 0, 1, 10))
    expect(round).toMatchObject({ attack: 300, defence: 60, attackerWon: true })
    // 2,5% ze stu piechurów (zaokrąglone) oraz 15% obrońców (10% i 5% za przegraną).
    expect(round.attacker.lost.units).toEqual({ warriors: 3, archers: 0, catapults: 0, barricades: 0 })
    expect(round.defender.lost.units).toEqual({ warriors: 0, archers: 2, catapults: 0, barricades: 2 })
    expect(round.attacker.gold).toBe(100 + 3 * 20 + 4 * 30)
    expect(round.defender.gold).toBe(-100)
    expect(round.attacker.force).toMatchObject({ warriors: 97, gold: 330, morale: 0.5, fatigue: 10 })
    expect(round.defender.force).toMatchObject({ archers: 8, gold: 900, morale: -0.3, fatigue: 10 })
  })

  it('przegrany atakujący traci dodatkowe 5% wojsk, a barykady zostają w domu', () => {
    const attacker = force({ warriors: 10, barricades: 50, gold: 200 })
    const round = fightRound(attacker, force({ archers: 100 }), rolls(0, 0, 10, 0))
    expect(round.attackerWon).toBe(false)
    // (10 + 1,5 + 5)% z dziesięciu piechurów.
    expect(round.attacker.lost.units).toEqual({ warriors: 2, archers: 0, catapults: 0, barricades: 0 })
    expect(round.attacker.gold).toBe(-20)
    expect(round.defender.gold).toBe(20 + 2 * 20)
    expect(round.attacker.leadership).toBeGreaterThanOrEqual(0.01)
    expect(round.defender.leadership).toBeGreaterThanOrEqual(round.attacker.leadership)
  })

  it('w jednym starciu giną najwyżej trzy bestie i trzech weteranów', () => {
    const attacker = force({
      warriors: 10,
      beasts: [1, 2, 3, 4].map((id) => beast(id, 6)),
      veterans: [veteran(1), veteran(2)],
    })
    const round = fightRound(attacker, force({ archers: 10 }), rolls(0, 0, 1, 5, 1, 1, 1, 2, 1))
    expect(round.attacker.lost.beasts.map(({ id }) => id)).toEqual([1, 2, 3])
    expect(round.attacker.force.beasts.map(({ id }) => id)).toEqual([4])
    expect(round.attacker.force.relief).toBe(18)
    expect(round.attacker.lost.veterans.map(({ id }) => id)).toEqual([2])
  })

  it('starcie pustych strażnic niczego nie psuje', () => {
    const round = fightRound(force(), force(), rolls(0, 0, 0, 0))
    expect(round).toMatchObject({ attack: 0, defence: 0, attackerWon: false })
    expect(round.attacker.leadership).toBeCloseTo(0.01)
  })
})

describe('resety', () => {
  it('każde potrojenie dwóch setek żołnierzy to jeden dodatkowy Punkt Akcji', () => {
    expect([0, 199, 200, 599, 600, 1799, 1800].map(extraTurns)).toEqual([0, 0, 1, 1, 2, 2, 3])
  })
  it('bez żołdu najpierw odchodzą piechurzy, potem machiny, a na końcu łucznicy', () => {
    const army = { warriors: 10, archers: 10, catapults: 5, barricades: 5 }
    expect(dismissUnpaid(army, 0)).toEqual(army)
    expect(dismissUnpaid(army, 45)).toEqual({ ...army, warriors: 5 })
    expect(dismissUnpaid(army, 90 + 15 + 5 + 18)).toEqual({
      warriors: 0,
      archers: 8,
      catapults: 0,
      barricades: 0,
    })
  })
})
