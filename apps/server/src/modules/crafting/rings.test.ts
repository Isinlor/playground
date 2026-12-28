import { describe, expect, it } from 'vitest'
import { craftStats, TRAIT_RINGS } from './rings.ts'

const player = { strength: 10, agility: 20, intelligence: 30, willpower: 40, speed: 50, endurance: 60 }
const ring = (name: string) => ({ type: 'ring', name, power: 5 }) as const

describe('pierścienie w warsztacie', () => {
  it('wzmacniają tylko cechy, które warsztat rozpoznaje', () => {
    const rings = [ring('pierścień ucznia siły'), ring('Elfi pierścień adepta inteligencji')]
    expect(craftStats(player, rings, TRAIT_RINGS)).toEqual({ ...player, strength: 15, intelligence: 35 })
  })
  it('każdy inny pierścień dodaje zręczność', () => {
    const rings = [ring('pierścień ucznia siły woli'), ring('pierścień ucznia szybkości')]
    expect(craftStats(player, rings, TRAIT_RINGS)).toEqual({ ...player, agility: 30 })
    expect(craftStats(player, rings, ['speed'])).toEqual({ ...player, agility: 25, speed: 55 })
  })
  it('pomija resztę ekwipunku', () => {
    const sword = { type: 'weapon', name: 'Miecz siły', power: 5 } as const
    expect(craftStats(player, [sword], TRAIT_RINGS)).toEqual(player)
  })
})
