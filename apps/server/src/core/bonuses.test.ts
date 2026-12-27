import { describe, expect, it } from 'vitest'
import { artisanBonus, effectiveStats, ringStat } from './bonuses.ts'

const player = { strength: 10, agility: 10, intelligence: 10, willpower: 10, speed: 10, endurance: 10 }
const item = { name: 'x', power: 0, agilityPenalty: 0, speedBonus: 0 }

describe('effectiveStats', () => {
  it('odejmuje karę procentową, a ujemną karę traktuje jak premię', () => {
    expect(effectiveStats(player, [{ ...item, type: 'armor', agilityPenalty: 20 }]).agility).toBe(8)
    expect(effectiveStats(player, [{ ...item, type: 'legs', agilityPenalty: -3 }]).agility).toBe(13)
  })
  it('dodaje szybkość broni i cechę pierścienia', () => {
    const stats = effectiveStats(player, [
      { ...item, type: 'bow', speedBonus: 4 },
      { ...item, type: 'ring', name: 'pierścień ucznia siły woli', power: 6 },
    ])
    expect(stats).toMatchObject({ speed: 14, willpower: 16, strength: 10 })
  })
})

it('odróżnia pierścień siły od pierścienia siły woli', () => {
  expect(ringStat('pierścień ucznia siły')).toBe('strength')
  expect(ringStat('pierścień ucznia siły woli')).toBe('willpower')
  expect(ringStat('pierścień')).toBeNull()
})

it('ogranicza premię rzemieślnika do podwojonej umiejętności', () => {
  expect(artisanBonus({ class: 'artisan', race: 'gnome', level: 100 }, 5)).toBe(10)
  expect(artisanBonus({ class: 'artisan', race: 'human', level: 100 }, 50)).toBe(10)
  expect(artisanBonus({ class: 'mage', race: 'gnome', level: 100 }, 50)).toBe(0)
})
