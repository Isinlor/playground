import { describe, expect, it } from 'vitest'
import { artisanBonus, effectiveStats, manaCapacity, maxManaOf, ringStat } from './bonuses.ts'
import type { Item } from './schema.ts'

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

describe('pełna mana', () => {
  const thinker = { ...player, intelligence: 40, willpower: 25.5 }
  const cape = { ...item, type: 'cape', name: 'szata', power: 15 } as Item
  const ring = { ...item, type: 'ring', name: 'pierścień ucznia inteligencji', power: 30 } as Item

  it('rośnie od szaty u każdej klasy, a od pierścieni tylko u maga', () => {
    expect(maxManaOf({ ...thinker, class: 'warrior' }, [])).toBe(66)
    expect(maxManaOf({ ...thinker, class: 'warrior' }, [cape, ring])).toBe(75)
    expect(maxManaOf({ ...thinker, class: 'mage' }, [cape, ring])).toBe(110)
  })
  it('przed zaokrągleniem może być ułamkowa', () => {
    expect(manaCapacity(thinker, [])).toBe(65.5)
  })
})
