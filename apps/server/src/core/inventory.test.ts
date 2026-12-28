import { describe, expect, it } from 'vitest'
import { itemSpec, type NewItem, sameItem } from './inventory.ts'

const arrows: NewItem = { name: 'strzały', type: 'arrows', power: 5, durability: 35, value: 98 }

describe('stosy przedmiotów', () => {
  it('cechy niepodane mają takie same wartości, jakie nadaje im baza', () => {
    expect(itemSpec(arrows)).toMatchObject({ minLevel: 1, twoHanded: false, poison: 0, poisonKind: null })
    expect(sameItem(arrows, itemSpec(arrows))).toBe(true)
  })
  it('koszt naprawy nie dzieli stosu, a wskazaną cechę można pominąć', () => {
    expect(sameItem(arrows, { ...arrows, repairCost: 30 })).toBe(true)
    expect(sameItem(arrows, { ...arrows, value: 1 })).toBe(false)
    expect(sameItem(arrows, { ...arrows, value: 1 }, ['value'])).toBe(true)
  })
})
