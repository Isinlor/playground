import { describe, expect, it } from 'vitest'
import { forceRolls, withRngScope } from '../../core/rng.ts'
import { canEnchant, enchanted, enchantmentBonus, enchantmentExp, refusal, succeeds } from './enchanting.ts'

const armor = { name: 'Zbroja łuskowa', type: 'armor', minLevel: 10, agilityPenalty: 4, power: 20 } as const

describe('zaczarowanie przedmiotu', () => {
  it('odmawia, gdy czar nie pasuje do przedmiotu', () => {
    expect(refusal('harden', 'arrows')).toContain('strzał')
    expect(refusal('improve', 'bow')).toContain('łuków')
    expect(refusal('improve', 'staff')).toContain('umagiczniać')
    expect(refusal('enchant', 'legs')).toBeNull()
    expect(canEnchant('legs')).toBe(true)
    expect(canEnchant('weapon')).toBe(false)
  })
  it('premia zależy od umiejętności, ale ma granicę', () => {
    expect(enchantmentBonus('harden', armor, 52, 5)).toBe(11)
    expect(enchantmentBonus('harden', armor, 5000, 5)).toBe(200)
    expect(enchantmentBonus('improve', armor, 5000, 10)).toBe(150)
    expect(enchantmentBonus('enchant', armor, 5000, 20)).toBe(25)
    expect(enchantmentBonus('enchant', { type: 'bow', minLevel: 3 }, 5000, 20)).toBe(15)
    expect(enchantmentBonus('enchant', { type: 'legs', minLevel: 5 }, 5000, 20)).toBe(5)
    expect(enchantmentBonus('harden', { type: 'helmet', minLevel: 5 }, 5000, 5)).toBe(100)
  })
  it('zmienia właściwą cechę i nazwę', () => {
    expect(enchanted('enchant', armor, 10).item).toMatchObject({
      name: 'Magiczna Zbroja łuskowa',
      magic: true,
      agilityPenalty: 14,
    })
    expect(enchanted('enchant', { ...armor, agilityPenalty: -4 }, 10).item.agilityPenalty).toBe(-14)
    expect(enchanted('improve', armor, 10).item.power).toBe(30)
    const bow = { name: 'Łuk', type: 'bow', speedBonus: 2, durability: 30, maxDurability: 40 } as const
    expect(enchanted('enchant', bow, 5).item.speedBonus).toBe(7)
    expect(enchanted('harden', bow, 5).item).toMatchObject({ durability: 35, maxDurability: 45 })
  })
  it('umagicznienie uczy tyle, ile dało przedmiotowi', () => {
    expect(enchantmentExp('harden', 5, 40)).toBe(125)
    expect(enchantmentExp('enchant', 20, 40)).toBe(40)
  })
  it('udaje się dopiero powyżej stu', () => {
    const roll = (value: number) => {
      forceRolls('enchanting-test', [value])
      return withRngScope('enchanting-test', () => succeeds(30, 5, 10))
    }
    expect(roll(85)).toBe(false)
    expect(roll(86)).toBe(true)
  })
})
