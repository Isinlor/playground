import { describe, expect, it } from 'vitest'
import {
  applyExperience,
  expForNextLevel,
  itemBonuses,
  parseAmount,
  renderBBCode,
  rules,
  toRoman,
} from './index.ts'

describe('renderBBCode', () => {
  it('escapuje HTML użytkownika', () => {
    expect(renderBBCode('<script>alert(1)</script>[b]a[/b]')).toBe(
      '&lt;script&gt;alert(1)&lt;/script&gt;<strong>a</strong>',
    )
  })
  it('nie tworzy odnośników do niebezpiecznych adresów', () => {
    expect(renderBBCode('[url=javascript:alert(1)]x[/url]')).not.toContain('<a')
    expect(renderBBCode('[url=//evil.test]x[/url]')).not.toContain('<a')
    expect(renderBBCode('[img]https://a.test/x.png" onerror="y[/img]')).not.toContain('<img')
    expect(renderBBCode('[url=/miasto]x[/url]')).toBe('<a href="/miasto">x</a>')
  })
  it('obsługuje zagnieżdżone cytaty', () => {
    expect(renderBBCode('[quote]a[quote]b[/quote][/quote]')).toBe(
      '<blockquote>a<blockquote>b</blockquote></blockquote>',
    )
  })
})

describe('parseAmount', () => {
  it.each([
    ['1500', 1500],
    ['1 500', 1500],
    ['10k', 10_000],
    ['1,5m', 1_500_000],
    ['', null],
    ['abc', null],
  ])('%s → %s', (text, value) => expect(parseAmount(text)).toBe(value))
})

describe('doświadczenie', () => {
  it('przenosi nadwyżkę na kolejne poziomy', () => {
    const player = { level: 1, exp: 0, race: 'human', class: 'warrior' } as const
    const need = expForNextLevel(1)
    const same = applyExperience(player, need - 1)
    expect(same).toMatchObject({ levels: 0, level: 1, exp: need - 1 })
    const next = applyExperience(player, need + 5)
    expect(next).toMatchObject({ levels: 1, level: 2, exp: 5 })
  })
})

describe('imię postaci', () => {
  it.each(['Żółw', 'Jan Kowalski', "O'neil"])('przyjmuje %s', (name) =>
    expect(rules.characterName.safeParse(name).success).toBe(true),
  )
  it.each(['jan', 'Jan  Kowal', 'Ja', 'Jan1', 'Jan<b>'])('odrzuca %s', (name) =>
    expect(rules.characterName.safeParse(name).success).toBe(false),
  )
})

it('opisuje premie przedmiotu', () => {
  const armor = {
    type: 'armor',
    power: 10,
    agilityPenalty: 5,
    speedBonus: 0,
    durability: 8,
    maxDurability: 20,
  } as const
  expect(itemBonuses(armor)).toEqual(['obrona +10', 'zręczność -5%', 'wytrz. 8/20'])
  expect(itemBonuses({ ...armor, agilityPenalty: -3 })).toContain('zręczność +3')
})

it('zapisuje liczby rzymskie', () => expect(toRoman(1994)).toBe('MCMXCIV'))
