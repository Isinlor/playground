import { describe, expect, it } from 'vitest'
import { z } from 'zod'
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

  it.each([
    ['0,5', 0.5],
    ['1.7', 1.5],
    ['0,2', 0],
    ['1k', 1000],
  ])('%s z krokiem 0,5 → %s', (text, value) => expect(parseAmount(text, 0.5)).toBe(value))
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

describe('komunikaty walidacji', () => {
  const messageOf = (schema: z.ZodType, value: unknown) => schema.safeParse(value).error?.issues[0]?.message
  it.each([
    [z.enum(['a', 'b']), null, 'Wypełnij to pole.'],
    [z.enum(['a', 'b']), 'c', 'Wybierz jedną z dostępnych możliwości.'],
    [z.string().min(3), 'ab', 'Wpisz co najmniej 3 znaki.'],
    [z.number().positive(), 0, 'Podaj liczbę większą niż 0.'],
    [z.number().max(5000), 5001, 'Największa dozwolona wartość to 5 000.'],
    [z.string().min(3, 'Własny komunikat'), 'ab', 'Własny komunikat'],
  ])('%#', (schema, value, message) =>
    expect(messageOf(schema, value)?.replace(/\u00a0|\u202f/g, ' ')).toBe(message),
  )
})
