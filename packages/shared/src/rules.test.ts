import { describe, expect, it } from 'vitest'
import { z } from 'zod'
import {
  applyExperience,
  expForNextLevel,
  itemBonuses,
  mysqlRound,
  parseAmount,
  phpRound,
  renderBBCode,
  rules,
  toRoman,
} from './index.ts'

describe('zaokrąglenia', () => {
  it('phpRound zaokrągla połówki w górę mimo niedokładnych ułamków', () => {
    expect(phpRound(1.005, 2)).toBe(1.01)
    expect(phpRound(4.485 * 100)).toBe(449)
    expect(phpRound(-2.5)).toBe(-3)
  })
  it('mysqlRound zaokrągla połówki do parzystej i nie poprawia ułamków', () => {
    expect(mysqlRound(0.125, 2)).toBe(0.12)
    expect(mysqlRound(0.375, 2)).toBe(0.38)
    expect(mysqlRound(1.005, 2)).toBe(1)
    expect(mysqlRound(10.02 + 0.005, 2)).toBe(10.03)
  })
})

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

  const emoticons = (text: string) =>
    [...renderBBCode(text).matchAll(/<img class="emoticon" src="[^"]*\/([^/"]+)"/g)].map(([, image]) => image)
  it.each([
    ['Cześć :)', ['smile.png']],
    [':-D;(>.>', ['grins.png', 'cry.png', 'proud.png']],
    ["<3 ];-> :'(", ['heart2.png', 'evil.png', 'cry.png']],
    ['[b]:*[/b] d[] <piwo>', ['cmok.png', 'scoop.png', 'scoop.png']],
    ['*macha ręką* :*)', ['clown.png']],
    ['8) B-) o.O', ['cool.png', 'cool.png', 'sweeteyes.png']],
  ])('zamienia emotikony: %s', (text, images) => expect(emoticons(text)).toEqual(images))
  it.each([
    '"cytat")',
    '(poziom 8)',
    'Uwaga:Ocena',
    'mecz 2:3',
    'https://a.test/x:)y',
    '[url=/a:/b]x[/url]',
    '[img]https://a.test/:P[/img]',
    'a & b)',
  ])('nie widzi emotikon w: %s', (text) => expect(emoticons(text)).toEqual([]))

  it('zamienia adresy w odnośniki i wyróżnia gesty', () => {
    expect(renderBBCode('Zobacz https://a.test/x?b=1&c=2.')).toBe(
      'Zobacz <a href="https://a.test/x?b=1&amp;c=2" target="_blank" rel="noopener noreferrer nofollow">https://a.test/x?b=1&amp;c=2</a>.',
    )
    expect(renderBBCode('"www.a.test"')).toContain('<a href="http://www.a.test"')
    expect(renderBBCode('[url=/miasto]https://a.test/[/url]')).toBe('<a href="/miasto">https://a.test/</a>')
    expect(renderBBCode('*kłania się* 2 * 3 * 4')).toBe('<span class="gesture">*kłania się*</span> 2 * 3 * 4')
    expect(renderBBCode('a[hr]b[clan=3]c[/clan]')).toBe('a<hr>b<a href="/klany/3">c</a>')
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
