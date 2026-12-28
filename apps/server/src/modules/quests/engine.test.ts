import { beforeEach, describe, expect, it } from 'vitest'
import { forceRolls, pendingRolls, withRngScope } from '../../core/rng.ts'
import type { Hero, Quest } from './dsl.ts'
import { enter, isRight, listChanges, screenOf, settle, tell } from './engine.ts'
import { QUESTS } from './registry.ts'

const SCOPE = 'quest-engine-test'
const rolled = <T>(values: number[], run: () => T): T => {
  forceRolls(SCOPE, values)
  const result = withRngScope(SCOPE, run)
  expect(pendingRolls(SCOPE)).toEqual([])
  return result
}
beforeEach(() => forceRolls(SCOPE, []))

const hero: Hero = {
  level: 3,
  hp: 41,
  mana: 120,
  energy: 6.5,
  gold: 300,
  speed: 50,
  agility: 60,
  intelligence: 40,
}

/** Ekrany, do których można dojść z podanego. */
function exits(quest: Quest, key: string): string[] {
  const node = quest.nodes[key]!
  switch (node.type) {
    case 'text':
      return [node.next]
    case 'choice':
      return node.options.map(({ to }) => to)
    case 'test':
    case 'riddle':
      return [node.pass, node.fail]
    case 'fight':
      return [node.victory, node.defeat, node.draw, node.escape]
    case 'end':
      return []
  }
}

describe.each(Object.entries(QUESTS))('zadanie %s', (_id, quest) => {
  it('prowadzi do każdego swojego ekranu i zawsze ma koniec', () => {
    const reached = new Set([quest.start, 'forfeit'])
    for (const key of reached) for (const next of exits(quest, key)) reached.add(next)
    expect(Object.keys(quest.nodes).filter((key) => !reached.has(key))).toEqual([])
    expect(screenOf(quest, 'forfeit').type).toBe('end')
  })

  it('ma teksty bez nierozwiązanych wstawek i niedomkniętych znaczników', () => {
    for (const node of Object.values(quest.nodes)) {
      if (node.type === 'test') continue
      const texts = [node.text, ...(node.type === 'choice' ? node.options.map(({ label }) => label) : [])]
      for (const text of texts) {
        for (const gender of ['male', 'female'] as const) {
          expect(tell(text, { name: 'Ala', gender, changes: { gold: 1, exp: 1 } })).not.toMatch(/[{}|]/)
        }
        for (const tag of ['i', 'b', 'url', 'quote', 'color']) {
          const opened = text.match(new RegExp(`\\[${tag}[\\]=]`, 'g')) ?? []
          expect(text.split(`[/${tag}]`).length - 1).toBe(opened.length)
        }
      }
    }
  })
})

describe('silnik zadań', () => {
  const shrine = QUESTS['sewer-shrine']!

  it('rozstrzyga ciche testy i liczy skutki ekranu, na którym gracz się zatrzyma', () => {
    // 40 / 2 + 60 = 80 punktów przeciwko rzutowi k80–200.
    expect(rolled([80], () => enter(shrine, 'search', { ...hero, agility: 61 }))).toEqual({
      node: 'disarmed',
      changes: {},
    })
    expect(rolled([80], () => enter(shrine, 'search', hero))).toEqual({
      node: 'poisoned',
      changes: { hp: -20 },
    })
  })

  it('nie odbiera więcej, niż gracz ma', () => {
    expect(settle({ hp: -999, mana: -999, energy: -999, gold: -999 }, hero)).toEqual({
      hp: -41,
      mana: -120,
      energy: -6.5,
      gold: -300,
    })
    expect(settle({ gold: -5, exp: 7 }, { ...hero, gold: -100 })).toMatchObject({ exp: 7 })
    expect(Math.abs(settle({ gold: -5 }, { ...hero, gold: -100 }).gold!)).toBe(0)
    expect(settle(undefined, hero)).toEqual({})
  })

  it('uzupełnia tekst o płeć, imię i wielkość zmian', () => {
    const text = '{imię}, {zapłaciłeś|zapłaciłaś} {złoto} zł za {doświadczenie} PD.'
    const changes = { gold: -1234, exp: 5 }
    expect(tell(text, { name: 'Jan', gender: 'male', changes })).toBe('Jan, zapłaciłeś 1 234 zł za 5 PD.')
    expect(tell(text, { name: 'Ala', gender: 'female', changes })).toContain('Ala, zapłaciłaś')
    expect(tell('Zostaje {nieznane}.', { name: 'Ala', gender: null, changes: {} })).toBe(
      'Zostaje {nieznane}.',
    )
  })

  it('porównuje odpowiedzi bez względu na wielkość liter i spacje', () => {
    expect(isRight('Żółw', ' żÓŁW ')).toBe(true)
    expect(isRight('żółw', 'zolw')).toBe(false)
  })

  it('wymienia tylko prawdziwe zmiany', () => {
    expect(listChanges({ hp: 0, gold: -5, resources: { mithril: 3 }, location: 'jail' })).toEqual([
      { label: 'Złoto', amount: -5 },
      { label: 'Mithril', amount: 3 },
    ])
  })

  it('nie zna nieistniejących ekranów', () => {
    expect(() => screenOf(shrine, 'nigdzie')).toThrow('nie ma takiego rozdziału')
    expect(() => screenOf(shrine, 'search')).toThrow('jest testem')
  })
})
