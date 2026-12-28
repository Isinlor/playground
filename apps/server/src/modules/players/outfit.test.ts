import { expect, test } from 'vitest'
import { describeOutfit } from './outfit.ts'

const alda = { name: 'Alda', gender: 'female' } as const

test('opisuje założony ekwipunek zgodnie z płcią', () => {
  const equipped = [
    { type: 'cape', name: 'Szata maga' },
    { type: 'staff', name: 'Kostur [b]' },
    { type: 'shield', name: 'Puklerz' },
    { type: 'helmet', name: 'Kaptur' },
    { type: 'legs', name: 'Buty' },
    { type: 'ring', name: 'pierścień siły' },
    { type: 'ring', name: 'pierścień szybkości' },
  ] as const
  const text = describeOutfit(alda, { gender: 'male' }, equipped)
  expect(text).toContain(
    'Kiedy ostatni raz widziałeś [b][i]Alda[/i][/b], była ubrana w [b][i]Szata maga[/i][/b]',
  )
  expect(text).toContain('natomiast w drugiej dłoni [b][i]Puklerz')
  expect(text).toContain('Na głowie nosiła')
  expect(text).toMatch(/pierścień siły\[\/i\]\[\/b\] oraz \[b\]\[i\]pierścień szybkości\[\/i\]\[\/b\]\.$/)
  expect(text).not.toContain('Kostur [b]')
})

test('zauważa, czego brakuje', () => {
  const text = describeOutfit({ name: 'Bor', gender: null }, { gender: 'female' }, [])
  expect(text).toBe(
    'Kiedy ostatni raz widziałaś [b][i]Bor[/i][/b], nie miał ubrania, o którym warto wspominać. ' +
      'Nie posiadał przy sobie broni lub nie była widoczna. Nie miał żadnego nakrycia głowy. ' +
      'Co ciekawe, chodził na bosaka lub przynajmniej nie można było dostrzec obuwia.',
  )
  expect(describeOutfit(alda, alda, [{ type: 'bow', name: 'Łuk' }])).toContain(', druga dłoń była wolna.')
})
