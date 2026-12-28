import { expect, test } from 'vitest'
import { censorWords } from './censor.ts'
import { content } from './seed.ts'

const words = await content<string>('bad-words')
const censor = (text: string) => censorWords(text, words)

test('znika cały wyraz, a interpunkcja i znaczniki zostają', () => {
  expect(censor('Ale [b]dupa[/b], no nie?')).toBe('Ale [b][kwiatek][/b], no nie?')
  expect(censor('Kurwa!')).toBe('[kwiatek]!')
  expect(censor('Spokojny tekst o smoku.')).toBe('Spokojny tekst o smoku.')
})

test('puste znaczniki nie ukryją przekleństwa', () => {
  expect(censor('du[b][/b]pa')).toBe('[kwiatek]')
  expect(censor('du[b][i][/i][/b]pa')).toBe('[kwiatek]')
})

test('pusta lista niczego nie zmienia, a znaki specjalne w słowach są zwykłymi znakami', () => {
  expect(censorWords('Dowolny tekst.', [])).toBe('Dowolny tekst.')
  expect(censorWords('abc a.c', ['a.c'])).toBe('abc [kwiatek]')
})
