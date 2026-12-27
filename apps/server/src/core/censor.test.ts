import { expect, test } from 'vitest'
import { censor } from './censor.ts'

test('znika cały wyraz, a interpunkcja i znaczniki zostają', async () => {
  expect(await censor('Ale [b]dupa[/b], no nie?')).toBe('Ale [b][kwiatek][/b], no nie?')
  expect(await censor('Kurwa!')).toBe('[kwiatek]!')
  expect(await censor('Spokojny tekst o smoku.')).toBe('Spokojny tekst o smoku.')
})

test('puste znaczniki nie ukryją przekleństwa', async () => {
  expect(await censor('du[b][/b]pa')).toBe('[kwiatek]')
  expect(await censor('du[b][i][/i][/b]pa')).toBe('[kwiatek]')
})

test('kto ma prawo do pomijania cenzury, pisze, co chce', async () => {
  expect(await censor('dupa', new Set(['omitCenshorship'] as const))).toBe('dupa')
})
