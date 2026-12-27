import { z } from 'zod'
import { formatNumber, plural } from './format.ts'

type Issue = Parameters<NonNullable<z.core.$ZodConfig['customError']>>[0]

const limit = (value: unknown) => (typeof value === 'number' ? formatNumber(value) : String(value))
const characters = (n: unknown) => `${n} ${plural(Number(n), 'znak', 'znaki', 'znaków')}`

/** Komunikaty walidacji dla gracza. Schemat z własnym komunikatem ma pierwszeństwo. */
export function polishMessage(issue: Issue): string {
  if (issue.input === null || issue.input === undefined || issue.input === '') return 'Wypełnij to pole.'
  switch (issue.code) {
    case 'invalid_value':
      return 'Wybierz jedną z dostępnych możliwości.'
    case 'too_small':
      if (issue.origin === 'string') return `Wpisz co najmniej ${characters(issue.minimum)}.`
      if (issue.origin === 'array')
        return `Liczba wybranych pozycji musi wynosić co najmniej ${limit(issue.minimum)}.`
      return issue.inclusive === false
        ? `Podaj liczbę większą niż ${limit(issue.minimum)}.`
        : `Najmniejsza dozwolona wartość to ${limit(issue.minimum)}.`
    case 'too_big':
      if (issue.origin === 'string') return `Wpisz najwyżej ${characters(issue.maximum)}.`
      if (issue.origin === 'array')
        return `Liczba wybranych pozycji może wynosić najwyżej ${limit(issue.maximum)}.`
      return issue.inclusive === false
        ? `Podaj liczbę mniejszą niż ${limit(issue.maximum)}.`
        : `Największa dozwolona wartość to ${limit(issue.maximum)}.`
    default:
      return 'Nieprawidłowa wartość.'
  }
}

z.config({ customError: polishMessage })
