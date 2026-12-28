import { z } from 'zod'

const LOWER = 'a-zążźćęśńłó'
const UPPER = 'A-ZĄŻŹĆĘŚŃŁÓ'
const WORD = `[${UPPER}][${LOWER}]*'?[${LOWER}]+`

/** Imię postaci: jeden lub więcej wyrazów, każdy z wielkiej litery. */
export const characterName = z
  .string()
  .trim()
  .min(3, 'Imię musi mieć co najmniej 3 znaki')
  .max(25, 'Imię może mieć najwyżej 25 znaków')
  .regex(new RegExp(`^${WORD}( ${WORD})*$`, 'u'), 'Niepoprawne imię')

/** Nazwa przedmiotu: pierwszy wyraz z wielkiej litery, a dalsze wszystkie z małych albo wszystkie z wielkich. */
export const itemName = z
  .string()
  .trim()
  .max(100, 'Nazwa jest za długa')
  .regex(new RegExp(`^${WORD}(?:( [${LOWER}]+)*|( ${WORD})*)$`, 'u'), 'Zły format nazwy!')

export const password = z
  .string()
  .min(5, 'Hasło musi mieć co najmniej 5 znaków')
  .max(255, 'Hasło jest za długie')
  .regex(/\d/, 'W haśle brakuje cyfry')

export const email = z.email('Nieprawidłowy adres email').max(60, 'Adres email jest za długi')

/** Dodatnia liczba całkowita (ilość, kwota). Górny limit chroni przed przepełnieniem. */
export const amount = z
  .number({ error: 'Podaj liczbę' })
  .int('Podaj liczbę całkowitą')
  .positive('Podaj liczbę większą od zera')
  .max(1_000_000_000_000, 'Podana liczba jest za duża')

/** Wskazany gracz, przedmiot albo inny wiersz; null z niewypełnionego pola daje zrozumiały błąd. */
export const id = z.number({ error: 'To pole nie może być puste' }).int().positive()

/** Tekst zapisywany w bazie i wyświetlany jako BBCode. */
export const text = (max: number, label = 'Tekst') =>
  z
    .string()
    .trim()
    .min(1, `${label}: to pole nie może być puste`)
    .max(max, `${label}: najwyżej ${max} znaków`)
