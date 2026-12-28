/**
 * Zaokrąglenia oryginalnej gry. Wyniki umiejętności i mnożników bywają tuż obok połówki,
 * więc zwykłe `Math.round` dawałoby czasem inną liczbę niż PHP i baza MySQL.
 */

/** Tyle cyfr znaczących PHP uważa za pewne; dalsze to niedokładność ułamków dwójkowych. */
const PRECISE_DIGITS = 15

/** `round()` i `number_format()` z PHP: połówki w górę, z pominięciem błędów zmiennoprzecinkowych. */
export function phpRound(value: number, digits = 0): number {
  const scale = 10 ** digits
  const scaled = Number((Math.abs(value) * scale).toPrecision(PRECISE_DIGITS))
  return (Math.sign(value) * Math.round(scaled)) / scale
}

/** Zapis nieujemnej liczby w kolumnie MySQL `double(n, digits)`: połówki do parzystej. */
export function mysqlRound(value: number, digits: number): number {
  const scale = 10 ** digits
  const whole = Math.floor(value)
  const scaled = (value - whole) * scale
  const rounded = Math.round(scaled)
  const isTie = scaled % 1 === 0.5
  return whole + (isTie && rounded % 2 === 1 ? rounded - 1 : rounded) / scale
}
