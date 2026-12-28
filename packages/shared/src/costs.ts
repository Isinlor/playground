/**
 * Koszt dokupienia kilku poziomów naraz, gdy każdy kolejny jest droższy:
 * poziom następny po `owned` kosztuje `owned × unit`.
 */
export const growingCost = (owned: number, count: number, unit: number): number =>
  unit * (owned * count + (count * (count - 1)) / 2)
