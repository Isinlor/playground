/**
 * Przedmioty astralne. Każdy z nich ma „przepis” (mapę, plan, recepturę albo wzór)
 * złożony z fragmentów oraz gotowy komponent. `tier` jest liczony od zera.
 */
export const ASTRAL_PLAN_KINDS = ['M', 'P', 'R', 'Y'] as const
export type AstralPlanKind = (typeof ASTRAL_PLAN_KINDS)[number]
export const ASTRAL_COMPONENT_KINDS = ['C', 'O', 'T', 'J'] as const
export type AstralComponentKind = (typeof ASTRAL_COMPONENT_KINDS)[number]
export type AstralKind = AstralPlanKind | AstralComponentKind

const CONSTRUCTIONS = [
  'Astralny komponent',
  'Gwiezdny portal',
  'Świetlisty obelisk',
  'Płomienny znicz',
  'Srebrzysta fontanna',
]
const POTIONS = [
  'Magiczna esencja',
  'Gwiezdna maść',
  'Eliksir Illuminati',
  'Astralne medium',
  'Magiczny absynt',
]
const JEWELLERY = [
  'Bransoleta Świtu',
  'Naszyjnik Prawdy',
  'Berło Mądrości',
  'Lśniący Diadem',
  'Pierścień Przeznaczenia',
]

export const ASTRAL: Record<AstralKind, { group: string; pieces: number; names: readonly string[] }> = {
  M: {
    group: 'Mapy',
    pieces: 5,
    names: [
      'Plan demoniczny',
      'Plan ognisty',
      'Plan piekielny',
      'Plan pustynny',
      'Plan wodny',
      'Plan niebiański',
      'Plan śmiertelny',
    ],
  },
  P: { group: 'Plany', pieces: 15, names: CONSTRUCTIONS },
  R: { group: 'Przepisy', pieces: 15, names: POTIONS },
  Y: { group: 'Wzory', pieces: 15, names: JEWELLERY },
  C: {
    group: 'Magiczne składniki',
    pieces: 1,
    names: [
      'Ząb Glabrezu',
      'Ognisty pył',
      'Pazur Zgłębiczarta',
      'Łuska Skorpendry',
      'Macka Krakena',
      'Piorun Tytana',
      'Żebro Licha',
    ],
  },
  O: { group: 'Magiczne konstrukcje', pieces: 1, names: CONSTRUCTIONS },
  T: { group: 'Magiczne mikstury', pieces: 1, names: POTIONS },
  J: { group: 'Magiczna biżuteria', pieces: 1, names: JEWELLERY },
}

export const isAstralPlanKind = (kind: AstralKind): kind is AstralPlanKind =>
  (ASTRAL_PLAN_KINDS as readonly string[]).includes(kind)

/** Czytelna nazwa, np. „Plan ognisty, fragment 3” albo „Ognisty pył”. */
export function astralLabel(kind: AstralKind, tier: number, piece?: number): string {
  const name = ASTRAL[kind].names[tier] ?? '?'
  return isAstralPlanKind(kind) && piece !== undefined ? `${name}, fragment ${piece + 1}` : name
}
