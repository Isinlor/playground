import { BLESSINGS, type Blessing, type Deity, type Race, STAT_GENITIVE, STATS } from '@orodlin/shared'

/** Koszt modlitwy w Punktach Wiary: hojna, zwyczajna albo wymagająca część cechy dla danej rasy. */
const CHEAP = 7
const NORMAL = 10
const DEAR = 15
const costs = (cheap: Blessing[], dear: Blessing[]): Record<Blessing, number> =>
  Object.fromEntries(
    BLESSINGS.map((b) => [b, cheap.includes(b) ? CHEAP : dear.includes(b) ? DEAR : NORMAL]),
  ) as Record<Blessing, number>

export const FAITH_COSTS: Record<Race, Record<Blessing, number>> = {
  human: costs([], []),
  elf: costs(
    [
      'agility',
      'speed',
      'alchemy',
      'fletching',
      'shooting',
      'magic',
      'breeding',
      'lumberjacking',
      'herbalism',
    ],
    ['strength', 'endurance', 'hp', 'smithing', 'attack', 'mining', 'smelting'],
  ),
  dwarf: costs(
    ['strength', 'endurance', 'hp', 'smithing', 'attack', 'mining', 'jewelling', 'smelting'],
    ['agility', 'speed', 'alchemy', 'shooting', 'magic', 'breeding', 'lumberjacking', 'herbalism'],
  ),
  hobbit: costs(['agility', 'speed', 'magic', 'breeding', 'herbalism'], ['strength', 'alchemy', 'smelting']),
  lizardman: costs(
    ['agility', 'strength', 'speed', 'endurance', 'hp'],
    ['intelligence', 'willpower', 'magic', 'breeding', 'mining', 'lumberjacking', 'herbalism', 'jewelling'],
  ),
  gnome: costs(
    ['smithing', 'alchemy', 'fletching', 'breeding', 'mining', 'herbalism', 'jewelling', 'smelting'],
    ['strength', 'willpower', 'speed', 'attack', 'shooting', 'dodge', 'magic', 'lumberjacking'],
  ),
}

/** Czym obdarza każde z bóstw. */
export const DEITY_BLESSINGS: Record<Deity, readonly Blessing[]> = {
  tartus: ['strength', 'intelligence', 'attack', 'magic', 'smelting'],
  anea: ['agility', 'willpower', 'dodge', 'magic'],
  meltis: ['strength', 'endurance', 'mining', 'lumberjacking', 'herbalism'],
  dintel: ['willpower', 'hp', 'alchemy', 'breeding', 'herbalism'],
  yala: ['strength', 'intelligence', 'smithing', 'fletching', 'jewelling'],
  unrod: ['agility', 'endurance', 'fletching', 'shooting'],
  luzubal: ['intelligence', 'speed', 'attack', 'shooting'],
  gulgard: ['willpower', 'endurance', 'smithing', 'mining', 'smelting'],
  artis: ['agility', 'speed', 'alchemy', 'jewelling'],
  veldorn: ['intelligence', 'endurance', 'attack', 'dodge'],
}
export const DEITY_GENITIVE: Record<Deity, string> = {
  tartus: 'Tartusa',
  anea: 'Anei',
  meltis: 'Meltis',
  dintel: 'Dintel',
  yala: 'Yali',
  unrod: 'Unroda',
  luzubal: 'Luzubala',
  gulgard: 'Gulgarda',
  artis: 'Artis',
  veldorn: 'Veldorna',
}
export const GODDESSES: readonly Deity[] = ['anea', 'meltis', 'dintel', 'yala', 'artis']

const SKILL_GENITIVE: Partial<Record<Blessing, string>> = {
  hp: 'punktów życia',
  attack: 'walki bronią',
  shooting: 'strzelectwa',
  dodge: 'uników',
  magic: 'rzucania czarów',
  smithing: 'kowalstwa',
  fletching: 'stolarstwa',
  jewelling: 'jubilerstwa',
  alchemy: 'alchemii',
  smelting: 'hutnictwa',
  mining: 'górnictwa',
  lumberjacking: 'drwalnictwa',
  herbalism: 'zielarstwa',
  breeding: 'hodowli',
}
export const isStat = (blessing: Blessing): blessing is (typeof STATS)[number] =>
  (STATS as readonly string[]).includes(blessing)
/** „błogosławieństwo do siły”, „trwała premia +1 do kowalstwa” */
export const blessingGenitive = (blessing: Blessing): string =>
  isStat(blessing) ? STAT_GENITIVE[blessing] : SKILL_GENITIVE[blessing]!

/** Rodzaje modlitwy: ile energii pochłaniają i ile razy mnożą premię. */
export const PRAYERS = { prayer: 1, orison: 2, psalm: 4, adoration: 6 } as const
export type Prayer = keyof typeof PRAYERS

/** Cena trwałej premii +1: cecha (i punkty życia) albo umiejętność. */
export const permanentCost = (blessing: Blessing): number =>
  isStat(blessing) || blessing === 'hp' ? 100 : 300

/** Umiejętności i punkty życia zyskują dziesięć razy mniej niż cechy, ale zawsze co najmniej 1. */
const SKILL_DIVISOR = 10
export const blessingValue = (blessing: Blessing, prayer: Prayer, level: number): number => {
  const strength = PRAYERS[prayer] * level
  return isStat(blessing) ? strength : Math.max(1, Math.round(strength / SKILL_DIVISOR))
}
