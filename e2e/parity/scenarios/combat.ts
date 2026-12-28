import { always, duel, quick, type Tactic, turns } from '../fights.ts'
import { scenario } from '../scenario.ts'
import type { ItemState, State } from '../state.ts'

/**
 * Szybkie i turowe walki na arenie oraz pojedynki: wszystkie klasy, rodzaje broni i osobliwości silnika.
 * Nie ma tu zmiany broni w walce turowej, bo PHP kasuje potem nową broń przy pierwszym zadrapaniu.
 */

const TRIALS = 240
type Player = State['player']
const even = (value: number): Player => ({
  strength: value,
  agility: value,
  intelligence: value,
  willpower: value,
  speed: value,
  endurance: value,
})
const worn = (type: ItemState['type'], fields: Partial<ItemState> = {}): ItemState => ({
  name: `Próbny ${type}`,
  type,
  power: 10,
  minLevel: 5,
  durability: 100,
  maxDurability: 100,
  place: 'equipped',
  ...fields,
})
const sword = (fields: Partial<ItemState> = {}) => worn('weapon', { power: 20, speedBonus: 10, ...fields })
const ARMOUR: ItemState[] = [
  worn('armor', { power: 40, minLevel: 20, agilityPenalty: 15 }),
  worn('shield', { power: 15, minLevel: 10, agilityPenalty: 5 }),
  worn('legs', { power: 12, minLevel: 8, agilityPenalty: -7 }),
  worn('helmet', { name: 'Elfi hełm', power: 9, minLevel: 12 }),
]
const bow = (fields: Partial<ItemState> = {}) => worn('bow', { power: 15, speedBonus: 8, ...fields })
const quiver = (fields: Partial<ItemState> = {}) =>
  worn('arrows', { power: 12, minLevel: 3, durability: 35, maxDurability: 35, ...fields })
const ring = (name: string, power: number) => worn('ring', { name, power, durability: 1, maxDurability: 1 })
const staff = (level: number) =>
  worn('staff', { minLevel: level, power: 30, durability: 1, maxDurability: 1 })
const backpack = (item: ItemState): ItemState => ({ ...item, place: 'backpack' })
const poisoned = (item: ItemState, poisonKind: 'illani' | 'nutari' | 'dynallca', poison: number) => ({
  ...item,
  name: `Zatruty ${item.name}`,
  poison,
  poisonKind,
})
const BOLT = 'Magiczny pocisk'
const SHIELD = 'Ochrona'
const spells = [{ name: BOLT, equipped: true }, { name: SHIELD, equipped: true }, { name: 'Armageddon' }]

const fighter = (cls: Player['class'], level: number, power: number, fields: Player = {}): Player => ({
  class: cls,
  level,
  energy: 5000,
  hp: 10 * level,
  maxHp: 10 * level,
  ...even(power),
  attack: level * 1.5,
  shooting: level * 1.5,
  magic: level * 1.5,
  dodge: level,
  mana: 2 * power,
  ...fields,
})

interface Bout {
  name: string
  state: Partial<State>
  foe: string
  count?: number
  repeat?: number
  trials?: number
  accepted?: Record<string, string>
}
const fast = ({ name, state, foe, count = 1, repeat = 1, trials = TRIALS }: Bout) =>
  scenario({ name: `szybka walka: ${name}`, state, trials, ...quick(foe, count, repeat) })
const turnBased = (tactic: Tactic, { name, state, foe, count = 1, trials = TRIALS, accepted }: Bout) =>
  scenario({ name: `walka turowa: ${name}`, state, trials, accepted, ...turns(foe, count, () => tactic) })

for (const cls of ['warrior', 'barbarian', 'rogue', 'artisan', 'mage'] as const) {
  const armed: Partial<State> = { player: fighter(cls, 20, 130), items: [sword(), ...ARMOUR] }
  fast({ name: `${cls} z mieczem`, state: armed, foe: 'Gnoll' })
  fast({ name: `${cls} z łukiem`, state: { ...armed, items: [bow(), quiver(), ...ARMOUR] }, foe: 'Gnoll' })
  fast({ name: `${cls} bez broni`, state: { ...armed, items: ARMOUR }, foe: 'Gnoll' })
  fast({
    name: `${cls} z mieczem, pięć walk po trzy ghule`,
    state: armed,
    foe: 'Goblin',
    count: 3,
    repeat: 5,
  })
  turnBased(always('normal'), { name: `${cls} z mieczem`, state: armed, foe: 'Gnoll' })
}
const veteran = { player: fighter('warrior', 60, 700), items: [sword({ power: 80 }), ...ARMOUR] }
fast({ name: 'dziesięć silnych naraz', state: veteran, foe: 'Orog', count: 10 })
fast({
  name: 'seria, w której miecz się łamie',
  state: { ...veteran, items: [sword({ durability: 12 })] },
  foe: 'Orog',
  repeat: 4,
})
fast({ name: 'nierówna walka', state: { player: fighter('warrior', 20, 60) }, foe: 'Orog', repeat: 3 })
fast({
  name: 'remisy w serii',
  state: { player: fighter('rogue', 20, 300, { strength: 1, hp: 5000 }) },
  foe: 'Orog',
  repeat: 4,
})
fast({
  name: 'awans w trakcie serii',
  state: { player: fighter('warrior', 2, 400, { hp: 300 }) },
  foe: 'Gnoll',
  repeat: 6,
})
fast({
  name: 'trucizna z Illani',
  state: { ...veteran, items: [poisoned(sword(), 'illani', 40)] },
  foe: 'Orog',
  count: 3,
})
fast({
  name: 'trucizna i śmierć',
  state: { player: fighter('warrior', 20, 90), items: [poisoned(sword(), 'dynallca', 10)] },
  foe: 'Orog',
  count: 2,
})
fast({
  name: 'zatrute strzały kończą się',
  state: { ...veteran, items: [bow({ durability: 9 }), poisoned(quiver({ durability: 5 }), 'dynallca', 20)] },
  foe: 'Orog',
  count: 3,
})
fast({
  name: 'zręczny, ale słaby łucznik',
  state: { player: fighter('rogue', 40, 400, { strength: 60 }), items: [bow(), quiver()] },
  foe: 'Orog',
})
fast({
  name: 'pierścienie',
  state: {
    ...veteran,
    items: [...veteran.items, ring('pierścień ucznia siły', 90), ring('Elfi pierścień szybkości', 200)],
  },
  foe: 'Orog',
  count: 3,
})
fast({
  name: 'szybki kontra stado',
  state: { player: fighter('rogue', 40, 300, { speed: 1500 }), items: [sword()] },
  foe: 'Orog',
  count: 4,
})
fast({
  name: 'dwadzieścia słabych, wyczerpany',
  state: { player: fighter('barbarian', 40, 300, { endurance: 40 }), items: [sword({ minLevel: 12 })] },
  foe: 'Goblin',
  count: 20,
})
for (const blessing of ['hp', 'strength', 'attack', 'dodge', 'endurance', 'fletching']) {
  const player = fighter('warrior', 20, 120, { blessing, blessingValue: 60, hp: 80 })
  fast({ name: `błogosławieństwo ${blessing}`, state: { player, items: [sword()] }, foe: 'Gnoll', repeat: 3 })
}

const mage = (level: number, power: number, items: ItemState[], fields: Player = {}): Partial<State> => ({
  player: fighter('mage', level, power, fields),
  items,
  spells,
})
fast({ name: 'mag z czarami', state: mage(40, 300, []), foe: 'Orog' })
fast({ name: 'mag z różdżką i zbroją', state: mage(40, 260, [staff(45), ...ARMOUR]), foe: 'Orog', count: 2 })
fast({ name: 'mag z mistrzowską różdżką', state: mage(40, 260, [staff(100)]), foe: 'Orog', count: 2 })
fast({ name: 'mag bez wprawy', state: mage(20, 200, [], { magic: 0.01 }), foe: 'Gnoll', repeat: 3 })
fast({
  name: 'mag, któremu kończy się mana',
  state: mage(30, 260, [staff(20)], { mana: 120 }),
  foe: 'Orog',
  count: 3,
})
fast({
  name: 'mag z mieczem i czarami',
  state: mage(30, 260, [sword({ durability: 4 })]),
  foe: 'Orog',
  count: 2,
})

// --- walki turowe ---
turnBased(always('defensive'), { name: 'ostrożnie', state: veteran, foe: 'Orog', count: 2 })
turnBased(always('aggressive'), { name: 'zaciekle', state: veteran, foe: 'Orog', count: 2 })
turnBased(always('rage'), { name: 'szał bojowy', state: veteran, foe: 'Orog', count: 3 })
turnBased(always('defensive', 'rest', 'aggressive', 'rage', 'rest'), {
  name: 'na zmianę z odpoczynkiem',
  state: veteran,
  foe: 'Orog',
  count: 3,
})
turnBased(always('normal', 'escape'), {
  name: 'ucieczka w środku walki',
  state: { player: fighter('warrior', 20, 160), items: [sword()] },
  foe: 'Gnoll',
  count: 2,
})
turnBased(always('escape'), {
  name: 'ucieczka od razu',
  state: { player: fighter('warrior', 5, 160) },
  foe: 'Gnoll',
})
turnBased(always('normal'), {
  name: 'remis po 24 rundach',
  state: { player: fighter('warrior', 20, 300, { strength: 1, hp: 9000 }) },
  foe: 'Orog',
  count: 2,
  trials: 60,
})
turnBased(always('normal'), {
  name: 'trucizna ściera się z miecza',
  state: { ...veteran, items: [poisoned(sword({ power: 1 }), 'illani', 40)] },
  foe: 'Orog',
  count: 2,
})
turnBased(always('normal'), {
  name: 'łucznik',
  state: { ...veteran, items: [bow(), quiver({ durability: 4 }), ...ARMOUR] },
  foe: 'Orog',
  count: 2,
})
// Jeden kołczan na rodzaj: PHP przy zmianie w walce kasuje resztę pęku i zapomina poziom strzał.
turnBased(({ arrows, step }) => (arrows || step > 40 ? 'normal' : { reload: 'Świeże strzały' }), {
  name: 'łucznik wymienia kołczan',
  state: {
    ...veteran,
    items: [bow(), quiver({ durability: 3 }), backpack(quiver({ name: 'Świeże strzały' }))],
  },
  foe: 'Orog',
  count: 2,
  accepted: {
    'arrows „Świeże strzały” (na sobie) minLevel': 'PHP zapomina poziom strzał zmienionych w walce',
  },
})
turnBased(({ hp }) => (hp < 250 ? { drink: 'Mikstura życia' } : 'normal'), {
  name: 'mikstury życia',
  state: {
    ...veteran,
    potions: [
      { name: 'Mikstura życia', type: 'healing', effect: 'regeneruje życie', power: 100, amount: 20 },
    ],
  },
  foe: 'Orog',
  count: 3,
})
turnBased(always({ cast: BOLT }), { name: 'mag rzuca czar', state: mage(40, 300, []), foe: 'Orog' })
turnBased(always({ cast: 'Armageddon' }), {
  name: 'mag rzuca nieprzygotowany czar',
  state: mage(40, 300, [staff(45), ...ARMOUR]),
  foe: 'Orog',
  count: 2,
})
turnBased(always({ cast: BOLT }), {
  name: 'mag bez przygotowanych czarów',
  state: { ...mage(40, 300, []), spells: [{ name: BOLT }] },
  foe: 'Orog',
})
turnBased(always({ cast: BOLT }), {
  name: 'mag z mieczem rzuca czar',
  state: mage(40, 300, [sword({ durability: 5 })]),
  foe: 'Orog',
  count: 2,
})
turnBased(always('normal'), { name: 'mag bije się na pięści', state: mage(40, 500, []), foe: 'Gnoll' })
turnBased(always({ cast: BOLT }), {
  name: 'magowi kończy się mana',
  state: mage(40, 400, [], { mana: 60 }),
  foe: 'Gnoll',
  count: 3,
})
turnBased(always('normal'), {
  name: 'błogosławieństwo życia',
  state: { player: fighter('warrior', 20, 150, { blessing: 'hp', blessingValue: 60 }), items: [sword()] },
  foe: 'Gnoll',
})
turnBased(always('defensive', 'normal'), {
  name: 'błogosławieństwo szybkości',
  state: { player: fighter('warrior', 20, 150, { blessing: 'speed', blessingValue: 80 }), items: [sword()] },
  foe: 'Gnoll',
  count: 2,
})

// --- pojedynki ---
const bout = (name: string, state: Partial<State>, opponent: Partial<State>, trials = TRIALS) =>
  scenario({ name: `pojedynek: ${name}`, state, trials, ...duel(opponent) })
const soldier = (cls: Player['class'], fields: Player = {}, items: ItemState[] = [sword(), ...ARMOUR]) => ({
  player: fighter(cls, 20, 130, { gold: 7777, ...fields }),
  items,
})
bout('wojownik i barbarzyńca', soldier('warrior'), soldier('barbarian'))
bout('łucznik i mag', soldier('rogue', {}, [bow(), quiver(), ...ARMOUR]), mage(25, 130, [staff(15)]))
bout(
  'mag i łucznik',
  mage(20, 150, [staff(20)]),
  soldier('rogue', { level: 30 }, [bow(), quiver(), ...ARMOUR]),
)
bout('mag bez many i rzemieślnik', mage(20, 150, [], { mana: 0 }), soldier('artisan'))
bout('mag z mieczem i mag bez many', mage(20, 150, [sword()]), mage(20, 150, [], { mana: 0 }))
bout(
  'słaby napada na silnego',
  soldier('warrior', {}),
  soldier('warrior', { level: 45, hp: 900, strength: 500 }),
)
bout(
  'silny napada na słabego',
  soldier('barbarian', { strength: 400 }),
  soldier('artisan', { level: 21, hp: 30 }, []),
)
bout('dwa żółwie', soldier('warrior', { endurance: 3000 }), soldier('warrior', { endurance: 3000 }), 60)
bout(
  'zatruta broń i pierścienie',
  soldier('warrior', {}, [poisoned(sword(), 'nutari', 30), ring('pierścień ucznia siły', 60)]),
  soldier('barbarian', { hp: 700 }, [poisoned(sword(), 'illani', 25), ring('Elfi pierścień szybkości', 90)]),
)
bout(
  'błogosławieństwa obu stron',
  soldier('warrior', { blessing: 'hp', blessingValue: 80 }),
  soldier('warrior', { blessing: 'strength', blessingValue: 90 }),
)
scenario({
  name: 'pojedynek: łucznik bez strzał',
  state: soldier('rogue', {}, [bow()]),
  refused: true,
  ...duel(soldier('artisan')),
})
