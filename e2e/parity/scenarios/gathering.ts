import type { Resource } from '@orodlin/shared'
import { legacyReset } from '../legacy.ts'
import { modernReset } from '../modern.ts'
import { type Scenario, scenario } from '../scenario.ts'
import type { State } from '../state.ts'

/** Zdobywanie surowców: las, kopalnie, farma i praca dla miasta, a także to, co z nimi robią resety. */

type Actions = Pick<Scenario, 'legacy' | 'modern'>
interface Options extends Omit<Partial<Scenario>, 'state'> {
  state?: Partial<State>
  player?: State['player']
}
const RANDOM = 300

/** Scenariusze jednego miejsca: wspólny stan początkowy, a w każdym tylko to, co go wyróżnia. */
const place =
  (name: string, base: Partial<State>) =>
  (title: string, actions: Actions, { state = {}, player = {}, ...rest }: Options = {}) =>
    scenario({
      name: `${name}: ${title}`,
      state: { ...base, ...state, player: { ...base.player, ...state.player, ...player } },
      ...actions,
      ...rest,
    })
const stock = (amount: number, ...resources: Resource[]) =>
  Object.fromEntries(resources.map((resource) => [resource, amount]))

// --- las ---------------------------------------------------------------------------
const WOODS = ['pine', 'hazel', 'yew', 'elm'] as const
type Wood = (typeof WOODS)[number]
const chop = (kind: Wood, amount: number): Actions => ({
  legacy: (player) => player.open('lumberjack.php?action=chop', { kind: WOODS.indexOf(kind), amount }),
  modern: (player) => player.act('gathering.chopWood', { kind, amount }),
})
const forest = place('las', {
  player: { location: 'forest', level: 7, energy: 100, hp: 5000, maxHp: 5000, lumberjacking: 12.34 },
  licence: 4,
})
for (const kind of WOODS) forest(`wyrąb (${kind})`, chop(kind, 20), { trials: RANDOM })
forest('jeden punkt energii', chop('elm', 1), { trials: RANDOM * 2 })
forest('nowicjusz', chop('hazel', 30), { player: { level: 1, lumberjacking: 0.01 }, trials: RANDOM })
forest('mistrz', chop('yew', 30), { player: { level: 60, lumberjacking: 412.5 }, trials: RANDOM })
forest('rzemieślnik gnom', chop('pine', 20), {
  player: { class: 'artisan', race: 'gnome', level: 40 },
  trials: RANDOM,
})
forest('licencja na leszczynę', chop('hazel', 20), { state: { licence: 2 }, trials: RANDOM })
forest('licencja za niska', chop('yew', 5), { state: { licence: 2 }, refused: true })
forest('bez licencji', chop('pine', 5), { state: { licence: 0 }, refused: true })
forest('bez energii', chop('pine', 5), { player: { energy: 4.99 }, refused: true })
forest('martwy drwal', chop('pine', 5), { player: { hp: 0 }, refused: true })
forest('śmierć przy pracy', chop('pine', 60), { player: { hp: 12 }, trials: RANDOM * 2 })
forest('błogosławieństwo drwalnictwa', chop('pine', 20), {
  player: { blessing: 'lumberjacking', blessingValue: 10 },
  trials: RANDOM,
})
forest('błogosławieństwo zdrowia zabiera życie', chop('pine', 2), {
  player: { hp: 400, blessing: 'hp', blessingValue: 120 },
  trials: RANDOM,
})
forest('błogosławieństwo zdrowia mniejsze od obrażeń', chop('pine', 60), {
  player: { hp: 400, blessing: 'hp', blessingValue: 20 },
  trials: RANDOM,
})
forest('błogosławieństwo zdrowia zabija', chop('pine', 1), {
  player: { hp: 40, blessing: 'hp', blessingValue: 40 },
  trials: RANDOM,
})
forest('cudze błogosławieństwo zostaje', chop('pine', 1), {
  player: { blessing: 'mining', blessingValue: 40 },
  trials: RANDOM,
})
forest('pożar lasu', chop('pine', 5), {
  events: [{ name: 'fire_in_forest', main: 2, after: 3 }],
  refused: true,
})
forest('pogorzelisko', chop('elm', 20), {
  events: [{ name: 'fire_in_forest', after: 3 }],
  trials: RANDOM,
})
forest('wiatrołomy', chop('elm', 20), {
  events: [{ name: 'trees_on_ground', main: 2, after: 3 }],
  trials: RANDOM,
})
forest('wiatrołomy na pogorzelisku', chop('elm', 20), {
  events: [
    { name: 'trees_on_ground', main: 2, after: 3 },
    { name: 'fire_in_forest', after: 1 },
  ],
  trials: RANDOM,
})

// --- góry --------------------------------------------------------------------------
const prospect = (amount: number): Actions => ({
  legacy: (player) => player.open('kopalnia.php', { amount }),
  modern: (player) => player.act('gathering.prospect', { amount }),
})
const mountains = place('góry', {
  player: { location: 'mountains', level: 8, energy: 50, hp: 5000, maxHp: 5000, mining: 7.77 },
})
mountains('poszukiwania', prospect(20), { trials: RANDOM * 2 })
mountains('jedna próba', prospect(1), { trials: RANDOM * 2 })
mountains('mistrz', prospect(30), { player: { level: 60, mining: 412.5 }, trials: RANDOM })
mountains('rzemieślnik', prospect(20), { player: { class: 'artisan' }, trials: RANDOM })
mountains('więcej prób niż energii', prospect(20), { player: { energy: 3.75 }, trials: RANDOM })
mountains('śmierć przy pracy', prospect(50), { player: { hp: 12 }, trials: RANDOM * 2 })
mountains('błogosławieństwo górnictwa', prospect(20), {
  player: { blessing: 'mining', blessingValue: 5 },
  trials: RANDOM,
})
mountains('błogosławieństwo zdrowia zostaje na stałe', prospect(5), {
  player: { hp: 60, maxHp: 60, blessing: 'hp', blessingValue: 120 },
  trials: RANDOM,
})
mountains('błogosławieństwo zdrowia bez energii', prospect(5), {
  player: { hp: 60, maxHp: 60, energy: 0.5, blessing: 'hp', blessingValue: 120 },
})
mountains('bez energii', prospect(5), { player: { energy: 0.99 }, refused: true })
mountains('martwy poszukiwacz', prospect(5), { player: { hp: 0 }, refused: true })

// --- kopalnie w Agarakar -------------------------------------------------------------
const DEPOSITS = ['copper', 'zinc', 'tin', 'iron', 'coal'] as const
type Deposit = (typeof DEPOSITS)[number]
const dig = (deposit: Deposit, amount: number): Actions => ({
  legacy: (player) => player.open('mines.php?step=dig', { selectedMine: deposit, energyAmount: amount }),
  modern: (player) => player.act('gathering.dig', { deposit, amount }),
})
const search = (deposit: Deposit, days: number, reports: number): Actions => ({
  legacy: (player) =>
    player.open('mines.php?step=search', {
      selectedMine: deposit,
      selectedDays: days,
      selectedTimes: reports,
    }),
  modern: (player) => player.act('gathering.searchDeposits', { deposit, days, reports }),
})
const mines = place('kopalnie', {
  player: { location: 'ardulith', level: 8, energy: 50, gold: 100_000, mining: 7.77 },
  resources: stock(500, 'mithril', 'adamantium', 'crystal'),
  deposits: { copper: 900, zinc: 900, tin: 900, iron: 900, coal: 900 },
})
for (const deposit of DEPOSITS) {
  mines(`wydobycie (${deposit})`, dig(deposit, 20), { trials: RANDOM })
  mines(`mało złóż (${deposit})`, dig(deposit, 20), {
    state: { deposits: { [deposit]: 17 } },
    trials: RANDOM,
  })
  mines(`bogata żyła (${deposit})`, dig(deposit, 20), {
    events: [{ name: 'rich_mine', main: 2, after: 3, detail: deposit }],
    trials: RANDOM,
  })
}
mines('jeden punkt energii', dig('iron', 1), { trials: RANDOM })
mines('rzemieślnik', dig('tin', 20), { player: { class: 'artisan' }, trials: RANDOM })
mines('mistrz', dig('zinc', 5), { player: { mining: 412.5, level: 60 }, trials: RANDOM })
mines('bogata żyła innego surowca', dig('zinc', 5), {
  events: [{ name: 'rich_mine', after: 1, detail: 'iron' }],
  trials: RANDOM,
})
mines('zawalony szyb', dig('tin', 5), {
  events: [{ name: 'cave_in', main: 2, after: 3, detail: 'tin' }],
  refused: true,
})
mines('błogosławieństwo górnictwa', dig('copper', 5), {
  player: { blessing: 'mining', blessingValue: 5 },
  trials: RANDOM,
})
mines('kopanie odbiera każde błogosławieństwo', dig('copper', 1), {
  player: { blessing: 'strength', blessingValue: 5 },
  trials: RANDOM,
})
mines('wydobycie bez energii', dig('copper', 5), { player: { energy: 4.9 }, refused: true })
mines('wydobycie przez martwego', dig('copper', 5), { player: { hp: 0 }, refused: true })

for (const [deposit, days, reports] of [
  ['copper', 1, 1],
  ['copper', 1, 3],
  ['zinc', 2, 2],
  ['tin', 3, 3],
  ['iron', 3, 2],
  ['coal', 1, 1],
  ['coal', 1, 3],
  ['coal', 2, 1],
  ['coal', 3, 3],
] as const) {
  mines(`geolog (${deposit}, ${days}, ${reports})`, search(deposit, days, reports))
}
mines('geolog za drogi', search('iron', 3, 3), { player: { gold: 34_937 }, refused: true })
mines('geolog bez minerałów', search('iron', 3, 3), {
  state: { resources: { mithril: 500, adamantium: 138, crystal: 500 } },
  refused: true,
})
const SEARCH = { deposit: 'tin', interval: 2, daysLeft: 1, reportsLeft: 2 } as const
mines('zajęty geolog', search('copper', 1, 1), { state: { search: SEARCH }, refused: true })
mines(
  'odwołanie geologa',
  {
    // Rozmowa tylko przekierowuje na stronę, która skreśla poszukiwania.
    legacy: (player) => player.open('mines.php?step=remove'),
    modern: (player) => player.act('gathering.talkToGeologist', { phrase: 'cancel' }),
  },
  { state: { search: SEARCH } },
)
mines(
  'pogawędka z krasnoludem',
  {
    legacy: (player) => player.open('mines.php?step=talk', { selectedSay: 'Aha' }),
    modern: (player) => player.act('gathering.talkToGeologist', { phrase: 'aha' }),
  },
  { state: { search: SEARCH }, refused: true },
)

// --- farma -------------------------------------------------------------------------
const HERBS = ['illani', 'illanias', 'nutari', 'dynallca'] as const
type Herb = (typeof HERBS)[number]
const EQUIPMENT = { glasshouses: 'G', irrigation: 'I', creepers: 'C' } as const
const UPGRADE = 'farm.php?step=plantation&action=upgrade'
const firstLand: Actions = {
  legacy: (player) => player.open(`${UPGRADE}&buy=L`),
  modern: (player) => player.act('gathering.buyLand', { amount: 1 }),
}
const buyLand = (amount: number): Actions => ({
  legacy: (player) => player.open(`${UPGRADE}&buy=L`, { amount }),
  modern: (player) => player.act('gathering.buyLand', { amount }),
})
const equip = (kind: keyof typeof EQUIPMENT, amount: number): Actions => ({
  legacy: (player) => player.open(`${UPGRADE}&buy=${EQUIPMENT[kind]}`, { amount }),
  modern: (player) => player.act('gathering.buyFarmEquipment', { kind, amount }),
})
const dry = (herb: Herb, amount: number): Actions => ({
  legacy: (player) => player.open('farm.php?step=house', { herb, amount }),
  modern: (player) => player.act('gathering.dryHerbs', { herb, amount }),
})
const sow = (herb: Herb, amount: number): Actions => ({
  legacy: (player) =>
    player.open('farm.php?step=plantation&action=sow&step2=next', { seeds: `${herb}_seeds`, amount }),
  modern: (player) => player.act('gathering.sowHerbs', { herb, amount }),
})
const harvest = (amount: number): Actions => ({
  legacy: async (player) =>
    player.open(`farm.php?step=plantation&action=chop&id=${await player.own('farm')}&step2=next`, { amount }),
  modern: async (player) => player.act('gathering.harvest', { fieldId: await player.fieldId(), amount }),
})
const FARM = { town: 'altara', lands: 40, glasshouses: 30, irrigation: 20, creepers: 10 } as const
const farm = place('farma', {
  player: { location: 'altara', level: 9, energy: 50, gold: 50_000, herbalism: 21.37 },
  resources: {
    mithril: 5000,
    pine: 500,
    ...stock(503, ...HERBS),
    ...stock(100, 'illani_seeds', 'illanias_seeds', 'nutari_seeds', 'dynallca_seeds'),
  },
  farms: [FARM],
})
farm('założenie', firstLand, { state: { farms: [], resources: { mithril: 15 } } })
farm('założenie w drugim mieście', firstLand, { player: { location: 'ardulith' } })
farm('założenie bez mithrilu', firstLand, {
  state: { farms: [], resources: { mithril: 14 } },
  refused: true,
})
farm('jeden obszar', buyLand(1), { state: { resources: { mithril: 600 } } })
farm('kilka obszarów', buyLand(7))
farm('obszary bez mithrilu', buyLand(1), { state: { resources: { mithril: 599 } }, refused: true })
for (const kind of ['glasshouses', 'irrigation', 'creepers'] as const)
  farm(`wyposażenie (${kind})`, equip(kind, 4))
farm('wyposażenie do pełna', equip('glasshouses', 10))
farm('za dużo wyposażenia', equip('glasshouses', 11), { refused: true })
farm('wyposażenie bez złota', equip('creepers', 2), { player: { gold: 1999 }, refused: true })
farm('wyposażenie bez drewna', equip('creepers', 2), { state: { resources: { pine: 19 } }, refused: true })

for (const herb of HERBS) farm(`suszenie (${herb})`, dry(herb, 60), { trials: RANDOM })
farm('suszenie wszystkich ziół', dry('illani', 999), { trials: RANDOM })
farm('suszenie do końca energii', dry('illani', 60), { player: { energy: 3.39 }, trials: RANDOM })
farm('jedna paczka', dry('illani', 1), { trials: RANDOM * 2 })
farm('suszenie czterech ziół', dry('illani', 1), { state: { resources: { illani: 4 } }, refused: true })
farm('suszenie bez energii', dry('illani', 1), { player: { energy: 0.19 }, refused: true })
farm('suszenie przez martwego', dry('illani', 1), { player: { hp: 0 }, refused: true })

for (const [herb, amount] of [
  ['illani', 40],
  ['illanias', 30],
  ['nutari', 20],
  ['dynallca', 10],
] as const) {
  farm(`siew (${herb})`, sow(herb, amount))
}
const field = (herb: Herb, amount: number, age: number, rich = 0) =>
  ({ town: 'altara', herb, amount, age, rich }) as const
farm('dosiewanie świeżego pola', sow('illani', 3), {
  state: { fields: [field('illani', 7, 0), field('illani', 5, 1)] },
})
farm('siew bez wyposażenia', sow('dynallca', 6), {
  state: { fields: [field('dynallca', 5, 3)] },
  refused: true,
})
farm('szklarnie zajęte przez inne zioła', sow('illanias', 11), {
  state: { fields: [field('nutari', 10, 3), field('dynallca', 10, 3)] },
  refused: true,
})
farm('siew bez miejsca', sow('illani', 6), { state: { fields: [field('illani', 35, 3)] }, refused: true })
farm('siew bez nasion', sow('illani', 6), { state: { resources: { illani_seeds: 5 } }, refused: true })
farm('siew bez energii', sow('illani', 6), { player: { energy: 1.19 }, refused: true })
farm('siew przez martwego', sow('illani', 6), { player: { hp: 0 }, refused: true })

for (const town of ['altara', 'ardulith'] as const) {
  for (const herb of HERBS) {
    farm(`zbiór (${herb}, ${town})`, harvest(17), {
      player: { location: town },
      state: { farms: [{ ...FARM, town }], fields: [{ ...field(herb, 25, 18), town }] },
      trials: RANDOM,
    })
  }
}
for (const age of [1, 3, 4, 12, 19, 22, 26]) {
  farm(`zbiór po ${age} resetach`, harvest(25), {
    state: { fields: [field('nutari', 25, age)] },
    trials: RANDOM,
  })
}
farm('zbiór mistrza', harvest(20), {
  player: { herbalism: 640.25, class: 'artisan', race: 'gnome', level: 60 },
  state: { fields: [field('dynallca', 25, 20)] },
  trials: RANDOM,
})
farm('zbiór z błogosławieństwem', harvest(20), {
  player: { blessing: 'herbalism', blessingValue: 10 },
  state: { fields: [field('illani', 25, 20)] },
  trials: RANDOM,
})
farm('urodzaj na części pola', harvest(20), {
  state: { fields: [field('illanias', 25, 20, 7)] },
  trials: RANDOM,
})
farm('urodzaj na większym polu niż zbierane', harvest(3), {
  state: { fields: [field('illanias', 25, 20, 7)] },
  trials: RANDOM,
})
farm('zbiór za młodych ziół', harvest(3), { state: { fields: [field('illani', 25, 0)] }, refused: true })
farm('zbiór z większego pola, niż jest', harvest(26), {
  state: { fields: [field('illani', 25, 9)] },
  refused: true,
})
farm('zbiór bez energii', harvest(3), {
  player: { energy: 0.59 },
  state: { fields: [field('illani', 25, 9)] },
  refused: true,
})

// --- praca dla miasta --------------------------------------------------------------
const cleanCity = (amount: number): Actions => ({
  legacy: (player) => player.open('landfill.php?action=work', { amount }),
  modern: (player) => player.act('gathering.cleanCity', { amount }),
})
const town = place('praca dla miasta', { player: { level: 13, energy: 12.75 } })
for (const amount of [1, 12, 0.75, 0.5, 0.03, 12.75]) town(`${amount} energii`, cleanCity(amount))
town('bez energii', cleanCity(13), { refused: true })
town('martwy', cleanCity(1), { player: { hp: 0 }, refused: true })

// --- resety --------------------------------------------------------------------------
const reset = (kind: 'small' | 'main'): Actions => ({
  legacy: () => legacyReset(kind),
  modern: () => modernReset(kind),
})
/** Reset może wylosować zdarzenie świata, dlatego po każdym trzeba je wyczyścić. */
const RESET: Options = { serial: true, events: [] }
const AGEING: Partial<State> = {
  farms: [FARM, { ...FARM, town: 'ardulith' }],
  fields: [
    field('illani', 3, 0),
    field('illanias', 4, 3),
    field('nutari', 5, 25),
    field('dynallca', 6, 26),
    { ...field('illani', 7, 25), town: 'ardulith' },
  ],
}
farm('mały reset starzeje pola', reset('small'), { ...RESET, state: AGEING })
farm('główny reset starzeje pola', reset('main'), { ...RESET, state: AGEING })
mines('mały reset nie rusza geologa', reset('small'), {
  ...RESET,
  player: { energy: 0 },
  state: { search: SEARCH },
})
for (const [title, days] of [
  ['geolog szuka dalej', { interval: 3, daysLeft: 3, reportsLeft: 1 }],
  ['ostatni raport', { interval: 1, daysLeft: 1, reportsLeft: 1 }],
  ['raport po dwóch dniach', { interval: 2, daysLeft: 1, reportsLeft: 2 }],
  ['raport po trzech dniach', { interval: 3, daysLeft: 1, reportsLeft: 3 }],
] as const) {
  mines(`główny reset: ${title}`, reset('main'), {
    ...RESET,
    player: { mining: 77.7 },
    state: { search: { deposit: 'tin', ...days }, deposits: { copper: 5 } },
    trials: 12,
  })
}
