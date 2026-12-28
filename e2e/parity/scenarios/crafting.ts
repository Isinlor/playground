import type { Resource, Stat } from '@orodlin/shared'
import { STAT_GENITIVE } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { legacyDb, shopPlan } from '../legacy.ts'
import { modernDb, planId, schema } from '../modern.ts'
import { type Pair, type Scenario, scenario } from '../scenario.ts'
import type { Craft, ItemState, State } from '../state.ts'

/** Rzemiosło: kuźnia, tartak, jubiler, alchemik, huta i wymiana Valarów. */

type Actions = Pick<Scenario, 'legacy' | 'modern'>
interface Options extends Omit<Partial<Scenario>, 'state'> {
  state?: Partial<State>
  /** Gdy pracownia leży gdzie indziej albo próba wymaga innej postaci. */
  player?: State['player']
}
const RANDOM = 300

/** Scenariusze jednej pracowni: wspólny stan początkowy, a w każdym tylko to, co go wyróżnia. */
const workshop =
  (place: string, base: Partial<State>) =>
  (name: string, actions: Actions, { state = {}, player = {}, ...rest }: Options = {}) =>
    scenario({
      name: `${place}: ${name}`,
      state: { ...base, ...state, player: { ...base.player, ...state.player, ...player } },
      ...actions,
      ...rest,
    })

const buyPlan = (craft: Craft, page: string, action: string, name: string): Actions => ({
  legacy: async (player) => player.open(`${page}&buy=${await shopPlan(craft, name)}`),
  modern: (player) => player.act(action, { planId: planId(craft, name) }),
})
const ring = (name: string, power: number, place: 'backpack' | 'equipped' = 'equipped'): ItemState => ({
  name,
  type: 'ring',
  power,
  place,
})
/** Po tyle sztuk każdego z podanych surowców. */
const stock = (amount: number, ...resources: Resource[]) =>
  Object.fromEntries(resources.map((resource) => [resource, amount]))

const HERO = { level: 20, strength: 95.5, agility: 81.25, intelligence: 73, speed: 64, endurance: 55 }
const WILLED = { ...HERO, willpower: 41 }

// --- kuźnia ------------------------------------------------------------------------
type Metal = 'copper' | 'bronze' | 'brass' | 'iron' | 'steel'
const METALS = ['copper', 'bronze', 'brass', 'iron', 'steel'] as const
const forge = (plan: string, metal: Metal, energy: number): Actions => ({
  legacy: async (player) =>
    player.open(`kowal.php?kowal=kuznia&rob=${await player.own('smith', plan)}`, {
      razy: energy,
      mineral: metal,
    }),
  modern: (player) => player.act('crafting.smithy.forge', { planId: planId('smithy', plan), metal, energy }),
})
const resumeForging = (energy: number): Actions => ({
  legacy: async (player) =>
    player.open(`kowal.php?kowal=kuznia&konty=${await player.own('smith_work')}`, { razy: energy }),
  modern: (player) => player.act('crafting.smithy.resume', { energy }),
})
const SMITH_PLANS = [
  'Kirys',
  'Nogawice łuskowe',
  'Scimitar',
  'Trójkątna tarcza',
  'Hełm otwarty',
  'Krótki miecz',
  'Bajdana',
]
const smithy = workshop('kuźnia', {
  player: { location: 'ardulith', class: 'artisan', smithing: 30, energy: 500, ...HERO },
  resources: stock(5000, ...METALS),
  plans: SMITH_PLANS.map((name) => ({ craft: 'smithy', name })),
})
const buySmithPlan = (name: string) =>
  buyPlan('smithy', 'kowal.php?kowal=plany', 'crafting.smithy.buyPlan', name)

smithy('kupno planu', buySmithPlan('Kaftan kolczy'), { player: { gold: 100_000 } })
smithy('plan już kupiony', buySmithPlan('Kirys'), { player: { gold: 100_000 }, refused: true })
smithy('plan za drogi', buySmithPlan('Bastard'), { refused: true })
for (const [plan, metal] of [
  ['Kirys', 'copper'],
  ['Nogawice łuskowe', 'steel'],
  ['Scimitar', 'bronze'],
  ['Trójkątna tarcza', 'iron'],
  ['Hełm otwarty', 'brass'],
] as const) {
  for (const cls of ['artisan', 'warrior'] as const) {
    smithy(`${plan} (${metal}, ${cls})`, forge(plan, metal, 125), {
      player: { class: cls, smithing: 90 },
      trials: RANDOM,
    })
  }
}
for (const race of ['gnome', 'dwarf'] as const) {
  smithy(`premia rasy i klasy (${race})`, forge('Scimitar', 'copper', 100), {
    player: { race, smithing: 12 },
    trials: RANDOM,
  })
}
smithy('mistrz robi proste rzeczy', forge('Krótki miecz', 'steel', 30), {
  player: { smithing: 640.25, level: 60 },
  trials: RANDOM,
})
smithy('mistrz robi zbroje', forge('Bajdana', 'steel', 60), {
  player: { smithing: 640.25, level: 60 },
  trials: RANDOM,
})
smithy('pierścienie siły i inteligencji', forge('Scimitar', 'copper', 100), {
  player: { smithing: 95 },
  state: { items: [ring('pierścień ucznia siły', 400), ring('pierścień ucznia inteligencji', 300)] },
  trials: RANDOM,
})
smithy('pierścień wytrzymałości działa jak pierścień zręczności', forge('Kirys', 'copper', 200), {
  player: { smithing: 95 },
  state: { items: [ring('pierścień ucznia wytrzymałości', 400), ring('pierścień ucznia siły woli', 300)] },
  trials: RANDOM,
})
smithy('za trudne', forge('Kirys', 'steel', 80), {
  player: { smithing: 0.01, class: 'warrior' },
  trials: RANDOM,
})
smithy('nadmiar energii przy broni zostaje', forge('Krótki miecz', 'copper', 1), {
  player: { smithing: 0.01, class: 'warrior', energy: 1.5 },
  trials: RANDOM,
})
smithy('nieparzysta wielokrotność przy zbroi przepada', forge('Kirys', 'copper', 65), { trials: RANDOM })
smithy('energia ponad to, co ma gracz', forge('Scimitar', 'copper', 45), {
  player: { energy: 41 },
  refused: true,
})
smithy('za mało sztabek', forge('Scimitar', 'copper', 60), {
  state: { resources: { copper: 100 } },
  refused: true,
})
smithy('początek pracy nad bronią', forge('Scimitar', 'copper', 19))
smithy('początek pracy nad zbroją', forge('Kirys', 'copper', 39))
smithy('początek pracy bez sztabek', forge('Kirys', 'copper', 39), {
  state: { resources: { copper: 79 } },
  refused: true,
})
const helmetWork = { craft: 'smithy', plan: 'Hełm otwarty', variant: 'steel', used: 5, needed: 20 } as const
const armorWork = { craft: 'smithy', plan: 'Kirys', variant: 'brass', used: 7, needed: 40 } as const
smithy('nowa praca, gdy jedna już trwa', forge('Scimitar', 'copper', 60), {
  state: { works: [helmetWork] },
  refused: true,
})
for (const cls of ['artisan', 'warrior'] as const) {
  smithy(`dokończenie hełmu (${cls})`, resumeForging(15), {
    player: { class: cls, smithing: 60 },
    state: { works: [helmetWork] },
    trials: RANDOM * 2,
  })
  smithy(`dokończenie zbroi (${cls})`, resumeForging(33), {
    player: { class: cls, smithing: 60 },
    state: { works: [armorWork] },
    trials: RANDOM * 2,
  })
}
smithy('dalsza praca', resumeForging(6), { state: { works: [armorWork] } })
smithy('dokładanie za dużo energii', resumeForging(34), { state: { works: [armorWork] }, refused: true })
smithy('dokładanie energii, której nie ma', resumeForging(33), {
  player: { energy: 32 },
  state: { works: [armorWork] },
  refused: true,
})
const SMITH_BLESSING = { blessing: 'smithing', blessingValue: 20, smithing: 15 }
smithy('błogosławieństwo', forge('Scimitar', 'copper', 60), { player: SMITH_BLESSING, trials: RANDOM })
smithy('błogosławieństwo większe od umiejętności', forge('Scimitar', 'copper', 60), {
  player: { ...SMITH_BLESSING, blessingValue: 200, class: 'warrior' },
  trials: RANDOM,
})
smithy('błogosławieństwo na początku pracy', forge('Scimitar', 'copper', 5), { player: SMITH_BLESSING })
smithy('błogosławieństwo podczas dalszej pracy', resumeForging(5), {
  player: SMITH_BLESSING,
  state: { works: [armorWork] },
})
smithy('cudze błogosławieństwo zostaje', forge('Scimitar', 'copper', 5), {
  player: { ...SMITH_BLESSING, blessing: 'fletching' },
})
smithy('martwy kowal', forge('Scimitar', 'copper', 60), { player: { hp: 0 }, refused: true })

// --- tartak ------------------------------------------------------------------------
const WOOD = { hazel: 'H', yew: 'Y', elm: 'E', reinforced: 'A', composite: 'C' } as const
type Wood = keyof typeof WOOD
const carve = (plan: string, wood: Wood, energy: number): Actions => ({
  legacy: async (player) =>
    player.open(`lumbermill.php?mill=mill&rob=${await player.own('mill', plan)}`, {
      razy: energy,
      lumber: WOOD[wood],
    }),
  modern: (player) => player.act('crafting.sawmill.carve', { planId: planId('sawmill', plan), wood, energy }),
})
const resumeCarving = (energy: number): Actions => ({
  legacy: async (player) =>
    player.open(`lumbermill.php?mill=mill&konty=${await player.own('mill_work')}`, { razy: energy }),
  modern: (player) => player.act('crafting.sawmill.resume', { energy }),
})
const sawmill = workshop('tartak', {
  player: { class: 'artisan', fletching: 30, energy: 500, ...HERO },
  resources: stock(5000, 'pine', 'hazel', 'yew', 'elm'),
  plans: ['Łuk zwiadowcy', 'Łuk ćwiczebny', 'Strzały zwiadowcy', 'Strzały ćwiczebne'].map((name) => ({
    craft: 'sawmill',
    name,
  })),
})
const buySawmillPlan = (name: string) =>
  buyPlan('sawmill', 'lumbermill.php?mill=plany', 'crafting.sawmill.buyPlan', name)
const buyLicence: Actions = {
  legacy: (player) => player.open('lumbermill.php?mill=licenses&step=buy'),
  modern: (player) => player.act('crafting.sawmill.buyLicence'),
}
sawmill('kupno planu', buySawmillPlan('Łuk giermka'), { player: { gold: 100_000 } })
sawmill('kupno planu strzał bez licencji', buySawmillPlan('Strzały krótkie'), { player: { gold: 2000 } })
sawmill('plan za drogi', buySawmillPlan('Łuk giermka'), { player: { gold: 1999 }, refused: true })
for (let licence = 0; licence < 4; licence++) {
  sawmill(`licencja ${licence + 1}`, buyLicence, {
    player: { gold: 50_000 },
    state: { licence, resources: { mithril: 250 } },
  })
}
sawmill('czwarta licencja bez mithrilu', buyLicence, {
  player: { gold: 50_000 },
  state: { licence: 3, resources: { mithril: 249 } },
  refused: true,
})
sawmill('piąta licencja', buyLicence, { player: { gold: 500_000 }, state: { licence: 4 }, refused: true })
for (const cls of ['artisan', 'rogue'] as const) {
  for (const wood of Object.keys(WOOD) as Wood[]) {
    sawmill(`łuk (${wood}, ${cls})`, carve('Łuk zwiadowcy', wood, 110), {
      player: { class: cls, fletching: 80 },
      trials: RANDOM,
    })
  }
  sawmill(`strzały (${cls})`, carve('Strzały zwiadowcy', 'hazel', 110), {
    player: { class: cls, fletching: 80 },
    trials: RANDOM,
  })
}
sawmill('mistrz robi proste łuki', carve('Łuk ćwiczebny', 'composite', 30), {
  player: { fletching: 640.25, level: 60 },
  trials: RANDOM,
})
sawmill('mistrz robi proste strzały', carve('Strzały ćwiczebne', 'hazel', 30), {
  player: { fletching: 1340.25, level: 60 },
  trials: RANDOM,
})
sawmill('pierścienie', carve('Łuk zwiadowcy', 'hazel', 100), {
  player: { fletching: 95 },
  state: { items: [ring('pierścień ucznia szybkości', 400), ring('pierścień ucznia inteligencji', 300)] },
  trials: RANDOM,
})
sawmill('energia ponad to, co ma gracz', carve('Łuk zwiadowcy', 'hazel', 45), {
  player: { energy: 41 },
  refused: true,
})
sawmill('brak jednego z rodzajów drewna', carve('Łuk zwiadowcy', 'composite', 20), {
  state: { resources: stock(80, 'pine', 'hazel', 'elm') },
  refused: true,
})
sawmill('początek pracy nad łukiem', carve('Łuk zwiadowcy', 'composite', 19))
sawmill('początek pracy nad strzałami', carve('Strzały zwiadowcy', 'hazel', 19), {
  accepted: {
    'praca sawmill': 'stara gra nie zapisuje drewna przy strzałach, które robi się tylko z leszczyny',
  },
})
const bowWork = { craft: 'sawmill', plan: 'Łuk zwiadowcy', variant: 'elm', used: 5, needed: 20 } as const
const arrowWork = { ...bowWork, plan: 'Strzały zwiadowcy', variant: 'hazel' } as const
sawmill('nowa praca, gdy jedna już trwa', carve('Łuk zwiadowcy', 'hazel', 45), {
  state: { works: [bowWork] },
  refused: true,
})
for (const cls of ['artisan', 'rogue'] as const) {
  sawmill(`dokończenie łuku (${cls})`, resumeCarving(15), {
    player: { class: cls, fletching: 60 },
    state: { works: [bowWork] },
    trials: RANDOM * 2,
  })
  sawmill(`dokończenie strzał (${cls})`, resumeCarving(15), {
    player: { class: cls, fletching: 60 },
    state: { works: [arrowWork] },
    trials: RANDOM * 2,
  })
}
sawmill('dalsza praca', resumeCarving(6), { state: { works: [bowWork] } })
sawmill('dokładanie za dużo energii', resumeCarving(100), { state: { works: [bowWork] }, trials: RANDOM })
sawmill('dokładanie energii, której nie ma', resumeCarving(33), {
  player: { energy: 32 },
  state: { works: [bowWork] },
  refused: true,
})
const SAWMILL_BLESSING = { blessing: 'fletching', blessingValue: 20, fletching: 15 }
sawmill('błogosławieństwo', carve('Łuk zwiadowcy', 'hazel', 60), { player: SAWMILL_BLESSING, trials: RANDOM })
sawmill('błogosławieństwo na początku pracy', carve('Łuk zwiadowcy', 'hazel', 6), {
  player: SAWMILL_BLESSING,
})
sawmill('błogosławieństwo podczas dalszej pracy', resumeCarving(6), {
  player: SAWMILL_BLESSING,
  state: { works: [bowWork] },
})

// --- jubiler -----------------------------------------------------------------------
const makeRings = (amount: number): Actions => ({
  legacy: (player) => player.open('jeweller.php?step=make&make=Y', { amount }),
  modern: (player) => player.act('crafting.jeweller.makeRings', { amount }),
})
const makeArtefacts = (plan: string, energy: number, stat?: Stat): Actions => ({
  legacy: async (player) =>
    player.open('jeweller.php?step=make2&action=create', {
      make: await player.own('jeweller', plan),
      amount: energy,
      ...(stat ? { bonus: STAT_GENITIVE[stat] } : {}),
    }),
  modern: (player) =>
    player.act('crafting.jeweller.makeArtefacts', { planId: planId('jeweller', plan), energy, stat }),
})
const resumeArtefact = (energy: number): Actions => ({
  legacy: async (player) =>
    player.open('jeweller.php?step=make2&action=continue', {
      make: await player.own('jeweller_work'),
      amount: energy,
    }),
  modern: (player) => player.act('crafting.jeweller.resume', { energy }),
})
const makeRelics = (name: string, energy: number): Actions => ({
  legacy: async (player) =>
    player.open('jeweller.php?step=make3&action=create', {
      rings: await player.own('equipment', name),
      amount: energy,
    }),
  modern: async (player) =>
    player.act('crafting.jeweller.makeRelics', { itemId: await player.itemId(name), energy }),
})
const plainRing = (amount: number): ItemState => ({
  name: 'pierścień',
  type: 'ring',
  value: 3,
  amount,
})
const jeweller = workshop('jubiler', {
  player: { location: 'ardulith', class: 'artisan', jewelling: 30, energy: 500, ...WILLED },
  resources: stock(5000, 'adamantium', 'crystal', 'meteor'),
  plans: ['pierścień', 'pierścień ucznia', 'pierścień znawcy'].map((name) => ({ craft: 'jeweller', name })),
  items: [plainRing(50)],
})
const buyJewellerPlan = (name: string) =>
  buyPlan('jeweller', 'jeweller.php?step=plans', 'crafting.jeweller.buyPlan', name)
jeweller('kupno planu', buyJewellerPlan('pierścień nadmistrza'), { player: { gold: 6_000_000 } })
jeweller('kupno zwykłego planu przez maga', buyJewellerPlan('pierścień'), {
  player: { class: 'mage' },
  state: { plans: [] },
})
jeweller('plan tylko dla rzemieślnika', buyJewellerPlan('pierścień adepta'), {
  player: { class: 'mage', gold: 1_000_000 },
  refused: true,
})
for (const cls of ['artisan', 'mage'] as const) {
  jeweller(`zwykłe pierścienie nowicjusza (${cls})`, makeRings(40), {
    player: { class: cls, jewelling: 0.35, level: 1 },
    trials: RANDOM,
  })
  jeweller(`zwykłe pierścienie mistrza (${cls})`, makeRings(41), { player: { class: cls }, trials: RANDOM })
}
jeweller('pierwsza próba', makeRings(1), {
  player: { jewelling: 0.01, class: 'mage', level: 1 },
  state: { items: [] },
  trials: RANDOM,
})
jeweller('błogosławieństwo przy zwykłych pierścieniach', makeRings(20), {
  player: { jewelling: 0.3, class: 'mage', blessing: 'jewelling', blessingValue: 5 },
  trials: RANDOM,
})
jeweller('zwykłe pierścienie bez adamantium', makeRings(20), {
  state: { resources: { adamantium: 19 } },
  refused: true,
})
jeweller('zwykłe pierścienie bez energii', makeRings(20), { player: { energy: 19.99 }, refused: true })
jeweller('zwykłe pierścienie bez planu', makeRings(20), { state: { plans: [] }, refused: true })
jeweller('artefakty z wybraną cechą', makeArtefacts('pierścień ucznia', 57, 'strength'), { trials: RANDOM })
jeweller('artefakty siły woli', makeArtefacts('pierścień ucznia', 57, 'willpower'), {
  player: { willpower: 740 },
  trials: RANDOM,
})
jeweller('artefakty z losową cechą', makeArtefacts('pierścień znawcy', 200, 'strength'), {
  player: { jewelling: 25 },
  trials: RANDOM * 2,
})
jeweller('artefakty z pierścieniami na palcach', makeArtefacts('pierścień ucznia', 60, 'speed'), {
  state: {
    items: [plainRing(9), ring('pierścień ucznia szybkości', 400), ring('pierścień ucznia siły', 300)],
  },
  trials: RANDOM,
})
jeweller('pierścień siły woli wzmacnia tylko zręczność', makeArtefacts('pierścień ucznia', 60, 'agility'), {
  state: { items: [plainRing(9), ring('Gnomi pierścień ucznia siły woli', 400)] },
  trials: RANDOM,
})
jeweller('pierścień siły woli nie pomaga woli', makeArtefacts('pierścień ucznia', 60, 'willpower'), {
  state: { items: [plainRing(9), ring('Gnomi pierścień ucznia siły woli', 400)] },
  trials: RANDOM,
})
jeweller('artefakty mistrza', makeArtefacts('pierścień ucznia', 100, 'endurance'), {
  player: { jewelling: 300, level: 60 },
  trials: RANDOM,
})
jeweller('za mało pierścieni', makeArtefacts('pierścień ucznia', 60, 'speed'), {
  state: { items: [plainRing(5)] },
  refused: true,
})
jeweller('artefakty bez energii', makeArtefacts('pierścień ucznia', 45, 'speed'), {
  player: { energy: 44 },
  refused: true,
})
jeweller('artefakty robione przez maga', makeArtefacts('pierścień ucznia', 45, 'speed'), {
  player: { class: 'mage' },
  refused: true,
})
jeweller('artefakty bez meteorytu', makeArtefacts('pierścień ucznia', 45, 'speed'), {
  state: { resources: { adamantium: 500, crystal: 500, meteor: 7 } },
  refused: true,
})
const beginArtefact = makeArtefacts('pierścień ucznia', 9, 'speed')
jeweller('początek artefaktu', beginArtefact)
jeweller('początek artefaktu z ostatniego pierścienia', beginArtefact, { state: { items: [plainRing(1)] } })
jeweller('początek artefaktu bez pierścienia', beginArtefact, { state: { items: [] } })
const artefactWork = {
  craft: 'jeweller',
  plan: 'pierścień ucznia',
  variant: 'intelligence',
  used: 4,
  needed: 10,
} as const
jeweller('dokończenie artefaktu', resumeArtefact(6), { state: { works: [artefactWork] }, trials: RANDOM * 2 })
jeweller('dokończenie artefaktu się nie udaje', resumeArtefact(6), {
  player: { jewelling: 0.5, level: 1 },
  state: { works: [artefactWork] },
  trials: RANDOM,
})
jeweller('dalsza praca nad artefaktem', resumeArtefact(5), {
  player: { blessing: 'jewelling', blessingValue: 5 },
  state: { works: [artefactWork] },
})
jeweller('dokładanie za dużo energii', resumeArtefact(7), { state: { works: [artefactWork] }, refused: true })
jeweller('błogosławieństwo na początku artefaktu', beginArtefact, {
  player: { blessing: 'jewelling', blessingValue: 5 },
})
jeweller('błogosławieństwo przy artefaktach', makeArtefacts('pierścień ucznia', 30), {
  player: { jewelling: 15, blessing: 'jewelling', blessingValue: 50 },
  trials: RANDOM,
})
const artefact = (name: string, amount = 1): ItemState => ({
  name,
  type: 'ring',
  power: 5,
  minLevel: 5,
  value: 55,
  amount,
})
for (const stat of ['agility', 'strength', 'intelligence', 'willpower', 'speed', 'endurance'] as const) {
  const name = `pierścień ucznia ${STAT_GENITIVE[stat]}`
  jeweller(`relikty (${stat})`, makeRelics(name, 100), {
    player: { jewelling: 700 },
    state: { items: [artefact(name, 20)] },
    trials: RANDOM,
  })
}
const RELIC = 'pierścień eksperta siły'
jeweller('relikt bez planu tego pierścienia', makeRelics(RELIC, 8), {
  state: { items: [artefact(RELIC, 3)] },
  trials: RANDOM * 2,
})
jeweller('relikt za mniej energii, niż potrzeba', makeRelics(RELIC, 1), {
  player: { blessing: 'jewelling', blessingValue: 5 },
  state: { items: [artefact(RELIC, 3)] },
  trials: RANDOM,
})
jeweller('relikt podczas pracy nad artefaktem', makeRelics(RELIC, 8), {
  state: { items: [artefact(RELIC)], works: [artefactWork] },
  trials: RANDOM,
})
jeweller('relikty bez planów', makeRelics(RELIC, 8), {
  state: { items: [artefact(RELIC)], plans: [{ craft: 'jeweller', name: 'pierścień' }] },
  refused: true,
})
jeweller('za mało pierścieni na relikty', makeRelics(RELIC, 30), {
  state: { items: [artefact(RELIC, 3)] },
  refused: true,
})
jeweller('relikt bez energii', makeRelics(RELIC, 1), {
  player: { energy: 7.49 },
  state: { items: [artefact(RELIC, 3)] },
  refused: true,
})
jeweller('martwy jubiler', makeRings(5), { player: { hp: 0 }, refused: true })

// --- alchemik ----------------------------------------------------------------------
const brew = (recipe: string, amount: number): Actions => ({
  legacy: async (player) =>
    player.open(`alchemik.php?alchemik=pracownia&rob=${await player.own('alchemy_mill', recipe)}`, {
      razy: amount,
    }),
  modern: (player) => player.act('crafting.alchemy.brew', { planId: planId('alchemy', recipe), amount }),
})
const POTIONS = [
  'bardzo słaba mikstura z Illani',
  'mikstura z Nutari',
  'słaba trucizna z Dynallca',
  'antidotum na truciznę z Illani',
  'mikstura wskrzeszenia',
]
const alchemy = workshop('alchemik', {
  player: { class: 'artisan', alchemy: 30.5, energy: 500, ...WILLED },
  resources: stock(5000, 'illani', 'illanias', 'nutari', 'dynallca'),
  plans: POTIONS.map((name) => ({ craft: 'alchemy', name })),
})
const buyRecipe = (name: string) =>
  buyPlan('alchemy', 'alchemik.php?alchemik=przepisy', 'crafting.alchemy.buyRecipe', name)
alchemy('kupno przepisu', buyRecipe('trucizna z Illani'), { player: { gold: 25_000 } })
alchemy('przepis za drogi', buyRecipe('trucizna z Illani'), { player: { gold: 24_999 }, refused: true })
for (const cls of ['artisan', 'mage'] as const) {
  for (const recipe of POTIONS) {
    alchemy(`${recipe} (${cls})`, brew(recipe, 5), { player: { class: cls }, trials: RANDOM })
  }
}
alchemy('nowicjusz', brew('mikstura z Nutari', 6), {
  player: { level: 6, alchemy: 0.01, class: 'mage', willpower: 30, intelligence: 30 },
  trials: RANDOM,
})
alchemy('mistrz', brew('mikstura z Nutari', 6), { player: { level: 50, alchemy: 250 }, trials: RANDOM })
alchemy('błogosławieństwo', brew('słaba trucizna z Dynallca', 4), {
  player: { alchemy: 20, blessing: 'alchemy', blessingValue: 12 },
  trials: RANDOM,
})
alchemy('brak ziół', brew('mikstura z Nutari', 5), { state: { resources: { nutari: 24 } }, refused: true })
alchemy('brak energii', brew('mikstura z Nutari', 5), { player: { energy: 14.99 }, refused: true })

// --- komponenty astralne -------------------------------------------------------------
interface AstralWorkshop {
  place: string
  craft: Craft
  kind: 'P' | 'R' | 'Y'
  location: 'altara' | 'ardulith'
  open: (tier: number) => string
  resources: Resource[]
}
const HERBS: Resource[] = ['illani', 'illanias', 'nutari', 'dynallca']
const MINERALS: Resource[] = [...METALS, 'adamantium', 'crystal', 'meteor', 'coal', 'mithril']
const WOODS: Resource[] = ['pine', 'hazel', 'yew', 'elm']
const ASTRAL: AstralWorkshop[] = [
  {
    place: 'kuźnia',
    craft: 'smithy',
    kind: 'P',
    location: 'ardulith',
    open: (tier) => `kowal.php?kowal=astral&component=${tier + 1}`,
    resources: [...MINERALS, ...WOODS],
  },
  {
    place: 'tartak',
    craft: 'sawmill',
    kind: 'P',
    location: 'altara',
    open: (tier) => `lumbermill.php?mill=astral&component=${tier + 1}`,
    resources: [...MINERALS, ...WOODS],
  },
  {
    place: 'jubiler',
    craft: 'jeweller',
    kind: 'Y',
    location: 'ardulith',
    open: (tier) => `jeweller.php?step=astral&component=${tier + 1}`,
    resources: MINERALS,
  },
  {
    place: 'alchemik',
    craft: 'alchemy',
    kind: 'R',
    location: 'altara',
    open: (tier) => `alchemik.php?alchemik=astral&potion=${tier + 1}`,
    resources: HERBS,
  },
]
for (const { place, craft, kind, location, open, resources } of ASTRAL) {
  const craftAstral = (tier: number): Actions => ({
    legacy: (player) => player.open(open(tier)),
    modern: (player) => player.act(`crafting.${craft}.craftAstral`, { tier }),
  })
  const astral = workshop(`${place}, komponent astralny`, {
    player: {
      location,
      class: 'artisan',
      level: 80,
      energy: 1000,
      smithing: 100,
      fletching: 100,
      jewelling: 200,
      alchemy: 200,
    },
    resources: stock(100_000, ...resources),
  })
  for (let tier = 0; tier < 5; tier++) {
    for (const cls of ['artisan', 'warrior'] as const) {
      astral(`poziom ${tier + 1} (${cls})`, craftAstral(tier), {
        player: { class: cls },
        state: { astralPlans: [{ kind, tier, amount: tier + 1 }] },
        trials: RANDOM,
      })
    }
  }
  const lastPlan = { astralPlans: [{ kind, tier: 4, amount: 1 }] }
  astral('brak umiejętności', craftAstral(4), {
    player: { smithing: 1, fletching: 1, jewelling: 2, alchemy: 2 },
    state: lastPlan,
    trials: RANDOM,
  })
  astral('brak energii', craftAstral(4), { player: { energy: 149.99 }, state: lastPlan, refused: true })
  astral('brak planu', craftAstral(3), { state: lastPlan, refused: true })
  astral('brak surowców', craftAstral(4), {
    state: { ...lastPlan, resources: { ...stock(100_000, ...resources), [resources[0]!]: 1499 } },
    refused: true,
  })
  astral('martwy rzemieślnik', craftAstral(0), {
    player: { hp: 0 },
    state: { astralPlans: [{ kind, tier: 0, amount: 2 }] },
    ...(craft === 'smithy' ? { refused: true } : { trials: RANDOM }),
  })
}

// --- huta --------------------------------------------------------------------------
const smelt = (metal: Metal, amount: number): Actions => ({
  legacy: (player) => player.open(`smelter.php?step=wytop&action=${metal}`, { amount }),
  modern: (player) => player.act('crafting.smelter.smelt', { metal, amount }),
})
const upgradeSmelter: Actions = {
  legacy: (player) => player.open('smelter.php?step=wytop&action=Y'),
  modern: (player) => player.act('crafting.smelter.upgrade'),
}
const scrap = (name: string, amount: number): Actions => ({
  legacy: async (player) =>
    player.open('smelter.php?step=przetop', { action: await player.own('equipment', name), amount }),
  modern: async (player) =>
    player.act('crafting.smelter.scrap', { itemId: await player.itemId(name), amount }),
})
const scrapAll = (code: string, type: string): Actions => ({
  legacy: (player) => player.open(`smelter.php?step=przetop_wszystkie&action=${code}`),
  modern: (player) => player.act('crafting.smelter.scrapAll', { type }),
})
const REINFORCER = { adamantium: 'a', crystal: 'k', meteor: 'm' } as const
const reinforce = (name: string, mineral: keyof typeof REINFORCER): Actions => ({
  legacy: async (player) =>
    player.open('smelter.php?step=wzmocnij', {
      action: await player.own('equipment', name),
      typ: REINFORCER[mineral],
    }),
  modern: async (player) =>
    player.act('crafting.smelter.reinforce', { itemId: await player.itemId(name), mineral }),
})
const ORES: Resource[] = ['copper_ore', 'tin_ore', 'zinc_ore', 'iron_ore', 'coal']
const smelter = workshop('huta', {
  player: { location: 'ardulith', class: 'artisan', smelting: 30.125, energy: 500, ...HERO },
  resources: stock(5000, ...ORES, 'adamantium', 'crystal', 'meteor'),
  smelter: 5,
})
for (let level = 0; level < 5; level++) {
  smelter(`rozbudowa do poziomu ${level + 1}`, upgradeSmelter, {
    player: { gold: 120_000 },
    state: { smelter: level },
  })
}
smelter('rozbudowa bez złota', upgradeSmelter, {
  player: { gold: 999 },
  state: { smelter: 0 },
  refused: true,
})
smelter('rozbudowa największej huty', upgradeSmelter, { player: { gold: 1_000_000 }, refused: true })
smelter('rozbudowa przez martwego', upgradeSmelter, {
  player: { hp: 0, gold: 50_000 },
  state: { smelter: 1 },
  refused: true,
})
for (const metal of METALS) {
  for (const skill of [0.01, 30.125, 52, 60, 250]) {
    smelter(`wytapianie (${metal}, umiejętność ${skill})`, smelt(metal, 100), {
      player: { smelting: skill, class: 'mage' },
      trials: RANDOM,
    })
  }
}
smelter('premia rzemieślnika', smelt('iron', 100), { trials: RANDOM })
smelter('wytapianie do końca energii', smelt('steel', 500), {
  player: { smelting: 100, class: 'mage', energy: 1.23 },
  trials: RANDOM,
})
smelter('wytapianie więcej, niż starcza rudy', smelt('bronze', 100), {
  state: { resources: { copper_ore: 30, tin_ore: 20, coal: 45 } },
  trials: RANDOM,
})
const SMELTER_BLESSING = { blessing: 'smelting', blessingValue: 20, class: 'mage' } as const
smelter('błogosławieństwo', smelt('iron', 50), { player: SMELTER_BLESSING, trials: RANDOM })
smelter('błogosławieństwo bez rudy', smelt('iron', 50), {
  player: SMELTER_BLESSING,
  state: { resources: { iron_ore: 1, coal: 50 } },
})
smelter('błogosławieństwo bez energii', smelt('iron', 50), { player: { ...SMELTER_BLESSING, energy: 0 } })
smelter('metal ponad poziom huty', smelt('iron', 50), { state: { smelter: 3 }, refused: true })

const gear = (name: string, type: ItemState['type'], minLevel: number, more: Partial<ItemState> = {}) => ({
  name,
  type,
  minLevel,
  power: minLevel,
  durability: 40,
  maxDurability: 40,
  value: 100,
  ...more,
})
const SCRAP = [
  gear('Bastard ze stali', 'weapon', 100, { amount: 12 }),
  gear('Scimitar z miedzi', 'weapon', 20, { amount: 30 }),
  gear('Krótki miecz z miedzi', 'weapon', 1, { amount: 30 }),
  gear('Kirys z brązu', 'armor', 20, { amount: 30 }),
  gear('Wyszczerbiony topór', 'weapon', 8, { amount: 30 }),
  gear('Smoczy pancerz ze stali i skóry', 'armor', 50, { amount: 30 }),
]
for (const { name } of SCRAP) {
  smelter(`złomowanie: ${name}`, scrap(name, 10), {
    player: { smelting: 60, energy: 2000 },
    state: { items: SCRAP },
    trials: RANDOM,
  })
}
smelter('złomowanie całego stosu i więcej', scrap('Scimitar z miedzi', 1000), {
  player: { smelting: 60 },
  state: { items: SCRAP },
  trials: RANDOM,
})
smelter('złomowanie z małą umiejętnością', scrap('Kirys z brązu', 10), {
  player: { smelting: 2, class: 'mage' },
  state: { items: SCRAP },
  trials: RANDOM,
})
smelter('złomowanie bez węgla', scrap('Kirys z brązu', 10), {
  state: { items: SCRAP, resources: { coal: 19 } },
  refused: true,
})
smelter('złomowanie bez energii', scrap('Kirys z brązu', 10), {
  player: { energy: 159 },
  state: { items: SCRAP },
  refused: true,
})
smelter('złomowanie w za małej hucie', scrap('Bastard ze stali', 1), {
  state: { items: SCRAP, smelter: 4 },
  refused: true,
})
smelter('złomowanie całej broni', scrapAll('W', 'weapon'), {
  player: { smelting: 60, energy: 5000 },
  state: { items: SCRAP },
  trials: RANDOM,
})
smelter('złomowanie całej broni nic nie daje', scrapAll('W', 'weapon'), {
  player: { smelting: 0.01, class: 'mage', energy: 5000 },
  state: { items: [gear('Bastard ze stali', 'weapon', 100)] },
  trials: RANDOM,
})
smelter('złomowanie zbroi bez energii', scrapAll('A', 'armor'), {
  player: { energy: 100 },
  state: { items: SCRAP },
  refused: true,
})
smelter('złomowanie całej broni w za małej hucie', scrapAll('W', 'weapon'), {
  player: { energy: 5000 },
  state: { items: SCRAP, smelter: 4 },
  refused: true,
})

for (const mineral of ['adamantium', 'crystal', 'meteor'] as const) {
  for (const [name, smelting] of [
    ['Scimitar z miedzi', 150],
    ['Bastard ze stali', 900],
    ['Kirys z brązu', 1200],
  ] as const) {
    smelter(`wzmacnianie: ${name} (${mineral})`, reinforce(name, mineral), {
      player: { smelting },
      state: { items: SCRAP },
      trials: RANDOM * 2,
    })
  }
}
smelter('wzmacnianie ostatniej sztuki', reinforce('Hełm z żelaza', 'meteor'), {
  player: { smelting: 700, blessing: 'smelting', blessingValue: 100 },
  state: { items: [gear('Hełm z żelaza', 'helmet', 3)] },
  trials: RANDOM * 2,
})
smelter('wzmacnianie bez minerałów', reinforce('Kirys z brązu', 'adamantium'), {
  state: { items: SCRAP, resources: { adamantium: 119 } },
  refused: true,
})
smelter('wzmacnianie bez energii', reinforce('Kirys z brązu', 'adamantium'), {
  player: { energy: 19 },
  state: { items: SCRAP },
  refused: true,
})
smelter('wzmacnianie przez wojownika', reinforce('Kirys z brązu', 'adamantium'), {
  player: { class: 'warrior' },
  state: { items: SCRAP },
  refused: true,
})

// --- Valary ------------------------------------------------------------------------
const OFFERS = {
  gold: 'gold',
  mithril: 'mith',
  faith: 'pw',
  buildPoints: 'pb',
  reputation: 'rep',
  energy: 'energy',
} as const
const exchange = (offer: keyof typeof OFFERS, amount: number): Actions => ({
  legacy: (player) => player.open(`premiummarket.php?action=${OFFERS[offer]}`, { [OFFERS[offer]]: amount }),
  modern: (player) => player.act('crafting.premium.exchange', { offer, amount }),
})
const rename = (item: string, name: string): Actions => ({
  legacy: async (player) =>
    player.open(`premiummarket.php?cname=${await player.own('equipment', item)}`, {
      itemName: name,
      nameSubmit: 'Zmień nazwę',
    }),
  modern: async (player) =>
    player.act('crafting.premium.renameItem', { itemId: await player.itemId(item), name }),
})
const premium = workshop('Valary', { player: { level: 13, energy: 5.5 }, valars: 250 })
for (const [offer, amount] of [
  ['gold', 1],
  ['gold', 700],
  ['gold', 5000],
  ['mithril', 3],
  ['mithril', 10],
  ['faith', 37],
  ['energy', 3],
  ['energy', 21],
] as const) {
  premium(`wymiana (${offer}, ${amount})`, exchange(offer, amount), amount === 1 ? { refused: true } : {})
}
premium('wymiana ponad stan', exchange('faith', 251), { refused: true })
premium('cena ponad stan przed zaokrągleniem', exchange('mithril', 4), {
  player: { level: 8 },
  state: { valars: 1 },
  refused: true,
})
premium('punkty budowlane bez domu', exchange('buildPoints', 3), { refused: true })
const { houses, reputationEntries } = schema
const sellHouses = async ({ legacy, modern }: Pair) => {
  await legacyDb.query('DELETE FROM houses WHERE owner = ?', [legacy.id])
  await modernDb.delete(houses).where(eq(houses.ownerId, modern.id))
}
premium('punkty budowlane w dwóch domach', exchange('buildPoints', 3), {
  async before(pair) {
    await sellHouses(pair)
    for (const [legacyTown, town] of [
      ['Altara', 'altara'],
      ['Ardulith', 'ardulith'],
    ] as const) {
      await legacyDb.query('INSERT INTO houses (owner, location) VALUES (?, ?)', [pair.legacy.id, legacyTown])
      await modernDb.insert(houses).values({ ownerId: pair.modern.id, town })
    }
  },
  async extra(pair) {
    const points = (rows: { town: string; points: number }[]) =>
      Object.fromEntries(rows.map((row) => [`punkty budowlane (${row.town.toLowerCase()})`, row.points]))
    const [legacy, modern] = await Promise.all([
      legacyDb.query('SELECT location town, points FROM houses WHERE owner = ?', [pair.legacy.id]),
      modernDb
        .select({ town: houses.town, points: houses.buildPoints })
        .from(houses)
        .where(eq(houses.ownerId, pair.modern.id)),
    ])
    await sellHouses(pair)
    return { legacy: points(legacy), modern: points(modern) }
  },
})
premium('punkty reputacji', exchange('reputation', 2), {
  async before({ legacy, modern }) {
    await legacyDb.query('DELETE FROM reputation WHERE player_id = ?', [legacy.id])
    await modernDb.delete(reputationEntries).where(eq(reputationEntries.playerId, modern.id))
  },
  async extra({ legacy, modern }) {
    const points = (rows: { description: string; points: number }[]) =>
      Object.fromEntries(rows.map((row) => [`reputacja: ${row.description}`, row.points]))
    const [before, after] = await Promise.all([
      legacyDb.query('SELECT description, points FROM reputation WHERE player_id = ?', [legacy.id]),
      modernDb.select().from(reputationEntries).where(eq(reputationEntries.playerId, modern.id)),
    ])
    return { legacy: points(before), modern: points(after) }
  },
})
premium('za mało na jeden punkt reputacji', exchange('reputation', 3), { refused: true })

const SWORD = gear('Scimitar z miedzi', 'weapon', 20)
for (const [name, more] of [
  ['Kieł zimowej wilczycy', {}],
  ['Kieł Zimowej Wilczycy', { amount: 3 }],
  ['Długi miecz ze stali', {}],
] as const) {
  premium(`zmiana nazwy na „${name}”`, rename(SWORD.name, name), {
    state: { items: [{ ...SWORD, ...more }] },
  })
}
premium('nazwa dłuższa niż 25 znaków', rename(SWORD.name, 'Najwspanialszy miecz całego królestwa'), {
  state: { items: [SWORD] },
})
for (const name of ['Kieł Zimowej wilczycy', 'kieł', 'Staff', 'Miecz 2', SWORD.name, 'Szabla z miedzi', '']) {
  premium(`odmowa nazwy „${name}”`, rename(SWORD.name, name), {
    state: { items: [SWORD] },
    refused: true,
  })
}
premium('zmiana nazwy bez Valarów', rename(SWORD.name, 'Kieł'), {
  state: { items: [SWORD], valars: 49 },
  refused: true,
})
premium('zmiana nazwy pierścienia', rename('pierścień', 'Kieł'), {
  state: { items: [plainRing(2)] },
  refused: true,
})
