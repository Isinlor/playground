import type { AstralComponentKind, AstralKind, Resource, Skill } from '@orodlin/shared'
import { and, desc, eq, isNotNull } from 'drizzle-orm'
import { db, type Hero, schema } from './hero.ts'
import { heroOdds, planeOdds } from './trials.ts'

const { ASTRAL, ASTRAL_MACHINE } = await import('@orodlin/shared')
const { ASTRAL_CRAFTS, ASTRAL_ENERGY, astralChance } = await import('@orodlin/server/modules/crafting/astral')
const { SMELTING, SMELTER_COSTS } = await import('@orodlin/server/modules/crafting/metallurgy')
const { METALS } = await import('@orodlin/server/modules/crafting/smithing')
const { DEPOSIT_RULES, depositsOf, searchOf, searchPrice } = await import(
  '@orodlin/server/modules/gathering/mines'
)
const { DEPOSITS } = await import('@orodlin/server/modules/gathering/schema')
const { fieldsOf, farmOf, HERB_RULES } = await import('@orodlin/server/modules/gathering/farm')
const { PLANES } = await import('@orodlin/server/modules/portal/planes')
const { giveable } = await import('./goods.ts')

/**
 * Droga do Astralnej Machiny. Gospodarka klanu: co i ile trzeba zdobyć, kto to robi i kto komu
 * co przekazuje. Każdy krok to zwykła akcja gracza.
 */

type Goods = Partial<Record<Resource, number>>
type Craft = 'P' | 'R' | 'Y'
type Metal = (typeof METALS)[number]
type Deposit = (typeof DEPOSITS)[number]

const CRAFTS = ['P', 'R', 'Y'] as const
/** Umiejętność, do której opłaca się ćwiczyć przed wytwarzaniem komponentów. */
const MASTERY: Record<Craft, { skill: Skill; target: number }> = {
  P: { skill: 'smithing', target: 400 },
  R: { skill: 'alchemy', target: 250 },
  Y: { skill: 'jewelling', target: 450 },
}
/** Średnia część surowców tracona przy nieudanej próbie. */
const FAILURE_LOSS = 0.26
const BUFFER = 1.08
const BLESSING_COST = 300
const GOODS_COUNT = 26
/** Tyle złota za sztukę opłaca się dać w magazynie, zamiast zdobywać towar samemu. */
const FAIR_PRICE: Goods = {
  meteor: 3000,
  adamantium: 100,
  crystal: 120,
  mithril: 30,
  copper: 40,
  bronze: 50,
  brass: 50,
  iron: 70,
  steel: 100,
  copper_ore: 5,
  zinc_ore: 10,
  tin_ore: 14,
  iron_ore: 20,
  coal: 3,
  pine: 20,
  hazel: 25,
  yew: 35,
  elm: 50,
  illani: 30,
  illanias: 50,
  nutari: 70,
  dynallca: 80,
}
/** Złoto na podróże i leczenie, którego nikt nie oddaje. */
const POCKET_MONEY = 100_000
/** Średnie znalezisko geologa po trzech dniach, podzielone potem przez rzadkość złoża. */
const SEARCH_YIELD = 27_500
const FARM_TOWNS = ['altara', 'ardulith'] as const
type FarmTown = (typeof FARM_TOWNS)[number]
const CROPS: Record<FarmTown, readonly ['illani' | 'illanias', 'nutari' | 'dynallca']> = {
  altara: ['illani', 'nutari'],
  ardulith: ['illanias', 'dynallca'],
}
const HERBS = ['illani', 'illanias', 'nutari', 'dynallca'] as const

export interface Roles {
  smith: Hero
  jeweller: Hero
  alchemist: Hero
  smelter: Hero
}

interface Survey {
  stocks: Map<Hero, Record<Resource, number>>
  demand: Map<Hero, Goods>
  /** Czego brakuje całemu klanowi razem. */
  missing: Goods
  components: Record<AstralComponentKind, number[]>
  pieces: Map<string, number>
  plans: Map<string, number>
  deposits: Map<Hero, Record<Deposit, number>>
  searches: Map<Hero, { deposit: Deposit; reportsLeft: number } | null>
  machine: { used: number; directed: number }
}
const planKey = (kind: AstralKind, tier: number) => `${kind}${tier}`

export class Guild {
  tribeId: number | null = null
  leader: Hero
  state!: Survey

  constructor(
    readonly party: readonly Hero[],
    readonly roles: Roles,
  ) {
    this.leader = party[0]!
  }
  /** Wraca do klanu z przerwanej rozgrywki. */
  async resume(): Promise<void> {
    const [tribe] = await db.select().from(schema.tribes)
    if (tribe) {
      this.tribeId = tribe.id
      this.leader = this.party.find(({ id }) => id === tribe.ownerId)!
    }
    await this.survey()
  }

  crafter(kind: Craft): Hero {
    return { P: this.roles.smith, R: this.roles.alchemist, Y: this.roles.jeweller }[kind]
  }

  // --- rachunki ----------------------------------------------------------------------------------
  async survey(): Promise<Survey> {
    const stocks = new Map<Hero, Record<Resource, number>>()
    const deposits: Survey['deposits'] = new Map()
    const searches: Survey['searches'] = new Map()
    for (const hero of this.party) {
      stocks.set(hero, await hero.stock())
      deposits.set(hero, await depositsOf(db, hero.id))
      searches.set(hero, await searchOf(db, hero.id))
    }
    const pieces = new Map<string, number>()
    const components: Survey['components'] = { C: [], O: [], T: [], J: [] }
    for (const kind of ['C', 'O', 'T', 'J'] as const) {
      components[kind] = ASTRAL_MACHINE.components[kind].map(() => 0)
    }
    for (const { kind, tier, piece, amount } of await db.select().from(schema.astralPieces)) {
      if (kind in components) components[kind as AstralComponentKind][tier]! += amount
      else {
        const key = `${planKey(kind, tier)}/${piece}`
        pieces.set(key, (pieces.get(key) ?? 0) + amount)
      }
    }
    const plans = new Map<string, number>()
    for (const { kind, tier, amount } of await db.select().from(schema.astralPlans)) {
      plans.set(planKey(kind, tier), (plans.get(planKey(kind, tier)) ?? 0) + amount)
    }
    const [machine] = this.tribeId
      ? await db.select().from(schema.tribeAstral).where(eq(schema.tribeAstral.tribeId, this.tribeId))
      : []
    const demand = new Map<Hero, Goods>(this.party.map((hero) => [hero, {}]))
    this.state = {
      stocks,
      demand,
      missing: {},
      components,
      pieces,
      plans,
      deposits,
      searches,
      machine: { used: machine?.machineUsed ?? 0, directed: machine?.machineDirected ?? 0 },
    }
    this.#reckon()
    return this.state
  }
  lacking(kind: AstralComponentKind, tier: number): number {
    const owned = this.state.components[kind][tier] ?? 0
    return Math.max(0, ASTRAL_MACHINE.components[kind][tier]! - owned)
  }
  get complete(): boolean {
    return (['C', 'O', 'T', 'J'] as const).every((kind) =>
      ASTRAL_MACHINE.components[kind].every((_, tier) => !this.lacking(kind, tier)),
    )
  }
  #reckon(): void {
    const { demand, stocks, missing } = this.state
    const want = (hero: Hero, goods: Goods, times = 1) => {
      const list = demand.get(hero)!
      for (const [resource, amount] of Object.entries(goods) as [Resource, number][]) {
        list[resource] = (list[resource] ?? 0) + Math.ceil(amount * times)
      }
    }
    for (const kind of CRAFTS) {
      const craft = ASTRAL_CRAFTS[kind]
      const hero = this.crafter(kind)
      const { skill, target } = MASTERY[kind]
      const practised = { ...hero.me, [skill]: Math.max(hero.me[skill], target) }
      for (const [tier, costs] of craft.costs.entries()) {
        const attempts = 100 / Math.max(5, astralChance(practised, craft, tier))
        want(hero, costs, this.lacking(craft.makes, tier) * (1 + (attempts - 1) * FAILURE_LOSS) * BUFFER)
      }
      // Punkt umiejętności to sto punktów energii przy najprostszych wyrobach.
      const practice = Math.max(0, target - hero.me[skill]) * 100
      if (kind === 'P') want(hero, { copper: practice })
      if (kind === 'R') want(hero, { illani: practice })
      if (kind === 'Y') want(hero, { adamantium: practice })
    }
    for (const hero of this.party) want(hero, { mithril: 100, adamantium: 200, crystal: 100 })
    want(this.roles.jeweller, { mithril: 400 })
    // Farma: grunty kosztują mithril, a wyposażenie drewno.
    want(this.roles.alchemist, {
      mithril: this.roles.alchemist.me.herbalism > 400 ? 40_000 : 8000,
      pine: 2000,
    })

    const owned = (resource: Resource) =>
      this.party.reduce((sum, hero) => sum + stocks.get(hero)![resource], 0)
    const wanted = (resource: Resource) =>
      this.party.reduce((sum, hero) => sum + (demand.get(hero)![resource] ?? 0), 0)
    for (const metal of METALS) {
      const bars = Math.max(0, wanted(metal) - owned(metal))
      missing[metal] = bars
      want(this.roles.smelter, SMELTING[metal].ores, bars / 0.93)
    }
    for (const resource of Object.keys(stocks.get(this.party[0]!)!) as Resource[]) {
      if ((METALS as readonly string[]).includes(resource)) continue
      missing[resource] = Math.max(0, wanted(resource) - owned(resource))
    }
  }

  // --- klan --------------------------------------------------------------------------------------
  /** Zakłada klan, przyjmuje pozostałych i buduje magazyn astralny. */
  async found(): Promise<boolean> {
    if (this.tribeId === null) {
      // Zakłada najbogatszy, a reszta się dokłada.
      this.leader = this.party.reduce((rich, hero) => (hero.me.gold > rich.me.gold ? hero : rich))
      const sponsors = this.party.filter((hero) => hero !== this.leader)
      const gift = (hero: Hero) => Math.max(0, hero.me.gold - POCKET_MONEY)
      const funds = this.leader.me.gold + sponsors.reduce((sum, hero) => sum + gift(hero), 0)
      if (funds < 2_700_000 + POCKET_MONEY) return false
      for (const hero of this.party) if (!(await hero.goTo('altara'))) return false
      for (const hero of sponsors) {
        const amount = gift(hero)
        if (amount < 1) continue
        await hero.act('bank.deposit', { amount })
        await hero.act('bank.sendGold', { playerId: this.leader.id, amount, note: 'Na klan' })
      }
      await this.leader.look()
      if (this.leader.me.bank) await this.leader.act('bank.withdraw', { amount: this.leader.me.bank })
    }
    const { leader } = this
    const others = this.party.filter((hero) => hero !== leader)
    if (this.tribeId === null) {
      await leader.act('tribes.found', { name: 'Kuźnia Gwiazd', tag: 'KG' })
      const [tribe] = await db.select().from(schema.tribes).where(eq(schema.tribes.ownerId, leader.id))
      this.tribeId = tribe!.id
      for (const hero of others) {
        await hero.act('tribes.join', { tribeId: this.tribeId, petition: 'Zbudujmy razem machinę.' })
        await leader.act('tribes.members.accept', { playerId: hero.id })
      }
    }
    const [building] = await db
      .select()
      .from(schema.tribeBuildings)
      .where(
        and(
          eq(schema.tribeBuildings.tribeId, this.tribeId),
          eq(schema.tribeBuildings.type, 'astralwarehouse'),
        ),
      )
    if (building?.finished) return true
    const materials = { mithril: 300, pine: 100, meteor: 100, adamantium: 100, crystal: 100 }
    const stock = await leader.stock()
    const ready = Object.entries(materials).every(([goods, amount]) => stock[goods as Resource] >= amount)
    if (!ready || leader.me.gold < 200_000 || leader.energy < 100 || !(await leader.goTo('altara')))
      return false
    await leader.act('tribes.treasury.donate', { goods: 'gold', amount: 200_000 })
    for (const [goods, amount] of Object.entries(materials)) {
      await leader.act('tribes.warehouse.donate', { goods, amount })
    }
    await leader.act('tribes.workshop.start', { type: 'astralwarehouse' })
    await leader.act('tribes.workshop.work', { type: 'astralwarehouse', energy: 100 })
    return true
  }
  /** Fragmenty trafiają do klanu, a skompletowane plany do tych, którzy umieją z nich skorzystać. */
  async sortAstralGoods(): Promise<void> {
    const { leader } = this
    for (const hero of this.party) {
      const { ownerId, kind } = schema.astralPieces
      const own = await db.select({ kind }).from(schema.astralPieces).where(eq(ownerId, hero.id))
      if (!own.length || !(await this.#inClanTown(hero))) continue
      if (own.some((row) => ['M', 'P', 'R', 'Y'].includes(row.kind))) {
        await hero.act('tribes.astral.donateAll', { what: 'pieces' })
      }
      if (own.some((row) => ['C', 'O', 'T', 'J'].includes(row.kind))) {
        await hero.act('tribes.astral.donateAll', { what: 'components' })
      }
    }
    await this.survey()
    if (!(await this.#inClanTown(leader))) return
    for (const kind of ['M', ...CRAFTS] as const) {
      const { pieces, names } = ASTRAL[kind]
      for (let tier = 0; tier < names.length; tier++) {
        const have = Array.from(
          { length: pieces },
          (_, piece) => this.state.pieces.get(`${planKey(kind, tier)}/${piece}`) ?? 0,
        )
        for (let sets = Math.min(...have, this.#plansWanted(kind, tier)); sets > 0; sets--) {
          await leader.act('tribes.astral.merge', { kind, tier })
        }
      }
    }
    const { tribeId } = schema.astralPlans
    for (const { kind, tier, amount } of await db
      .select()
      .from(schema.astralPlans)
      .where(isNotNull(tribeId))) {
      const to = kind === 'M' ? await this.#champion(tier) : this.crafter(kind as Craft)
      if (to) await leader.act('tribes.astral.givePlan', { kind, tier, amount, playerId: to.id })
    }
    await this.survey()
  }
  /** Ile jeszcze planów tego rodzaju się przyda. */
  #plansWanted(kind: 'M' | Craft, tier: number): number {
    const owned = this.state.plans.get(planKey(kind, tier)) ?? 0
    if (kind !== 'M') return this.lacking(ASTRAL_CRAFTS[kind].makes, tier) && !owned ? 1 : 0
    const chance = PLANES[tier]!.componentChance / 100
    return Math.max(0, Math.ceil(this.lacking('C', tier) / chance) - owned)
  }
  /** Ilu fragmentów brakuje do potrzebnych planów. */
  get fragmentsMissing(): number {
    let missing = 0
    for (const kind of ['M', ...CRAFTS] as const) {
      const { pieces, names } = ASTRAL[kind]
      for (let tier = 0; tier < names.length; tier++) {
        const wanted = this.#plansWanted(kind, tier)
        for (let piece = 0; piece < pieces; piece++) {
          missing += Math.max(0, wanted - (this.state.pieces.get(`${planKey(kind, tier)}/${piece}`) ?? 0))
        }
      }
    }
    return missing
  }
  async #champion(tier: number): Promise<Hero | null> {
    let best: { hero: Hero; chance: number } | null = null
    for (const hero of this.party) {
      const chance = await planeOdds(hero, tier)
      if (chance > (best?.chance ?? 0.9)) best = { hero, chance }
    }
    return best?.hero ?? null
  }
  async #inClanTown(hero: Hero): Promise<boolean> {
    if (hero.me.location === 'altara' || hero.me.location === 'ardulith') return true
    return hero.goTo(hero.me.location === 'forest' ? 'altara' : 'ardulith')
  }
  /** Rozdziela surowce: każdy zatrzymuje, co sam zużyje, a resztę oddaje temu, komu brakuje. */
  async share(): Promise<void> {
    await this.survey()
    const { stocks, demand } = this.state
    for (const giver of this.party) {
      if (!giver.alive || !(await this.#inClanTown(giver))) continue
      for (const taker of this.party) {
        if (taker === giver) continue
        for (const [resource, wanted] of Object.entries(demand.get(taker)!) as [Resource, number][]) {
          const spare = stocks.get(giver)![resource] - (demand.get(giver)![resource] ?? 0)
          const amount = Math.min(spare, wanted - stocks.get(taker)![resource])
          if (amount < 1 || amount < giveable(resource)) continue
          await giver.act('bank.sendResource', { playerId: taker.id, resource, amount, note: '' })
          stocks.get(giver)![resource] -= amount
          stocks.get(taker)![resource] += amount
        }
      }
    }
    await this.survey()
  }

  /** Najbogatszy wspiera pozostałych, żeby każdego było stać na broń i geologów. */
  async poolGold(): Promise<void> {
    const [poor, ...rest] = [...this.party].sort((a, b) => a.me.gold - b.me.gold) as [Hero, ...Hero[]]
    const rich = rest.at(-1)!
    const amount = Math.floor((rich.me.gold - poor.me.gold) / 2)
    if (amount < 500_000 || !(await this.#inClanTown(rich))) return
    await rich.act('bank.deposit', { amount })
    await rich.act('bank.sendGold', { playerId: poor.id, amount, note: 'Na ekwipunek' })
    await poor.look()
  }
  /** Skupuje z magazynu królewskiego brakujące towary, póki są tanie. */
  async buyGoods(): Promise<void> {
    const rows = await db.select().from(schema.warehouseDays).orderBy(desc(schema.warehouseDays.day))
    for (const { resource, price, stock } of rows.slice(0, GOODS_COUNT)) {
      const missing = Math.floor(this.state.missing[resource] ?? 0)
      const buyer = this.party.reduce((rich, hero) => (hero.me.gold > rich.me.gold ? hero : rich))
      const cost = Math.round(price * 2)
      if (cost > (FAIR_PRICE[resource] ?? 0) || !(await this.#inClanTown(buyer))) continue
      const affordable = Math.floor(((buyer.me.gold - POCKET_MONEY) * 0.3) / cost)
      const amount = Math.min(missing, stock, affordable)
      if (amount >= 50) await buyer.attempt('warehouse.buy', { resource, amount })
    }
    await this.survey()
  }
  /** Wiara, która rośnie sama z każdym resetem, daje trwałe punkty umiejętności rzemieślnika. */
  async pray(hero: Hero, kind: Craft): Promise<void> {
    const { skill, target } = MASTERY[kind]
    while (hero.me.faith >= BLESSING_COST && hero.me[skill] < target) {
      if (!(await this.#inClanTown(hero))) return
      if (!(await hero.attempt('temple.strengthen', { blessing: skill }))) return
    }
  }

  // --- zadania -----------------------------------------------------------------------------------
  /** Wysyła geologa po złoże, którego najbardziej brakuje. */
  async sendGeologist(hero: Hero): Promise<void> {
    if (this.state.searches.get(hero) || !hero.alive) return
    const { missing, deposits, searches } = this.state
    let best: { deposit: Deposit; searches: number } | null = null
    for (const deposit of DEPOSITS) {
      const { ore, rarity } = DEPOSIT_RULES[deposit]
      let lacking = missing[ore] ?? 0
      for (const member of this.party) {
        lacking -= deposits.get(member)![deposit]
        const running = searches.get(member)
        if (running?.deposit === deposit) lacking -= (running.reportsLeft * SEARCH_YIELD) / rarity
      }
      const count = (lacking * rarity) / SEARCH_YIELD
      if (count > (best?.searches ?? 0)) best = { deposit, searches: count }
    }
    if (!best) return
    const reports = best.searches > 2 ? 3 : best.searches > 1 ? 2 : 1
    const price = searchPrice(best.deposit, 3, reports)
    const stock = await hero.stock()
    if (hero.me.gold < price.gold + 50_000 || stock.mithril < price.mithril) return
    if (stock.adamantium < price.adamantium || stock.crystal < price.crystal) return
    if (!(await hero.goTo('ardulith'))) return
    await hero.act('gathering.searchDeposits', { deposit: best.deposit, days: 3, reports })
    await this.survey()
  }
  async dig(hero: Hero, budget: number): Promise<void> {
    for (const deposit of DEPOSITS) {
      const available = this.state.deposits.get(hero)![deposit]
      const energy = Math.floor(Math.min(budget, hero.energy))
      if (!available || energy < 1 || !(this.state.missing[DEPOSIT_RULES[deposit].ore] ?? 0)) continue
      if (!(await hero.goTo('ardulith'))) return
      const before = hero.energy
      // Zawał potrafi na kilka dni zamknąć szyb.
      await hero.attempt('gathering.dig', { deposit, amount: energy })
      budget -= before - hero.energy
    }
  }
  async smelt(hero: Hero, budget: number): Promise<void> {
    const [level = 0] = (
      await db.select().from(schema.smelters).where(eq(schema.smelters.playerId, hero.id))
    ).map((row) => row.level)
    const cost = SMELTER_COSTS[level]
    if (cost && hero.me.gold > cost * 3 && (await hero.goTo('ardulith'))) {
      await hero.act('crafting.smelter.upgrade')
    }
    for (const metal of METALS.slice(0, level) as Metal[]) {
      // Trudniejsze stopy czekają, aż hutnik nabierze wprawy i nie będzie marnował rudy.
      if (100 + hero.me.smelting - SMELTING[metal].difficulty < (metal === 'copper' ? 40 : 90)) continue
      const wanted = Math.ceil((this.state.missing[metal] ?? 0) / 0.95)
      const stock = await hero.stock()
      const possible = Math.min(
        ...Object.entries(SMELTING[metal].ores).map(([ore, needed]) =>
          Math.floor(stock[ore as Resource] / needed),
        ),
      )
      const amount = Math.min(wanted, possible, Math.floor(Math.min(budget, hero.energy) / 0.05))
      if (amount < 20 || !(await hero.goTo('ardulith'))) continue
      const before = hero.energy
      await hero.act('crafting.smelter.smelt', { metal, amount })
      budget -= before - hero.energy
    }
  }
  /** Ćwiczy rzemiosło na najprostszych wyrobach, a potem je sprzedaje. */
  async practise(hero: Hero, kind: Craft, budget: number): Promise<void> {
    const { skill, target } = MASTERY[kind]
    const energy = Math.floor(Math.min(budget, hero.energy, (target - hero.me[skill]) * 100))
    if (energy < 5) return
    const stock = await hero.stock()
    const { workshops } = await import('./goods.ts')
    const { town, buy, plan, cheapest } = workshops[kind]
    if (!(await hero.goTo(town))) return
    const owned = await db
      .select({ id: schema.playerCraftPlans.planId })
      .from(schema.playerCraftPlans)
      .where(eq(schema.playerCraftPlans.playerId, hero.id))
    const { id, materials } = await plan()
    if (!owned.some((row) => row.id === id)) await hero.act(buy, { planId: id })
    const resource = { P: 'copper', R: 'illani', Y: 'adamantium' }[kind] as Resource
    const amount = Math.min(energy, Math.floor(stock[resource] / materials))
    if (amount < 5) return
    await cheapest(hero, id, amount)
  }
  async craft(hero: Hero, kind: Craft): Promise<void> {
    const { costs, makes } = ASTRAL_CRAFTS[kind]
    const { workshops } = await import('./goods.ts')
    const { town, craft } = workshops[kind]
    if (hero.me[MASTERY[kind].skill] < MASTERY[kind].target * 0.95) return
    for (let tier = 0; tier < costs.length; tier++) {
      while (this.lacking(makes, tier) && hero.energy >= ASTRAL_ENERGY[tier]!) {
        const { ownerId } = schema.astralPlans
        const plans = await db.select().from(schema.astralPlans).where(eq(ownerId, hero.id))
        const stock = await hero.stock()
        const supplied = Object.entries(costs[tier]!).every(
          ([goods, amount]) => stock[goods as Resource] >= amount,
        )
        if (!supplied || !plans.some((plan) => plan.kind === kind && plan.tier === tier)) break
        if (!(await hero.goTo(town))) return
        await hero.act(craft, { tier })
        await this.survey()
      }
    }
  }
  async prospect(hero: Hero, budget: number): Promise<void> {
    const { missing } = this.state
    const wanted = (['adamantium', 'crystal', 'mithril'] as const).some(
      (mineral) => (missing[mineral] ?? 0) > 100,
    )
    const energy = Math.floor(Math.min(budget, hero.energy))
    if (!wanted || energy < 20 || !(await hero.goTo('mountains'))) return
    await hero.act('gathering.prospect', { amount: energy })
  }
  async chop(hero: Hero, budget: number): Promise<void> {
    const { missing } = this.state
    const kinds = ['pine', 'hazel', 'yew', 'elm'] as const
    const hardest = kinds.findLast((kind) => (missing[kind] ?? 0) > 100)
    const energy = Math.floor(Math.min(budget, hero.energy))
    if (!hardest || energy < 20) return
    const licences = async () => {
      const rows = await db
        .select()
        .from(schema.lumberLicences)
        .where(eq(schema.lumberLicences.playerId, hero.id))
      return rows[0]?.level ?? 0
    }
    while ((await licences()) < 4) {
      if (!(await hero.goTo('altara')) || !(await hero.attempt('crafting.sawmill.buyLicence'))) break
    }
    const kind = kinds[Math.min(kinds.indexOf(hardest), (await licences()) - 1)]
    if (!kind || !(await hero.goTo('forest'))) return
    await hero.attempt('gathering.chopWood', { kind, amount: energy })
    await hero.goTo('altara')
  }
  /** Wędruje po górach: meteoryt, fragmenty planów i mapy skarbów. */
  async wander(hero: Hero, budget: number, lacksMaps = false): Promise<void> {
    const wanted = () => (this.state.missing.meteor ?? 0) > 0 || this.fragmentsMissing > 0 || lacksMaps
    if (!wanted() || budget < 5 || !(await hero.goTo('mountains'))) return
    let left = Math.min(budget, hero.energy)
    while (left >= 1 && hero.energy >= 1) {
      if (hero.me.hp < hero.me.maxHp * 0.5) {
        if (!(await hero.goTo('ardulith')) || !(await hero.heal())) return
        if (!(await hero.goTo('mountains'))) return
      }
      const before = hero.energy
      await hero.act('exploration.expedition.wander', { energy: Math.floor(Math.min(left, 60)) })
      if (hero.me.location !== 'mountains') return
      left -= Math.max(0.5, before - hero.energy)
    }
    await hero.goTo('ardulith')
  }
  /** Uprawia zioła w obu miastach; wizyta co dwa dni trafia w pełnię ich rozkwitu. */
  async farm(hero: Hero): Promise<void> {
    for (const town of hero.me.location === 'ardulith' ? (['ardulith', 'altara'] as const) : FARM_TOWNS) {
      const crops = CROPS[town]
      const needed = HERBS.some((herb) => (this.state.missing[herb] ?? 0) > 0)
      if (!needed || !hero.alive || !(await hero.goTo(town))) return
      for (const field of await fieldsOf(db, hero.id, town)) {
        if (field.age > 15 && hero.energy * 5 >= field.amount)
          await hero.act('gathering.harvest', { fieldId: field.id, amount: field.amount })
      }
      await this.#enlargeFarm(hero, town)
      const farm = await farmOf(db, hero.id, town)
      if (!farm) continue
      const sown = (await fieldsOf(db, hero.id, town)).reduce((sum, { amount }) => sum + amount, 0)
      const [easy, hard] = crops
      const lacking = (herb: (typeof HERBS)[number]) =>
        (this.state.missing[herb] ?? 0) * HERB_RULES[herb].divisor[town]
      const herb = hero.me.herbalism > 200 && lacking(hard) > lacking(easy) ? hard : easy
      const equipped = HERB_RULES[herb].needs.map((kind) => farm[kind])
      const free = Math.min(farm.lands, ...equipped) - sown
      if (free < 1) continue
      const seeds = (await hero.stock())[`${herb}_seeds`]
      if (seeds < free) {
        const herbs = (await hero.stock())[herb]
        const packs = Math.min(
          Math.floor(herbs / 5),
          Math.ceil((free - seeds) * 1.2),
          Math.floor(hero.energy * 5),
        )
        if (packs > 0) await hero.act('gathering.dryHerbs', { herb, amount: packs })
      }
      const amount = Math.min(free, (await hero.stock())[`${herb}_seeds`], Math.floor(hero.energy * 5))
      if (amount > 0) await hero.act('gathering.sowHerbs', { herb, amount })
    }
  }
  async #enlargeFarm(hero: Hero, town: FarmTown): Promise<void> {
    const farm = await farmOf(db, hero.id, town)
    if (!farm) await hero.attempt('gathering.buyLand', { amount: 1 })
    let lands = farm?.lands ?? 1
    const limit = hero.me.herbalism > 400 ? 80 : 30
    while (lands < limit) {
      const { mithril } = await hero.stock()
      let step = Math.min(10, limit - lands)
      const price = (count: number) => 15 * (count * lands + (count * (count - 1)) / 2)
      while (step > 0 && price(step) > mithril * 0.6) step--
      if (!step || !(await hero.attempt('gathering.buyLand', { amount: step }))) break
      lands += step
    }
    const [easy] = CROPS[town]
    const kinds = ['glasshouses', 'irrigation', 'creepers'] as const
    const useful = easy === 'illani' ? kinds.slice(0, 2) : kinds
    for (const kind of useful) {
      const owned = (await farmOf(db, hero.id, town))?.[kind] ?? 0
      const { pine } = await hero.stock()
      const amount = Math.min(lands - owned, Math.floor(pine / 10), Math.floor(hero.me.gold / 5000))
      if (amount > 0) await hero.attempt('gathering.buyFarmEquipment', { kind, amount })
    }
  }
  /** Wyprawy na astralne plany po trofea ich strażników. */
  async visitPlanes(hero: Hero): Promise<void> {
    const { ownerId } = schema.astralPlans
    for (const { kind, tier, amount } of await db
      .select()
      .from(schema.astralPlans)
      .where(eq(ownerId, hero.id))) {
      if (kind !== 'M') continue
      for (let i = 0; i < amount; i++) {
        const { level } = PLANES[tier]!
        if (hero.energy < 3 + level / 5 || !(await hero.heal(0.95)) || !(await hero.goTo('altara'))) return
        if ((await planeOdds(hero, tier)) < 0.8) break
        await hero.act('portal.plane.enter', { tier })
        await hero.act('portal.plane.fight')
      }
    }
  }
  /** Kieruje energię do machiny: klan wkłada w nią najwyżej 1000 punktów dziennie. */
  async power(): Promise<void> {
    await this.survey()
    let left = Math.min(
      ASTRAL_MACHINE.dailyEnergy - this.state.machine.directed,
      ASTRAL_MACHINE.energy - this.state.machine.used - this.state.machine.directed,
    )
    for (const hero of [...this.party].sort((a, b) => b.energy - a.energy)) {
      const energy = Math.floor(Math.min(left, hero.energy))
      if (energy < 1 || !(await this.#inClanTown(hero))) continue
      await hero.act('tribes.astral.buildMachine', { energy })
      left -= energy
    }
  }
  /** Czy gracz może się już mierzyć ze Strażnikiem Skarbu. */
  ready = async (hero: Hero): Promise<boolean> => (await heroOdds(hero)) >= 0.95
}
