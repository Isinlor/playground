import '../env.ts'
import { and, eq, or } from 'drizzle-orm'
import { BASE_URL } from '../env.ts'
import type { Craft as _Craft } from './state.ts'
import {
  BASE_PLAYER,
  EMPTY,
  FULL_QUIVER,
  type FullPlayer,
  type HouseState,
  type ItemState,
  type State,
  type WorldEventState,
} from './state.ts'

/** Nowa gra: akcje idą przez publiczne API, a stan jest ustawiany i czytany w Postgresie. */

export const { db: modernDb, sqlClient } = await import('@orodlin/server/db/client')
export const schema = await import('@orodlin/server/db/schema')
const { createPlayer } = await import('@orodlin/server/core/new-player')
const { issueSession, SESSION_COOKIE } = await import('@orodlin/server/core/session')
const { runReset } = await import('@orodlin/server/core/resets')
const { setSetting } = await import('@orodlin/server/core/settings')
const { QUESTS } = await import('@orodlin/server/modules/quests/registry')

const spellIds = new Map((await modernDb.select().from(schema.spells)).map(({ id, name }) => [name, id]))
const planIds = new Map(
  (await modernDb.select().from(schema.craftPlans)).map(({ id, craft, name }) => [`${craft}/${name}`, id]),
)
export const planId = (craft: _Craft, name: string) => {
  const id = planIds.get(`${craft}/${name}`)
  if (!id) throw new Error(`Nieznany plan ${craft}/${name}`)
  return id
}

/** Nowa gra trzyma pełne kołczany i ten napoczęty w osobnych wierszach. */
function quivers(item: ItemState): ItemState[] {
  const { amount = 1, durability } = item
  if (item.type !== 'arrows' || amount === 1 || durability === FULL_QUIVER) return [item]
  return [
    { ...item, amount: amount - 1, durability: FULL_QUIVER },
    { ...item, amount: 1 },
  ]
}

export interface Outcome {
  ok: boolean
  message: string
  data?: unknown
}

export class ModernPlayer {
  id = 0
  #cookie = ''
  constructor(readonly name: string) {}

  // --- żądania ---
  async #request(path: string, init: RequestInit): Promise<Outcome> {
    const response = await fetch(`${BASE_URL}/api/trpc/${path}`, {
      ...init,
      headers: { 'content-type': 'application/json', cookie: this.#cookie, origin: BASE_URL },
    })
    const body = (await response.json()) as {
      result?: { data: { message?: string } }
      error?: { message: string }
    }
    if (response.status >= 500) throw new Error(`${path}: ${body.error?.message} (${response.status})`)
    if (body.error) return { ok: false, message: body.error.message }
    return { ok: true, message: body.result?.data?.message ?? '', data: body.result?.data }
  }
  act(path: string, input: unknown = {}): Promise<Outcome> {
    return this.#request(path, { method: 'POST', body: JSON.stringify(input) })
  }
  ask(path: string, input?: unknown): Promise<Outcome> {
    const query = input === undefined ? '' : `?input=${encodeURIComponent(JSON.stringify(input))}`
    return this.#request(path + query, { method: 'GET' })
  }

  /** Numer przedmiotu gracza o tej nazwie. */
  async itemId(name: string): Promise<number> {
    const { items } = schema
    const [row] = await modernDb
      .select({ id: items.id })
      .from(items)
      .where(and(eq(items.ownerId, this.id), eq(items.name, name)))
      .orderBy(items.id)
      .limit(1)
    return row?.id ?? 0
  }

  /** Numer pierwszego obsianego pola gracza. */
  async fieldId(): Promise<number> {
    const { farmFields } = schema
    const [row] = await modernDb
      .select({ id: farmFields.id })
      .from(farmFields)
      .where(eq(farmFields.playerId, this.id))
      .orderBy(farmFields.id)
      .limit(1)
    return row?.id ?? 0
  }

  // --- stan ---
  async create(): Promise<void> {
    const email = `${this.name.toLowerCase().replaceAll(/[^a-z0-9]/g, '')}@example.test`
    await modernDb.delete(schema.players).where(eq(schema.players.email, email))
    const player = await createPlayer(modernDb, {
      name: this.name,
      email,
      passwordHash: 'x',
      ...BASE_PLAYER,
      logins: 50,
    })
    this.id = player.id
    await modernDb
      .insert(schema.takenQuests)
      .values(Object.keys(QUESTS).map((quest) => ({ playerId: this.id, quest })))
    await this.login()
    await this.put({ ...EMPTY, player: { ...BASE_PLAYER } })
  }
  /** Zaczyna nową sesję, np. gdy akcja wylogowała gracza. */
  async login(): Promise<void> {
    this.#cookie = `${SESSION_COOKIE}=${await issueSession(modernDb, this.id)}`
  }
  async put(state: State): Promise<void> {
    const { id } = this
    const player: FullPlayer = { ...BASE_PLAYER, ...state.player }
    await modernDb.transaction(async (tx) => {
      await tx
        .update(schema.players)
        .set({ ...player, blessing: player.blessing as never, immune: false })
        .where(eq(schema.players.id, id))
      for (const [table, owner] of [
        [schema.items, schema.items.ownerId],
        [schema.potions, schema.potions.ownerId],
        [schema.playerSpells, schema.playerSpells.playerId],
        [schema.playerCraftPlans, schema.playerCraftPlans.playerId],
        [schema.unfinishedWorks, schema.unfinishedWorks.playerId],
        [schema.smelters, schema.smelters.playerId],
        [schema.lumberLicences, schema.lumberLicences.playerId],
        [schema.mineDeposits, schema.mineDeposits.playerId],
        [schema.mineSearches, schema.mineSearches.playerId],
        [schema.farms, schema.farms.playerId],
        [schema.trainedStats, schema.trainedStats.playerId],
        [schema.astralPieces, schema.astralPieces.ownerId],
        [schema.astralPlans, schema.astralPlans.ownerId],
        [schema.playerResources, schema.playerResources.playerId],
        [schema.encounters, schema.encounters.playerId],
        [schema.jailSentences, schema.jailSentences.playerId],
        [schema.logEntries, schema.logEntries.playerId],
        [schema.houses, schema.houses.ownerId],
        [schema.resourceOffers, schema.resourceOffers.ownerId],
        [schema.astralOffers, schema.astralOffers.ownerId],
        [schema.bankDeposits, schema.bankDeposits.playerId],
        [schema.bankSafes, schema.bankSafes.playerId],
        [schema.cores, schema.cores.ownerId],
        [schema.valars, schema.valars.playerId],
      ] as const) {
        await tx.delete(table).where(eq(owner, id))
      }
      const some = <T>(rows: T[]) => (rows.length ? rows : null)
      const resources = Object.entries(state.resources).filter(([, amount]) => amount)
      const add = async (table: never, rows: unknown[]) => {
        if (some(rows)) await tx.insert(table).values(rows as never)
      }
      await add(
        schema.playerResources as never,
        resources.map(([resource, amount]) => ({ playerId: id, resource, amount })),
      )
      await add(
        schema.items as never,
        state.items.flatMap(quivers).map(({ poisonKind, ...item }) => ({
          ownerId: id,
          durability: 1,
          maxDurability: item.durability ?? 1,
          value: 1,
          ...item,
          poisonKind: poisonKind ?? null,
        })),
      )
      await add(
        schema.potions as never,
        state.potions.map((potion) => ({ ownerId: id, ...potion })),
      )
      await add(
        schema.playerSpells as never,
        state.spells.map(({ name, equipped }) => ({
          playerId: id,
          spellId: spellIds.get(name),
          equipped: !!equipped,
        })),
      )
      await add(
        schema.playerCraftPlans as never,
        state.plans.map(({ craft, name }) => ({ playerId: id, planId: planId(craft, name) })),
      )
      await add(
        schema.unfinishedWorks as never,
        state.works.map(({ craft, plan, variant, used, needed }) => ({
          playerId: id,
          craft,
          planId: planId(craft, plan),
          variant,
          energyUsed: used,
          energyNeeded: needed,
        })),
      )
      if (state.smelter) await tx.insert(schema.smelters).values({ playerId: id, level: state.smelter })
      if (state.licence) await tx.insert(schema.lumberLicences).values({ playerId: id, level: state.licence })
      await add(
        schema.mineDeposits as never,
        Object.entries(state.deposits).map(([deposit, amount]) => ({ playerId: id, deposit, amount })),
      )
      if (state.search) await tx.insert(schema.mineSearches).values({ playerId: id, ...state.search })
      await add(
        schema.farms as never,
        state.farms.map((farm) => ({ playerId: id, ...farm })),
      )
      await add(
        schema.farmFields as never,
        state.fields.map(({ rich = 0, ...field }) => ({ playerId: id, richFields: rich, ...field })),
      )
      await add(
        schema.trainedStats as never,
        Object.entries(state.trained).map(([stat, amount]) => ({ playerId: id, stat, amount })),
      )
      await add(
        schema.astralPieces as never,
        state.pieces.map((piece) => ({ ownerId: id, ...piece })),
      )
      await add(
        schema.astralPlans as never,
        state.astralPlans.map((plan) => ({ ownerId: id, ...plan })),
      )
      await add(
        schema.houses as never,
        state.houses.map((house) => ({ ownerId: id, name: 'Zacisze', ...house })),
      )
      await add(
        schema.resourceOffers as never,
        state.resourceOffers.map((offer) => ({ ownerId: id, ...offer })),
      )
      await add(
        schema.astralOffers as never,
        state.astralOffers.map((offer) => ({ ownerId: id, ...offer })),
      )
      await add(
        schema.bankDeposits as never,
        state.bankDeposits.map((deposit) => ({ playerId: id, ...deposit })),
      )
      if (state.bankSafe) await tx.insert(schema.bankSafes).values({ playerId: id, level: state.bankSafe })
      await add(
        schema.cores as never,
        state.cores.map((core) => ({ ownerId: id, ...core })),
      )
      if (state.valars) await tx.insert(schema.valars).values({ playerId: id, balance: state.valars })
    })
  }
  async take(): Promise<State> {
    const { id } = this
    const planNames = new Map(
      [...planIds].map(([key, plan]) => [plan, key.split(/\/(.*)/s) as [_Craft, string]]),
    )
    const spellNames = new Map([...spellIds].map(([name, spell]) => [spell, name]))
    const mine = <T extends { playerId: unknown }>(table: T) => eq(table.playerId as never, id)
    const db = modernDb
    const [
      [row],
      resources,
      items,
      potions,
      spells,
      plans,
      works,
      [smelter],
      [licence],
      deposits,
      [search],
      farms,
      fields,
      trained,
      pieces,
      astralPlans,
      houses,
      resourceOffers,
      astralOffers,
      bankDeposits,
      [safe],
      cores,
      [valars],
    ] = await Promise.all([
      db.select().from(schema.players).where(eq(schema.players.id, id)),
      db.select().from(schema.playerResources).where(mine(schema.playerResources)),
      db.select().from(schema.items).where(eq(schema.items.ownerId, id)),
      db.select().from(schema.potions).where(eq(schema.potions.ownerId, id)),
      db.select().from(schema.playerSpells).where(mine(schema.playerSpells)),
      db.select().from(schema.playerCraftPlans).where(mine(schema.playerCraftPlans)),
      db.select().from(schema.unfinishedWorks).where(mine(schema.unfinishedWorks)),
      db.select().from(schema.smelters).where(mine(schema.smelters)),
      db.select().from(schema.lumberLicences).where(mine(schema.lumberLicences)),
      db.select().from(schema.mineDeposits).where(mine(schema.mineDeposits)),
      db.select().from(schema.mineSearches).where(mine(schema.mineSearches)),
      db.select().from(schema.farms).where(mine(schema.farms)),
      db.select().from(schema.farmFields).where(mine(schema.farmFields)),
      db.select().from(schema.trainedStats).where(mine(schema.trainedStats)),
      db
        .select()
        .from(schema.astralPieces)
        .where(or(eq(schema.astralPieces.ownerId, id))),
      db.select().from(schema.astralPlans).where(eq(schema.astralPlans.ownerId, id)),
      db.select().from(schema.houses).where(eq(schema.houses.ownerId, id)),
      db.select().from(schema.resourceOffers).where(eq(schema.resourceOffers.ownerId, id)),
      db.select().from(schema.astralOffers).where(eq(schema.astralOffers.ownerId, id)),
      db.select().from(schema.bankDeposits).where(mine(schema.bankDeposits)),
      db.select().from(schema.bankSafes).where(mine(schema.bankSafes)),
      db.select().from(schema.cores).where(eq(schema.cores.ownerId, id)),
      db.select().from(schema.valars).where(mine(schema.valars)),
    ])
    const player = Object.fromEntries(
      Object.keys(BASE_PLAYER).map((key) => [key, row![key as keyof typeof row]]),
    ) as unknown as State['player']
    return {
      player,
      resources: Object.fromEntries(resources.map(({ resource, amount }) => [resource, amount])),
      items: items as State['items'],
      potions,
      spells: spells.map(({ spellId, equipped }) => ({ name: spellNames.get(spellId)!, equipped })),
      plans: plans.map((plan) => {
        const [craft, name] = planNames.get(plan.planId)!
        return { craft, name }
      }),
      works: works.map((work) => ({
        craft: work.craft,
        plan: planNames.get(work.planId)![1],
        variant: work.variant,
        used: work.energyUsed,
        needed: work.energyNeeded,
      })),
      smelter: smelter?.level ?? 0,
      licence: licence?.level ?? 0,
      deposits: Object.fromEntries(deposits.map(({ deposit, amount }) => [deposit, amount])),
      search: search ?? null,
      farms: farms.map(({ playerId: _, ...farm }) => farm),
      fields: fields.map(({ richFields, ...field }) => ({ ...field, rich: richFields })),
      trained: Object.fromEntries(trained.map(({ stat, amount }) => [stat, amount])),
      pieces,
      astralPlans,
      houses: houses.map(
        ({ id: _, ownerId: __, lodgerId: ___, name: ____, ...house }) => house as HouseState,
      ),
      resourceOffers,
      astralOffers,
      bankDeposits: bankDeposits.map(({ amount, interest, resetsLeft }) => ({
        amount,
        interest,
        resetsLeft,
      })),
      bankSafe: safe?.level ?? 0,
      cores: cores.map(({ id: _, ownerId: __, name: ___, ...core }) => core),
      valars: valars?.balance ?? 0,
    }
  }
}
// --- świat -----------------------------------------------------------------------------------------
/** Po resecie wraca pierwszy dzień ery, żeby ceny w scenariuszach nie zależały od liczby resetów, chyba że `keepDay`. */
export async function modernReset(kind: 'small' | 'main', { keepDay = false } = {}): Promise<void> {
  await runReset(kind)
  if (!keepDay) await setSetting(modernDb, 'day', 1)
}
/** Kończy trwające zdarzenia świata i zaczyna podane. */
export async function setModernEvents(events: WorldEventState[]): Promise<void> {
  const { worldEvents } = schema
  await modernDb.delete(worldEvents)
  for (const { name, main = 0, after = 0, detail = null } of events) {
    // Czy zdarzenie jest dobre, ma znaczenie tylko dla plotek karczmarza.
    await modernDb
      .insert(worldEvents)
      .values({ name, good: true, mainResets: main, afterResets: after, detail })
  }
}
