import {
  applyExperience,
  isTown,
  type LogCategory,
  mysqlRound,
  phpRound,
  plural,
  RESOURCE_LABELS,
  type Resource,
  type Skill,
  type Stat,
} from '@orodlin/shared'
import { and, eq, getTableColumns, inArray, sql } from 'drizzle-orm'
import type { Executor, Tx } from '../db/client.ts'
import { playerTopic, publish } from './bus.ts'
import { fail, must } from './errors.ts'
import { addLog } from './log.ts'
import {
  DEFAULT_PREFERENCES,
  type Player,
  playerResources,
  players,
  tribeBuildings,
  tribeMembers,
} from './schema.ts'

/** Walka i cechy mają w oryginalnej bazie trzy miejsca po przecinku, a te umiejętności dwa. */
const COARSE_SKILLS: ReadonlySet<Skill | Stat> = new Set([
  'smithing',
  'fletching',
  'jewelling',
  'alchemy',
  'mining',
  'lumberjacking',
  'herbalism',
  'breeding',
  'leadership',
])

type PlayerPatch = Partial<typeof players.$inferInsert>

/**
 * Gracz wczytany z blokadą wiersza (`SELECT … FOR UPDATE`). Dopóki trwa transakcja,
 * nikt inny nie zmieni jego złota, energii ani surowców, więc „sprawdź, potem
 * odejmij” jest bezpieczne nawet przy podwójnym kliknięciu.
 */
export class Actor {
  constructor(
    readonly tx: Tx,
    public row: Player,
  ) {}

  get id(): number {
    return this.row.id
  }
  get name(): string {
    return this.row.name
  }
  get alive(): boolean {
    return this.row.hp > 0
  }
  get inTown(): boolean {
    return isTown(this.row.location)
  }
  get preferences() {
    return { ...DEFAULT_PREFERENCES, ...this.row.preferences }
  }
  get isFemale(): boolean {
    return this.row.gender === 'female'
  }
  /** Forma zależna od płci: actor.gendered('zrobiłeś', 'zrobiłaś'). */
  gendered(male: string, female: string): string {
    return this.isFemale ? female : male
  }

  async update(patch: PlayerPatch): Promise<void> {
    if (!Object.keys(patch).length) return
    const [row] = await this.tx.update(players).set(patch).where(eq(players.id, this.id)).returning()
    this.row = must(row)
    await publish(this.tx, playerTopic(this.id), 'me')
  }

  log(body: string, category?: LogCategory): Promise<void> {
    return addLog(this.tx, this.id, body, category)
  }

  // --- złoto -----------------------------------------------------------------
  async pay(gold: number, message = 'Nie masz tyle złota przy sobie.'): Promise<void> {
    if (gold < 0) throw new Error('pay: ujemna kwota')
    if (this.row.gold < gold) fail(message)
    await this.update({ gold: this.row.gold - gold })
  }
  async earn(gold: number): Promise<void> {
    if (gold < 0) throw new Error('earn: ujemna kwota')
    await this.update({ gold: this.row.gold + gold })
  }
  async payFromBank(gold: number, message = 'Nie masz tyle złota w skarbcu.'): Promise<void> {
    if (this.row.bank < gold) fail(message)
    await this.update({ bank: this.row.bank - gold })
  }
  async earnToBank(gold: number): Promise<void> {
    await this.update({ bank: this.row.bank + gold })
  }

  // --- energia, zdrowie --------------------------------------------------------
  async spendEnergy(energy: number, message = 'Nie masz tyle energii.'): Promise<void> {
    if (energy < 0) throw new Error('spendEnergy: ujemna wartość')
    // Zaokrąglenie usuwa błędy zmiennoprzecinkowe (0.1 + 0.2).
    const left = Math.round((this.row.energy - energy) * 100) / 100
    if (left < 0) fail(message)
    await this.update({ energy: left })
  }
  requireAlive(message = 'Nie możesz tego zrobić, ponieważ jesteś martwy!'): void {
    if (!this.alive) fail(message)
  }
  async damage(points: number): Promise<void> {
    await this.update({ hp: Math.max(0, Math.round(this.row.hp - points)) })
  }

  // --- rozwój ------------------------------------------------------------------
  async raise(key: Skill | Stat, by: number): Promise<void> {
    if (by <= 0) return
    const raised = this.row[key] + phpRound(by, 3)
    await this.update({ [key]: mysqlRound(raised, COARSE_SKILLS.has(key) ? 2 : 3) })
  }
  /**
   * Dodaje doświadczenie i ewentualne poziomy. Zwraca gotowy opis awansu
   * (pusty, gdy gracz nie awansował).
   */
  async gainExp(exp: number): Promise<string> {
    if (exp <= 0) return ''
    const next = applyExperience(this.row, exp)
    await this.update({
      exp: phpRound(next.exp),
      level: next.level,
      ap: this.row.ap + next.ap,
      maxHp: this.row.maxHp + next.maxHp,
      maxEnergy: Math.round((this.row.maxEnergy + next.maxEnergy) * 100) / 100,
    })
    if (!next.levels) return ''
    return (
      `Awansujesz o ${next.levels} ${plural(next.levels, 'poziom', 'poziomy', 'poziomów')}: ` +
      `${next.ap} AP, ${next.maxHp} punktów życia, ${next.maxEnergy} energii.`
    )
  }

  // --- surowce -----------------------------------------------------------------
  async resources(): Promise<Record<Resource, number>> {
    return resourcesOf(this.tx, this.id)
  }
  async amountOf(resource: Resource): Promise<number> {
    const [row] = await this.tx
      .select({ amount: playerResources.amount })
      .from(playerResources)
      .where(and(eq(playerResources.playerId, this.id), eq(playerResources.resource, resource)))
    return row?.amount ?? 0
  }
  give(resource: Resource, amount: number): Promise<void> {
    return giveResource(this.tx, this.id, resource, amount)
  }
  async take(resource: Resource, amount: number, message?: string): Promise<void> {
    if (amount <= 0) return
    const rows = await this.tx
      .update(playerResources)
      .set({ amount: sql`${playerResources.amount} - ${amount}` })
      .where(
        and(
          eq(playerResources.playerId, this.id),
          eq(playerResources.resource, resource),
          sql`${playerResources.amount} >= ${amount}`,
        ),
      )
      .returning()
    if (!rows.length) fail(message ?? `Nie masz tyle surowca: ${RESOURCE_LABELS[resource]}.`)
    await publish(this.tx, playerTopic(this.id), 'me')
  }

  // --- klan --------------------------------------------------------------------
  async tribeId(): Promise<number | null> {
    return tribeOf(this.tx, this.id)
  }
  async tribeHas(building: string): Promise<boolean> {
    const tribeId = await this.tribeId()
    return tribeId !== null && tribeHasBuilding(this.tx, tribeId, building)
  }
}

export async function resourcesOf(tx: Executor, playerId: number): Promise<Record<Resource, number>> {
  const rows = await tx.select().from(playerResources).where(eq(playerResources.playerId, playerId))
  const all = Object.fromEntries(Object.keys(RESOURCE_LABELS).map((r) => [r, 0])) as Record<Resource, number>
  for (const row of rows) all[row.resource] = row.amount
  return all
}

/** Dodaje surowiec dowolnemu graczowi (np. sprzedawcy na rynku) bez wczytywania go. */
export async function giveResource(tx: Executor, playerId: number, resource: Resource, amount: number) {
  if (amount <= 0) return
  await tx
    .insert(playerResources)
    .values({ playerId, resource, amount: Math.floor(amount) })
    .onConflictDoUpdate({
      target: [playerResources.playerId, playerResources.resource],
      set: { amount: sql`${playerResources.amount} + excluded.amount` },
    })
  await publish(tx, playerTopic(playerId), 'me')
}

/** Dodaje złoto graczowi, który nie bierze bezpośredniego udziału w akcji. */
export async function giveGold(tx: Executor, playerId: number, gold: number, to: 'gold' | 'bank' = 'bank') {
  if (gold <= 0) return
  const column = getTableColumns(players)[to]
  await tx
    .update(players)
    .set({ [to]: sql`${column} + ${gold}` })
    .where(eq(players.id, playerId))
  await publish(tx, playerTopic(playerId), 'me')
}

export async function tribeOf(tx: Executor, playerId: number): Promise<number | null> {
  const [row] = await tx
    .select({ tribeId: tribeMembers.tribeId })
    .from(tribeMembers)
    .where(and(eq(tribeMembers.playerId, playerId), eq(tribeMembers.active, true)))
  return row?.tribeId ?? null
}
/** Czy klan ma ukończony budynek; zniżkę u uzdrowiciela daje już sam plac budowy lecznicy. */
export async function tribeHasBuilding(tx: Executor, tribeId: number, type: string): Promise<boolean> {
  const [row] = await tx
    .select({ type: tribeBuildings.type })
    .from(tribeBuildings)
    .where(
      and(
        eq(tribeBuildings.tribeId, tribeId),
        eq(tribeBuildings.type, type),
        type === 'feldsher' ? undefined : eq(tribeBuildings.finished, true),
      ),
    )
  return row !== undefined
}

/** Wczytuje innego gracza z blokadą (np. przeciwnika lub odbiorcę przelewu). */
export async function lockPlayer(
  tx: Tx,
  playerId: number,
  message = 'Nie ma takiego gracza.',
): Promise<Actor> {
  const [row] = await tx.select().from(players).where(eq(players.id, playerId)).for('update')
  return new Actor(tx, must(row, message))
}

/** Blokuje kilku graczy w stałej kolejności, co zapobiega zakleszczeniom. */
export async function lockPlayers(tx: Tx, ids: number[]): Promise<Map<number, Actor>> {
  if (!ids.length) return new Map()
  const rows = await tx
    .select()
    .from(players)
    .where(inArray(players.id, ids))
    .orderBy(players.id)
    .for('update')
  return new Map(rows.map((row) => [row.id, new Actor(tx, row)]))
}
