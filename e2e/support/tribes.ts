import type { Player, Tribe } from '@orodlin/server/core/schema'
import {
  ALL_TRIBE_GRANTS,
  STARTING_TRIBE_BUILDINGS,
  type TribeBuildingType,
  type TribeGrants,
} from '@orodlin/shared'
import { and, eq } from 'drizzle-orm'
import { type Game, type PlayerSetup, type Session, uniqueName } from './fixtures.ts'

const { giveToTribe, tribeStock } = await import('@orodlin/server/modules/tribes/service')
type Goods = Parameters<typeof giveToTribe>[2]

const TAG_LETTERS = 'abcdefghijklmnoprstuwyz0123456789'
export const uniqueTag = (): string =>
  [...crypto.getRandomValues(new Uint8Array(4))].map((n) => TAG_LETTERS[n % TAG_LETTERS.length]).join('')

/** Klan założony wprost w bazie, razem z oknem przeglądarki jego przywódcy. */
export class Clan {
  constructor(
    readonly game: Game,
    readonly tribe: Tribe,
    readonly leader: Session,
  ) {}

  get id(): number {
    return this.tribe.id
  }
  get name(): string {
    return this.tribe.name
  }
  async row(): Promise<Tribe> {
    const { tribes } = this.game.schema
    const [row] = await this.game.db.select().from(tribes).where(eq(tribes.id, this.id))
    return row!
  }
  async set(fields: Partial<typeof this.game.schema.tribes.$inferInsert>): Promise<void> {
    const { tribes } = this.game.schema
    await this.game.db.update(tribes).set(fields).where(eq(tribes.id, this.id))
  }
  stock() {
    return tribeStock(this.game.db, this.id)
  }
  give(goods: Goods, amount: number) {
    return giveToTribe(this.game.db, this.id, goods, amount)
  }
  async build(...types: (TribeBuildingType | [TribeBuildingType, number])[]): Promise<void> {
    await this.game.db.insert(this.game.schema.tribeBuildings).values(
      types.map((entry) => {
        const [type, amount] = typeof entry === 'string' ? [entry, 1] : entry
        return { tribeId: this.id, type, amount, finished: true }
      }),
    )
  }
  async addRank(name: string, permissions: TribeGrants): Promise<number> {
    const [rank] = await this.game.db
      .insert(this.game.schema.tribeRanks)
      .values({ tribeId: this.id, name, permissions })
      .returning()
    return rank!.id
  }
  /** Dopisuje nową postać do klanu; `grants` daje jej własną rangę. */
  async enlist(setup: PlayerSetup = {}, grants?: TribeGrants): Promise<Player> {
    const player = await this.game.createPlayer(setup)
    const rankId = grants ? await this.addRank('Pomocnik', grants) : null
    await this.game.db
      .insert(this.game.schema.tribeMembers)
      .values({ playerId: player.id, tribeId: this.id, rankId, active: true })
    return player
  }
  /** Jak `enlist`, ale z otwartym oknem przeglądarki. */
  async join(setup: PlayerSetup = {}, grants?: TribeGrants): Promise<Session> {
    return this.game.enter(await this.enlist(setup, grants))
  }
}

export interface ClanSetup extends Partial<Tribe> {
  leader?: PlayerSetup
  buildings?: (TribeBuildingType | [TribeBuildingType, number])[]
  goods?: Partial<Record<Goods, number>>
}

export async function foundClan(game: Game, setup: ClanSetup = {}): Promise<Clan> {
  const { leader: leaderSetup, buildings = [], goods = {}, ...fields } = setup
  const { db, schema } = game
  const leader = await game.play(leaderSetup)
  const [tribe] = await db
    .insert(schema.tribes)
    .values({ name: uniqueName('Klan'), tag: uniqueTag(), ...fields, ownerId: leader.id })
    .returning()
  const clan = new Clan(game, tribe!, leader)
  await clan.build(...STARTING_TRIBE_BUILDINGS, ...buildings)
  const rankId = await clan.addRank('Założyciel', ALL_TRIBE_GRANTS)
  await db.insert(schema.tribeMembers).values({ playerId: leader.id, tribeId: clan.id, rankId, active: true })
  for (const [kind, amount] of Object.entries(goods)) await clan.give(kind as Goods, amount)
  return clan
}

export async function membershipOf(game: Game, playerId: number) {
  const { tribeMembers } = game.schema
  const [row] = await game.db.select().from(tribeMembers).where(eq(tribeMembers.playerId, playerId))
  return row ?? null
}

/** Wpisy w dzienniku gracza, od najnowszego, sklejone w jeden tekst. */
export async function journalOf(game: Game, playerId: number, category?: string): Promise<string> {
  const { logEntries } = game.schema
  const rows = await game.db
    .select({ body: logEntries.body })
    .from(logEntries)
    .where(
      and(
        eq(logEntries.playerId, playerId),
        category ? eq(logEntries.category, category as never) : undefined,
      ),
    )
  return rows.map((row) => row.body).join('\n')
}

/** Wybiera w polu listy opcję, której tekst pasuje do wzorca. */
export async function choose(
  session: Session,
  label: string | RegExp,
  option: RegExp,
  within = session.page.getByRole('main'),
) {
  const select = within.getByLabel(label, { exact: true })
  await select.selectOption(
    await select
      .locator('option')
      .filter({ hasText: option })
      .first()
      .getAttribute('value')
      .then((value) => value ?? ''),
  )
}
