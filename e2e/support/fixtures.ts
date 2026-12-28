import '../env.ts'
import type { Player } from '@orodlin/server/core/schema'
import type { Resource } from '@orodlin/shared'
import {
  type Browser,
  type BrowserContext,
  test as base,
  expect,
  type Locator,
  type Page,
} from '@playwright/test'
import { eq } from 'drizzle-orm'
import { BASE_URL } from '../env.ts'

const { db } = await import('@orodlin/server/db/client')
const schema = await import('@orodlin/server/db/schema')
const { createPlayer } = await import('@orodlin/server/core/new-player')
const { issueSession, SESSION_COOKIE } = await import('@orodlin/server/core/session')
const { giveResource, resourcesOf } = await import('@orodlin/server/core/actor')
const { addItem, addPotion } = await import('@orodlin/server/core/inventory')
const { grantRole } = await import('@orodlin/server/core/permissions')
const { runReset } = await import('@orodlin/server/core/resets')
const { getSetting, setSetting } = await import('@orodlin/server/core/settings')
const { forceRolls, pendingRolls } = await import('@orodlin/server/core/rng')
const { FATE } = await import('@orodlin/server/modules/events/hooks')
const { QUESTS } = await import('@orodlin/server/modules/quests/registry')

type NewItem = Parameters<typeof addItem>[2]
type NewPotion = Parameters<typeof addPotion>[2]
type PlayerFields = Partial<typeof schema.players.$inferInsert>

export interface PlayerSetup extends PlayerFields {
  resources?: Partial<Record<Resource, number>>
  /** ID rang nadawanych dodatkowo (1 = Administrator); listę zawiera roles.json. */
  roles?: number[]
  /** Zadania, których postać jeszcze nie spotkała; wszystkie inne ma już za sobą, by nie przerywały testu. */
  quests?: string[]
}
/** Od tylu logowań gra nie zaprasza już do samouczka. */
const EXPERIENCED_LOGINS = 31
/** Rzut na losowe zdarzenia, po którym nic się nie dzieje. */
const QUIET_DAY = 50

export const PASSWORD = 'haslo1'
/** Jeden skrót wystarcza wszystkim postaciom; liczenie Argon2 dla każdej spowalniałoby testy. */
let passwordHash: Promise<string> | undefined
async function sharedHash(): Promise<string> {
  const { hashPassword } = await import('@orodlin/server/core/new-player')
  passwordHash ??= hashPassword(PASSWORD)
  return passwordHash
}

const LETTERS = 'abcdefghijklmnoprstuwz'
/** Niepowtarzalne imię zgodne z zasadami gry (same litery). */
export function uniqueName(prefix = 'Test'): string {
  const random = crypto.getRandomValues(new Uint8Array(12))
  return prefix + [...random].map((n) => LETTERS[n % LETTERS.length]).join('')
}
const randomIp = () => `10.${[...crypto.getRandomValues(new Uint8Array(3))].join('.')}`

/** Postać gracza razem z jej własnym oknem przeglądarki. */
export class Session {
  constructor(
    readonly player: Player,
    readonly page: Page,
    readonly context: BrowserContext,
  ) {}

  get id(): number {
    return this.player.id
  }
  get name(): string {
    return this.player.name
  }
  /** Komunikat o wyniku ostatniej akcji. */
  get flash(): Locator {
    return this.page.getByTestId('flash')
  }
  async goto(path: string): Promise<void> {
    await this.page.goto(path)
  }
  /** Sekcja strony o podanym nagłówku. */
  section(name: string): Locator {
    return this.page.getByRole('region', { name, exact: true })
  }
  /** Klika przycisk i czeka na komunikat; `confirm` zatwierdza też okno potwierdzenia. */
  async act(
    button: string | RegExp | Locator,
    message: string | RegExp,
    options: { confirm?: boolean; within?: Locator } = {},
  ): Promise<void> {
    const target =
      typeof button === 'string' || button instanceof RegExp
        ? (options.within ?? this.page).getByRole('button', {
            name: button,
            exact: typeof button === 'string',
          })
        : button
    // Numer komunikatu odróżnia świeży wynik od pozostałości po poprzedniej akcji. Odczyt jest jednym
    // krokiem, bo stary komunikat może właśnie znikać razem z opuszczaną stroną.
    const previous = await this.flash.evaluateAll(([flash]) => flash?.getAttribute('data-id') ?? null)
    await target.click()
    if (options.confirm) await this.page.getByRole('button', { name: 'Potwierdź' }).click()
    if (previous) await expect(this.flash).not.toHaveAttribute('data-id', previous)
    await expect(this.flash).toContainText(message)
  }
  /** Wybiera gracza w polu z podpowiedziami. */
  async pickPlayer(label: string, player: { name: string; id: number }, within?: Locator): Promise<void> {
    const field = (within ?? this.page).getByRole('combobox', { name: label })
    await field.fill(player.name)
    await this.page.getByRole('option', { name: `${player.name} (${player.id})` }).click()
  }
  /** Aktualny wiersz gracza z bazy. */
  async row(): Promise<Player> {
    const [row] = await db.select().from(schema.players).where(eq(schema.players.id, this.id))
    return row!
  }
  resources() {
    return resourcesOf(db, this.id)
  }
  give(resource: Resource, amount: number) {
    return giveResource(db, this.id, resource, amount)
  }
  giveItem(item: NewItem, options?: Parameters<typeof addItem>[3]) {
    return addItem(db, { ownerId: this.id }, item, options)
  }
  givePotion(potion: NewPotion, amount?: number) {
    return addPotion(db, { ownerId: this.id }, potion, amount)
  }
  /** Zmienia pola gracza w bazie z pominięciem interfejsu. */
  async set(fields: PlayerFields): Promise<void> {
    await db.update(schema.players).set(fields).where(eq(schema.players.id, this.id))
  }
  /** Ustala wyniki kolejnych rzutów kością w akcjach tego gracza. */
  async roll(...values: number[]): Promise<void> {
    const response = await this.page.request.post('/__test/rolls', { data: { playerId: this.id, values } })
    expect(response.ok()).toBe(true)
  }
}

export class Game {
  readonly db = db
  readonly schema = schema
  readonly #contexts: BrowserContext[] = []
  constructor(readonly browser: Browser) {}

  /** Tworzy gotową do gry postać bez otwierania przeglądarki. */
  async createPlayer(setup: PlayerSetup = {}): Promise<Player> {
    const { resources = {}, roles = [], quests = [], ...fields } = setup
    const name = fields.name ?? uniqueName()
    const player = await createPlayer(db, {
      email: `${name.toLowerCase().replaceAll(/[^a-z]/g, '')}@example.test`,
      race: 'human',
      class: 'warrior',
      gender: 'male',
      homeland: 'altara',
      maxEnergy: 7,
      logins: EXPERIENCED_LOGINS,
      ...fields,
      name,
      passwordHash: await sharedHash(),
    })
    for (const [resource, amount] of Object.entries(resources) as [Resource, number][]) {
      await db
        .insert(schema.playerResources)
        .values({ playerId: player.id, resource, amount })
        .onConflictDoUpdate({
          target: [schema.playerResources.playerId, schema.playerResources.resource],
          set: { amount },
        })
    }
    for (const role of roles) await grantRole(db, player.id, role, true)
    const taken = Object.keys(QUESTS).filter((quest) => !quests.includes(quest))
    await db.insert(schema.takenQuests).values(taken.map((quest) => ({ playerId: player.id, quest })))
    return player
  }

  /** Okno przeglądarki gościa, z własnym adresem IP. */
  async guest(): Promise<Page> {
    const context = await this.browser.newContext({ extraHTTPHeaders: { 'x-forwarded-for': randomIp() } })
    this.#contexts.push(context)
    return context.newPage()
  }

  /** Tworzy postać i loguje ją w nowym oknie. */
  async play(setup: PlayerSetup = {}): Promise<Session> {
    return this.enter(await this.createPlayer(setup))
  }

  /** Loguje istniejącą postać w nowym oknie. */
  async enter(player: Player): Promise<Session> {
    const page = await this.guest()
    const context = page.context()
    const token = await issueSession(db, player.id)
    await context.addCookies([
      { name: SESSION_COOKIE, value: token, url: BASE_URL, httpOnly: true, sameSite: 'Lax' },
    ])
    return new Session(player, page, context)
  }

  async mailTo(email: string): Promise<{ subject: string; text: string }[]> {
    const response = await fetch(`${BASE_URL}/__test/outbox?to=${encodeURIComponent(email)}`)
    return response.json() as Promise<{ subject: string; text: string }[]>
  }

  /**
   * Reset świata. Używaj tylko w plikach `*.global.spec.ts`. Losowe zdarzenie nadejdzie tylko wtedy,
   * gdy test poda rzuty, które je sprowadzą; bez nich los daje spokojny dzień.
   */
  async reset(kind: 'small' | 'main', fate: number[] = [QUIET_DAY]): Promise<void> {
    forceRolls(FATE, kind === 'main' ? fate : [])
    await runReset(kind)
    expect(pendingRolls(FATE)).toEqual([])
  }
  getSetting = <K extends Parameters<typeof getSetting>[1]>(key: K) => getSetting(db, key)
  setSetting = <K extends Parameters<typeof setSetting>[1]>(
    key: K,
    value: Parameters<typeof setSetting<K>>[2],
  ) => setSetting(db, key, value)

  async close(): Promise<void> {
    await Promise.all(this.#contexts.map((context) => context.close()))
  }
}

export const test = base.extend<{ game: Game }>({
  game: async ({ browser }, use) => {
    const game = new Game(browser)
    await use(game)
    await game.close()
  },
})
export { expect }
