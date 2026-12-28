import '../env.ts'
import type { Encounter } from '@orodlin/server/core/world'
import type { Player } from '@orodlin/server/db/schema'
import type { Recruit } from '@orodlin/server/modules/combat/engine'
import type { TurnFight } from '@orodlin/server/modules/combat/turn-fight'
import type { CharacterClass, Deity, Gender, Location, Race, Resource, Stat } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { BASE_URL } from '../env.ts'
import type { Style } from './tactics.ts'

export const { db, sqlClient } = await import('@orodlin/server/db/client')
export const schema = await import('@orodlin/server/db/schema')
const { resourcesOf } = await import('@orodlin/server/core/actor')
const { getEncounter } = await import('@orodlin/server/core/world')
const { equippedItems } = await import('@orodlin/server/core/bonuses')
const { recruit } = await import('@orodlin/server/modules/combat/fighter')
const { nextMove } = await import('./tactics.ts')
const { isTown } = await import('@orodlin/shared')

export interface Profile {
  name: string
  class: CharacterClass
  race: Race
  gender: Gender
  deity: Deity
  style: Style
  /** Docelowe proporcje cech. */
  shares: Partial<Record<Stat, number>>
}
export interface Result {
  message: string
  tone?: 'success' | 'info' | 'danger'
  goto?: string
  summary?: string[]
}
/** Odmowa gry: warunek akcji nie jest spełniony. */
export class Refusal extends Error {}

const PASSWORD = 'haslo1'

/** Gracz sterowany programem. Działa wyłącznie przez publiczne API gry; z bazy tylko czyta. */
export class Hero {
  me!: Player
  #cookie = ''
  /** Energia zużyta na poszczególne akcje. */
  readonly spent = new Map<string, number>()
  readonly deaths: string[] = []
  calls = 0
  /** Rodzaje strzał, z których gracz już brał kołczan w trwającej walce. */
  readonly #emptied = new Set<string>()

  constructor(readonly profile: Profile) {}

  get id(): number {
    return this.me.id
  }
  get alive(): boolean {
    return this.me.hp > 0
  }
  get energy(): number {
    return this.me.energy
  }

  // --- API ---------------------------------------------------------------------------------------
  async #request(path: string, init: RequestInit): Promise<{ data: unknown; response: Response }> {
    this.calls++
    const response = await fetch(`${BASE_URL}/api/trpc/${path}`, {
      ...init,
      headers: { 'content-type': 'application/json', cookie: this.#cookie, origin: BASE_URL },
    })
    const body = (await response.json()) as { result?: { data: unknown }; error?: { message: string } }
    if (!body.error) return { data: body.result?.data, response }
    if (response.status >= 500) throw new Error(`${path}: ${body.error.message} (${response.status})`)
    throw new Refusal(`${path}: ${body.error.message}`)
  }
  async ask<T>(path: string, input?: unknown): Promise<T> {
    const query = input === undefined ? '' : `?input=${encodeURIComponent(JSON.stringify(input))}`
    return (await this.#request(path + query, { method: 'GET' })).data as T
  }
  /** Pojedyncza akcja bez sprzątania po tym, co z niej wynikło. */
  async raw(path: string, input?: unknown): Promise<Result> {
    const before = this.me?.energy ?? 0
    const { data, response } = await this.#request(path, {
      method: 'POST',
      body: JSON.stringify(input ?? {}),
    })
    const [cookie] = response.headers.getSetCookie()
    if (cookie) this.#cookie = cookie.split(';')[0]!
    if (this.me) {
      await this.look()
      const used = before - this.me.energy
      if (used > 0) this.spent.set(path, (this.spent.get(path) ?? 0) + used)
    }
    return data as Result
  }
  /** Akcja, po której gracz kończy wszystkie przygody, jakie go przy tym spotkały. */
  async act(path: string, input?: unknown): Promise<Result> {
    const result = await this.raw(path, input)
    if (!this.alive) this.deaths.push(`${path} (poziom ${this.me.level}): ${result.message.slice(0, 160)}`)
    await this.settle()
    return result
  }
  /** Akcja, która może się nie udać z powodów opisanych w regułach gry. */
  async attempt(path: string, input?: unknown): Promise<Result | null> {
    try {
      return await this.act(path, input)
    } catch (error) {
      if (error instanceof Refusal) return null
      throw error
    }
  }

  // --- stan --------------------------------------------------------------------------------------
  async look(): Promise<Player> {
    const [row] = await db.select().from(schema.players).where(eq(schema.players.id, this.me.id))
    this.me = row!
    return row!
  }
  stock(): Promise<Record<Resource, number>> {
    return resourcesOf(db, this.id)
  }
  items() {
    return db.select().from(schema.items).where(eq(schema.items.ownerId, this.id))
  }
  worn() {
    return equippedItems(db, this.id)
  }
  recruit(): Promise<Recruit> {
    return recruit(db, this.me)
  }
  encounter(): Promise<Encounter | null> {
    return getEncounter(db, this.id)
  }

  // --- początek gry ------------------------------------------------------------------------------
  get email(): string {
    return `${this.profile.class}@example.com`
  }
  async register(): Promise<void> {
    const { name } = this.profile
    await this.raw('auth.register', { name, email: this.email, password: PASSWORD, rules: true })
  }
  async login(): Promise<void> {
    await this.raw('auth.login', { email: this.email, password: PASSWORD })
    const [row] = await db.select().from(schema.players).where(eq(schema.players.email, this.email))
    this.me = row!
  }
  async createCharacter(): Promise<void> {
    const { race, gender, deity } = this.profile
    if (!this.me.gender) await this.raw('character.chooseGender', { gender })
    await this.raw('character.chooseRace', { race })
    await this.raw('character.chooseClass', { class: this.profile.class })
    await this.raw('character.chooseDeity', { deity })
    await this.raw('character.chooseHomeland', { homeland: 'altara' })
    await this.settle()
  }

  // --- przygody po drodze ------------------------------------------------------------------------
  /** Kończy zadania, spotkania i walki, aż gracz znów może robić, co chce. */
  async settle(): Promise<void> {
    for (let step = 0; step < 5000; step++) {
      const encounter = await this.encounter()
      if (!encounter) return
      switch (encounter.kind) {
        case 'quest':
          await this.raw('quests.forfeit').catch(ignoreRefusal)
          await this.raw('quests.leave').catch(ignoreRefusal)
          break
        case 'meeting':
          await this.raw('exploration.meeting.quickFight')
          break
        case 'bridge':
          await this.raw('exploration.bridge.decline')
          break
        case 'fight':
          await this.fightOn(encounter)
          break
        default:
          return
      }
    }
    throw new Error(`${this.profile.name}: przygoda bez końca`)
  }
  /** Jedna decyzja w walce turowej albo zamknięcie zakończonej walki. */
  async fightOn(encounter: Encounter): Promise<Result> {
    const fight = encounter.state as TurnFight
    if (fight.result) {
      this.#emptied.clear()
      return this.raw('combat.fight.leave')
    }
    const action = await nextMove(this.me, this.profile.style, fight, this.#emptied)
    return this.raw('combat.fight.act', { action })
  }
  // --- drobne sprawy -----------------------------------------------------------------------------
  /** Dba o życie: wskrzeszenie albo leczenie, jeśli gracza na to stać. Zwraca, czy może działać. */
  async heal(threshold = 0.9): Promise<boolean> {
    if (!this.alive && !isTown(this.me.location)) await this.attempt('exploration.place.returnSoul')
    if (!isTown(this.me.location)) return this.alive
    if (!this.alive) await this.attempt('combat.hospital.resurrect')
    else if (this.me.hp < this.me.maxHp * threshold) await this.attempt('combat.hospital.healAll')
    return this.alive
  }
  /** Podróżuje bezpiecznie, jeśli go stać; zwraca, czy dotarł. */
  async goTo(to: Location): Promise<boolean> {
    for (let leg = 0; leg < 6 && this.me.location !== to; leg++) {
      if (!this.alive) return false
      const from = this.me.location
      if (from === 'mountains' && to !== 'forest') await this.attempt('exploration.place.walkToTown')
      else if (from === 'ardulith' && to === 'mountains') await this.attempt('city.leave', { to })
      else {
        const means = this.me.gold > 60_000 ? 'teleport' : this.me.gold > 1500 ? 'caravan' : 'walk'
        const stop = from === 'altara' && to === 'mountains' ? 'ardulith' : to
        if (!(await this.attempt('exploration.stable.travel', { to: stop, means }))) return false
      }
    }
    return this.me.location === to
  }
}

function ignoreRefusal(error: unknown): void {
  if (!(error instanceof Refusal)) throw error
}
