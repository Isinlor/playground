import { eq } from 'drizzle-orm'
import { LegacyPlayer, legacyRows, plainText } from './legacy.ts'
import { ModernPlayer, modernDb, schema } from './modern.ts'
import type { Pair } from './scenario.ts'
import { BASE_PLAYER, EMPTY, flatten, type State } from './state.ts'

/** Prowadzi tę samą walkę turową w obu grach: o ruchach decyduje taktyka, która widzi to, co gracz na stronie. */

export interface Moment {
  round: number
  points: number
  hp: number
  mana: number
  exhaustion: number
  /** Strzały w założonym kołczanie. */
  arrows: number
  /** Numery i życie potworów, które jeszcze stoją. */
  foes: { index: number; hp: number }[]
  /** Który to ruch w tej walce. */
  step: number
}
export type Move =
  | 'normal'
  | 'defensive'
  | 'aggressive'
  | 'rage'
  | 'rest'
  | 'escape'
  | { cast: string }
  | { drink: string }
  | { reload: string }
  | { wield: string }
export type Tactic = (moment: Moment) => Move

/** Ruch zawsze taki sam albo kolejne z listy, a gdy brakuje punktów na szał bojowy - zwykły cios. */
export const always =
  (...moves: Move[]): Tactic =>
  ({ step, points }) => {
    const move = moves[step % moves.length]!
    return (move === 'rage' || (typeof move === 'object' && 'wield' in move)) && points < 2 ? 'normal' : move
  }

interface Diary {
  moves: number
  lastRound: number
  lastExhaustion: number
}
const diaries = new WeakMap<LegacyPlayer | ModernPlayer, Diary>()
/** Przeczytany dziennik znika, bo przed następną walką ma być pusty. */
function readDiary(player: LegacyPlayer | ModernPlayer) {
  const diary = { ...diaries.get(player) } as Record<string, number>
  diaries.delete(player)
  return diary
}
/** Długość walki i zmęczenie przy ostatnim ruchu - do porównania razem ze stanem gracza. */
export const fightDiary = async ({ legacy, modern }: Pair) => ({
  legacy: readDiary(legacy),
  modern: readDiary(modern),
})

const MAX_MOVES = 3000
async function direct(
  player: LegacyPlayer | ModernPlayer,
  tactic: Tactic,
  look: () => Promise<Omit<Moment, 'step'> | null>,
  act: (move: Move, target: number) => Promise<unknown>,
): Promise<void> {
  const diary: Diary = { moves: 0, lastRound: 0, lastExhaustion: 0 }
  diaries.set(player, diary)
  for (let moment = await look(); moment; moment = await look()) {
    if (diary.moves >= MAX_MOVES) throw new Error('Walka się nie kończy')
    diary.lastRound = moment.round
    diary.lastExhaustion = moment.exhaustion
    await act(tactic({ ...moment, step: diary.moves++ }), moment.foes[0]!.index)
  }
}

// --- PHP ---
const LEGACY_ACTIONS = {
  normal: 'nattack',
  defensive: 'dattack',
  aggressive: 'aattack',
  rage: 'battack',
  rest: 'rest',
  escape: 'escape',
} as const
/** Co gracz widzi w menu walki; `null`, gdy walka już się skończyła. */
export function readMenu(page: string): Omit<Moment, 'step'> | null {
  const [, round] = page.match(/Runda: (\d+)/) ?? []
  if (!round) return null
  const read = (label: string) => Number(page.match(new RegExp(`${label}: (-?[\\d.]+)`))?.[1])
  const [, monsters = ''] = page.match(/<select name="monster">(.*?)<\/select>/s) ?? []
  return {
    round: Number(round),
    points: read('Punkty Akcji'),
    hp: read('Punkty Życia'),
    mana: read('Punkty Magii'),
    exhaustion: read('Zmęczenie'),
    arrows: read('Strzał w kołczanie') || 0,
    foes: [...monsters.matchAll(/value="(\d+)"[^>]*>[^<]*?(-?\d+)<\/option>/g)].map(([, index, hp]) => ({
      index: Number(index),
      hp: Number(hp),
    })),
  }
}
async function legacyId(player: LegacyPlayer, table: string, where: string): Promise<number> {
  const owner = table === 'czary' ? 'gracz' : 'owner'
  const [row] = await legacyRows<{ id: number }>(
    `SELECT id FROM ${table} WHERE ${owner}=${player.id} AND ${where} ORDER BY id LIMIT 1`,
  )
  return row?.id ?? 0
}
/** `start` to żądanie, które rozpoczyna walkę, a `path` - adres jej kolejnych ruchów. */
export async function legacyTurns(
  player: LegacyPlayer,
  path: string,
  start: Promise<string>,
  tactic: Tactic,
): Promise<string> {
  let page = await start
  const form = async (move: Move): Promise<Record<string, string | number>> => {
    if (typeof move === 'string') return { action: LEGACY_ACTIONS[move] }
    if ('cast' in move) {
      return { action: 'cast', castspell: await legacyId(player, 'czary', `nazwa='${move.cast}'`) }
    }
    if ('drink' in move) {
      return {
        action: 'drink',
        potion2: await legacyId(player, 'potions', `name='${move.drink}' AND status='K'`),
      }
    }
    const [action, field, name] =
      'reload' in move ? ['use', 'arrows', move.reload] : ['weapons', 'weapon', move.wield]
    return { action, [field]: await legacyId(player, 'equipment', `name='${name}' AND status='U'`) }
  }
  /** Strona podaje liczbę strzał sprzed ostatniego strzału, więc prawdziwą trzeba odczytać z bazy. */
  const arrowsLeft = async (): Promise<number> => {
    const [quiver] = await legacyRows<{ wt: number }>(
      `SELECT wt FROM equipment WHERE owner=${player.id} AND type='R' AND status='E'`,
    )
    return quiver?.wt ?? 0
  }
  /** Strona błędu nie pokazuje menu, choć walka trwa; gracz otwiera ją wtedy jeszcze raz. */
  const reopen = async () => {
    const [row] = await legacyRows<{ fight: number }>(`SELECT fight FROM players WHERE id=${player.id}`)
    if (!row?.fight) return null
    page = await player.open(path)
    const menu = readMenu(page)
    if (menu) return menu
    await player.login()
    throw new Error(`PHP przerwało walkę: ${plainText(page).slice(-700)}`)
  }
  await direct(
    player,
    tactic,
    async () => {
      const menu = readMenu(page) ?? (await reopen())
      return menu && { ...menu, arrows: menu.arrows && (await arrowsLeft()) }
    },
    async (move, monster) => {
      page = await player.open(path, { ...(await form(move)), monster })
    },
  )
  return page
}

// --- nowa gra ---
interface FightView {
  round: number
  points: number
  exhaustion: number
  arrows: number | null
  foes: { index: number; hp: number }[]
  result: unknown
  spells: { id: number; name: string }[]
  potions: { id: number; name: string }[]
  quivers: { id: number; name: string }[]
  weapons: { id: number; name: string }[]
}
export async function modernTurns(player: ModernPlayer, tactic: Tactic): Promise<void> {
  let view: FightView | null = null
  const id = (list: { id: number; name: string }[], name: string) =>
    list.find((one) => one.name === name)?.id ?? 0
  const translate = (move: Move, target: number) => {
    if (move === 'rest' || move === 'escape') return { type: move }
    if (typeof move === 'string') return { type: 'attack', stance: move, target }
    if ('cast' in move) return { type: 'cast', spellId: id(view!.spells, move.cast), target }
    if ('drink' in move) return { type: 'drink', potionId: id(view!.potions, move.drink) }
    if ('reload' in move) return { type: 'reload', itemId: id(view!.quivers, move.reload) }
    return { type: 'weapon', itemId: id(view!.weapons, move.wield) }
  }
  await direct(
    player,
    tactic,
    async () => {
      view = (await player.ask('combat.fight.state')).data as FightView | null
      if (!view || view.result) return null
      const { hp, mana } = schema.players
      const [vitals] = await modernDb
        .select({ hp, mana })
        .from(schema.players)
        .where(eq(schema.players.id, player.id))
      return { ...view, ...vitals!, arrows: view.arrows ?? 0, foes: view.foes.filter((foe) => foe.hp > 0) }
    },
    async (move, target) => {
      const outcome = await player.act('combat.fight.act', { action: translate(move, target) })
      if (!outcome.ok) throw new Error(`Ruch ${JSON.stringify(move)}: ${outcome.message}`)
    },
  )
  if (view) await player.act('combat.fight.leave')
}

// --- arena ---
const arena = new Map(
  (await modernDb.select().from(schema.monsters)).map(({ id, name, location }) => [
    `${name}@${location}`,
    id,
  ]),
)
/** Potwory mają w obu grach te same numery. */
export function monsterId(name: string, town = 'altara'): number {
  const id = arena.get(`${name}@${town}`)
  if (!id) throw new Error(`Nie ma potwora ${name} (${town})`)
  return id
}
/** Seria szybkich walk na arenie. */
export const quick = (name: string, count: number, repeat: number) => ({
  legacy: (player: LegacyPlayer) =>
    player.open(`battle.php?action=monster&fight=${monsterId(name)}`, { razy: count, times: repeat }),
  modern: (player: ModernPlayer) =>
    player.act('combat.arena.quickFight', { monsterId: monsterId(name), count, repeat }),
})
/** Walka turowa na arenie. */
export const turns = (name: string, count: number, tactic: () => Tactic) => ({
  legacy: (player: LegacyPlayer) => {
    const path = `battle.php?action=monster&fight1=${monsterId(name)}`
    return legacyTurns(player, path, player.open(path, { razy: count, write: 'Y' }), tactic())
  },
  modern: async (player: ModernPlayer) => {
    const outcome = await player.act('combat.arena.startTurnFight', { monsterId: monsterId(name), count })
    if (outcome.ok) await modernTurns(player, tactic())
    return outcome
  },
  extra: fightDiary,
})

/** Walka z jedynym strażnikiem w miejscu, do którego gracz trafił inną drogą. */
export const guarded = (
  path: string,
  enter: (player: LegacyPlayer) => Promise<string>,
  action: string,
  tactic: () => Tactic,
) => ({
  legacy: (player: LegacyPlayer) => legacyTurns(player, path, enter(player), tactic()),
  modern: async (player: ModernPlayer) => {
    const outcome = await player.act(action)
    if (outcome.ok) await modernTurns(player, tactic())
    return outcome
  },
  extra: fightDiary,
})

// --- pojedynki ---
const rivals = new WeakMap<LegacyPlayer, Pair>()
async function rivalOf({ legacy, modern }: Pair): Promise<Pair> {
  const known = rivals.get(legacy)
  if (known) return known
  const name = `${legacy.name} Rywal`
  const rival: Pair = { legacy: new LegacyPlayer(legacy.id + 500, name), modern: new ModernPlayer(name) }
  rivals.set(legacy, rival)
  await rival.legacy.create()
  await rival.modern.create()
  rivalIds.set(legacy, rival.legacy.id)
  rivalIds.set(modern, rival.modern.id)
  return rival
}
const rivalIds = new WeakMap<LegacyPlayer | ModernPlayer, number>()
/** Atak na drugiego gracza; po walce porównywane są oba stany. */
export const duel = (opponent: Partial<State>) => ({
  before: async (pair: Pair) => {
    const rival = await rivalOf(pair)
    const state = { ...EMPTY, ...opponent, player: { ...BASE_PLAYER, ...opponent.player } }
    await Promise.all([rival.legacy.put(state), rival.modern.put(state)])
  },
  legacy: (player: LegacyPlayer) => player.open(`battle.php?battle=${rivalIds.get(player)}`),
  modern: (player: ModernPlayer) => player.act('combat.arena.attack', { playerId: rivalIds.get(player) }),
  extra: async (pair: Pair) => {
    const { legacy, modern } = await rivalOf(pair)
    const label = (state: State) =>
      Object.fromEntries([...flatten(state)].map(([key, value]) => [`rywal: ${key}`, value]))
    return { legacy: label(await legacy.take()), modern: label(await modern.take()) }
  },
})
