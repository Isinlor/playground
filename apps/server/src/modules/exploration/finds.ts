import { formatDecimal, formatNumber, plural, type Resource } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { permissionsOf } from '../../core/permissions.ts'
import { rng } from '../../core/rng.ts'
import { bumpSetting } from '../../core/settings.ts'

/** Tyle kawałków mapy skarbów można mieć przy sobie. */
const MAX_MAP_PIECES = 20
const MAP_PIECE_CHANCE = 50

/**
 * Szansa 1/50 na kawałek mapy skarbów. Pula kawałków jest wspólna dla całego świata,
 * a bohater, który już zdobył artefakt, nie szuka ich wcale.
 */
export async function findMapPiece(actor: Actor): Promise<boolean> {
  if (rng.int(1, MAP_PIECE_CHANCE) !== MAP_PIECE_CHANCE) return false
  const { tx, id, row } = actor
  if (row.mapPieces >= MAX_MAP_PIECES || (await permissionsOf(tx, id)).has('heroStuff')) return false
  if ((await bumpSetting(tx, 'maps', -1)) < 0) {
    await bumpSetting(tx, 'maps', 1)
    return false
  }
  await actor.update({ mapPieces: row.mapPieces + 1 })
  return true
}

const roundEnergy = (energy: number): number => Math.round(energy * 100) / 100

/** Wędrówka i napad bandytów zabierają energię bez pytania, choćby miało jej zabraknąć. */
export const exhaust = (actor: Actor, energy: number): Promise<void> =>
  actor.update({ energy: roundEnergy(actor.row.energy - energy) })
/** Walka męczy najwyżej do zera, a dług energii po wędrówce wtedy znika. */
export const tire = (actor: Actor, energy: number): Promise<void> =>
  actor.update({ energy: Math.max(0, roundEnergy(actor.row.energy - energy)) })

/** Dopełniacze surowców, które można znaleźć w drodze. */
export const LOOT_NAMES = {
  mithril: 'mithrilu',
  crystal: 'kryształów',
  adamantium: 'brył adamantium',
  meteor: 'kawałków meteorytu',
  illani: 'Illani',
  illanias: 'Illanias',
  nutari: 'Nutari',
  dynallca: 'Dynallca',
  pine: 'sztuk drewna sosnowego',
  hazel: 'sztuk drewna z leszczyny',
  yew: 'sztuk drewna cisowego',
  elm: 'sztuk drewna z wiązu',
} as const satisfies Partial<Record<Resource, string>>
export type Loot = keyof typeof LOOT_NAMES

export const describeLoot = (resource: Loot, amount: number): string =>
  `[b]${formatNumber(amount)}[/b] ${LOOT_NAMES[resource]}`

/** Zdobycze z całej wędrówki; do gracza trafiają na jej końcu. */
export class Knapsack {
  gold = 0
  energy = 0
  maps = 0
  readonly astral: string[] = []
  readonly resources = new Map<Loot, number>()

  add(resource: Loot, amount: number): void {
    this.resources.set(resource, (this.resources.get(resource) ?? 0) + amount)
  }
  async unpack(actor: Actor): Promise<void> {
    if (this.gold) await actor.earn(this.gold)
    if (this.energy) await actor.update({ energy: actor.row.energy + this.energy })
    for (const [resource, amount] of this.resources) await actor.give(resource, amount)
  }
  describe(): string[] {
    const { gold, energy, maps } = this
    return [
      ...(gold ? [`[b]${formatNumber(gold)}[/b] sztuk złota`] : []),
      ...(energy ? [`[b]${formatDecimal(energy)}[/b] energii`] : []),
      ...[...this.resources].map(([resource, amount]) => describeLoot(resource, amount)),
      ...(maps ? [`[b]${maps}[/b] ${plural(maps, 'kawałek', 'kawałki', 'kawałków')} mapy skarbów`] : []),
      ...this.astral,
    ]
  }
}
