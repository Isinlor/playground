import '../env.ts'
import type { Player } from '@orodlin/server/db/schema'
import type { FightAction, TurnFight } from '@orodlin/server/modules/combat/turn-fight'
import { and, desc, eq, isNull } from 'drizzle-orm'

const { db } = await import('@orodlin/server/db/client')
const { items, potions } = await import('@orodlin/server/db/schema')
const { recruit, knownBattleSpells } = await import('@orodlin/server/modules/combat/fighter')
const { fullActionPoints } = await import('@orodlin/server/modules/combat/engine')

/** Czym soldat walczy; mag rzuca czary. */
export type Style = 'sword' | 'bow' | 'spell'

/** Poniżej tej części wytrzymałości gracz odpoczywa, zamiast atakować. */
const TIRED = 0.2
const WOUNDED = 0.35

/**
 * Rozsądny ruch w walce turowej: atak, dopóki starcza sił, strzał i many. W PHP zmiana kołczanu w walce kasuje resztę
 * pęku, więc łucznik sięga do każdego rodzaju strzał najwyżej raz i zapamiętuje je w `emptied`.
 */
export async function nextMove(
  me: Player,
  style: Style,
  fight: TurnFight,
  emptied: Set<string>,
): Promise<FightAction> {
  const fighter = await recruit(db, me)
  const target = fight.foes.findIndex(({ hp }) => hp > 0)
  if (fight.exhaustion > fullActionPoints(fighter) * (1 - TIRED)) return { type: 'rest' }
  if (me.hp < me.maxHp * WOUNDED) {
    const potion = await findPotion(me, 'healing')
    if (potion) return { type: 'drink', potionId: potion }
  }
  if (me.class === 'mage') {
    if (me.mana <= 0) {
      const potion = await findPotion(me, 'mana')
      return potion ? { type: 'drink', potionId: potion } : { type: 'escape' }
    }
    const spell = (await knownBattleSpells(db, me.id)).at(-1)
    return spell ? { type: 'cast', target, spellId: spell.id } : { type: 'escape' }
  }
  if (style === 'bow' && fighter.gear.bow && !fighter.gear.arrows) {
    const quiver = (await spareArrows(me.id)).find(({ name }) => !emptied.has(name))
    if (!quiver) return { type: 'escape' }
    emptied.add(quiver.name)
    return { type: 'reload', itemId: quiver.id }
  }
  return { type: 'attack', target, stance: 'normal' }
}

/** Strzały w plecaku, od najlepszych. */
export const spareArrows = (playerId: number) =>
  db
    .select()
    .from(items)
    .where(and(eq(items.ownerId, playerId), eq(items.type, 'arrows'), eq(items.place, 'backpack')))
    .orderBy(desc(items.power))

async function findPotion(me: Player, type: 'healing' | 'mana'): Promise<number | null> {
  const [potion] = await db
    .select()
    .from(potions)
    .where(and(eq(potions.ownerId, me.id), eq(potions.type, type), isNull(potions.marketPrice)))
    .limit(1)
  return potion?.id ?? null
}
