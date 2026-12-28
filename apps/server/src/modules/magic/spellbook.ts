import { escapeBBCode, formatDecimal, rules } from '@orodlin/shared'
import { and, asc, eq, inArray, notInArray } from 'drizzle-orm'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { equippedItems } from '../../core/bonuses.ts'
import { fail, must } from '../../core/errors.ts'
import { addItem, itemSpec, type NewItem, ownItem, removeItem } from '../../core/inventory.ts'
import { type Item, items, playerSpells, type SpellKind, spells } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { addArrows, QUIVER, spareArrows, takeQuiver } from '../equipment/service.ts'
import {
  canEnchant,
  ENCHANTMENT_EFFECTS,
  ENCHANTMENTS,
  type Enchantment,
  enchanted,
  enchantmentBonus,
  enchantmentExp,
  refusal,
  succeeds,
} from './enchanting.ts'

/** Umiejętność zyskana mimo nieudanego zaklęcia. */
const FAILURE_LESSON = 0.01
const NOT_MAGE = 'Nie możesz używać czarów, ponieważ nie jesteś magiem!'

const spellInput = z.object({ spellId: rules.id })
const ownSpells = (tx: Executor, playerId: number) =>
  tx
    .select({
      id: spells.id,
      name: spells.name,
      kind: spells.kind,
      level: spells.level,
      power: spells.power,
      active: playerSpells.equipped,
    })
    .from(playerSpells)
    .innerJoin(spells, eq(spells.id, playerSpells.spellId))
    .where(eq(playerSpells.playerId, playerId))
    .orderBy(asc(spells.level), asc(spells.id))

async function ownSpell(tx: Executor, playerId: number, spellId: number) {
  const known = await ownSpells(tx, playerId)
  return must(
    known.find(({ id }) => id === spellId),
    'Nie posiadasz takiego czaru!',
  )
}
function checkMage(actor: Actor, spell: { level: number }): void {
  if (actor.row.class !== 'mage') fail(NOT_MAGE)
  if (actor.row.level < spell.level) fail('Nie masz odpowiednio wysokiego poziomu!')
}
async function setActive(tx: Executor, playerId: number, spellId: number, equipped: boolean): Promise<void> {
  await tx
    .update(playerSpells)
    .set({ equipped })
    .where(and(eq(playerSpells.playerId, playerId), eq(playerSpells.spellId, spellId)))
}
async function deactivateKind(tx: Executor, playerId: number, kind: SpellKind): Promise<void> {
  await tx
    .update(playerSpells)
    .set({ equipped: false })
    .where(
      and(
        eq(playerSpells.playerId, playerId),
        inArray(playerSpells.spellId, tx.select({ id: spells.id }).from(spells).where(eq(spells.kind, kind))),
      ),
    )
}

/**
 * Wyjmuje z plecaka sztukę, na którą pada czar. Strzały traci się pełnym kołczanem, ale zaklęcie obejmuje
 * tylko tyle sztuk, ile leży w napoczętym, jeśli gracz taki ma.
 */
async function takeTarget(tx: Tx, item: Item): Promise<NewItem> {
  if (item.type !== 'arrows') return removeItem(tx, item)
  const quivers = await spareArrows(tx, item.ownerId!, item)
  const started = quivers.find(({ durability }) => durability < QUIVER)
  await takeQuiver(tx, item.ownerId!, item)
  return { ...itemSpec(item), durability: started?.durability ?? QUIVER }
}
/** Zaczarowana rzecz dołącza do stosu, od którego różni się tylko tym, na co czar nie patrzy. */
async function keepEnchanted(tx: Tx, ownerId: number, spec: NewItem): Promise<void> {
  const ignoring = ['value', 'minLevel', 'twoHanded', 'reinforced'] as const
  if (spec.type === 'arrows') await addArrows(tx, ownerId, spec, spec.durability!, ignoring)
  else {
    const fits = ({ repairCost }: Item) => repairCost === spec.repairCost
    await addItem(tx, { ownerId }, spec, { ignoring, fits })
  }
}

/** Rzuca czar na jedną sztukę przedmiotu: albo staje się magiczna, albo ulega zniszczeniu. */
async function castOn(
  actor: Actor,
  spell: { name: string; level: number },
  kind: Enchantment,
  itemId: number,
) {
  const item = await ownItem(actor.tx, actor.id, itemId, 'backpack')
  if (item.magic) fail('Ten przedmiot jest już magiczny!')
  const refused = refusal(kind, item.type)
  if (refused) fail(refused)
  if (actor.row.mana < spell.level) fail('Nie masz tyle punktów magii!')
  await actor.spendEnergy(spell.level, 'Nie masz tyle energii!')
  await actor.update({ mana: actor.row.mana - spell.level })

  const { magic } = actor.row
  const success = succeeds(magic, spell.level, item.minLevel)
  // Mag poznaje, że to zły przedmiot, dopiero gdy panuje nad zaklęciem; inaczej po prostu go niszczy.
  if (success && kind === 'enchant' && !canEnchant(item.type)) fail('Nie możesz umagicznić tego przedmiotu!')
  const spec = await takeTarget(actor.tx, item)
  const name = `[b]${escapeBBCode(item.name)}[/b]`
  if (!success) {
    await actor.raise('magic', FAILURE_LESSON)
    return done(
      `${actor.gendered('Próbowałeś', 'Próbowałaś')} umagicznić ${name}, ale niestety nie udało się. ` +
        'Na skutek nieudanego zaklęcia przedmiot niszczy się! ' +
        `Dostajesz ${formatDecimal(FAILURE_LESSON)} do umiejętności rzucania czarów.`,
      { tone: 'danger' },
    )
  }
  const bonus = enchantmentBonus(kind, item, magic, spell.level)
  const { item: result, changed } = enchanted(kind, spec, bonus)
  await keepEnchanted(actor.tx, actor.id, result)
  const exp = enchantmentExp(kind, spell.level, bonus)
  const gain = spell.level / 100
  await actor.raise('magic', gain)
  const levelUp = await actor.gainExp(exp)
  return done(
    `${actor.gendered('Zwiększyłeś', 'Zwiększyłaś')} ${changed} przedmiotu ${name} o [b]${bonus}[/b]! ` +
      `Jest to teraz przedmiot magiczny! ${actor.gendered('Zdobyłeś', 'Zdobyłaś')} [b]${exp}[/b] Punktów ` +
      `Doświadczenia oraz [b]${formatDecimal(gain)}[/b] w umiejętności rzucanie czarów. ${levelUp}`.trim(),
  )
}

export const spellbookRouter = router({
  overview: page.query(async ({ ctx }) => {
    const { me, db } = ctx
    const known = await ownSpells(db, me.id)
    return {
      isMage: me.class === 'mage',
      battle: known.filter(({ kind }) => kind === 'battle'),
      defence: known.filter(({ kind }) => kind === 'defence'),
      utility: known
        .filter(({ kind }) => kind === 'utility')
        .map(({ id, name, level }) => ({ id, name, level, effect: ENCHANTMENT_EFFECTS[ENCHANTMENTS[id]!] })),
      /** Przedmioty z plecaka, na które można rzucić czar użytkowy. */
      items: await db
        .select()
        .from(items)
        .where(
          and(
            eq(items.ownerId, me.id),
            eq(items.place, 'backpack'),
            eq(items.magic, false),
            notInArray(items.type, ['ring', 'staff', 'cape']),
          ),
        )
        .orderBy(asc(items.type), asc(items.name), asc(items.id)),
    }
  }),

  activate: action.input(spellInput).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const spell = await ownSpell(tx, actor.id, input.spellId)
    checkMage(actor, spell)
    if (spell.kind === 'utility') fail('Tego czaru się nie aktywuje. Rzuć go na wybrany przedmiot.')
    if (spell.kind === 'battle') {
      const armed = (await equippedItems(tx, actor.id)).some(
        ({ type }) => type === 'weapon' || type === 'bow',
      )
      if (armed) {
        fail(
          'Masz już założoną broń! Jeśli chcesz użyć tego czaru, zdejmij broń w swoim ' +
            '[url=/ekwipunek]ekwipunku[/url].',
        )
      }
    }
    await deactivateKind(tx, actor.id, spell.kind)
    await setActive(tx, actor.id, spell.id, true)
    return done(`Czar [b]${spell.name}[/b] został aktywowany.`)
  }),

  deactivate: action.input(spellInput).mutation(async ({ ctx, input }) => {
    const spell = await ownSpell(ctx.tx, ctx.actor.id, input.spellId)
    await setActive(ctx.tx, ctx.actor.id, spell.id, false)
    return done(`Czar [b]${spell.name}[/b] został deaktywowany.`, { tone: 'info' })
  }),

  /** Utwardza, ulepsza albo umagicznia przedmiot z plecaka. */
  cast: action
    .input(spellInput.extend({ itemId: z.number({ error: 'Wybierz przedmiot' }).int().positive() }))
    .mutation(async ({ ctx, input }) => {
      const { actor, tx } = ctx
      const spell = await ownSpell(tx, actor.id, input.spellId)
      checkMage(actor, spell)
      const kind = ENCHANTMENTS[spell.id] ?? fail('Tego czaru nie można rzucić na przedmiot.')
      return castOn(actor, spell, kind, input.itemId)
    }),
})
