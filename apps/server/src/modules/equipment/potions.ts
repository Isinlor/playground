import { type PoisonKind, plural } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { equippedItems, maxManaOf } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { addItem, ownItem, ownPotion, removeItem, removePotion } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import type { Potion } from '../../core/schema.ts'
import { content } from '../../core/seed.ts'
import type { Tone } from '../../core/trpc.ts'
import { addArrows } from './arrows.ts'

interface Recipe {
  name: string
  level: number
  illani: number
  illanias: number
  nutari: number
  dynallca: number
}
/** Wartość ziół, od której zależy cena skupu mikstury. */
const HERB_VALUE = { illanias: 6, illani: 4, nutari: 8, dynallca: 10 }

let recipes: Promise<Map<string, Recipe>> | undefined
const allRecipes = () => {
  recipes ??= content<Recipe>('alchemy-recipes').then((rows) => new Map(rows.map((row) => [row.name, row])))
  return recipes
}

/** „(S)” to mocna mikstura rzemieślnika, „(K)” - wadliwa kopia. Obie powstają z tego samego przepisu. */
const recipeOf = async (potionName: string) => (await allRecipes()).get(potionName.replace(/ \([KS]\)$/, ''))
const isFaulty = (name: string) => name.endsWith('(K)')

/** Cena skupu jednej mikstury. */
export async function potionPrice(name: string): Promise<number> {
  const recipe = await recipeOf(name)
  if (!recipe) return 1
  return (Object.keys(HERB_VALUE) as (keyof typeof HERB_VALUE)[]).reduce(
    (sum, herb) => sum + recipe[herb] * HERB_VALUE[herb],
    0,
  )
}

export type PotionQuality = 'works' | 'fails' | 'disaster'
/** Wadliwa mikstura w połowie przypadków nie działa, a raz na sto jeden kończy się katastrofą. */
function rollQuality(name: string): PotionQuality {
  if (!isFaulty(name)) return 'works'
  const roll = rng.int(0, 100)
  if (roll === 1) return 'disaster'
  return roll > 50 ? 'works' : 'fails'
}

export const maxMana = async (actor: Actor): Promise<number> =>
  maxManaOf(actor.row, await equippedItems(actor.tx, actor.id))

/** Dodaje manę, najwyżej do pełna. Zwraca, ile jej przybyło. */
export async function restoreMana(actor: Actor, points: number): Promise<number> {
  const gained = Math.max(0, Math.min(points, (await maxMana(actor)) - actor.row.mana))
  await actor.update({ mana: actor.row.mana + gained })
  return gained
}

const POISONED =
  'Kiedy wypiłeś miksturę, świat zawirował Ci przed oczami. Napój okazał się trucizną. Przez krótką chwilę ' +
  'próbowałeś walczyć z ogarniającą Cię ciemnością, lecz niestety Twój organizm nie wytrzymał takiej walki. ' +
  'Martwy, padasz na ziemię.'
/** Tyle resetów działa mikstura wskrzeszenia. */
const RESURRECTION_RESETS = 3

export interface DrinkResult {
  message: string
  tone: Tone
}

const failed = (potion: Potion): DrinkResult => ({
  message: `Wypiłeś [b]${potion.name}[/b] i... nic się nie stało. Okazało się, że mikstura nie zadziałała.`,
  tone: 'info',
})

async function die(actor: Actor): Promise<DrinkResult> {
  await actor.update({ hp: 0 })
  return { message: POISONED, tone: 'danger' }
}

async function drinkAntidote(actor: Actor, potion: Potion): Promise<DrinkResult> {
  await removePotion(actor.tx, potion)
  const quality = rollQuality(potion.name)
  if (quality === 'disaster') return die(actor)
  if (quality === 'fails') return failed(potion)
  const immunity = Math.max(1, potion.power)
  const herb = (['Dynallca', 'Nutari', 'Illani'] as const).find((name) => potion.name.includes(name))
  if (herb) {
    await actor.update({ [`antidote${herb}`]: immunity })
    return {
      message: `Wypiłeś [b]${potion.name}[/b] i zdobyłeś czasową odporność na truciznę z ${herb}.`,
      tone: 'success',
    }
  }
  await actor.update({ resurrectionCharm: RESURRECTION_RESETS })
  return {
    message: `Wypiłeś [b]${potion.name}[/b] i zdobyłeś czasową możliwość wskrzeszenia bez utraty Punktów Doświadczenia.`,
    tone: 'success',
  }
}

/**
 * Wypija mikstury leczące, many i antidota (te ostatnie pojedynczo). Przerywa,
 * gdy zdrowie lub mana są już pełne, więc nadmiarowe mikstury zostają w plecaku.
 */
export async function drinkPotion(actor: Actor, potionId: number, times = 1): Promise<DrinkResult> {
  const potion = await ownPotion(actor.tx, actor.id, potionId)
  if (potion.type === 'poison') fail('Trucizny się nie pije! Możesz nią zatruć broń.')
  if (potion.amount < times) fail('Nie masz tylu mikstur!')
  if (potion.type === 'antidote') {
    if (times > 1) fail('Antidotum można pić tylko pojedynczo.')
    return drinkAntidote(actor, potion)
  }
  const healing = potion.type === 'healing'
  if (healing && !actor.alive) fail('Musisz się wskrzesić u uzdrowiciela, a nie leczyć!')
  const before = healing ? actor.row.hp : actor.row.mana
  const max = healing ? actor.row.maxHp : await maxMana(actor)
  if (before >= max) {
    fail(healing ? 'Nie musisz się leczyć, jesteś w pełni sił!' : 'Nie musisz regenerować punktów magii!')
  }

  let level = before
  let drunk = 0
  let worked = 0
  let quality: PotionQuality = 'works'
  while (drunk < times && level < max && quality !== 'disaster') {
    drunk++
    quality = rollQuality(potion.name)
    if (quality !== 'works') continue
    worked++
    level = Math.min(max, level + potion.power)
  }
  await removePotion(actor.tx, potion, drunk)
  await actor.update(healing ? { hp: level } : { mana: level })
  if (quality === 'disaster') return die(actor)
  if (!worked && drunk === 1) return failed(potion)

  const gained = level - before
  const points = healing ? 'życia' : 'magii'
  const restored =
    level === max
      ? `wszystkie punkty ${points}`
      : `${gained} ${plural(gained, 'punkt', 'punkty', 'punktów')} ${points}`
  return {
    message:
      drunk === 1
        ? `Wypiłeś [b]${potion.name}[/b] i odzyskałeś ${restored}.`
        : `Wypiłeś ${drunk} ${plural(drunk, 'miksturę', 'mikstury', 'mikstur')} [b]${potion.name}[/b] i odzyskałeś ${restored}.`,
    tone: worked ? 'success' : 'info',
  }
}

/** Trucizna na ostrzu nie może być silniejsza niż siedmiokrotność poziomu broni. */
const POISON_PER_LEVEL = 7
/** Porcja trucizny rozkłada się na wszystkie strzały w kołczanie. */
const ARROWS_POISON_DIVISOR = 4
const POISON_KIND: Record<string, PoisonKind> = { Dynallca: 'dynallca', Nutari: 'nutari', Illani: 'illani' }

/** Zatruwa jedną broń lub jeden kołczan z plecaka. */
export async function poisonItem(actor: Actor, potionId: number, itemId: number): Promise<DrinkResult> {
  const { tx, id } = actor
  const potion = await ownPotion(tx, id, potionId)
  if (potion.type !== 'poison') fail('To nie jest trucizna!')
  const item = await ownItem(tx, id, itemId, 'backpack')
  if (item.type !== 'weapon' && item.type !== 'arrows') fail('To nie jest broń!')
  if (item.poison) fail('Ten przedmiot jest już zatruty.')
  if (item.minLevel < ((await recipeOf(potion.name))?.level ?? 1)) {
    fail('Trucizna jest zbyt mocna, aby użyć jej na tym przedmiocie.')
  }
  await removePotion(tx, potion)
  const quality = rollQuality(potion.name)
  if (quality === 'fails') {
    return {
      message: `Próbowałeś zatruć broń [b]${item.name}[/b], ale trucizna nie zadziałała.`,
      tone: 'info',
    }
  }
  const spec = await removeItem(tx, item)
  if (quality === 'disaster') {
    return {
      message:
        'Kiedy polałeś ostrze trucizną, nagle zaczęło się ono topić. Przerażony próbowałeś usunąć miksturę ' +
        'z broni, lecz było już za późno. Twoja broń została kompletnie zniszczona.',
      tone: 'danger',
    }
  }
  const strength = Math.min(potion.power, item.minLevel * POISON_PER_LEVEL)
  const poisoned = {
    ...spec,
    name: item.name.startsWith('Zatruty ') ? item.name : `Zatruty ${item.name}`,
    poison: Math.max(1, item.type === 'arrows' ? Math.floor(strength / ARROWS_POISON_DIVISOR) : strength),
    poisonKind: Object.entries(POISON_KIND).find(([herb]) => potion.name.includes(herb))?.[1] ?? null,
  }
  if (item.type === 'arrows') await addArrows(tx, id, poisoned, item.durability)
  else await addItem(tx, { ownerId: id }, poisoned)
  return { message: `Zatrułeś [b]${item.name}[/b].`, tone: 'success' }
}
