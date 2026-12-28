import { type PoisonKind, phpRound, plural } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { equippedItems, manaCapacity } from '../../core/bonuses.ts'
import { fail } from '../../core/errors.ts'
import { addItem, itemSpec, ownItem, ownPotion, removeItem, removePotion } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import type { Potion } from '../../core/schema.ts'
import { content } from '../../core/seed.ts'
import type { Tone } from '../../core/trpc.ts'
import { addArrows, takeQuiver } from './arrows.ts'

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

/** Cena skupu jednej mikstury; za taką, której nie warzą alchemicy, kupiec nic nie da. */
export async function potionPrice(name: string): Promise<number> {
  const recipe = await recipeOf(name)
  if (!recipe) return 0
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

const ANTIDOTE_HERBS = ['Dynallca', 'Nutari', 'Illani'] as const
/** Skutek antidotum albo mikstury wskrzeszenia. */
async function takeAntidote(actor: Actor, { name, power }: Potion): Promise<string> {
  const herb = ANTIDOTE_HERBS.find((name_) => name.includes(name_))
  if (herb) {
    await actor.update({ [`antidote${herb}`]: Math.max(1, power) })
    return `zdobyłeś czasową odporność na truciznę z ${herb}`
  }
  await actor.update({ resurrectionCharm: RESURRECTION_RESETS })
  return 'zdobyłeś czasową możliwość wskrzeszenia bez utraty Punktów Doświadczenia'
}

/**
 * Wypija kolejno mikstury lecznicze albo many; antidota pojedynczo. Leczniczą można wypić na próżno,
 * ale kto ma już pełną manę, następnej porcji many nie tknie. Umarłemu żadna mikstura nie pomoże.
 */
export async function drinkPotion(actor: Actor, potionId: number, times = 1): Promise<DrinkResult> {
  const { tx, id, row } = actor
  const potion = await ownPotion(tx, id, potionId)
  if (potion.type === 'poison') fail('Trucizny się nie pije! Możesz nią zatruć broń.')
  if (potion.amount < times) fail('Nie masz tylu mikstur!')
  if (potion.type === 'antidote' && times > 1) fail('Antidotum można pić tylko pojedynczo.')

  const healing = potion.type === 'healing'
  const max = healing ? row.maxHp : manaCapacity(row, await equippedItems(tx, id))
  const before = healing ? row.hp : row.mana
  let level = before
  let drunk = 0
  let worked = 0
  let quality: PotionQuality = 'works'
  let refusal = ''
  while (drunk < times && quality !== 'disaster') {
    quality = rollQuality(potion.name)
    if (quality === 'works' && healing && level <= 0) {
      refusal = 'Musisz się wskrzesić u uzdrowiciela, a nie leczyć!'
    }
    if (quality === 'works' && potion.type === 'mana' && level === phpRound(max)) {
      refusal = 'Nie musisz regenerować punktów magii!'
    }
    if (refusal) break
    drunk++
    if (quality !== 'works') continue
    worked++
    level = Math.min(level + potion.power, max)
  }
  if (!drunk) fail(refusal)
  await removePotion(tx, potion, drunk)
  if (quality === 'disaster') {
    await actor.update({ hp: 0, ...(potion.type === 'mana' ? { mana: phpRound(level) } : {}) })
    return { message: POISONED, tone: 'danger' }
  }

  const bottles =
    drunk === 1
      ? `Wypiłeś [b]${potion.name}[/b]`
      : `Wypiłeś ${drunk} ${plural(drunk, 'miksturę', 'mikstury', 'mikstur')} [b]${potion.name}[/b]`
  if (!worked) {
    return {
      message:
        `${bottles} i... nic się nie stało. Okazało się, że mikstura nie zadziałała. ${refusal}`.trim(),
      tone: 'info',
    }
  }
  if (potion.type === 'antidote') {
    return { message: `${bottles} i ${await takeAntidote(actor, potion)}.`, tone: 'success' }
  }
  await actor.update({ [healing ? 'hp' : 'mana']: phpRound(level) })
  const gained = Math.max(0, phpRound(level - before))
  const points = healing ? 'życia' : 'magii'
  const restored =
    level === max
      ? `wszystkie punkty ${points}`
      : `${gained} ${plural(gained, 'punkt', 'punkty', 'punktów')} ${points}`
  return { message: `${bottles} i odzyskałeś ${restored}. ${refusal}`.trim(), tone: 'success' }
}

/** Trucizna na ostrzu nie może być silniejsza niż siedmiokrotność poziomu broni. */
const POISON_PER_LEVEL = 7
/** Porcja trucizny rozkłada się na wszystkie strzały w kołczanie. */
const ARROWS_POISON_DIVISOR = 4
const POISON_KIND: Record<string, PoisonKind> = { Dynallca: 'dynallca', Nutari: 'nutari', Illani: 'illani' }

/** Do silniejszych trucizn potrzeba lepszej broni, ale tylko przy tych z Dynalki liczą się wszystkie stopnie. */
const WEAPON_LEVEL_CAP = 40
async function poisonLevel(potionName: string): Promise<number> {
  const level = (await recipeOf(potionName))?.level ?? 1
  return potionName.includes('Dynallca') ? level : Math.min(level, WEAPON_LEVEL_CAP)
}

/** Zatruwa jedną broń lub jeden kołczan z plecaka. */
export async function poisonItem(actor: Actor, potionId: number, itemId: number): Promise<DrinkResult> {
  const { tx, id } = actor
  const potion = await ownPotion(tx, id, potionId)
  if (potion.type !== 'poison') fail('To nie jest trucizna!')
  const item = await ownItem(tx, id, itemId, 'backpack')
  if (item.type !== 'weapon' && item.type !== 'arrows') fail('To nie jest broń!')
  if (item.poison) fail('Ten przedmiot jest już zatruty.')
  if (item.minLevel < (await poisonLevel(potion.name))) {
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
  const arrows = item.type === 'arrows' ? await takeQuiver(tx, id, item) : 0
  if (!arrows) await removeItem(tx, item)
  if (quality === 'disaster') {
    return {
      message:
        'Kiedy polałeś ostrze trucizną, nagle zaczęło się ono topić. Przerażony próbowałeś usunąć miksturę ' +
        'z broni, lecz było już za późno. Twoja broń została kompletnie zniszczona.',
      tone: 'danger',
    }
  }
  const strength = Math.min(potion.power, item.minLevel * POISON_PER_LEVEL)
  // Zatrute ostrze nie jest już wzmocnione, a broń dwuręczną da się odtąd trzymać jedną ręką.
  const poisoned = {
    ...itemSpec(item),
    name: item.name.startsWith('Zatruty ') ? item.name : `Zatruty ${item.name}`,
    poison: Math.max(1, arrows ? Math.floor(strength / ARROWS_POISON_DIVISOR) : strength),
    poisonKind: Object.entries(POISON_KIND).find(([herb]) => potion.name.includes(herb))?.[1] ?? null,
    twoHanded: false,
    reinforced: false,
  }
  // Tak samo zatrute rzeczy trafiają razem, choćby były warte co innego.
  if (arrows) await addArrows(tx, id, poisoned, arrows, ['value'])
  else await addItem(tx, { ownerId: id }, poisoned, { ignoring: ['value'] })
  return { message: `Zatrułeś [b]${item.name}[/b].`, tone: 'success' }
}
