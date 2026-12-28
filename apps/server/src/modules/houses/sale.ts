import { formatNumber, playerTag } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { type Actor, giveGold } from '../../core/actor.ts'
import { fail, must } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { actorHome, requireOwnHome, updateHouse } from './home.ts'
import { evict } from './lodgers.ts'
import { type House, houses } from './schema.ts'

const ONE_HOUSE = 'Nie możesz kupić domu, ponieważ posiadasz już jeden!'

/** Wystawia dom na sprzedaż: właściciel i współlokator tracą do niego dostęp. */
export async function offerHouse(actor: Actor, price: number): Promise<string> {
  const house = await requireOwnHome(actor)
  if (house.lodgerId) await evict(actor, house, house.lodgerId)
  await updateHouse(actor.tx, house, { salePrice: price })
  return `Wystawiłeś swój dom na sprzedaż za ${formatNumber(price)} sztuk złota.`
}

/** Dom na sprzedaż w mieście, w którym przebywa postać. */
async function offerOf(actor: Actor, houseId: number): Promise<House & { salePrice: number }> {
  if (await actorHome(actor)) fail(ONE_HOUSE)
  const [row] = await actor.tx.select().from(houses).where(eq(houses.id, houseId)).for('update')
  const house = must(row, 'Nie ma takiego domu!')
  const { salePrice, town } = house
  if (salePrice === null || town !== actor.row.location) fail('Ten dom nie jest na sprzedaż!')
  return { ...house, salePrice }
}

export async function buyHouse(actor: Actor, houseId: number): Promise<string> {
  const { salePrice, ownerId, ...house } = await offerOf(actor, houseId)
  if (ownerId === actor.id) fail('To Twoja oferta. Możesz ją najwyżej wycofać.')
  await actor.pay(salePrice, 'Nie masz tylu sztuk złota przy sobie!')
  await updateHouse(actor.tx, house, { ownerId: actor.id, salePrice: null })
  await giveGold(actor.tx, ownerId, salePrice, 'bank')
  await addLog(
    actor.tx,
    ownerId,
    `[b]${playerTag(actor)}[/b] ${actor.gendered('zaakceptował', 'zaakceptowała')} Twoją ofertę za dom. ` +
      `Dostałeś [b]${formatNumber(salePrice)}[/b] sztuk złota do banku.`,
    'house',
  )
  return 'Kupiłeś dom.'
}

export async function withdrawOffer(actor: Actor, houseId: number): Promise<string> {
  const house = await offerOf(actor, houseId)
  if (house.ownerId !== actor.id) fail('Nie możesz wycofywać cudzych ofert!')
  await updateHouse(actor.tx, house, { salePrice: null })
  return 'Wycofałeś swoją ofertę.'
}
