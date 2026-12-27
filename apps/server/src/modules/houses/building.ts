import { HOUSE_COSTS, type HouseCost, RESOURCE_GENITIVE, type Resource } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { actorHome, freeRooms, type HouseTown, requireHome, updateHouse } from './home.ts'
import { type House, houses } from './schema.ts'

const NO_ROOM = 'Nie możesz dokupywać nowych rzeczy do domu, ponieważ nie masz w nim wolnego miejsca!'

/** Pobiera złoto i surowce od gracza, a punkty budowlane z domu. */
async function settle(actor: Actor, house: House | null, cost: HouseCost): Promise<void> {
  const { points = 0, gold = 0, ...materials } = cost
  if (house && points) {
    if (!house.buildPoints) {
      fail('Nie masz punktów budowlanych, aby wykonywać jakiekolwiek czynności z domem!')
    }
    if (house.buildPoints < points) fail('Nie masz tylu punktów budowlanych!')
    await updateHouse(actor.tx, house, { buildPoints: house.buildPoints - points })
  }
  await actor.pay(gold, 'Nie masz tylu sztuk złota przy sobie!')
  for (const [resource, amount] of Object.entries(materials) as [Resource, number][]) {
    await actor.take(resource, amount, `Nie masz wystarczającej ilości ${RESOURCE_GENITIVE[resource]}!`)
  }
}

/** Pierwszy obszar ziemi w mieście. */
export async function buyPlot(actor: Actor): Promise<string> {
  if (await actorHome(actor)) fail('Masz już dom w tym mieście!')
  await settle(actor, null, HOUSE_COSTS.plot)
  await actor.tx.insert(houses).values({ ownerId: actor.id, town: actor.row.location as HouseTown })
  return 'Kupiłeś ziemię pod dom. Teraz możesz udać się do [url=/domy/warsztat]warsztatu[/url], aby zacząć budować dom.'
}

export async function buyLand(actor: Actor, count: number): Promise<string> {
  const house = await requireHome(actor, 'Nie masz jeszcze ziemi w tym mieście!')
  await settle(actor, house, HOUSE_COSTS.land(house.lands, count))
  await updateHouse(actor.tx, house, { lands: house.lands + count })
  return count === 1
    ? 'Kupiłeś kolejny obszar ziemi pod Twój dom.'
    : 'Kupiłeś kolejne obszary ziemi pod Twój dom.'
}

export async function buildHouse(actor: Actor, name: string): Promise<string> {
  const house = await requireHome(actor, 'Nie masz ziemi, aby budować dom!')
  if (house.rooms) fail('Masz już zbudowany dom!')
  await settle(actor, house, HOUSE_COSTS.house)
  await updateHouse(actor.tx, house, { name, rooms: 1 })
  return 'Wybudowałeś swój pierwszy dom!'
}

/** Dom, w którym można już coś wstawić lub zmienić. */
async function builtHome(actor: Actor, message: string): Promise<House> {
  const house = await requireHome(actor, message)
  if (!house.rooms) fail(message)
  return house
}

export async function addRooms(actor: Actor, count: number): Promise<string> {
  const house = await builtHome(actor, 'Nie masz domu, aby go rozbudować!')
  if (house.rooms + count > house.lands) {
    fail('Nie możesz rozbudować domu, ponieważ nie masz wolnej ziemi!')
  }
  await settle(actor, house, HOUSE_COSTS.rooms(house.rooms, count))
  await updateHouse(actor.tx, house, {
    rooms: house.rooms + count,
    value: Math.max(1, house.value - count),
  })
  return 'Rozbudowałeś nieco swój dom, ale stracił on nieco na wartości.'
}

export async function addBedroom(actor: Actor): Promise<string> {
  const house = await builtHome(actor, 'Nie masz domu, aby budować sypialnię!')
  if (house.bedroom) fail('Nie możesz wybudować sypialni, ponieważ masz już jedną!')
  if (!freeRooms(house)) fail(NO_ROOM)
  await settle(actor, house, HOUSE_COSTS.bedroom)
  await updateHouse(actor.tx, house, { bedroom: true })
  return 'Wybudowałeś sypialnię.'
}

export async function addWardrobes(actor: Actor, count: number): Promise<string> {
  const house = await builtHome(actor, 'Nie masz domu, aby wstawić do niego szafy!')
  if (freeRooms(house) < count) fail(NO_ROOM)
  await settle(actor, house, HOUSE_COSTS.wardrobes(house.wardrobes, count))
  await updateHouse(actor.tx, house, { wardrobes: house.wardrobes + count })
  return 'Dostawiłeś nieco szaf do domu.'
}

export async function beautify(actor: Actor, count: number): Promise<string> {
  const house = await builtHome(actor, 'Nie masz domu, aby go upiększać!')
  await settle(actor, house, HOUSE_COSTS.beauty(count))
  await updateHouse(actor.tx, house, { value: house.value + count })
  return 'Zwiększyłeś wartość swojego domu.'
}
