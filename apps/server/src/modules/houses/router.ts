import { escapeBBCode, rules } from '@orodlin/shared'
import { and, asc, desc, eq, gt, isNotNull, isNull } from 'drizzle-orm'
import { z } from 'zod'
import { playerRefs } from '../../core/player-ref.ts'
import { items } from '../../core/schema.ts'
import { fallAsleep } from '../../core/session.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import { requireBedroom, restAtHome } from './bedroom.ts'
import { addBedroom, addRooms, addWardrobes, beautify, buildHouse, buyLand, buyPlot } from './building.ts'
import {
  freeRooms,
  HOUSE_TOWNS,
  type HouseTown,
  homeOf,
  houseType,
  requireOwnHome,
  updateHouse,
} from './home.ts'
import { addLodger, leaveHouse, removeLodger } from './lodgers.ts'
import { buyHouse, offerHouse, withdrawOffer } from './sale.ts'
import { type House, houses } from './schema.ts'
import { storedAmount, storedItems, storeItem, takeItem } from './wardrobe.ts'

const housePage = page.meta({ at: HOUSE_TOWNS })
const houseAction = action.meta({ at: HOUSE_TOWNS })

/** Tyle największych domów pokazuje tablica w dzielnicy mieszkalnej. */
const LIST_SIZE = 50

const houseName = z
  .string()
  .trim()
  .min(1, 'Podaj nazwę domu!')
  .max(60, 'Nazwa domu może mieć najwyżej 60 znaków')
const count = z.object({ amount: rules.amount })
const byId = z.object({ id: rules.id })
const itemAndAmount = z.object({ id: z.int('Podaj, o który przedmiot chodzi!'), amount: rules.amount })

const summary = ({ id, name, rooms, value }: House) => ({
  id,
  name,
  rooms,
  type: houseType({ rooms, value }),
})

export const housesRouter = router({
  // --- dzielnica mieszkalna ------------------------------------------------------------
  overview: housePage.query(async ({ ctx: { db, me } }) => {
    const town = me.location as HouseTown
    return {
      town,
      /** Opis dzielnicy zmienia się z każdym logowaniem. */
      variant: me.logins % 2 ? 0 : 1,
      hasHome: (await homeOf(db, me.id, town)) !== null,
    }
  }),
  list: housePage.query(async ({ ctx: { db, me } }) => {
    const rows = await db
      .select()
      .from(houses)
      .where(and(eq(houses.town, me.location as HouseTown), isNull(houses.salePrice), gt(houses.rooms, 0)))
      .orderBy(desc(houses.rooms), desc(houses.value), asc(houses.id))
      .limit(LIST_SIZE)
    const people = await playerRefs(
      db,
      rows.flatMap((house) => [house.ownerId, house.lodgerId]),
    )
    return rows.map((house) => ({
      ...summary(house),
      owner: people.get(house.ownerId)!,
      lodger: house.lodgerId === null ? null : people.get(house.lodgerId)!,
    }))
  }),
  offers: housePage.query(async ({ ctx: { db, me } }) => {
    const town = me.location as HouseTown
    const rows = await db
      .select()
      .from(houses)
      .where(and(eq(houses.town, town), isNotNull(houses.salePrice)))
      .orderBy(desc(houses.rooms), desc(houses.value), asc(houses.id))
    const people = await playerRefs(
      db,
      rows.map((house) => house.ownerId),
    )
    return {
      hasHome: (await homeOf(db, me.id, town)) !== null,
      offers: rows.map((house) => ({
        ...summary(house),
        lands: house.lands,
        price: house.salePrice!,
        seller: people.get(house.ownerId)!,
        mine: house.ownerId === me.id,
      })),
    }
  }),
  buyHouse: houseAction
    .input(byId)
    .mutation(async ({ ctx, input }) => done(await buyHouse(ctx.actor, input.id))),
  withdrawOffer: houseAction
    .input(byId)
    .mutation(async ({ ctx, input }) => done(await withdrawOffer(ctx.actor, input.id))),

  // --- ziemia i warsztat budowlany -------------------------------------------------------
  workshop: housePage.query(async ({ ctx: { db, me } }) => {
    const house = await homeOf(db, me.id, me.location as HouseTown)
    return (
      house && {
        lands: house.lands,
        rooms: house.rooms,
        freeRooms: freeRooms(house),
        bedroom: house.bedroom,
        wardrobes: house.wardrobes,
        value: house.value,
        points: house.buildPoints,
      }
    )
  }),
  buyPlot: houseAction.mutation(async ({ ctx }) => done(await buyPlot(ctx.actor))),
  buyLand: houseAction
    .input(count)
    .mutation(async ({ ctx, input }) => done(await buyLand(ctx.actor, input.amount))),
  build: houseAction
    .input(z.object({ name: houseName }))
    .mutation(async ({ ctx, input }) => done(await buildHouse(ctx.actor, input.name))),
  addRooms: houseAction
    .input(count)
    .mutation(async ({ ctx, input }) => done(await addRooms(ctx.actor, input.amount))),
  addBedroom: houseAction.mutation(async ({ ctx }) => done(await addBedroom(ctx.actor))),
  addWardrobes: houseAction
    .input(count)
    .mutation(async ({ ctx, input }) => done(await addWardrobes(ctx.actor, input.amount))),
  beautify: houseAction
    .input(count)
    .mutation(async ({ ctx, input }) => done(await beautify(ctx.actor, input.amount))),

  // --- dom gracza ----------------------------------------------------------------------
  home: housePage.query(async ({ ctx: { db, me } }) => {
    const town = me.location as HouseTown
    const house = await homeOf(db, me.id, town)
    if (!house) return null
    const people = await playerRefs(db, [house.ownerId, house.lodgerId])
    return {
      ...summary(house),
      lands: house.lands,
      freeRooms: freeRooms(house),
      value: house.value,
      bedroom: house.bedroom,
      wardrobes: house.wardrobes,
      items: await storedAmount(db, me.id, town),
      owner: people.get(house.ownerId)!,
      lodger: house.lodgerId === null ? null : people.get(house.lodgerId)!,
      mine: house.ownerId === me.id,
      rested: me.restedAtHome,
    }
  }),
  rename: houseAction.input(z.object({ name: houseName })).mutation(async ({ ctx, input }) => {
    const house = await requireOwnHome(ctx.actor)
    await updateHouse(ctx.tx, house, { name: input.name })
    return done(`Zmieniłeś nazwę domu na: ${escapeBBCode(input.name)}.`)
  }),
  offerHouse: houseAction
    .input(z.object({ price: rules.amount }))
    .mutation(async ({ ctx, input }) => done(await offerHouse(ctx.actor, input.price))),
  addLodger: houseAction
    .input(z.object({ playerId: z.int('Podaj gracza') }))
    .mutation(async ({ ctx, input }) => done(await addLodger(ctx.actor, input.playerId))),
  removeLodger: houseAction.mutation(async ({ ctx }) => done(await removeLodger(ctx.actor))),
  leave: houseAction.mutation(async ({ ctx }) => done(await leaveHouse(ctx.actor))),
  rest: houseAction.mutation(async ({ ctx }) => done(await restAtHome(ctx.actor))),
  sleep: houseAction.mutation(async ({ ctx: { actor, tx, req, res } }) => {
    await requireBedroom(actor)
    await fallAsleep(tx, actor.id, req, res)
    return done('Zostałeś pomyślnie wylogowany.')
  }),

  // --- szafy ---------------------------------------------------------------------------
  wardrobe: housePage.query(async ({ ctx: { db, me } }) => {
    const town = me.location as HouseTown
    const house = await homeOf(db, me.id, town)
    if (!house) return null
    return {
      wardrobes: house.wardrobes,
      stored: await storedItems(db, me.id, town),
      backpack: await db
        .select()
        .from(items)
        .where(and(eq(items.ownerId, me.id), eq(items.place, 'backpack')))
        .orderBy(asc(items.type), asc(items.name), desc(items.durability), asc(items.id)),
    }
  }),
  storeItem: houseAction
    .input(itemAndAmount)
    .mutation(async ({ ctx, input }) => done(await storeItem(ctx.actor, input.id, input.amount))),
  takeItem: houseAction
    .input(itemAndAmount)
    .mutation(async ({ ctx, input }) => done(await takeItem(ctx.actor, input.id, input.amount))),
})
