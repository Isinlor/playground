import { formatNumber, playerTag, rules } from '@orodlin/shared'
import { and, asc, eq, gte } from 'drizzle-orm'
import { z } from 'zod'
import { giveGold } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { marketInput, marketPage } from '../../core/market.ts'
import { DEAD_SOUL, playerRefs } from '../../core/player-ref.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import type { Tx } from '../../db/client.ts'
import { chanceLabel, coreCrimeEnergy, coreCrimeOdds } from '../rogue/service.ts'
import { assassinateCore } from './crime.ts'
import { coreSpecies, cores } from './schema.ts'
import { type Core, coreTag, lockCores, selectCores } from './service.ts'

const act = action.meta({ at: 'town' })
const offer = { coreId: rules.id, price: rules.amount }
const minimum = z.number().int().min(0).nullish()

const SORTS = {
  species: cores.speciesId,
  attack: cores.attack,
  defence: cores.defence,
  speed: cores.speed,
  maxHp: cores.maxHp,
  gender: cores.gender,
  price: cores.price,
}
const listInput = marketInput(['species', 'attack', 'defence', 'speed', 'maxHp', 'gender', 'price'], {
  speciesId: rules.id.nullish(),
  sellerId: rules.id.nullish(),
  gender: z.enum(['male', 'female']).nullish(),
  minAttack: minimum,
  minDefence: minimum,
  minSpeed: minimum,
  minHp: minimum,
})

const NO_OFFER = 'Nie ma takiej oferty.'
async function lockOffer(tx: Tx, coreId: number): Promise<Core> {
  const core = (await lockCores(tx, [coreId])).get(coreId)
  if (core?.status !== 'market') fail(NO_OFFER)
  return core
}
async function ownOffer(tx: Tx, ownerId: number, coreId: number): Promise<Core> {
  const core = await lockOffer(tx, coreId)
  if (core.ownerId !== ownerId) fail(NO_OFFER)
  return core
}

export const coreMarketRouter = router({
  list: page
    .meta({ at: 'town' })
    .input(listInput)
    .query(async ({ ctx, input }) => {
      const { me, db } = ctx
      const query = selectCores(db).where(
        and(
          eq(cores.status, 'market'),
          input.speciesId ? eq(cores.speciesId, input.speciesId) : undefined,
          input.sellerId ? eq(cores.ownerId, input.sellerId) : undefined,
          input.gender ? eq(cores.gender, input.gender) : undefined,
          input.minAttack ? gte(cores.attack, input.minAttack) : undefined,
          input.minDefence ? gte(cores.defence, input.minDefence) : undefined,
          input.minSpeed ? gte(cores.speed, input.minSpeed) : undefined,
          input.minHp ? gte(cores.maxHp, input.minHp) : undefined,
        ),
      )
      const { offers, ...paging } = await marketPage(db, query, input, SORTS, cores.id)
      const sellers = await playerRefs(
        db,
        offers.map((core) => core.ownerId),
      )
      const odds = me.class === 'rogue' ? await coreCrimeOdds(db, me) : null
      return {
        ...paging,
        offers: offers.map((core) => ({
          ...core,
          price: core.price!,
          mine: core.ownerId === me.id,
          seller: sellers.get(core.ownerId) ?? DEAD_SOUL,
          assassination:
            odds && core.ownerId !== me.id
              ? {
                  energy: coreCrimeEnergy('assassination', core.speciesId),
                  chance: chanceLabel(odds('assassination', core)),
                }
              : null,
        })),
      }
    }),

  /** Chowańce, które można od razu wystawić, oraz gatunki do filtra. */
  options: page.meta({ at: 'town' }).query(async ({ ctx }) => ({
    sellable: await selectCores(ctx.db)
      .where(and(eq(cores.ownerId, ctx.me.id), eq(cores.status, 'idle')))
      .orderBy(asc(cores.speciesId), asc(cores.id)),
    species: await ctx.db
      .select({ id: coreSpecies.id, name: coreSpecies.name })
      .from(coreSpecies)
      .orderBy(asc(coreSpecies.id)),
  })),

  offer: act.input(z.object(offer)).mutation(async ({ ctx, input }) => {
    const core = (await lockCores(ctx.tx, [input.coreId])).get(input.coreId)
    if (!core) fail('Nie ma takiego chowańca!')
    if (core.ownerId !== ctx.actor.id) fail('To nie Twój chowaniec!')
    if (core.status === 'outpost') fail('Nie możesz sprzedać chowańca, który znajduje się w Strażnicy.')
    if (core.status === 'arena') {
      fail('Nie możesz sprzedać aktywnego chowańca. Najpierw zabierz go z areny.')
    }
    if (core.status === 'market') fail('Ten chowaniec jest już wystawiony na sprzedaż.')
    if (core.hp <= 0) fail('Nie możesz sprzedać martwego chowańca.')
    await ctx.tx.update(cores).set({ status: 'market', price: input.price }).where(eq(cores.id, core.id))
    return done('Wystawiłeś chowańca na sprzedaż.')
  }),

  changePrice: act.input(z.object(offer)).mutation(async ({ ctx, input }) => {
    const core = await ownOffer(ctx.tx, ctx.actor.id, input.coreId)
    if (core.price === input.price) fail('Nieprawidłowa cena: oferta już tyle kosztuje.')
    await ctx.tx.update(cores).set({ price: input.price }).where(eq(cores.id, core.id))
    return done('Zmieniłeś cenę.')
  }),

  withdraw: act.input(z.object({ coreId: rules.id })).mutation(async ({ ctx, input }) => {
    const core = await ownOffer(ctx.tx, ctx.actor.id, input.coreId)
    await ctx.tx.update(cores).set({ status: 'idle', price: null }).where(eq(cores.id, core.id))
    return done('Wycofałeś ofertę sprzedaży chowańca.')
  }),

  withdrawAll: act.mutation(async ({ ctx }) => {
    const withdrawn = await ctx.tx
      .update(cores)
      .set({ status: 'idle', price: null })
      .where(and(eq(cores.ownerId, ctx.actor.id), eq(cores.status, 'market')))
      .returning({ id: cores.id })
    if (!withdrawn.length) fail('Nie masz na rynku żadnych ofert.')
    return done('Wycofałeś wszystkie swoje oferty.')
  }),

  /** `price` to cena, którą widział kupujący: zmiana oferty w ostatniej chwili nie uszczupli jego sakiewki. */
  buy: act.input(z.object(offer)).mutation(async ({ ctx, input }) => {
    const { actor, tx } = ctx
    const core = await lockOffer(tx, input.coreId)
    if (core.ownerId === actor.id) {
      fail(
        'Gratuluję! Kupiłeś chowańca od samego siebie. Wpłaciłeś już pieniądze na swoje konto bankowe, a Twój chowaniec został przetransportowany z Twojej polany na Twoją polanę. I czego Ci oczy wyłażą? Myślisz, że nie mam nic lepszego do roboty? Zajmij się czymś pożytecznym, a nie porządnym ludziom głowę zawracasz. I to już! Bo psem poszczuję.',
      )
    }
    const price = core.price!
    if (price !== input.price) fail('Sprzedający właśnie zmienił cenę. Sprawdź ofertę jeszcze raz.')
    await actor.pay(price, 'Nie stać Cię na zakup tego chowańca. Wróć, gdy zdobędziesz więcej pieniędzy.')
    await giveGold(tx, core.ownerId, price)
    await tx
      .update(cores)
      .set({ ownerId: actor.id, status: 'idle', price: null, separatePen: false })
      .where(eq(cores.id, core.id))
    await addLog(
      tx,
      core.ownerId,
      `${playerTag(actor)} ${actor.gendered('kupił', 'kupiła')} chowańca ${coreTag(core)}. Dostałeś ${formatNumber(price)} sztuk złota do banku.`,
      'market',
    )
    return done('Kupiłeś chowańca. Został on przetransportowany na Twoją polanę.')
  }),

  assassinate: act
    .input(z.object({ coreId: rules.id }))
    .mutation(({ ctx, input }) => assassinateCore(ctx.actor, input.coreId, 'market')),
})
