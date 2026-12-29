import { formatNumber, plural, rules } from '@orodlin/shared'
import { z } from 'zod'
import type { Actor } from '../../../core/actor.ts'
import { fail } from '../../../core/errors.ts'
import { action, done, page, router } from '../../../core/trpc.ts'
import { isAssassinated } from '../../rogue/service.ts'
import { GOLD_PER_HP, healingCost, pricePerHp, resurrect } from '../healing.ts'

const act = action.meta({ at: 'town' })

/** Ofiary zamachu szpital nie przyjmie aż do resetu. */
async function admit(actor: Actor): Promise<void> {
  if (await isAssassinated(actor.tx, actor.id)) {
    fail(
      'Dokonano na tobie udanego zamachu, więc niestety nie możesz zostać przywrócony do życia. ' +
        'Dusza złączy się z ciałem po najbliższym resecie.',
    )
  }
}
async function heal(actor: Actor, points: number): Promise<void> {
  await admit(actor)
  actor.requireAlive('Musisz być wskrzeszony, nie uleczony!')
  const missing = actor.row.maxHp - actor.row.hp
  if (missing <= 0) fail('Nie marnuj mojego czasu!')
  if (points > missing) fail(`Brakuje ci tylko ${missing} punktów życia.`)
  const price = Math.ceil(points * (await pricePerHp(actor.tx, actor.id)))
  await actor.pay(price, `Nie stać cię na leczenie. Potrzebujesz [b]${formatNumber(price)}[/b] sztuk złota.`)
  await actor.update({ hp: actor.row.hp + points })
}

export const hospitalRouter = router({
  overview: page.meta({ at: 'town' }).query(async ({ ctx }) => {
    const { me, db } = ctx
    const perHp = await pricePerHp(db, me.id)
    const missing = Math.max(0, me.maxHp - me.hp)
    return {
      dead: me.hp <= 0,
      missing,
      cost: await healingCost(db, me),
      perHp,
      discounted: perHp < GOLD_PER_HP,
      /** Tyle punktów życia gracz może wyleczyć za złoto, które ma przy sobie. */
      affordable: Math.min(missing, Math.floor(Math.max(0, me.gold) / perHp)),
      charmed: me.resurrectionCharm > 0,
    }
  }),

  healAll: act.mutation(async ({ ctx }) => {
    await heal(ctx.actor, ctx.actor.row.maxHp - ctx.actor.row.hp)
    return done(`Jesteś kompletnie ${ctx.actor.gendered('wyleczony', 'wyleczona')}.`)
  }),

  heal: act.input(z.object({ points: rules.amount })).mutation(async ({ ctx, input }) => {
    await heal(ctx.actor, input.points)
    const points = plural(input.points, 'punkt', 'punkty', 'punktów')
    return done(`${ctx.actor.gendered('Uleczyłeś', 'Uleczyłaś')} [b]${input.points}[/b] ${points} życia.`)
  }),

  resurrect: act.mutation(async ({ ctx }) => {
    await admit(ctx.actor)
    return done(await resurrect(ctx.actor))
  }),
})
