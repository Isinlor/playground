import { BLESSINGS, DEITY_LABELS, formatNumber, isTown, plural, rules } from '@orodlin/shared'
import { z } from 'zod'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { rng } from '../../core/rng.ts'
import type { Player } from '../../core/schema.ts'
import { action, done, page, router } from '../../core/trpc.ts'
import {
  blessingGenitive,
  blessingValue,
  DEITY_BLESSINGS,
  DEITY_GENITIVE,
  FAITH_COSTS,
  GODDESSES,
  PRAYERS,
  type Prayer,
  permanentCost,
} from './rules.ts'

const ENERGY_PER_FAITH = 0.5
/** Rzut k10: 1–8 bóg wysłuchuje modlitwy, 9 milczy, 10 wpada w gniew. */
const SILENCE = 9
const WRATH = 10
const PRAYER_KEYS = Object.keys(PRAYERS) as [Prayer, ...Prayer[]]
const inTemple = action.meta({ at: 'town', alive: true })

function believer(player: Player) {
  const { deity, race } = player
  if (!deity) fail('Nie możesz modlić się w świątyni, ponieważ jesteś ateistą!')
  // Rasę ma każdy, kto dokończył tworzenie postaci; bez niej ta akcja jest niedostępna.
  return { deity, race: race! }
}
async function spendFaith(actor: Actor, faith: number): Promise<void> {
  if (actor.row.faith < faith) fail('Nie masz Punktów Wiary, aby się modlić!')
  await actor.update({ faith: actor.row.faith - faith })
}

export const templeRouter = router({
  overview: page.meta({ at: 'town' }).query(({ ctx: { me } }) => ({
    town: isTown(me.location) ? me.location : null,
    deity: me.deity,
    genitive: me.deity ? DEITY_GENITIVE[me.deity] : null,
    faith: me.faith,
    energy: me.energy,
    alive: me.hp > 0,
    blessing: me.blessing ? { to: blessingGenitive(me.blessing), value: me.blessingValue } : null,
    blessings:
      me.deity && me.race
        ? DEITY_BLESSINGS[me.deity].map((key) => ({
            key,
            to: blessingGenitive(key),
            cost: FAITH_COSTS[me.race!][key],
            permanentCost: permanentCost(key),
          }))
        : [],
  })),

  serve: inTemple.input(z.object({ faith: rules.amount })).mutation(async ({ ctx, input }) => {
    const { actor } = ctx
    if (!actor.row.deity) fail('Nie możesz pracować w świątyni, ponieważ jesteś ateistą!')
    await actor.spendEnergy(input.faith * ENERGY_PER_FAITH, 'Nie masz tyle energii!')
    await actor.update({ faith: actor.row.faith + input.faith })
    const worked = actor.gendered('Pracowałeś', 'Pracowałaś')
    const points = plural(input.faith, 'Punkt', 'Punkty', 'Punktów')
    return done(
      `${worked} przez pewien czas dla świątyni i zdobywasz ${formatNumber(input.faith)} ${points} Wiary.`,
    )
  }),

  pray: inTemple
    .input(
      z.object({
        blessing: z.enum(BLESSINGS, { error: 'Wybierz, o co prosisz' }),
        prayer: z.enum(PRAYER_KEYS),
      }),
    )
    .mutation(async ({ ctx, input }) => {
      const { actor } = ctx
      const { deity, race } = believer(actor.row)
      if (!DEITY_BLESSINGS[deity].includes(input.blessing)) {
        fail(`${DEITY_LABELS[deity]} nie obdarza takim błogosławieństwem.`)
      }
      if (actor.row.blessing) fail('Posiadasz już błogosławieństwo od boga!')
      await actor.spendEnergy(PRAYERS[input.prayer], 'Nie masz tyle energii!')
      await spendFaith(actor, FAITH_COSTS[race][input.blessing])

      const she = GODDESSES.includes(deity)
      const prayed = `${actor.gendered('Modliłeś', 'Modliłaś')} się przez pewien czas do ${DEITY_GENITIVE[deity]}`
      const roll = rng.int(1, WRATH)
      if (roll === WRATH) {
        await actor.update({ hp: 0 })
        return done(
          `${prayed}, lecz ${she ? 'ona okazała się nieprzychylna' : 'on okazał się nieprzychylny'}. Twe modły rozdrażniły bóstwo. ` +
            `Nagle posąg ${DEITY_GENITIVE[deity]} wystrzelił w Twoją stronę błyskawicę, która uśmierciła Cię na miejscu…`,
          { tone: 'danger' },
        )
      }
      if (roll === SILENCE) {
        return done(`${prayed}. Niestety, ${she ? 'została głucha' : 'został głuchy'} na Twe prośby.`, {
          tone: 'info',
        })
      }
      const value = blessingValue(input.blessing, input.prayer, actor.row.level)
      await actor.update({
        blessing: input.blessing,
        blessingValue: value,
        ...(input.blessing === 'hp' ? { hp: actor.row.hp + value } : {}),
      })
      return done(
        `${prayed}, ${she ? 'która okazała się zadowolona' : 'który okazał się zadowolony'} z Twej pobożności. ` +
          `Otrzymujesz błogosławieństwo do ${blessingGenitive(input.blessing)}: +${value}.`,
      )
    }),

  /** Trwała premia +1 za duży zapas Punktów Wiary, bez ryzyka i bez energii. */
  strengthen: inTemple
    .input(z.object({ blessing: z.enum(BLESSINGS, { error: 'Wybierz, o co prosisz' }) }))
    .mutation(async ({ ctx, input }) => {
      const { actor } = ctx
      const { blessing } = input
      const { deity } = believer(actor.row)
      if (!DEITY_BLESSINGS[deity].includes(blessing)) {
        fail(`${DEITY_LABELS[deity]} nie obdarza takim błogosławieństwem.`)
      }
      await spendFaith(actor, permanentCost(blessing))
      if (blessing !== 'hp') await actor.raise(blessing, 1)
      if (blessing === 'hp' || blessing === 'endurance') {
        await actor.update({
          maxHp: actor.row.maxHp + 1,
          ...(blessing === 'hp' ? { hp: actor.row.hp + 1 } : {}),
        })
      }
      const got = actor.gendered('Otrzymałeś', 'Otrzymałaś')
      return done(`${got} trwałą premię +1 do ${blessingGenitive(blessing)}.`)
    }),
})
