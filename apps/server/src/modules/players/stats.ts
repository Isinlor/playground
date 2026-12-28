import { STATS, type Stat } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { effectiveStats, equippedItems, maxManaOf } from '../../core/bonuses.ts'
import { mainRole } from '../../core/permissions.ts'
import type { Player } from '../../core/schema.ts'
import { page, router } from '../../core/trpc.ts'
import { activeEvent } from '../../core/world.ts'
import type { Executor } from '../../db/client.ts'
import { publicClass } from '../character/service.ts'
import { valarsOf } from '../pages/service.ts'
import { rogueEscapes } from '../rogue/schema.ts'
import { blessingGenitive } from '../temple/rules.ts'
import { deathsOf, membershipOf } from './profile.ts'
import { rankPoints } from './rank-points.ts'
import { reputationOf } from './service.ts'

/** Zdarzenie, które w tej okolicy podwaja albo połowi siłę czarów. */
async function magicEvent(tx: Executor, location: string): Promise<'breakthrough' | 'antimagic' | null> {
  const breakthrough = await activeEvent(tx, 'magic_breakthrough')
  if (breakthrough?.location === location) return 'breakthrough'
  const antimagic = await activeEvent(tx, 'antimagic_field')
  return antimagic?.location === location ? 'antimagic' : null
}

/** Ucieczki łotrzyka z lochów i to, jak długo straż będzie mu jeszcze pamiętać ostatnią. */
async function escapesOf(tx: Executor, { id, location }: Player) {
  const [record] = await tx.select().from(rogueEscapes).where(eq(rogueEscapes.playerId, id))
  const { attempts, successes, rememberedResets, unservedResets } = record ?? {
    attempts: 0,
    successes: 0,
    rememberedResets: 0,
    unservedResets: 0,
  }
  const wanted = location !== 'jail' && rememberedResets > 0
  return { attempts, successes, wanted: wanted ? { rememberedResets, unservedResets } : null }
}

export const statsRouter = router({
  /** Wszystko, co gracz wie o własnej postaci. */
  stats: page.query(async ({ ctx: { me, db } }) => {
    const { passwordHash, googleId, facebookId, ...character } = me
    const equipped = await equippedItems(db, me.id)
    const effective = effectiveStats(me, equipped)
    const { blessing, blessingValue } = me
    if (blessing && STATS.some((stat) => stat === blessing)) effective[blessing as Stat] += blessingValue
    return {
      ...character,
      effective,
      maxMana: maxManaOf(me, equipped),
      disguise: me.class === 'rogue' ? await publicClass(db, me) : null,
      escapes: me.class === 'rogue' ? await escapesOf(db, me) : null,
      blessingName: blessing && blessingGenitive(blessing),
      magicEvent: await magicEvent(db, me.location),
      rankPoints: rankPoints(me),
      ...deathsOf(me),
      role: await mainRole(db, me.id, me.gender),
      tribe: await membershipOf(db, me.id),
      reputation: await reputationOf(db, me.id),
      valars: await valarsOf(db, me.id),
    }
  }),
})
