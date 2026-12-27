import { rules } from '@orodlin/shared'
import { and, eq, isNotNull } from 'drizzle-orm'
import { z } from 'zod'
import { must } from '../../../core/errors.ts'
import { monsters } from '../../../core/schema.ts'
import { publicPage, router } from '../../../core/trpc.ts'

export const bestiaryRouter = router({
  /** Każdy gatunek raz, choćby żył w kilku okolicach. */
  list: publicPage.query(async ({ ctx }) => {
    const rows = await ctx.db
      .select({ id: monsters.id, name: monsters.name, level: monsters.level, hp: monsters.hp })
      .from(monsters)
      .where(isNotNull(monsters.location))
      .orderBy(monsters.level, monsters.id)
    return [...new Map(rows.toReversed().map((row) => [row.name, row])).values()].reverse()
  }),

  monster: publicPage.input(z.object({ id: rules.id })).query(async ({ ctx, input }) => {
    const [monster] = await ctx.db
      .select({
        id: monsters.id,
        name: monsters.name,
        level: monsters.level,
        hp: monsters.hp,
        description: monsters.description,
        avatar: monsters.avatar,
      })
      .from(monsters)
      .where(and(eq(monsters.id, input.id), isNotNull(monsters.location)))
    return must(monster, 'Nie ma takiej bestii.')
  }),
})
