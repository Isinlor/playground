import { eq } from 'drizzle-orm'
import type { FastifyInstance } from 'fastify'
import { z } from 'zod'
import { fail } from '../../core/errors.ts'
import { imageUpload } from '../../core/image-upload.ts'
import { roles } from '../../core/schema.ts'
import { record } from './access.ts'
import { assertMasters, findRole } from './ranks.ts'

const target = z.object({ roleId: z.coerce.number().int().positive(), gender: z.enum(['male', 'female']) })

export async function roleIconRoutes(app: FastifyInstance): Promise<void> {
  imageUpload(app, '/api/panel/role/:roleId/obrazek/:gender', {
    rules: { folder: 'rangi', maxBytes: 100 * 1024, maxWidth: 128, maxHeight: 128 },
    meta: { can: 'editGroups', incomplete: true, during: '*' },
    async save({ actor, permissions, tx, image, params }) {
      const { success, data } = target.safeParse(params)
      if (!success) return fail('Nie ma takiej rangi.')
      const role = await findRole(tx, data.roleId)
      await assertMasters(tx, permissions, role.id)
      const column = `${data.gender}Icon` as const
      await tx
        .update(roles)
        .set({ [column]: image })
        .where(eq(roles.id, role.id))
      await record({ actor, permissions, tx }, `Nowy obrazek rangi: ${role.maleName}.`)
      return { message: 'Pomyślnie zmieniono ustawienia obrazków.', replaced: role[column] }
    },
  })
}
