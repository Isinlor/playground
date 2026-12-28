import { playerTag, TRIBE_LOGO } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import type { FastifyInstance } from 'fastify'
import { imageUpload } from '../../core/image-upload.ts'
import { tribes } from '../../core/schema.ts'
import { AT_TRIBES, lockMembership } from './access.ts'
import { notifyTribe } from './service.ts'

/** Wgrywanie herbu klanu. */
export async function tribeLogoRoute(app: FastifyInstance): Promise<void> {
  imageUpload(app, '/api/klan/herb', {
    rules: { folder: 'herby', ...TRIBE_LOGO },
    meta: AT_TRIBES,
    async save({ actor, tx, image }) {
      const membership = await lockMembership(tx, actor.id)
      membership.require('profileEdit')
      const { id, logo } = membership.tribe
      await tx.update(tribes).set({ logo: image }).where(eq(tribes.id, id))
      await notifyTribe(tx, id, 'profileEdit', `Gracz ${playerTag(actor)} zmienił herb klanu.`)
      return { message: 'Herb klanu został zmieniony.', replaced: logo }
    },
  })
}
