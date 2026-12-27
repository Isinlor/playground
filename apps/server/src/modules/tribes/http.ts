import { playerTag, TRIBE_LOGO } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import type { FastifyInstance } from 'fastify'
import { must } from '../../core/errors.ts'
import { tribes } from '../../core/schema.ts'
import { playerFromRequest } from '../../core/session.ts'
import { createCallerFactory, done } from '../../core/trpc.ts'
import { removeImage, saveImage, sendUploadError } from '../../core/uploads.ts'
import { db } from '../../db/client.ts'
import { NO_TRIBE } from './access.ts'
import { profileRouter } from './management.ts'
import { notifyTribe } from './service.ts'

const callerOf = createCallerFactory(profileRouter)

/** Wgrywanie herbu klanu (multipart), czego tRPC nie obsługuje. */
export async function tribeLogoRoute(app: FastifyInstance): Promise<void> {
  app.post('/api/tribes/logo', async (request, reply) => {
    try {
      const player = await playerFromRequest(request)
      // Formularz profilu otwiera tylko ktoś, kto może go zmieniać; tu obowiązują te same warunki.
      const { id } = await callerOf({ req: request, res: reply, player }).form()
      const logo = await saveImage(request, { folder: 'tribes', ...TRIBE_LOGO })
      const previous = await db.transaction(async (tx) => {
        const [tribe] = await tx
          .select({ logo: tribes.logo })
          .from(tribes)
          .where(eq(tribes.id, id))
          .for('update')
        await tx.update(tribes).set({ logo }).where(eq(tribes.id, id))
        await notifyTribe(tx, id, 'profileEdit', `Gracz ${playerTag(player!)} zmienił herb klanu.`)
        return must(tribe, NO_TRIBE).logo
      })
      await removeImage(previous)
      return done('Herb klanu został zmieniony.')
    } catch (error) {
      return sendUploadError(reply, error)
    }
  })
}
