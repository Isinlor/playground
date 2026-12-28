import type { Permission } from '@orodlin/shared'
import { getHTTPStatusCodeFromError } from '@trpc/server/http'
import type { FastifyInstance } from 'fastify'
import type { Tx } from '../db/client.ts'
import type { Actor } from './actor.ts'
import { GameError } from './errors.ts'
import { playerFromRequest } from './session.ts'
import { type ProcedureMeta, performAction } from './trpc.ts'
import { type ImageRules, removeImage, saveImage } from './uploads.ts'

export interface ImageUpload {
  rules: ImageRules
  meta?: ProcedureMeta
  /** Zapisuje adres obrazka w bazie i zwraca komunikat oraz adres zastąpionego obrazka. */
  save: (context: {
    actor: Actor
    permissions: Set<Permission>
    tx: Tx
    image: string
    /** Parametry ze ścieżki, np. `:roleId`. */
    params: unknown
  }) => Promise<{ message: string; replaced: string | null }>
}

/**
 * Trasa przyjmująca jeden obrazek od zalogowanego gracza. Po stronie klienta
 * odpowiada jej `useUpload(path)`.
 */
export function imageUpload(
  app: FastifyInstance,
  path: string,
  { rules, meta = {}, save }: ImageUpload,
): void {
  app.post(path, async (request, reply) => {
    try {
      const player = await playerFromRequest(request)
      if (!player) throw new GameError('Musisz się zalogować.', 'UNAUTHORIZED')
      // Plik odbieramy przed transakcją, żeby wolne łącze nie trzymało blokady wiersza.
      const image = await saveImage(request, rules)
      const { message, replaced } = await performAction(player.id, meta, (context) =>
        save({ ...context, image, params: request.params }),
      ).catch(async (error: unknown) => {
        await removeImage(image)
        throw error
      })
      await removeImage(replaced)
      return { message }
    } catch (error) {
      if (!(error instanceof GameError)) throw error
      return reply.code(getHTTPStatusCodeFromError(error)).send({ message: error.message, code: error.code })
    }
  })
}
