import type { FastifyInstance } from 'fastify'
import { imageUpload } from '../../core/image-upload.ts'
import { setAvatar } from './service.ts'

export async function avatarRoutes(app: FastifyInstance): Promise<void> {
  imageUpload(app, '/api/konto/awatar', {
    rules: { folder: 'awatary', maxBytes: 30 * 1024, maxWidth: 800, maxHeight: 800 },
    meta: { incomplete: true, during: '*' },
    async save({ actor, tx, image }) {
      const replaced = await setAvatar(tx, actor.id, image)
      return { message: 'Awatar został załadowany!', replaced }
    },
  })
}
