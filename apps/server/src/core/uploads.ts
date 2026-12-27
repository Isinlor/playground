import { randomUUID } from 'node:crypto'
import { mkdir, rm, writeFile } from 'node:fs/promises'
import { dirname, resolve, sep } from 'node:path'
import type {} from '@fastify/multipart'
import { TRPCError } from '@trpc/server'
import { getHTTPStatusCodeFromError } from '@trpc/server/http'
import type { FastifyReply, FastifyRequest } from 'fastify'
import { env } from '../env.ts'
import { fail, GameError } from './errors.ts'

export interface ImageLimits {
  /** Podkatalog w `UPLOAD_DIR`. */
  folder: string
  maxBytes: number
  maxWidth: number
  maxHeight: number
}
interface ImageInfo {
  extension: 'png' | 'jpg' | 'gif' | 'webp'
  width: number
  height: number
}

const PUBLIC_PREFIX = '/uploads/'
const FORBIDDEN_FORMAT = 'Niedozwolony format pliku (tylko png, jpg, gif oraz webp).'
const PNG_SIGNATURE = Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a])

function jpegSize(data: Buffer): Omit<ImageInfo, 'extension'> | null {
  let offset = 2
  while (offset + 9 < data.length) {
    if (data[offset] !== 0xff) return null
    const marker = data[offset + 1]!
    // SOF0-SOF15 niosą wymiary; C4, C8 i CC z tego zakresu to inne segmenty.
    if (marker >= 0xc0 && marker <= 0xcf && ![0xc4, 0xc8, 0xcc].includes(marker)) {
      return { height: data.readUInt16BE(offset + 5), width: data.readUInt16BE(offset + 7) }
    }
    offset += 2 + data.readUInt16BE(offset + 2)
  }
  return null
}

function webpSize(data: Buffer): Omit<ImageInfo, 'extension'> | null {
  switch (data.toString('latin1', 12, 16)) {
    case 'VP8X':
      return { width: data.readUIntLE(24, 3) + 1, height: data.readUIntLE(27, 3) + 1 }
    case 'VP8L': {
      const bits = data.readUInt32LE(21)
      return { width: (bits & 0x3fff) + 1, height: ((bits >> 14) & 0x3fff) + 1 }
    }
    case 'VP8 ':
      return { width: data.readUInt16LE(26) & 0x3fff, height: data.readUInt16LE(28) & 0x3fff }
    default:
      return null
  }
}

/** Rozpoznaje obrazek po zawartości; nazwa pliku i nagłówki przeglądarki nie mają znaczenia. */
export function inspectImage(data: Buffer): ImageInfo | null {
  if (data.length < 30) return null
  if (data.subarray(0, 8).equals(PNG_SIGNATURE)) {
    return { extension: 'png', width: data.readUInt32BE(16), height: data.readUInt32BE(20) }
  }
  if (['GIF87a', 'GIF89a'].includes(data.toString('latin1', 0, 6))) {
    return { extension: 'gif', width: data.readUInt16LE(6), height: data.readUInt16LE(8) }
  }
  if (data[0] === 0xff && data[1] === 0xd8) {
    const size = jpegSize(data)
    return size && { extension: 'jpg', ...size }
  }
  if (data.toString('latin1', 0, 4) === 'RIFF' && data.toString('latin1', 8, 12) === 'WEBP') {
    const size = webpSize(data)
    return size && { extension: 'webp', ...size }
  }
  return null
}

async function readFile(request: FastifyRequest, maxBytes: number): Promise<Buffer> {
  const tooLarge = `Rozmiar pliku nie może przekraczać ${Math.floor(maxBytes / 1000)} kB.`
  if (!request.isMultipart()) fail('Wybierz plik z obrazkiem.')
  const file = await request.file({ limits: { fileSize: maxBytes } })
  if (!file) return fail('Wybierz plik z obrazkiem.')
  try {
    const data = await file.toBuffer()
    return data.length ? data : fail('Wybierz plik z obrazkiem.')
  } catch (error) {
    if ((error as { code?: string }).code === 'FST_REQ_FILE_TOO_LARGE') fail(tooLarge)
    throw error
  }
}

/** Zapisuje obrazek z żądania pod losową nazwą i zwraca jego publiczną ścieżkę. */
export async function saveImage(request: FastifyRequest, limits: ImageLimits): Promise<string> {
  const data = await readFile(request, limits.maxBytes)
  const image = inspectImage(data)
  if (!image?.width || !image.height) return fail(FORBIDDEN_FORMAT)
  if (image.width > limits.maxWidth || image.height > limits.maxHeight) {
    fail(`Obrazek jest zbyt duży (dozwolone wymiary to ${limits.maxWidth}x${limits.maxHeight}px).`)
  }
  const name = `${limits.folder}/${randomUUID()}.${image.extension}`
  const path = resolve(env.UPLOAD_DIR, name)
  await mkdir(dirname(path), { recursive: true })
  await writeFile(path, data, { flag: 'wx' })
  return PUBLIC_PREFIX + name
}

/** Usuwa wcześniej zapisany obrazek; adresy spoza `UPLOAD_DIR` pomija. */
export async function removeImage(path: string | null): Promise<void> {
  if (!path?.startsWith(PUBLIC_PREFIX)) return
  const root = resolve(env.UPLOAD_DIR)
  const file = resolve(root, path.slice(PUBLIC_PREFIX.length))
  if (file.startsWith(root + sep)) await rm(file, { force: true })
}

/** Odpowiedź na nieudane wgranie pliku: treść błędu gry trafia do gracza, reszta do obsługi błędów. */
export function sendUploadError(reply: FastifyReply, error: unknown): FastifyReply {
  if (!(error instanceof GameError || (error instanceof TRPCError && error.code === 'UNAUTHORIZED'))) {
    throw error
  }
  return reply.code(getHTTPStatusCodeFromError(error)).send({ message: error.message })
}
