import '@fastify/multipart'
import { randomUUID } from 'node:crypto'
import { mkdir, rm, writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import type { FastifyRequest } from 'fastify'
import { env } from '../env.ts'
import { fail } from './errors.ts'

export interface ImageRules {
  /** Podkatalog w `UPLOAD_DIR`, np. „awatary”. */
  folder: string
  maxBytes: number
  maxWidth: number
  maxHeight: number
}
interface ImageInfo {
  extension: 'png' | 'gif' | 'jpg' | 'webp'
  width: number
  height: number
}

const PNG_SIGNATURE = Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a])

/** Rozmiar JPEG-a zapisany jest w pierwszym segmencie SOF. */
function readJpeg(bytes: Buffer): ImageInfo | null {
  let offset = 2
  while (offset + 9 <= bytes.length && bytes[offset] === 0xff) {
    const marker = bytes[offset + 1]!
    const isFrame = marker >= 0xc0 && marker <= 0xcf && ![0xc4, 0xc8, 0xcc].includes(marker)
    if (isFrame) {
      return {
        extension: 'jpg',
        height: bytes.readUInt16BE(offset + 5),
        width: bytes.readUInt16BE(offset + 7),
      }
    }
    offset += 2 + bytes.readUInt16BE(offset + 2)
  }
  return null
}

/** WebP ma trzy odmiany: rozszerzoną, bezstratną i zwykłą; każda inaczej zapisuje wymiary. */
function readWebp(bytes: Buffer): ImageInfo | null {
  const extension = 'webp'
  switch (bytes.toString('latin1', 12, 16)) {
    case 'VP8X':
      return { extension, width: bytes.readUIntLE(24, 3) + 1, height: bytes.readUIntLE(27, 3) + 1 }
    case 'VP8L': {
      const bits = bytes.readUInt32LE(21)
      return { extension, width: (bits & 0x3fff) + 1, height: ((bits >> 14) & 0x3fff) + 1 }
    }
    case 'VP8 ':
      return {
        extension,
        width: bytes.readUInt16LE(26) & 0x3fff,
        height: bytes.readUInt16LE(28) & 0x3fff,
      }
    default:
      return null
  }
}

/** Rozpoznaje obrazek po zawartości; nazwy pliku i nagłówków przeglądarki nie bierzemy pod uwagę. */
export function readImage(bytes: Buffer): ImageInfo | null {
  if (bytes.length >= 24 && bytes.subarray(0, 8).equals(PNG_SIGNATURE)) {
    return { extension: 'png', width: bytes.readUInt32BE(16), height: bytes.readUInt32BE(20) }
  }
  if (bytes.length >= 10 && /^GIF8[79]a$/.test(bytes.toString('latin1', 0, 6))) {
    return { extension: 'gif', width: bytes.readUInt16LE(6), height: bytes.readUInt16LE(8) }
  }
  if (bytes.length >= 4 && bytes[0] === 0xff && bytes[1] === 0xd8) return readJpeg(bytes)
  if (bytes.length >= 30 && /^RIFF.{4}WEBP$/s.test(bytes.toString('latin1', 0, 12))) return readWebp(bytes)
  return null
}

/** Zapisuje przesłany obrazek pod losową nazwą i zwraca jego publiczny adres `/uploads/…`. */
export async function saveImage(request: FastifyRequest, rules: ImageRules): Promise<string> {
  const tooBig = `Plik jest za duży. Może mieć najwyżej ${Math.floor(rules.maxBytes / 1024)} kB.`
  const file = await request.file({ limits: { fileSize: rules.maxBytes } })
  if (!file) fail('Nie wybrałeś pliku!')
  const bytes = await file.toBuffer().catch(() => fail(tooBig))
  if (!bytes.length) fail('Nie wybrałeś pliku!')
  const image = readImage(bytes)
  if (!image) fail('Zły typ pliku! Dozwolone są obrazki JPG, PNG, GIF i WebP.')
  if (image.width > rules.maxWidth || image.height > rules.maxHeight) {
    fail(`Obrazek może mieć najwyżej ${rules.maxWidth} × ${rules.maxHeight} pikseli.`)
  }
  const name = `${randomUUID()}.${image.extension}`
  await mkdir(join(env.UPLOAD_DIR, rules.folder), { recursive: true })
  await writeFile(join(env.UPLOAD_DIR, rules.folder, name), bytes)
  return `/uploads/${rules.folder}/${name}`
}

const UPLOADED = /^\/uploads\/([\w-]+)\/([\w-]+\.(?:png|gif|jpg|webp))$/

/** Usuwa wcześniej przesłany obrazek; adresy spoza `/uploads/` zostawia w spokoju. */
export async function removeImage(path: string | null): Promise<void> {
  const [, folder, name] = UPLOADED.exec(path ?? '') ?? []
  if (folder && name) await rm(join(env.UPLOAD_DIR, folder, name), { force: true })
}
