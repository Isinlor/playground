import { describe, expect, it } from 'vitest'
import { readImage } from './uploads.ts'

const webp = (chunk: string, write: (bytes: Buffer) => void) => {
  const bytes = Buffer.alloc(40)
  bytes.write('RIFF', 0, 'latin1')
  bytes.write(`WEBP${chunk}`, 8, 'latin1')
  write(bytes)
  return bytes
}

describe('readImage', () => {
  it('czyta wymiary wszystkich odmian WebP', () => {
    const size = { extension: 'webp', width: 200, height: 120 }
    const extended = webp('VP8X', (bytes) => {
      bytes.writeUIntLE(199, 24, 3)
      bytes.writeUIntLE(119, 27, 3)
    })
    const lossless = webp('VP8L', (bytes) => bytes.writeUInt32LE((119 << 14) | 199, 21))
    const lossy = webp('VP8 ', (bytes) => {
      bytes.writeUInt16LE(200, 26)
      bytes.writeUInt16LE(120, 28)
    })
    for (const image of [extended, lossless, lossy]) expect(readImage(image)).toEqual(size)
  })
  it('odrzuca pliki, które tylko udają obrazek', () => {
    expect(readImage(webp('ABCD', () => {}))).toBeNull()
    expect(readImage(Buffer.from('<svg xmlns="http://www.w3.org/2000/svg"></svg>'))).toBeNull()
    expect(readImage(Buffer.alloc(0))).toBeNull()
  })
})
