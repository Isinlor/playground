import { rules } from '@orodlin/shared'
import { z } from 'zod'
import { must } from '../../core/errors.ts'
import { content } from '../../core/seed.ts'
import { page, router } from '../../core/trpc.ts'

/**
 * Pradawne kroniki: archiwum dwóch królestw, z których wyrósł Orodlin. To zamknięte,
 * tylko czytane teksty, dlatego leżą w plikach, a nie w bazie.
 */
type AncientText = { title: string; author: string | null; body: string }
type Library = Record<string, AncientText>
/** [id, imię, ranga, rasa, poziom, wiek] */
type Member = [number, string, string, string, number, number]
interface Kingdom {
  members: Member[]
  heroes: { name: string; fame: string }[]
  astral: { era: string; tribes: string[] }[]
  library: { tales: number[]; poetry: number[] }
}
interface Kingdoms {
  wasteland: Kingdom
  vallheru: Kingdom & { newspaper: { name: string; articles: number[] }[][] }
}

const files = new Map<string, Promise<unknown>>()
function load<T>(name: string): Promise<T> {
  const file = files.get(name) ?? content(`ancient-${name}`)
  files.set(name, file)
  return file as Promise<T>
}
const MEMBERS_PER_PAGE = 50
const realm = z.enum(['wasteland', 'vallheru'])
const COLLECTIONS = [
  'wasteland-library',
  'wasteland-chronicle',
  'vallheru-library',
  'vallheru-newspaper',
] as const

const spines = (texts: Library, ids: number[]) =>
  ids.map((id) => ({ id, title: texts[id]!.title, author: texts[id]!.author }))

export const ancientRouter = router({
  members: page
    .input(z.object({ realm, page: rules.id, name: z.string().trim().max(50) }))
    .query(async ({ input }) => {
      const { members } = (await load<Kingdoms>('kingdoms'))[input.realm]
      const wanted = input.name.toLowerCase()
      const found = members.filter(([, name]) => name.toLowerCase().includes(wanted))
      const from = (input.page - 1) * MEMBERS_PER_PAGE
      return {
        total: found.length,
        pages: Math.max(1, Math.ceil(found.length / MEMBERS_PER_PAGE)),
        members: found
          .slice(from, from + MEMBERS_PER_PAGE)
          .map(([id, name, rank, race, level, age]) => ({ id, name, rank, race, level, age })),
      }
    }),

  fame: page.input(z.object({ realm })).query(async ({ input }) => {
    const { heroes, astral } = (await load<Kingdoms>('kingdoms'))[input.realm]
    return { heroes, astral }
  }),

  library: page.input(z.object({ realm })).query(async ({ input }) => {
    const { library } = (await load<Kingdoms>('kingdoms'))[input.realm]
    const texts = await load<Library>(`${input.realm}-library`)
    return { tales: spines(texts, library.tales), poetry: spines(texts, library.poetry) }
  }),

  chronicle: page.query(async () => {
    const texts = await load<Library>('wasteland-chronicle')
    return spines(texts, Object.keys(texts).map(Number))
  }),

  newspaper: page.query(async () => {
    const { newspaper } = (await load<Kingdoms>('kingdoms')).vallheru
    const texts = await load<Library>('vallheru-newspaper')
    return newspaper.map((sections, index) => ({
      number: index + 1,
      sections: sections.map(({ name, articles }) => ({ name, articles: spines(texts, articles) })),
    }))
  }),

  text: page
    .input(z.object({ collection: z.enum(COLLECTIONS), id: rules.id }))
    .query(async ({ input }) =>
      must((await load<Library>(input.collection))[input.id], 'Ten zwój rozsypał się w pył.'),
    ),
})
