import type { Outputs } from '@/lib/trpc'

export type Section = Outputs['newspaper']['draft'][number]['section']
/** Działy gazety w kolejności druku. */
export const SECTION_LABELS: Record<Section, string> = {
  news: 'Nowości',
  gossip: 'Ploty',
  court: 'Sąd Najwyższy',
  council: 'Rada Królewska',
  rulers: 'Serwis władców',
  chronicle: 'Kronika Orodlin',
  sensations: 'Sensacje',
  humour: 'Humor',
  interviews: 'Wywiady',
  classifieds: 'Ogłoszenia drobne',
  creative: 'Twórczość',
}
/** Dzieli spis treści na działy, w których coś jest. */
export const bySection = <T extends { section: Section }>(articles: T[]) =>
  (Object.keys(SECTION_LABELS) as Section[])
    .map((section) => ({ section, articles: articles.filter((article) => article.section === section) }))
    .filter((group) => group.articles.length)
