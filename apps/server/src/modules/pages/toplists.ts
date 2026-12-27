import type { VisitKind } from '@orodlin/shared'

/** Toplisty gier. Znacznik „nieodwiedzone” oznacza, że gracz dziś tam jeszcze nie głosował. */
export const TOPLISTS = [
  { kind: 'voteOne', name: 'MMORPG top 50', url: 'http://mmorpg.toplista.pl/?we=dellas' },
  { kind: 'voteTwo', name: 'Toplista gier top 50', url: 'http://rpgtextowe.topka.pl/?we=dellas' },
  { kind: 'voteThree', name: 'Gry online', url: 'http://graonline.toplista.pl/?we=orodlin' },
] as const satisfies readonly { kind: VisitKind; name: string; url: string }[]
