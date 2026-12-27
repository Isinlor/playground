import type { VisitKind } from '@orodlin/shared'
import { watch } from 'vue'
import { useMe } from './me'
import { useAction } from './query'

/** Gasi znacznik „nowe” przy odnośniku do tej strony, gdy gracz ją otworzy. */
export function useVisited(kind: Extract<VisitKind, 'news' | 'updates' | 'changes' | 'chronicles'>) {
  const { me } = useMe()
  const visited = useAction((api) => api.pages.visited, { silent: true })
  watch(
    () => me.value?.unseen.includes(kind) ?? false,
    (unseen) => {
      if (unseen) void visited.run({ kind })
    },
    { immediate: true },
  )
}
