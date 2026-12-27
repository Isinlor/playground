import { useQueryClient } from '@tanstack/vue-query'
import { onScopeDispose, watch } from 'vue'
import { useMe } from './me'
import { api } from './trpc'

/** Odświeża dane, gdy serwer zgłosi zmianę (list, wpis w dzienniku, atak innego gracza). */
export function useLiveUpdates() {
  const client = useQueryClient()
  const { me } = useMe()
  let stop: (() => void) | undefined

  watch(
    () => me.value?.id,
    (id) => {
      stop?.()
      stop = undefined
      if (!id) return
      const subscription = api.shell.live.subscribe(undefined, {
        onData(event) {
          void client.invalidateQueries({ queryKey: ['shell', 'me'] })
          if (event !== 'me') void client.invalidateQueries({ queryKey: [event] })
        },
      })
      stop = () => subscription.unsubscribe()
    },
    { immediate: true },
  )
  onScopeDispose(() => stop?.())
}
