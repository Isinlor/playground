import type { Permission } from '@orodlin/shared'
import { computed } from 'vue'
import { useGameQuery } from './query'

/** Zalogowany gracz (null = gość). Dane są współdzielone przez całą aplikację. */
export function useMe() {
  const query = useGameQuery((api) => api.shell.me)
  const me = computed(() => query.data.value ?? null)
  const can = (permission: Permission) => me.value?.permissions.includes(permission) ?? false
  return { me, can, query }
}
