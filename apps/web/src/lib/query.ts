import { keepPreviousData, type QueryClient, useQuery, useQueryClient } from '@tanstack/vue-query'
import { computed, type MaybeRefOrGetter, ref, toValue } from 'vue'
import { useRouter } from 'vue-router'
import { useFlash } from './flash'
import type { GameQuery } from './query-types'
import { type Api, type ApiError, api, toApiError } from './trpc'

type QueryProcedure<I, O> = { query: (input: I, options?: { signal?: AbortSignal }) => Promise<O> }
type MutationProcedure<I, O> = { mutate: (input: I) => Promise<O> }

/** Zapamiętuje, którą procedurę wskazano: `(api) => api.bank.overview` → ['bank', 'overview']. */
function pathOf(select: (api: Api) => unknown): string[] {
  const path: string[] = []
  const recorder: unknown = new Proxy(() => {}, {
    get(_target, key) {
      path.push(String(key))
      return recorder
    },
  })
  select(recorder as Api)
  return path
}

/**
 * Dane strony. Odświeżają się po każdej akcji gracza.
 *
 *   const bank = useGameQuery((api) => api.bank.overview)
 *   const profile = useGameQuery((api) => api.players.profile, () => ({ id: props.id }))
 */
export function useGameQuery<I, O>(
  select: (api: Api) => QueryProcedure<I, O>,
  input?: MaybeRefOrGetter<NoInfer<I>>,
  options: {
    enabled?: MaybeRefOrGetter<boolean>
    refetchInterval?: number
    /** Po zmianie `input` pokazuj poprzednie dane, dopóki nie przyjdą nowe. */
    keepPrevious?: boolean
  } = {},
): GameQuery<O> {
  const path = pathOf(select)
  return useQuery({
    queryKey: computed(() => [...path, toValue(input)]),
    queryFn: ({ signal }) => select(api).query(toValue(input) as I, { signal }),
    enabled: computed(() => toValue(options.enabled) ?? true),
    ...(options.refetchInterval ? { refetchInterval: options.refetchInterval } : {}),
    ...(options.keepPrevious ? { placeholderData: keepPreviousData } : {}),
  }) as GameQuery<O>
}

export interface ActionOutcome {
  message: string
  tone?: 'success' | 'info' | 'danger'
  goto?: string
}
export interface GameAction<I = never, O = unknown> {
  run: (input: I) => Promise<O | undefined>
  pending: boolean
  error: ApiError | null
}

/** Pobiera na nowo wszystkie dane widoczne na ekranie. */
export const refreshAll = (client: QueryClient) => client.invalidateQueries()

/**
 * Akcja gracza: wysyła mutację, pokazuje komunikat, odświeża dane na stronie
 * i przenosi gracza, jeśli serwer o to poprosi (`goto`).
 *
 *   const deposit = useAction((api) => api.bank.deposit)
 *   <ActionButton :action="deposit" :input="{ amount: 10 }">Zdeponuj</ActionButton>
 */
export function useAction<I, O>(
  select: (api: Api) => MutationProcedure<I, O>,
  options: {
    onSuccess?: (result: NoInfer<O>) => void
    /** Nie pokazuj komunikatu (strona wyświetla wynik po swojemu). */
    silent?: boolean
  } = {},
): GameAction<I, O> {
  const client = useQueryClient()
  const flash = useFlash()
  const router = useRouter()
  const pending = ref(false)
  const error = ref<ApiError | null>(null)

  async function run(input: I) {
    if (pending.value) return undefined
    pending.value = true
    error.value = null
    try {
      const result = await select(api).mutate(input)
      const outcome = result as ActionOutcome
      if (!options.silent) flash.show(outcome.message, outcome.tone ?? 'success')
      options.onSuccess?.(result)
      if (outcome.goto) {
        // Strażnik tras czyta dane gracza, więc muszą być świeże jeszcze przed przejściem.
        await client.refetchQueries({ queryKey: ['shell', 'me'] })
        flash.keepForNextPage()
        await router.push(outcome.goto)
      }
      void refreshAll(client)
      return result
    } catch (cause) {
      error.value = toApiError(cause)
      flash.show(error.value.message, 'danger')
      // Odmowa często oznacza, że stan na ekranie jest nieaktualny.
      void refreshAll(client)
      return undefined
    } finally {
      pending.value = false
    }
  }
  return {
    run,
    get pending() {
      return pending.value
    },
    get error() {
      return error.value
    },
  }
}
