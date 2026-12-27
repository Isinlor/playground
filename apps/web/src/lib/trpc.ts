import type { AppRouter } from '@orodlin/server'
import {
  createTRPCClient,
  httpBatchLink,
  httpSubscriptionLink,
  splitLink,
  TRPCClientError,
} from '@trpc/client'
import type { inferRouterInputs, inferRouterOutputs } from '@trpc/server'

const url = '/api/trpc'

export const api = createTRPCClient<AppRouter>({
  links: [
    splitLink({
      condition: (op) => op.type === 'subscription',
      true: httpSubscriptionLink({ url }),
      false: httpBatchLink({ url, headers: { 'x-orodlin-client': 'web' }, maxURLLength: 4000 }),
    }),
  ],
})
export type Api = typeof api
export type Inputs = inferRouterInputs<AppRouter>
/** Typy odpowiedzi, np. `Outputs['bank']['overview']`. */
export type Outputs = inferRouterOutputs<AppRouter>

export interface ApiError {
  message: string
  code: string
  fields: Record<string, string[] | undefined> | null
}
export function toApiError(error: unknown): ApiError {
  if (error instanceof TRPCClientError && error.data) {
    return { message: error.message, code: error.data.code, fields: error.data.fields ?? null }
  }
  return { message: 'Brak połączenia z krainą. Spróbuj ponownie za chwilę.', code: 'OFFLINE', fields: null }
}
