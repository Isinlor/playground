import { type ActionOutcome, type GameAction, useAction } from './query'
import { RequestError } from './trpc'

async function send(path: string, file: File | null): Promise<ActionOutcome> {
  if (!file) throw new RequestError('Nie wybrałeś pliku!', 'BAD_REQUEST')
  const body = new FormData()
  body.append('file', file)
  const response = await fetch(path, { method: 'POST', body })
  const result = (await response.json().catch(() => ({}))) as { message?: string; code?: string }
  if (!response.ok) {
    throw new RequestError(result.message ?? 'Nie udało się wysłać pliku.', result.code ?? 'BAD_REQUEST')
  }
  return { message: result.message ?? '' }
}

/**
 * Akcja wgrywająca obrazek; po stronie serwera odpowiada jej `imageUpload`.
 *
 *   const upload = useUpload('/api/konto/awatar')
 *   <ActionForm :action="upload" :input="{ file }" submit="Wyślij"><FileField v-model="file" … /></ActionForm>
 */
export const useUpload = (path: string): GameAction<{ file: File | null }, ActionOutcome> =>
  useAction(() => ({ mutate: ({ file }: { file: File | null }) => send(path, file) }))
