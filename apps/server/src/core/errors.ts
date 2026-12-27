import { TRPCError } from '@trpc/server'

/** Błąd reguł gry: treść (po polsku) trafia wprost do gracza. */
export class GameError extends TRPCError {
  constructor(message: string, code: TRPCError['code'] = 'BAD_REQUEST') {
    super({ code, message })
    this.name = 'GameError'
  }
}

export function fail(message: string): never {
  throw new GameError(message)
}
export function forbid(message = 'Nie masz uprawnień, by to zrobić.'): never {
  throw new GameError(message, 'FORBIDDEN')
}
export function notFound(message = 'Nie znaleziono.'): never {
  throw new GameError(message, 'NOT_FOUND')
}
/** Zwraca wartość albo przerywa akcję błędem 404. */
export function must<T>(value: T | null | undefined, message?: string): T {
  if (value === null || value === undefined) notFound(message)
  return value as T
}
