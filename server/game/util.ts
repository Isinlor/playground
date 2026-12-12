// =============================================================================
// Small validation helpers for the game logic (agent: server-core).
//
// Handlers validate EVERYTHING before mutating anything. A failed check throws a GameError whose message
// is sent back to the client as {t:'error', error}; any other exception is a bug (logged, generic error).
// =============================================================================

/** A rejected request; the message is safe to show to the player. */
export class GameError extends Error {
  constructor(message: string) {
    super(message);
    this.name = 'GameError';
  }
}

/** Rejects the current request. */
export function fail(message: string): never {
  throw new GameError(message);
}

export function hasOwn(obj: object, key: PropertyKey): boolean {
  return Object.prototype.hasOwnProperty.call(obj, key);
}

/** Own-property lookup: never returns inherited members such as `constructor` or `__proto__`. */
export function getOwn<T>(rec: Record<string, T>, key: unknown): T | undefined {
  return typeof key === 'string' && Object.prototype.hasOwnProperty.call(rec, key) ? rec[key] : undefined;
}

export function isSafeInt(v: unknown): v is number {
  return typeof v === 'number' && Number.isSafeInteger(v);
}

/** A safe integer within [min, max], else fail(`Invalid <what>`). */
export function requireInt(v: unknown, min: number, max: number, what: string): number {
  if (!isSafeInt(v) || v < min || v > max) fail(`Invalid ${what}`);
  return v;
}

/** A non-empty string of at most maxLen characters, else fail(`Invalid <what>`). */
export function requireString(v: unknown, what: string, maxLen = 64): string {
  if (typeof v !== 'string' || v.length === 0 || v.length > maxLen) fail(`Invalid ${what}`);
  return v;
}

/** Squared Euclidean distance between two tiles. */
export function dist2(ax: number, ay: number, bx: number, by: number): number {
  return (ax - bx) * (ax - bx) + (ay - by) * (ay - by);
}
