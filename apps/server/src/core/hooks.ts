import type { Tx } from '../db/client.ts'

/**
 * Punkty zaczepienia modułów. Każdy moduł dba o własne dane w
 * `modules/<dziedzina>/hooks.ts`; rdzeń wywołuje haki, nie znając modułów.
 */
export interface ModuleHooks {
  /** Dane startowe świata. Wywoływane raz, na pustej bazie. */
  seed?: (tx: Tx) => Promise<void>
  /** Każdy reset (11 razy na dobę). */
  every?: (tx: Tx) => Promise<void>
  /** Tylko główny reset o północy, po hakach `every`. */
  daily?: (tx: Tx) => Promise<void>
  /**
   * Restart postaci: moduł usuwa dorobek gracza ze swoich tabel. `hard` oznacza
   * pełne wyczyszczenie konta przez administratora.
   */
  resetPlayer?: (tx: Tx, playerId: number, hard: boolean) => Promise<void>
  /**
   * Nowa era: moduł opróżnia swoje tabele z tego, co gracze zdobyli w poprzedniej. Wiersze graczy,
   * klany, przedmioty, surowce i ustawienia świata czyści `startNewEra` w module `admin`.
   */
  newEra?: (tx: Tx) => Promise<void>
}
