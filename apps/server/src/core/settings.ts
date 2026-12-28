import { eq, sql } from 'drizzle-orm'
import type { Executor } from '../db/client.ts'
import { settings } from './schema.ts'

/** Znane ustawienia świata wraz z wartościami domyślnymi. */
export const SETTING_DEFAULTS = {
  /** Numer ery i dzień w erze. */
  era: 1,
  day: 1,
  /** Powód zamknięcia gry przez budowniczych / przez władze (null = otwarta). */
  closedByTech: null as string | null,
  closedByAdmin: null as string | null,
  registrationOpen: true,
  registrationClosedReason: '',
  /** Znaczniki meta strony dla wyszukiwarek; pusty opis zostawia ten z `index.html`. */
  metaKeywords: '',
  metaDescription: '',
  /** Bohater, który pokonał strażnika portalu w tej erze. */
  heroId: null as number | null,
  /** Klan, który ukończył astralną machinę w tej erze. */
  astralTribeId: null as number | null,
  /** Artefakt, który bohater tej ery zabrał z portalu (null = skarb wciąż czeka). */
  portalPrize: null as 'armor' | 'sword' | 'staff' | 'cape' | null,
  /** Pula fragmentów map skarbu pozostałych do znalezienia. */
  maps: 100,
  caravan: false,
  /** Ilu graczy może naraz przebywać w grze. */
  maxOnline: 120,
  visitsToday: 0,
  visitsTotal: 0,
  playersEver: 0,
  onlineRecord: { count: 0, at: null } as { count: number; at: string | null },
  pollTurnoutRecord: { percent: 0, at: null } as { percent: number; at: string | null },
  currentMarriage: null as number | null,
  slotJackpot: 5000,
  blackjackBank: 0,
  /** Do tej chwili (ISO) po ostatnim resecie gracze nie mogą się atakować. */
  truceUntil: null as string | null,
  /** Zmienia się raz dziennie; decyduje, które wydobycie w kanałach jest dostępne. */
  dailySeed: 1,
}
export type SettingKey = keyof typeof SETTING_DEFAULTS
export type SettingValue<K extends SettingKey> = (typeof SETTING_DEFAULTS)[K]

export async function getSetting<K extends SettingKey>(tx: Executor, key: K): Promise<SettingValue<K>> {
  const [row] = await tx.select().from(settings).where(eq(settings.key, key))
  return (row ? row.value : SETTING_DEFAULTS[key]) as SettingValue<K>
}

export async function getSettings<K extends SettingKey>(
  tx: Executor,
  ...keys: K[]
): Promise<{ [P in K]: SettingValue<P> }> {
  const rows = await tx.select().from(settings)
  const found = new Map(rows.map((r) => [r.key, r.value]))
  return Object.fromEntries(keys.map((k) => [k, found.has(k) ? found.get(k) : SETTING_DEFAULTS[k]])) as {
    [P in K]: SettingValue<P>
  }
}

export async function setSetting<K extends SettingKey>(
  tx: Executor,
  key: K,
  value: SettingValue<K>,
): Promise<void> {
  const json = sql`${JSON.stringify(value)}::jsonb`
  await tx
    .insert(settings)
    .values({ key, value: json })
    .onConflictDoUpdate({ target: settings.key, set: { value: json } })
}

/** Atomowo zwiększa liczbowe ustawienie i zwraca nową wartość. */
export async function bumpSetting(
  tx: Executor,
  key: {
    [K in SettingKey]: SettingValue<K> extends number ? K : never
  }[SettingKey],
  by = 1,
): Promise<number> {
  const initial = SETTING_DEFAULTS[key] + by
  const [row] = await tx
    .insert(settings)
    .values({ key, value: sql`${JSON.stringify(initial)}::jsonb` })
    .onConflictDoUpdate({
      target: settings.key,
      set: { value: sql`to_jsonb((${settings.value})::text::numeric + ${by}::numeric)` },
    })
    .returning()
  return Number(row!.value)
}
