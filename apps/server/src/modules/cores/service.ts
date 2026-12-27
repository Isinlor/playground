import { and, asc, desc, eq, ne, sql } from 'drizzle-orm'
import type { Executor } from '../../db/client.ts'
import { playerCores } from './schema.ts'

const SPECIES_NAMES = [
  'Łasica',
  'Sokół',
  'Zmutowany żądlak',
  'Jeleń',
  'Dzik',
  'Pustynny wąż',
  'Wielki orzeł',
  'Wilk',
  'Wielki skorpion',
  'Bizon',
  'Olbrzymi jaszczur',
  'Niedźwiedź',
  'Tygrys',
  'Nosorożec',
  'Olifant',
  'Harpia',
  'Pegaz',
  'Minotaur',
  'Centaur',
  'Jednorożec',
  'Gorgona',
  'Gryf',
  'Astralny Wojownik',
  'Feniks',
  'Mantikora',
  'Behemot',
  'Hydra',
  'Zielony smok',
  'Czerwony smok',
  'Czarny smok',
] as const
/** Nazwa gatunku chowańca (numery od 1). */
export const speciesName = (speciesId: number): string => SPECIES_NAMES[speciesId - 1] ?? 'Chowaniec'

export interface OutpostCore {
  id: number
  speciesId: number
  name: string
  attack: number
  defence: number
  speed: number
  onSale: boolean
}
/** Chowańce gracza, których nie ma jeszcze w strażnicy. */
export async function coresForOutpost(tx: Executor, playerId: number): Promise<OutpostCore[]> {
  const rows = await tx
    .select()
    .from(playerCores)
    .where(and(eq(playerCores.ownerId, playerId), ne(playerCores.place, 'outpost')))
    .orderBy(
      asc(playerCores.speciesId),
      desc(sql`${playerCores.attack} + ${playerCores.defence} + ${playerCores.speed}`),
      asc(playerCores.id),
    )
  return rows.map(({ id, speciesId, name, attack, defence, speed, place }) => ({
    id,
    speciesId,
    name,
    attack,
    defence,
    speed,
    onSale: place === 'market',
  }))
}

/** Przenosi chowańca między polaną a strażnicą. */
export async function moveCore(tx: Executor, coreId: number, place: 'outpost' | 'glade'): Promise<void> {
  await tx.update(playerCores).set({ place }).where(eq(playerCores.id, coreId))
}

/** Chowaniec zginął. */
export async function removeCore(tx: Executor, coreId: number): Promise<void> {
  await tx.delete(playerCores).where(eq(playerCores.id, coreId))
}
