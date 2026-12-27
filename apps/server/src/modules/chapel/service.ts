import type { PlayerRef } from '../../core/player-ref.ts'
import type { Executor } from '../../db/client.ts'

export interface MaritalStatus {
  status: 'single' | 'engaged' | 'married' | 'widowed'
  /** Narzeczony lub małżonek; `null` tylko dla stanu wolnego. */
  partner: PlayerRef | null
}

/** Stan cywilny gracza, pokazywany na profilu. Dopóki kaplica nie udziela ślubów, każdy jest stanu wolnego. */
export async function maritalStatus(_tx: Executor, _playerId: number): Promise<MaritalStatus> {
  return { status: 'single', partner: null }
}
