import { ASTRAL_COMPONENT_KINDS, ASTRAL_MACHINE, tribeLink } from '@orodlin/shared'
import { asc, eq } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { takeAstral } from '../../core/inventory.ts'
import { tribes } from '../../core/schema.ts'
import { getSetting, setSetting } from '../../core/settings.ts'
import { removeImage } from '../../core/uploads.ts'
import { markNew } from '../../core/visits.ts'
import type { Tx } from '../../db/client.ts'
import { publishUpdate } from '../news/service.ts'
import { addTribeOfFame } from '../pages/service.ts'
import { tribeAstral } from './schema.ts'
import { activeMemberIds } from './service.ts'

/**
 * Klan, który zgromadził całą energię, kończy machinę tej ery. Z komponentów zużywają się tylko magiczne
 * składniki, a ich liczbę wyznacza miejsce klanu na liście budujących.
 */
async function completeMachine(tx: Tx, tribeId: number, place: number): Promise<void> {
  const kind = ASTRAL_COMPONENT_KINDS[place]
  for (const [tier, amount] of (kind ? ASTRAL_MACHINE.components[kind] : []).entries()) {
    await takeAstral(tx, { tribeId }, { kind: 'C', tier, piece: 0 }, amount)
  }
  const [tribe] = await tx
    .select({ id: tribes.id, name: tribes.name })
    .from(tribes)
    .where(eq(tribes.id, tribeId))
  await setSetting(tx, 'astralTribeId', tribeId)
  await addTribeOfFame(tx, { name: tribe!.name, members: (await activeMemberIds(tx, tribeId)).length })
  await publishUpdate(tx, {
    authorId: null,
    title: 'Astralna machina',
    body: [
      'I tak oto na Orodlinie pojawiła się nowa konstrukcja - Astralna Machina.',
      `Władze Orodlinu pragną poinformować swoich poddanych, iż dzisiaj ową konstrukcję dla własnej chwały wybudował klan [b]${tribeLink(tribe!)}[/b].`,
      'Sława bohaterom!',
    ].join('\n'),
  })
}

/** Energia przeznaczona w ciągu dnia wchodzi do machin klanów, które mają komplet komponentów. */
async function buildMachines(tx: Tx): Promise<void> {
  if ((await getSetting(tx, 'astralTribeId')) !== null) return
  const machines = await tx
    .select()
    .from(tribeAstral)
    .where(eq(tribeAstral.machineReady, true))
    .orderBy(asc(tribeAstral.tribeId))
  for (const [place, { tribeId, machineUsed, machineDirected }] of machines.entries()) {
    const used = machineUsed + machineDirected
    const finished = used >= ASTRAL_MACHINE.energy
    if (finished) await completeMachine(tx, tribeId, place)
    await tx
      .update(tribeAstral)
      .set({ machineUsed: used, machineDirected: 0 })
      .where(eq(tribeAstral.tribeId, tribeId))
    if (finished) return
  }
}

export const hooks: ModuleHooks = {
  daily: async (tx) => {
    await markNew(tx, 'clanTemple')
    await buildMachines(tx)
  },
  async newEra(tx) {
    const disbanded = await tx.delete(tribes).returning({ logo: tribes.logo })
    for (const { logo } of disbanded) await removeImage(logo)
  },
}
