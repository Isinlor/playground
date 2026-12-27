import { ASTRAL_COMPONENT_KINDS, ASTRAL_MACHINE, tribeLink } from '@orodlin/shared'
import { eq, gt, lte, or, sql } from 'drizzle-orm'
import type { ModuleHooks } from '../../core/hooks.ts'
import { takeAstral } from '../../core/inventory.ts'
import { tribes } from '../../core/schema.ts'
import { getSettings, setSetting } from '../../core/settings.ts'
import { markNew } from '../../core/visits.ts'
import type { Tx } from '../../db/client.ts'
import { addToHallOfFame } from '../chronicles/service.ts'
import { publishUpdate } from '../news/service.ts'
import { hasMachineComponents } from './astral.ts'
import { tribeAstral, tribeChatBans } from './schema.ts'
import { activeMemberIds } from './service.ts'

/** Wyroki na karczmianych awanturników skracają się z każdym resetem. */
async function shortenBans(tx: Tx): Promise<void> {
  await tx.update(tribeChatBans).set({ resetsLeft: sql`${tribeChatBans.resetsLeft} - 1` })
  await tx.delete(tribeChatBans).where(lte(tribeChatBans.resetsLeft, 0))
}

/** Pierwszy klan, który zgromadzi całą energię i ma komplet części, kończy machinę tej ery. */
async function completeMachine(tx: Tx, tribeId: number, era: number): Promise<boolean> {
  if (!(await hasMachineComponents(tx, tribeId))) return false
  for (const kind of ASTRAL_COMPONENT_KINDS) {
    for (const [tier, amount] of ASTRAL_MACHINE.components[kind].entries()) {
      await takeAstral(tx, { tribeId }, { kind, tier, piece: 0 }, amount)
    }
  }
  const [tribe] = await tx
    .select({ id: tribes.id, name: tribes.name })
    .from(tribes)
    .where(eq(tribes.id, tribeId))
  await setSetting(tx, 'astralTribeId', tribeId)
  await addToHallOfFame(tx, {
    name: tribe!.name,
    description: '',
    type: 'T',
    era,
    heroId: (await activeMemberIds(tx, tribeId)).length,
    newId: 0,
  })
  await publishUpdate(tx, {
    authorId: null,
    signature: '(Herold)',
    title: 'Astralna machina',
    body: [
      'I tak oto na Orodlinie pojawiła się nowa konstrukcja - Astralna Machina.',
      `Władze Orodlinu pragną poinformować swoich poddanych, iż dzisiaj ową konstrukcję dla własnej chwały wybudował klan [b]${tribeLink(tribe!)}[/b].`,
      'Sława bohaterom!',
    ].join('\n'),
  })
  return true
}

/** Energia przeznaczona w ciągu dnia wchodzi do machin. */
async function buildMachines(tx: Tx): Promise<void> {
  const { astralTribeId, era } = await getSettings(tx, 'astralTribeId', 'era')
  if (astralTribeId !== null) return
  const machines = await tx
    .update(tribeAstral)
    .set({
      machineUsed: sql`least(${tribeAstral.machineUsed} + ${tribeAstral.machineDirected}, ${ASTRAL_MACHINE.energy})`,
      machineDirected: 0,
    })
    .where(or(gt(tribeAstral.machineDirected, 0), gt(tribeAstral.machineUsed, 0)))
    .returning()
  const ready = machines
    .filter((machine) => machine.machineUsed >= ASTRAL_MACHINE.energy)
    .sort((a, b) => a.tribeId - b.tribeId)
  for (const { tribeId } of ready) if (await completeMachine(tx, tribeId, era)) return
}

export const hooks: ModuleHooks = {
  every: shortenBans,
  daily: async (tx) => {
    await markNew(tx, 'clanTemple')
    await buildMachines(tx)
  },
}
