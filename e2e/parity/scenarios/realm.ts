import { and, eq } from 'drizzle-orm'
import { setTreasure, treasure } from '../adventures.ts'
import { legacyPhp, legacyReset, modernReset, setEvents } from '../events.ts'
import { type LegacyPlayer, legacyRows, legacyRun } from '../legacy.ts'
import { type ModernPlayer, modernDb, schema } from '../modern.ts'
import { type Pair, scenario } from '../scenario.ts'
import type { State } from '../state.ts'

/** Sprawy całej krainy: otwieranie i zamykanie bram oraz to, co przynosi nowy dzień. */

const { getSetting, setSetting } = await import('@orodlin/server/core/settings')

const ADMINISTRATOR = 1
async function setGate(closed: boolean): Promise<void> {
  await legacyRun(
    `UPDATE settings SET value='${closed ? 'Y' : 'N'}' WHERE setting='closeAdmin';
     UPDATE settings SET value='${closed ? 'Remont' : ''}' WHERE setting='closeAdmin_reason'`,
  )
  await setSetting(modernDb, 'closedByAdmin', closed ? 'Remont' : null)
}
/** Czy kraina jest zamknięta i z jakiego powodu. */
async function gate() {
  const rows = await legacyRows<{ setting: string; value: string }>(
    "SELECT setting, value FROM settings WHERE setting LIKE 'closeAdmin%'",
  )
  const old = Object.fromEntries(rows.map(({ setting, value }) => [setting, value]))
  const describe = (reason: string | null): Record<string, number> =>
    reason === null ? {} : { [`zamknięte: ${reason}`]: 1 }
  return {
    legacy: describe(old.closeAdmin === 'Y' ? old.closeAdmin_reason! : null),
    modern: describe(await getSetting(modernDb, 'closedByAdmin')),
  }
}
/** Daje graczom władzę nad krainą albo ją odbiera. */
async function crown({ legacy, modern }: Pair, ruler: boolean): Promise<void> {
  const { playerRoles } = schema
  // PHP pamięta uprawnienia poza bazą, więc rangi musi zmieniać samo.
  const change = ruler
    ? `addUserToGroup(${legacy.id}, ${ADMINISTRATOR})`
    : `removeUsersFromGroup(array(${legacy.id}), ${ADMINISTRATOR})`
  await legacyPhp(`require_once('class/rbac/RBAC.php'); RBAC::${change};`)
  await modernDb
    .delete(playerRoles)
    .where(and(eq(playerRoles.playerId, modern.id), eq(playerRoles.roleId, ADMINISTRATOR)))
  if (ruler) {
    await modernDb.insert(playerRoles).values({ playerId: modern.id, roleId: ADMINISTRATOR })
  }
}

const REASON = 'Przebudowa rynku'
const close = {
  legacy: (player: LegacyPlayer) => player.open('admin.php?view=closeAdmin&step=make', { reason: REASON }),
  modern: (player: ModernPlayer) => player.act('admin.world.setAdminGate', { open: false, reason: REASON }),
}
const open = {
  legacy: (player: LegacyPlayer) => player.open('admin.php?view=closeAdmin&step=undo'),
  modern: (player: ModernPlayer) => player.act('admin.world.setAdminGate', { open: true, reason: '' }),
}
const goOut = {
  legacy: (player: LegacyPlayer) => player.open('city.php?step=gory'),
  modern: (player: ModernPlayer) => player.act('city.leave', { to: 'mountains' }),
}
for (const [name, ruler, closed, action, refused] of [
  ['władca ją zamyka', true, false, close, false],
  ['władca ją otwiera', true, true, open, false],
  ['mieszkaniec nie może jej zamknąć', false, false, close, true],
  ['przy zamkniętej mieszkaniec nic nie zrobi', false, true, goOut, true],
  ['przy zamkniętej władca chodzi swobodnie', true, true, goOut, false],
] as const) {
  scenario({
    name: `brama krainy: ${name}`,
    state: { player: { location: 'ardulith' } },
    serial: true,
    before: async (pair) => {
      await crown(pair, ruler)
      await pair.legacy.login()
      await setGate(closed)
    },
    ...action,
    extra: gate,
    after: async (pair) => {
      await setGate(false)
      await crown(pair, false)
      await pair.legacy.login()
    },
    refused,
  })
}

// --- nowy dzień ------------------------------------------------------------------------------------
/** Reset zaczyna się w spokojnej krainie; los może w nim jeszcze coś dołożyć, więc zdarzeń nie porównuje. */
for (const [name, state] of [
  ['wojownik odzyskuje siły', { class: 'warrior', hp: 3, maxHp: 80, energy: 5, maxEnergy: 12.5 }],
  ['mag odzyskuje manę', { class: 'mage', mana: 1, intelligence: 40.25, willpower: 21.25 }],
  ['zapas energii ma granicę', { energy: 900, maxEnergy: 10 }],
  ['więzień zdrowieje w celi', { location: 'jail', hp: 3, maxHp: 80, energy: 5 }],
  ['odtrutki słabną', { antidoteDynallca: 5, antidoteNutari: 2, antidoteIllani: 1, resurrectionCharm: 3 }],
  ['niewierzący nie zyskuje łaski', { deity: null, faith: 4 }],
] satisfies [string, State['player']][]) {
  scenario({
    name: `nowy dzień: ${name}`,
    state: { player: state },
    serial: true,
    before: async () => {
      await setTreasure()
      await setEvents()
    },
    legacy: () => legacyReset('main'),
    modern: () => modernReset('main'),
    extra: treasure,
  })
}
