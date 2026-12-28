import { playerTag } from '@orodlin/shared'
import { and, desc, eq, isNull } from 'drizzle-orm'
import { type Actor, lockPlayer } from '../../core/actor.ts'
import { fail, forbid } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { grantRole, playersWith } from '../../core/permissions.ts'
import { playerRefs } from '../../core/player-ref.ts'
import { playerRoles, roles } from '../../core/schema.ts'
import type { Executor, Tx } from '../../db/client.ts'
import { characterVerifications as verifications } from './schema.ts'

/** Ranga „Awanturnik”, którą mają zweryfikowane postacie fabularne. */
const ADVENTURER_ROLE = 3

export async function isAdventurer(tx: Executor, playerId: number): Promise<boolean> {
  const rows = await tx
    .select({ id: playerRoles.roleId })
    .from(playerRoles)
    .where(and(eq(playerRoles.playerId, playerId), eq(playerRoles.roleId, ADVENTURER_ROLE)))
  return rows.length > 0
}

const isPending = isNull(verifications.decidedAt)
export async function pendingVerification(tx: Executor, playerId: number) {
  const [row] = await tx
    .select()
    .from(verifications)
    .where(and(eq(verifications.playerId, playerId), isPending))
  return row ?? null
}

/** Gracz prosi Mistrzów Gry o uznanie swojej postaci za fabularną. */
export async function requestVerification(actor: Actor): Promise<void> {
  const { tx, id, name } = actor
  if (await isAdventurer(tx, id)) fail('Twoja postać została już zweryfikowana.')
  if (await pendingVerification(tx, id)) {
    fail(
      `${actor.gendered('Wysłałeś', 'Wysłałaś')} już wcześniej zgłoszenie, które do tej pory nie zostało rozpatrzone. Jeśli czekasz za długo, przypomnij się komuś z Mistrzów Gry.`,
    )
  }
  await tx.insert(verifications).values({ playerId: id })
  for (const verifierId of await playersWith(tx, 'characterAccept')) {
    await addLog(
      tx,
      verifierId,
      `Mieszkaniec ${playerTag({ id, name })} wysłał podanie o zweryfikowanie go pod względem fabularnym. Lista osób z oczekującym podaniem znajduje się w Panelu MG. To powiadomienie zostało wysłane do wszystkich osób z uprawnieniem weryfikowania graczy.`,
      'staff',
    )
  }
}

/** Odbiera rangę Awanturnika. Jeśli była główną, wraca ranga domyślna. */
async function revokeAdventurer(tx: Tx, playerId: number): Promise<void> {
  const [revoked] = await tx
    .delete(playerRoles)
    .where(and(eq(playerRoles.playerId, playerId), eq(playerRoles.roleId, ADVENTURER_ROLE)))
    .returning()
  if (!revoked?.isMain) return
  const [standard] = await tx.select({ id: roles.id }).from(roles).where(eq(roles.isDefault, true))
  if (standard) await grantRole(tx, playerId, standard.id, true)
}

interface Decision {
  accept: boolean
  comment: string
  /** Czy postać była dotąd fabularna i czy czekała na weryfikację. */
  adventurer: boolean
  requested: boolean
}

/** Wpis do dziennika gracza, którego postać oceniono. */
function verdict({ accept, comment, adventurer, requested }: Decision, master: string): string {
  if (accept && !requested) {
    return `Od tej pory należysz do grona Awanturników, uczyniło się to decyzją Mistrza Gry: ${master}. Możesz teraz bez przeszkód zaglądać i wypowiadać się w takich miejscach jak Tawerna fabularna czy Kaplica Ślubów. Możesz również pisać i komentować fabularne Plotki. Pamiętaj jednak, żeby swoją postacią zawsze reprezentować godne wzorce fabularne (imię, wizerunek, profil), inaczej możesz stracić przydomek Awanturnika.${comment && `\n${comment}`}`
  }
  if (adventurer) {
    return `Z powodu pewnych nieprawidłowości cofnięto Tobie przydomek Awanturnika, uczyniło się to decyzją Mistrza Gry: ${master}. Oto jego komentarz:\n${comment}`
  }
  const result = accept ? 'pozytywnie' : 'negatywnie'
  return `Twoje podanie o weryfikację fabularną zostało rozpatrzone przez Mistrza Gry: ${master}. Zgłoszenie zostało rozpatrzone ${result}${comment ? `, z komentarzem:\n${comment}` : '. Gratulacje!'}`
}

/**
 * Mistrz Gry przyznaje albo odbiera postaci miano fabularnej, rozpatrując przy okazji
 * oczekujące podanie. Odmowa zawsze wymaga komentarza.
 */
export async function decideVerification(
  actor: Actor,
  playerId: number,
  { accept, comment }: { accept: boolean; comment: string },
): Promise<void> {
  const { tx } = actor
  if (playerId === actor.id) forbid('Nie możesz weryfikować własnej postaci.')
  await lockPlayer(tx, playerId)
  const request = await pendingVerification(tx, playerId)
  const adventurer = await isAdventurer(tx, playerId)
  if (request?.verifierId && request.verifierId !== actor.id) fail('To zgłoszenie rozpatruje już inna osoba.')
  if (accept && adventurer) fail('Ta postać jest już uznana za fabularną.')
  if (!accept && !adventurer && !request) fail('Ta postać nie jest fabularna i nie czeka na weryfikację.')
  if (!accept && !comment) fail('Podaj powód odmowy.')

  if (accept) await grantRole(tx, playerId, ADVENTURER_ROLE)
  else if (adventurer) await revokeAdventurer(tx, playerId)
  if (request) {
    await tx
      .update(verifications)
      .set({ verifierId: actor.id, accepted: accept, comment, decidedAt: new Date() })
      .where(eq(verifications.id, request.id))
  }
  const decision = { accept, comment, adventurer, requested: request !== null }
  await addLog(tx, playerId, verdict(decision, playerTag({ id: actor.id, name: actor.name })), 'staff')
}

/** Mistrz Gry zajmuje się podaniem, którego nikt jeszcze nie wziął. Zwraca, czy się udało. */
export async function takeVerification(tx: Tx, requestId: number, verifierId: number): Promise<boolean> {
  const rows = await tx
    .update(verifications)
    .set({ verifierId })
    .where(and(eq(verifications.id, requestId), isPending, isNull(verifications.verifierId)))
    .returning({ id: verifications.id })
  return rows.length > 0
}

/** Mistrz Gry oddaje wzięte wcześniej podanie innym. Zwraca, czy się udało. */
export async function dropVerification(tx: Tx, requestId: number, verifierId: number): Promise<boolean> {
  const rows = await tx
    .update(verifications)
    .set({ verifierId: null })
    .where(and(eq(verifications.id, requestId), isPending, eq(verifications.verifierId, verifierId)))
    .returning({ id: verifications.id })
  return rows.length > 0
}

/** Podania dla Panelu MG: oczekujące, przyjęte i odrzucone, od najnowszych. */
export async function listVerifications(tx: Executor) {
  const rows = await tx
    .select()
    .from(verifications)
    .orderBy(desc(verifications.decidedAt), desc(verifications.createdAt))
  const refs = await playerRefs(
    tx,
    rows.flatMap((row) => [row.playerId, row.verifierId]),
  )
  const all = rows.map(({ playerId, verifierId, ...row }) => ({
    ...row,
    player: refs.get(playerId)!,
    verifier: verifierId === null ? null : refs.get(verifierId)!,
  }))
  return {
    pending: all.filter((row) => row.decidedAt === null),
    accepted: all.filter((row) => row.accepted === true),
    rejected: all.filter((row) => row.accepted === false),
  }
}
