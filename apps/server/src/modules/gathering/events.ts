import { phpRound } from '@orodlin/shared'
import { and, asc, eq } from 'drizzle-orm'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import type { Tx } from '../../db/client.ts'
import { DEPOSIT_RULES } from './mines.ts'
import { DEPOSITS, farmFields, mineDeposits } from './schema.ts'

/**
 * Losowe zdarzenia dotykające pojedynczych graczy. Wybiera je i losuje ofiary moduł zdarzeń;
 * każda funkcja zmienia dorobek jednego gracza, wpisuje to do dziennika i mówi, czy coś się stało.
 */
const MAX_FIELDS = 10
const MAX_RICHER = 15
const MAX_POORER = 25

/** Właściciele upraw. Kto obsiał kilka pól, ma kilka losów i może zostać wylosowany więcej niż raz. */
export const playersWithFields = async (tx: Tx): Promise<number[]> =>
  (await tx.select({ id: farmFields.playerId }).from(farmFields)).map(({ id }) => id)
export const playersWithDeposits = async (tx: Tx): Promise<number[]> =>
  (await tx.selectDistinct({ id: mineDeposits.playerId }).from(mineDeposits)).map(({ id }) => id)

async function firstField(tx: Tx, playerId: number) {
  const [field] = await tx
    .select()
    .from(farmFields)
    .where(eq(farmFields.playerId, playerId))
    .orderBy(asc(farmFields.id))
    .limit(1)
    .for('update')
  return field
}

/** Dzień urodzaju: kilka obszarów da podwójny plon. */
export async function harvestDay(tx: Tx, playerId: number): Promise<boolean> {
  const field = await firstField(tx, playerId)
  if (!field) return false
  await tx
    .update(farmFields)
    .set({ richFields: rng.int(1, MAX_FIELDS) })
    .where(eq(farmFields.id, field.id))
  await addLog(
    tx,
    playerId,
    'Przechodząc obok swojej farmy, zauważyłeś niezwykle rozrośnięte rośliny. Następne zbiory przyniosą ' +
      'znacznie więcej plonów.',
    'event',
  )
  return true
}

/** Powódź: zabiera kilka obsianych obszarów, a małą uprawę niszczy w całości. */
export async function flood(tx: Tx, playerId: number): Promise<boolean> {
  const field = await firstField(tx, playerId)
  if (!field) return false
  const lost = rng.int(1, MAX_FIELDS)
  const thisField = eq(farmFields.id, field.id)
  let effect = 'jedna z plantacji została całkowicie zniszczona.'
  if (field.amount <= lost) {
    await tx.delete(farmFields).where(thisField)
  } else {
    await tx
      .update(farmFields)
      .set({ amount: field.amount - lost })
      .where(thisField)
    effect = `straciłeś ${lost} ziem uprawnych na swojej plantacji ${field.herb}.`
  }
  await addLog(tx, playerId, `Przez szalejącą w krainie powódź ${effect}`, 'event')
  return true
}

/** Zmienia losowe złoże gracza o kilka procent. Los bywa złośliwy: może trafić na złoże, którego nie ma. */
async function changeDeposit(
  tx: Tx,
  playerId: number,
  sign: 1 | -1,
  maxPercent: number,
  describe: (genitive: string, percent: number) => string,
): Promise<boolean> {
  const deposit = rng.pick(DEPOSITS)
  const thisDeposit = and(eq(mineDeposits.playerId, playerId), eq(mineDeposits.deposit, deposit))
  const [mine] = await tx.select().from(mineDeposits).where(thisDeposit).for('update')
  const percent = rng.int(1, maxPercent)
  if (mine) {
    await tx
      .update(mineDeposits)
      .set({ amount: phpRound(mine.amount + (sign * mine.amount * percent) / 100) })
      .where(thisDeposit)
  }
  await addLog(tx, playerId, describe(DEPOSIT_RULES[deposit].genitive, percent), 'event')
  return true
}

/** Bogata żyła powiększa jedno ze złóż. */
export const richVein = (tx: Tx, playerId: number): Promise<boolean> =>
  changeDeposit(
    tx,
    playerId,
    1,
    MAX_RICHER,
    (genitive, percent) =>
      `Natrafiłeś w kopalni na bogatą żyłę ${genitive}. Złoża owego surowca zwiększyły się o ${percent}%.`,
  )

/** Zawał w prywatnym szybie zmniejsza jedno ze złóż. */
export const shaftCollapse = (tx: Tx, playerId: number): Promise<boolean> =>
  changeDeposit(
    tx,
    playerId,
    -1,
    MAX_POORER,
    (genitive, percent) =>
      `Jeden z szybów w Twojej kopalni zawalił się. Straciłeś ${percent}% zasobów ${genitive}.`,
  )
