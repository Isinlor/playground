import { and, eq, gt, isNotNull, ne, sql } from 'drizzle-orm'
import { db, type Tx } from '../db/client.ts'
import { items, jailSentences, players } from './schema.ts'
import { onlineSince } from './session.ts'
import { bumpSetting, setSetting } from './settings.ts'

export type ResetKind = 'small' | 'main'

/** Maksymalny zapas energii: 77 przydziałów. */
export const ENERGY_CAP = 77

/** W celi zdrowie wraca znacznie wolniej, a odrobinę energii dostaje tylko ten, kto może obmyślać ucieczkę. */
async function restorePrisoners(tx: Tx): Promise<void> {
  await tx
    .update(players)
    .set({ hp: sql`round(${players.hp} + ${players.maxHp} / 4.0)` })
    .from(jailSentences)
    .where(eq(jailSentences.playerId, players.id))
  await tx
    .update(players)
    .set({ energy: sql`round((${players.energy} + ${players.maxEnergy} / 5)::numeric, 2)` })
    .from(jailSentences)
    .where(and(eq(jailSentences.playerId, players.id), jailSentences.canEscape))
}

async function restorePlayers(tx: Tx): Promise<void> {
  // Mana maga: (inteligencja + siła woli + pierścienie) × premia szaty; połówki zaokrągla się w górę.
  await tx.execute(sql`
    update ${players} p set
      mana = round(((p.intelligence + p.willpower + case when p.class = 'mage' then coalesce(r.bonus, 0) else 0 end)
             * case when p.class = 'mage' then 1 + coalesce(c.power, 0) / 100.0 else 1 end)::numeric)::int,
      antidote_dynallca = p.antidote_dynallca / 2,
      antidote_nutari = p.antidote_nutari / 2,
      antidote_illani = p.antidote_illani / 2,
      resurrection_charm = greatest(p.resurrection_charm - 1, 0)
    from ${players} q
      left join lateral (
        select sum(i.power) as bonus from ${items} i
        where i.owner_id = q.id and i.type = 'ring' and i.place = 'equipped'
          and (i.name like '%inteligencji' or i.name like '%siły woli')
      ) r on true
      left join lateral (
        select max(i.power) as power from ${items} i
        where i.owner_id = q.id and i.type = 'cape' and i.place = 'equipped'
      ) c on true
    where q.id = p.id`)
  await tx
    .update(players)
    .set({ energy: sql`${players.energy} + ${players.maxEnergy}`, hp: players.maxHp })
    .where(
      and(
        ne(players.location, 'jail'),
        eq(players.frozenDays, 0),
        isNotNull(players.race),
        isNotNull(players.class),
      ),
    )
  await restorePrisoners(tx)
  // Błogosławieństwo podnosi zdrowie ponad zwykłe maksimum, ale nie sumuje się z poprzednim resetem.
  await tx.update(players).set({
    hp: sql`least(${players.hp}, ${players.maxHp}) + case when ${players.blessing} = 'hp' then ${players.blessingValue} else 0 end`,
  })
  // Świeża postać bez klasy nie ma przydziału, więc zostaje jej energia na start.
  await tx
    .update(players)
    .set({ energy: sql`least(${players.energy}, ${ENERGY_CAP} * ${players.maxEnergy})` })
    .where(ne(players.maxEnergy, 0))
  await tx
    .update(players)
    .set({ faith: sql`${players.faith} + 2` })
    .where(isNotNull(players.deity))
}

async function newDay(tx: Tx): Promise<void> {
  await tx.update(players).set({ age: sql`${players.age} + 1`, restedAtHome: false })
  // Zamrożenie nie liczy się jako nieobecność: po nim gracz ma pełny czas na powrót.
  await tx
    .update(players)
    .set({ frozenDays: sql`${players.frozenDays} - 1`, lastSeenAt: onlineSince() })
    .where(gt(players.frozenDays, 0))
  await setSetting(tx, 'visitsToday', 0)
  await setSetting(tx, 'dailySeed', Math.floor(Math.random() * 100_000) + 1)
  await bumpSetting(tx, 'maps', 5)
  await bumpSetting(tx, 'day', 1)
}

/**
 * Wykonuje reset w jednej transakcji. Blokada doradcza gwarantuje, że dwie
 * instancje serwera nie zrobią tego samego resetu równocześnie.
 */
export async function runReset(kind: ResetKind): Promise<void> {
  const { moduleHooks } = await import('../modules/hooks.ts')
  await db.transaction(async (tx) => {
    await tx.execute(sql`select pg_advisory_xact_lock(hashtext('orodlin_reset'))`)
    await restorePlayers(tx)
    for (const hooks of moduleHooks) await hooks.every?.(tx)
    if (kind === 'main') {
      await newDay(tx)
      for (const hooks of moduleHooks) await hooks.daily?.(tx)
    }
  })
}
