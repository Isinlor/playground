import { CLASS_LABELS, LOCATION_PATHS, PLACES, RACE_LABELS } from '@orodlin/shared'
import { sql } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addItem, type NewItem } from '../../core/inventory.ts'
import { grantRole } from '../../core/permissions.ts'
import { getSetting, type SettingValue, setSetting } from '../../core/settings.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import { endEncounter, getEncounter, saveEncounter } from '../../core/world.ts'
import type { Tx } from '../../db/client.ts'
import { type MonsterSpec, onFightEnd, startTurnFight } from '../combat/service.ts'
import { publishUpdate } from '../news/service.ts'
import { addHero } from '../pages/service.ts'

/** Przebieg: Strażnik nie żyje, a starzec czeka, aż zwycięzca wybierze nagrodę. */
export const TREASURE = 'treasure'
const GUARDIAN_FIGHT = 'treasure-guardian'
const HERO_ROLE = 19

export const GUARDIAN: MonsterSpec = {
  id: null,
  name: 'Strażnik Skarbu',
  level: 1,
  hp: 100_000,
  strength: 25_000,
  agility: 25_000,
  speed: 25_000,
  endurance: 25_000,
  expMin: 1_000_000,
  expMax: 1_000_000,
  goldMin: 5_000_000,
  goldMax: 5_000_000,
  exact: true,
}

export type Prize = NonNullable<SettingValue<'portalPrize'>>
const relic = { value: 1, minLevel: 1, magic: true, repairCost: 10 } as const
const PRIZE_ITEMS: Record<Prize, NewItem> = {
  sword: {
    ...relic,
    name: 'Miecz Orodlinu',
    type: 'weapon',
    power: 500,
    speedBonus: 100,
    durability: 5000,
    maxDurability: 5000,
    twoHanded: true,
  },
  armor: {
    ...relic,
    name: 'Zbroja Światła',
    type: 'armor',
    power: 2000,
    agilityPenalty: -100,
    speedBonus: 100,
    durability: 20_000,
    maxDurability: 20_000,
  },
  staff: { ...relic, name: 'Różdżka Potęgi', type: 'staff', power: 500 },
  cape: { ...relic, name: 'Szata Pierwszych', type: 'cape', power: 500 },
}
export const PRIZES = Object.keys(PRIZE_ITEMS) as Prize[]
export const prizes = () => PRIZES.map((prize) => ({ prize, name: PRIZE_ITEMS[prize].name }))

const TIRED_OUT = { location: 'altara', energy: 0 } as const

export async function challengeGuardian(actor: Actor): Promise<ActionResult> {
  actor.requireAlive('Nie masz wystarczająco dużo życia, aby walczyć.')
  if (actor.row.energy <= 0) fail('Nie masz wystarczająco dużo energii, aby walczyć.')
  const goto = await startTurnFight(actor, [GUARDIAN], {
    returnTo: PLACES.portal.path,
    origin: GUARDIAN_FIGHT,
    rules: { criticals: false, maxRounds: null },
  })
  return done('Kiedy owa postać zaczyna ruszać w twoją stronę, szybko przygotowujesz się do walki.', {
    tone: 'info',
    goto,
  })
}

const RETREAT =
  'Szybko odwracasz się i zaczynasz uciekać w stronę portalu, czując na swoich plecach oddech owej dziwnej istoty. ' +
  'Nie wiesz, jak długo biegłeś z powrotem, kiedy w końcu wbiegasz w bramę portalu. Po chwili słyszysz dookoła ' +
  'siebie gwar różnych rozmów - znak, że jesteś z powrotem w Meredith. Jednak owa podróż zmęczyła cię ' +
  'niesamowicie. Dlatego na razie musisz odpocząć.'

/** Powrót kosztuje całą energię, a mapa skarbów przepada. Zmarłego męczyć już nie ma czym. */
export async function retreat(actor: Actor): Promise<ActionResult> {
  if (!actor.alive) {
    await actor.update({ location: 'altara' })
    return done('Ponieważ jesteś martwy, twa dusza podąża z powrotem do szpitala w Meredith.', {
      tone: 'info',
      goto: PLACES.hospital.path,
    })
  }
  await actor.update(TIRED_OUT)
  return done(RETREAT, { tone: 'info', goto: LOCATION_PATHS.altara })
}

onFightEnd(GUARDIAN_FIGHT, async (actor, { outcome }) => {
  if (!actor.alive) {
    await actor.update(TIRED_OUT)
    return {
      message:
        'Ostatnią rzeczą, jaką zauważasz, jest miecz Strażnika spadający na twą głowę, chwilę potem następuje ' +
        'ciemność. Ponieważ jesteś martwy, twa dusza podąża z powrotem do szpitala w Meredith.',
      tone: 'danger',
      goto: PLACES.hospital.path,
    }
  }
  // Kto wymknął się Strażnikowi, stoi nadal przed skarbcem i może spróbować jeszcze raz.
  if (outcome === 'escape') return {}
  // Gdy skarb już zabrano, zostaje sama walka: bez starca, nagrody i zmęczenia.
  if (!(await isTreasureLeft(actor.tx))) return {}
  await actor.update({ energy: 0 })
  await saveEncounter(actor.tx, actor.id, { kind: TREASURE, path: PLACES.portal.path, state: {} })
  return {}
})

const isTreasureLeft = async (tx: Tx): Promise<boolean> => (await getSetting(tx, 'heroId')) === null
/** Artefakt jest jeden na erę: drugi zwycięzca czeka tu, aż pierwszy dokończy wybór. */
async function lockTreasure(tx: Tx): Promise<boolean> {
  await tx.execute(sql`select pg_advisory_xact_lock(hashtext('portal:treasure'))`)
  return isTreasureLeft(tx)
}

export async function claimPrize(actor: Actor, prize: Prize) {
  const { tx, id, name, row } = actor
  if ((await getEncounter(tx, id))?.kind !== TREASURE) fail('Najpierw musisz pokonać Strażnika.')
  await endEncounter(tx, id)
  if (!(await lockTreasure(tx))) {
    return done('Już ktoś wziął przedmiot!', { tone: 'danger' as const, item: null })
  }
  await actor.update({ location: 'altara' })
  const item = PRIZE_ITEMS[prize]
  await addItem(tx, { ownerId: id }, item)
  await setSetting(tx, 'portalPrize', prize)
  await setSetting(tx, 'heroId', id)
  await grantRole(tx, id, HERO_ROLE, true)
  const fame = [row.race && RACE_LABELS[row.race], row.class && CLASS_LABELS[row.class]]
  await addHero(tx, { playerId: id, name, fame: fame.filter(Boolean).join(' ') })
  await publishUpdate(tx, {
    title: actor.gendered('Nowy Bohater', 'Nowa Bohaterka'),
    body:
      'I tak oto w krainie Orodlin ' +
      `${actor.gendered('pojawił się kolejny bohater, który przeszedł cało', 'pojawiła się kolejna bohaterka, która przeszła cało')} ` +
      'i zdrowo tajemnicze miejsce.\n' +
      'Władze Orodlinu pragną poinformować swoich poddanych, iż dziś do panteonu bohaterów ' +
      `${actor.gendered('wstąpił', 'wstąpiła')} [b]${name}[/b] o ID: ${id}.\nCześć ${actor.gendered('mu', 'jej')} i chwała!`,
    authorId: null,
  })
  return done(`Twoim oczom ukazuje się [b]${item.name}[/b].`, { item: item.name })
}
