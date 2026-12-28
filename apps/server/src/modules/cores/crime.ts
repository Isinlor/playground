import { formatDecimal, formatNumber } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import type { Actor } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { rng } from '../../core/rng.ts'
import { players } from '../../core/schema.ts'
import { type ActionResult, done } from '../../core/trpc.ts'
import type { Tx } from '../../db/client.ts'
import {
  arrestRogue,
  beginCrime,
  type CoreCrime,
  coreCrimeEnergy,
  coreCrimeOdds,
  coreFactsLearned,
  countOffence,
  drainEnergy,
  spendCrimeBlessing,
} from '../rogue/service.ts'
import { type Core, coreTag, killCore, lockCores } from './service.ts'

/** Gdzie łotrzyk dopadł chowańca: na arenie albo wśród ofert na rynku. */
type Scene = 'arena' | 'market'

const MAX_SENTENCE = 10
const LEVELS_PER_RESET = 10
const ESPIONAGE_BAIL_PER_LEVEL = 500
const ASSASSINATION_BAIL_PER_SPECIES = 50_000

const ARREST_TEXTS: Record<CoreCrime, { verdict: string; charge: string; message: string }> = {
  espionage: {
    verdict: 'Próba szpiegowania chowańca',
    charge: 'szpiegostwo',
    message:
      'Kiedy próbowałeś dowiedzieć się czegoś więcej na temat jednego z chowańców, jego właściciel zorientował się co do Twoich intencji i wezwał strażników. Próbowałeś uciec, niestety wylądowałeś w lochach!',
  },
  assassination: {
    verdict: 'Próba skrytobójstwa chowańca',
    charge: 'skrytobójstwo',
    message:
      'Kiedy próbowałeś z zaskoczenia zabić chowańca, jego właściciel zauważył Twój ruch. Szybko złapał Cię za nadgarstek i wezwał straż. Obrót spraw tak Cię zaskoczył, że zapomniałeś zareagować w jakikolwiek sposób. I tak oto znalazłeś się w lochach!',
  },
}
const OWN_CORE: Record<CoreCrime, string> = {
  espionage:
    'Przez pewien czas obserwowałeś chowańca na arenie i próbowałeś się dowiedzieć na jego temat czegoś więcej. Uświadamiasz sobie, że to Twój chowaniec i nie ma on przed Tobą tajemnic!',
  assassination: 'Nie możesz zabić własnego chowańca!',
}
const SCENES: Record<Scene, { at: string; along: string; from: string }> = {
  arena: { at: 'na arenie chowańców', along: 'po arenie chowańców', from: 'Z areny chowańców' },
  market: { at: 'na rynku chowańców', along: 'po rynku chowańców', from: 'Z rynku chowańców' },
}
/** Wpis w dzienniku właściciela, który przyłapał łotrzyka. */
const caught = (crime: CoreCrime, scene: Scene) => (rogue: string) =>
  crime === 'espionage'
    ? `Kiedy zajmowałeś się swoim chowańcem ${SCENES[scene].at}, zauważyłeś, że ktoś stara się dowiedzieć rzeczy, których nie powinien wiedzieć. To ${rogue}. Szybko wezwałeś strażników, by pochwycili osobnika i wtrącili do lochów za szpiegostwo.`
    : `Kiedy zajmowałeś się swoimi sprawami ${SCENES[scene].at}, zauważyłeś, że ktoś skrada się do Twojego chowańca z nożem w ręce. To ${rogue}. Szybko wezwałeś strażników, by pochwycili osobnika i wtrącili do lochów za skrytobójstwo.`

async function targetOf(tx: Tx, coreId: number, scene: Scene): Promise<Core> {
  const core = (await lockCores(tx, [coreId])).get(coreId)
  if (core?.status !== scene) fail('Nie ma takiego chowańca!')
  if (core.hp <= 0) fail('Ten chowaniec jest już martwy.')
  return core
}

/** Losuje, czy się udało. Porażka oznacza lochy, więc zwracany jest gotowy wynik akcji. */
async function attempt(
  actor: Actor,
  crime: CoreCrime,
  core: Core,
  scene: Scene,
): Promise<{ energy: number; arrest: ActionResult | null }> {
  if (core.ownerId === actor.id) fail(OWN_CORE[crime])
  const energy = coreCrimeEnergy(crime, core.speciesId)
  await beginCrime(actor, energy)
  const [owner] = await actor.tx
    .select({ espionage: players.espionage })
    .from(players)
    .where(eq(players.id, core.ownerId))
  const chanceOf = await coreCrimeOdds(actor.tx, actor.row)
  if (chanceOf(crime, { ...core, ownerEspionage: owner!.espionage }) >= rng.int(1, 100)) {
    await spendCrimeBlessing(actor)
    // Droga powrotna mordercy męczy tak samo jak skradanie się, ale o niej nikt nie uprzedza.
    if (crime === 'assassination') await drainEnergy(actor, energy)
    return { energy: crime === 'assassination' ? 2 * energy : energy, arrest: null }
  }
  // Właściciel przyłapanego szpiega ma się na baczności, jakby to jego samego szpiegowano.
  if (crime === 'espionage') await countOffence(actor.tx, actor.id, 'player_espionage', core.ownerId)
  const bail =
    crime === 'espionage'
      ? ESPIONAGE_BAIL_PER_LEVEL * actor.row.level
      : ASSASSINATION_BAIL_PER_SPECIES * core.speciesId
  const arrest = await arrestRogue(actor, {
    ...ARREST_TEXTS[crime],
    duration: Math.min(Math.ceil(actor.row.level / LEVELS_PER_RESET), MAX_SENTENCE),
    bail,
    victimId: core.ownerId,
    notice: caught(crime, scene),
  })
  return { energy, arrest }
}

/** Nauka ze szpiegowania: im rzadszy gatunek, tym więcej, także po wpadce. */
const espionageGain = (speciesId: number) => Math.ceil(speciesId / 2) / 100

const FACTS: readonly ((core: Core) => string)[] = [
  (core) => `Atak: ${formatDecimal(core.attack)}`,
  (core) => `Obrona: ${formatDecimal(core.defence)}`,
  (core) => `Szybkość: ${formatDecimal(core.speed)}`,
  (core) => `Stoczone walki (wygrane / przegrane): ${core.wins} / ${core.losses}`,
  (core) => `Punkty życia: ${formatDecimal(core.hp)} / ${formatDecimal(core.maxHp)}`,
]
function pickFacts(core: Core, count: number): string[] {
  const left = [...FACTS]
  if (count >= left.length) return left.map((fact) => fact(core))
  return Array.from({ length: count }, () => left.splice(rng.int(0, left.length - 1), 1)[0]!(core))
}

export async function spyOnCore(actor: Actor, coreId: number): Promise<ActionResult> {
  const core = await targetOf(actor.tx, coreId, 'arena')
  const { energy, arrest } = await attempt(actor, 'espionage', core, 'arena')
  const facts = arrest ? [] : pickFacts(core, coreFactsLearned(actor.row.espionage, core.speciesId))
  const gain = espionageGain(core.speciesId)
  await actor.raise('espionage', gain)
  if (arrest) return arrest
  const report = [`Chowaniec: ${coreTag(core)}`, ...facts].join('\n')
  await actor.log(report, 'espionage')
  const exp = core.speciesId * 5
  const promotion = await actor.gainExp(exp)
  return done(
    [
      'Przemieszczałeś się po arenie chowańców, a Twoja uwaga skupiona była na jednym z nich. Twoje obserwacje nie poszły na marne!',
      report,
      `Podczas szpiegowania zużyłeś energii: ${formatDecimal(energy)}, otrzymałeś ${exp} PD, a umiejętność szpiegostwa wzrosła o ${formatDecimal(gain)}.`,
      promotion,
    ]
      .filter(Boolean)
      .join('\n'),
  )
}

export async function assassinateCore(actor: Actor, coreId: number, scene: Scene): Promise<ActionResult> {
  const core = await targetOf(actor.tx, coreId, scene)
  const { energy, arrest } = await attempt(actor, 'assassination', core, scene)
  if (arrest) return arrest
  await killCore(actor.tx, core)
  await addLog(
    actor.tx,
    core.ownerId,
    `${SCENES[scene].from} doszły Cię niepokojące wieści. Ktoś niezauważenie zabił Twojego chowańca ${coreTag(core)}. Chowaniec stracił po 2,5% wszystkich cech (atak, obrona, szybkość, zdrowie).`,
    'rogue',
  )
  const exp = core.speciesId * 100
  const promotion = await actor.gainExp(exp)
  return done(
    `Skradając się ${SCENES[scene].along}, podszedłeś niezauważenie do chowańca i szybkim ruchem podciąłeś mu gardło. Szybko opuszczasz miejsce zbrodni, ciesząc się z wykonanego zadania!\nNa skrytobójstwo zużyłeś energii: ${formatNumber(energy)} i otrzymałeś ${formatNumber(exp)} PD.${promotion ? `\n${promotion}` : ''}`,
  )
}
