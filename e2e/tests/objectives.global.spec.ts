import { addAstral } from '@orodlin/server/core/inventory'
import type { Item } from '@orodlin/server/core/schema'
import type { TurnFight } from '@orodlin/server/modules/combat/turn-fight'
import { ASTRAL_COMPONENT_KINDS, ASTRAL_MACHINE } from '@orodlin/shared'
import { eq } from 'drizzle-orm'
import { nextMove, type Style } from '../playthrough/tactics.ts'
import { move } from '../support/combat.ts'
import { encounterOf, leaveFight } from '../support/exploration.ts'
import { expect, type Game, type PlayerSetup, type Session, test } from '../support/fixtures.ts'
import { foundClan } from '../support/tribes.ts'

/**
 * Dwa główne cele gry w całości, z prawdziwymi kośćmi. Cechy i ekwipunek bohaterów to te, z którymi
 * `pnpm playthrough` doprowadza postacie od pierwszego dnia do zwycięstwa.
 */
interface Champion {
  who: string
  style: Style
  setup: PlayerSetup
  gear: Partial<Item>[]
  opening: string
  prize: string
}
type Gear = Parameters<Session['giveItem']>[0]
const relic = (fields: Partial<Item>): Partial<Item> => ({
  minLevel: 1,
  durability: 40,
  maxDurability: 40,
  ...fields,
})
const HERO = { location: 'altara', mapPieces: 10, energy: 60, gold: 0 } as const

const CHAMPIONS: Champion[] = [
  {
    who: 'wojownik z łukiem',
    style: 'bow',
    setup: {
      class: 'warrior',
      race: 'dwarf',
      level: 210,
      strength: 19_000,
      endurance: 25_000,
      agility: 3500,
      speed: 100,
      shooting: 100,
      hp: 2500,
      maxHp: 2500,
    },
    gear: [
      // Każdy strzał zużywa łuk, a zmiana broni kosztuje więcej punktów akcji, niż ma powolny łucznik,
      // więc zwykły łuk na 40 strzałów pęka w połowie walki. Wystarcza dopiero kompozytowy.
      relic({
        name: 'Łuk ćwiczebny kompozytowy',
        type: 'bow',
        speedBonus: 1,
        twoHanded: true,
        durability: 640,
        maxDurability: 640,
      }),
      relic({ name: 'Strzały ząbkowane', type: 'arrows', power: 100, durability: 35, maxDurability: 35 }),
    ],
    opening: 'Normalny atak',
    prize: 'Zbroja Światła',
  },
  {
    who: 'barbarzyńca z mieczem',
    style: 'sword',
    setup: {
      class: 'barbarian',
      race: 'dwarf',
      level: 230,
      strength: 28_500,
      endurance: 25_500,
      agility: 2600,
      speed: 100,
      attack: 100,
      hp: 3000,
      maxHp: 3000,
    },
    gear: [relic({ name: 'Bastard z miedzi', type: 'weapon', power: 100, minLevel: 100 })],
    opening: 'Normalny atak',
    prize: 'Miecz Orodlinu',
  },
  {
    who: 'mag z czarem arcymaga',
    style: 'spell',
    setup: {
      class: 'mage',
      race: 'elf',
      level: 215,
      intelligence: 19_500,
      willpower: 12_000,
      agility: 6000,
      speed: 2700,
      endurance: 2500,
      magic: 100,
      hp: 2000,
      maxHp: 2000,
      mana: 90_000,
    },
    gear: [
      relic({
        name: 'różdżka arcymaga',
        type: 'staff',
        power: 1,
        minLevel: 100,
        durability: 1,
        maxDurability: 1,
      }),
      relic({
        name: 'szata arcymaga',
        type: 'cape',
        power: 200,
        minLevel: 100,
        durability: 1,
        maxDurability: 1,
      }),
    ],
    opening: 'Rzuć czar',
    prize: 'Różdżka Potęgi',
  },
]

async function equip(game: Game, hero: Session, { gear, style }: Champion): Promise<void> {
  for (const item of gear) await hero.giveItem({ value: 1, ...item } as Gear, { place: 'equipped' })
  // Kołczan z każdego rodzaju strzał: w walce do jednego pęku sięga się tylko raz.
  if (style === 'bow') {
    for (const kind of [
      'wojenne',
      'liściaste',
      'bitewne',
      'wojskowe',
      'zwiadowcy',
      'łowieckie',
      'myśliwskie',
    ]) {
      await hero.giveItem({ value: 1, ...gear[1], name: `Strzały ${kind}` } as Gear)
    }
  }
  if (style === 'spell') {
    const { playerSpells, spells } = game.schema
    for (const { id } of await game.db.select().from(spells).where(eq(spells.level, 100))) {
      await game.db.insert(playerSpells).values({ playerId: hero.id, spellId: id, equipped: true })
    }
  }
}
/** Toczy walkę bez klikania: te same żądania, które wysyła strona walki. */
async function fightThrough(game: Game, hero: Session, style: Style): Promise<number> {
  const emptied = new Set<string>()
  for (let moves = 0; moves < 2000; moves++) {
    const fight = (await encounterOf(game, hero))!.state as TurnFight
    if (fight.result) return moves
    const action = await nextMove(await hero.row(), style, fight, emptied)
    const response = await hero.page.request.post('/api/trpc/combat.fight.act', { data: { action } })
    expect(response.ok(), await response.text()).toBe(true)
  }
  throw new Error('Walka ze Strażnikiem nie ma końca')
}

/** Setki prawdziwych decyzji i dwadzieścia głównych resetów: na wolnej maszynie to więcej niż zwykły limit. */
const PATIENCE = 180_000
// Cele są jedne na cały świat, więc nawet przerwany test musi zostawić je wolne dla następnych.
test.afterEach(async ({ game }) => {
  await game.setSetting('heroId', null)
  await game.setSetting('portalPrize', null)
  await game.setSetting('astralTribeId', null)
})

test.describe('Strażnik Skarbu', () => {
  test.describe.configure({ timeout: PATIENCE })
  test.beforeEach(async ({ game }) => {
    await game.setSetting('heroId', null)
    await game.setSetting('portalPrize', null)
  })

  for (const champion of CHAMPIONS) {
    test(`${champion.who} pokonuje go i zdobywa artefakt`, async ({ game }) => {
      const hero = await game.play({ ...HERO, ...champion.setup })
      await equip(game, hero, champion)
      await hero.goto('/stajnia')
      await hero.act('Tak', 'Niepewnie przechodzisz przez portal.', {
        within: hero.section('Dziwny starzec'),
      })
      await hero.act('Walczę', 'szybko przygotowujesz się do walki.')
      await expect(hero.page).toHaveURL('/walka')

      const guardian = hero.page.getByRole('meter', { name: 'Życie: 1. Strażnik Skarbu' })
      await expect(guardian).toHaveAttribute('aria-valuenow', '100000')
      if (champion.style === 'spell') await hero.page.getByLabel('Atak czarem').selectOption({ index: 1 })
      await move(hero, champion.opening)
      expect(await fightThrough(game, hero, champion.style)).toBeGreaterThan(10)

      await hero.page.reload()
      await expect(hero.section('Koniec walki')).toContainText('1 × Strażnik Skarbu i zwyciężyłeś!')
      await leaveFight(hero, '/portal')
      await hero.act(champion.prize, `Twoim oczom ukazuje się ${champion.prize}.`, { confirm: true })
      expect(await game.getSetting('heroId')).toBe(hero.id)
      await hero.goto('/hala-chwaly')
      await expect(hero.page.getByText(hero.name).first()).toBeVisible()
    })
  }

  test('początkujący nie ma z nim szans', async ({ game }) => {
    const hero = await game.play({
      ...HERO,
      level: 20,
      strength: 600,
      endurance: 600,
      agility: 100,
      hp: 200,
      maxHp: 200,
    })
    await hero.goto('/stajnia')
    await hero.act('Tak', 'Niepewnie przechodzisz przez portal.', { within: hero.section('Dziwny starzec') })
    await hero.act('Walczę', 'szybko przygotowujesz się do walki.')
    await expect(hero.page).toHaveURL('/walka')
    await fightThrough(game, hero, 'sword')
    await hero.page.reload()
    await expect(hero.section('Koniec walki')).toContainText('i niestety przegrałeś.')
    await leaveFight(hero, '/uzdrowiciel')
    expect(await hero.row()).toMatchObject({ hp: 0, energy: 0, mapPieces: 0, location: 'altara' })
    expect(await game.getSetting('heroId')).toBeNull()
  })
})

test('trzyosobowy klan buduje Astralną Machinę od pierwszego komponentu do zwycięstwa', async ({ game }) => {
  test.setTimeout(PATIENCE)
  await game.setSetting('astralTribeId', null)
  const energy = 8000
  const clan = await foundClan(game, { buildings: ['astralwarehouse'], leader: { energy, maxEnergy: 110 } })
  const crew = [
    clan.leader,
    await clan.join({ class: 'barbarian', energy, maxEnergy: 110 }),
    await clan.join({ class: 'mage', energy, maxEnergy: 110 }),
  ]
  // Każdy przynosi to, co zdobył na planach i zrobił w swoim warsztacie.
  for (const [index, kind] of ASTRAL_COMPONENT_KINDS.entries()) {
    const maker = crew[index % crew.length]!
    for (const [tier, amount] of ASTRAL_MACHINE.components[kind].entries()) {
      await addAstral(game.db, { ownerId: maker.id }, { kind, tier, piece: 0 }, amount)
    }
  }
  const page = '/moj-klan/magazyn-astralny'
  const progress = (hero: Session) => hero.section('Budowa astralnej machiny')
  for (const hero of crew) {
    await hero.goto(page)
    await expect(progress(hero)).toContainText('brakuje mu komponentów')
    await hero.act('Przekaż wszystkie komponenty', 'Dodałeś do astralnego skarbca klanu', { confirm: true })
  }

  const shares = [400, 350, 250]
  const days = ASTRAL_MACHINE.energy / ASTRAL_MACHINE.dailyEnergy
  for (let day = 1; day <= days; day++) {
    for (const [index, hero] of crew.entries()) {
      const share = shares[index]!
      if (day > 1 && day < days) {
        const data = { energy: share }
        const response = await hero.page.request.post('/api/trpc/tribes.astral.buildMachine', { data })
        expect(response.ok(), await response.text()).toBe(true)
        continue
      }
      await hero.goto(page)
      await expect(progress(hero)).toContainText(`Wykonano ${(day - 1) * 5}% prac.`)
      await hero.page.getByLabel('Ile energii', { exact: true }).fill(`${share}`)
      await hero.act('Buduj machinę', `Przeznaczyłeś na budowę astralnej machiny ${share} energii.`)
    }
    expect(await game.getSetting('astralTribeId')).toBeNull()
    await game.reset('main')
  }
  expect(await game.getSetting('astralTribeId')).toBe(clan.id)

  const [leader] = crew
  await leader!.goto(page)
  await expect(progress(leader!)).toContainText('została ona już wybudowana')
  await leader!.goto('/hala-chwaly')
  const monument = leader!.section('Galeria Klanów').getByRole('listitem').filter({ hasText: clan.name })
  await expect(monument).toContainText('Liczba członków w dawnych czasach: 3')
})
