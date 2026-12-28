import type { Player } from '@orodlin/server/core/schema'
import { eq } from 'drizzle-orm'
import { coreRow, giveCore, lastLog, updateCore } from '../support/cores.ts'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

const STRONG = { attack: 100, defence: 50, speed: 100, maxHp: 100 }
const WEAK = { attack: 60, defence: 10, speed: 50, maxHp: 90 }

/** Arena jest wspólna dla wszystkich testów, więc przeciwnika wskazujemy po numerze. */
async function choose(hero: Session, coreId: number, opponentId: number): Promise<void> {
  await hero.page.getByLabel('Wybierz swojego chowańca do walki').selectOption(String(coreId))
  await hero.page.getByLabel('Wybierz przeciwnika').selectOption(String(opponentId))
}
async function rivals(game: Game, setup: Parameters<Game['play']>[0] = {}) {
  const hero = await game.play({ corePass: true, energy: 5, gold: 0, ...setup })
  const rival = await game.createPlayer({ bank: 0 })
  return { hero, rival }
}

test('zwycięstwo: nagroda, hart ducha i dziennik przegranego', async ({ game }) => {
  const { hero, rival } = await rivals(game, { resources: { mithril: 0 } })
  const mine = await giveCore(game, hero, { ...STRONG, name: 'Burek', status: 'arena' })
  const foe = await giveCore(game, rival, { ...WEAK, status: 'arena' })
  await hero.goto('/chowance/arena')
  await hero.page.getByRole('link', { name: 'Arena Zwykła' }).click()
  await choose(hero, mine.id, foe.id)
  // Najszybszy uderza dwa razy: 100 - 10 to dokładnie całe życie rywala. Potem przyrost życia 1-5.
  await hero.roll(100, 5)
  await hero.act('Walcz', 'Twój chowaniec zwycięża. Zdobywasz 157 sztuk złota i 5 sztuk mithrilu.')
  const report = hero.section('Przebieg walki')
  await expect(report).toContainText(`Burek (Wilk) (${hero.name}) przeciwko Wilk (${rival.name})`)
  await expect(report.getByRole('listitem')).toHaveText([
    /atakuje i zadaje\s+90 obrażeń.*zostało\s+0 punktów życia/s,
  ])
  expect(await hero.row()).toMatchObject({ gold: 157, energy: 4.5 })
  expect((await hero.resources()).mithril).toBe(5)
  expect(await coreRow(game, mine.id)).toMatchObject({ wins: 1, fights: 1, hp: 100, maxHp: 100.5 })
  expect(await coreRow(game, foe.id)).toMatchObject({ losses: 1, fights: 1, hp: 0, maxHp: 90 })
  expect(await lastLog(game, rival)).toContain('Twój chowaniec przegrywa.')
})

test('porażka: nagrodę do banku dostaje obrońca', async ({ game }) => {
  const { hero, rival } = await rivals(game)
  const mine = await giveCore(game, hero, { ...WEAK, speciesId: 16, status: 'arena' })
  const foe = await giveCore(game, rival, { ...STRONG, speciesId: 16, status: 'arena' })
  await hero.goto('/chowance/arena/magiczna')
  await choose(hero, mine.id, foe.id)
  await hero.roll(100, 1)
  await hero.act('Walcz', 'Twój chowaniec przegrywa.')
  const { players } = game.schema
  const [owner] = await game.db.select().from(players).where(eq(players.id, rival.id))
  // 120 * (1 + ln 6) / 2 * 1,2 na arenie magicznej.
  expect(owner!.bank).toBe(202)
  expect(await lastLog(game, rival)).toMatch(/zwycięża\. Zdobywasz 202 sztuk złota i 7 sztuk mithrilu/)
  expect(await coreRow(game, foe.id)).toMatchObject({ wins: 1, maxHp: 100.1 })
  await expect(hero.section('Walka')).toContainText('Nie masz chowańców zapisanych na tę arenę.')
})

test('remis i zmęczenie', async ({ game }) => {
  const { hero, rival } = await rivals(game, { energy: 1.4 })
  const wall = { attack: 1, defence: 1000 }
  const mine = await giveCore(game, hero, { ...wall, status: 'arena', fights: 1 })
  const foe = await giveCore(game, rival, { ...wall, status: 'arena' })
  await hero.goto('/chowance/arena/zwykla')
  await choose(hero, mine.id, foe.id)
  await hero.act('Walcz', 'Walka została nierozstrzygnięta.')
  expect(await lastLog(game, rival)).toContain('Walka została nierozstrzygnięta.')
  expect(await coreRow(game, mine.id)).toMatchObject({ fights: 2, wins: 0, losses: 0, hp: 180 })

  await hero.page.reload()
  await choose(hero, mine.id, foe.id)
  await updateCore(game, mine.id, { fights: 3 })
  await hero.act('Walcz', 'Twój chowaniec jest zbyt zmęczony, by dalej walczyć.')
  await updateCore(game, mine.id, { fights: 0 })
  await hero.page.reload()
  await choose(hero, mine.id, foe.id)
  await updateCore(game, foe.id, { fights: 3 })
  await hero.act('Walcz', 'Chowaniec przeciwnika jest zbyt zmęczony, by dalej walczyć.')
})

test('odmowy walki', async ({ game }) => {
  const { hero, rival } = await rivals(game, { energy: 0.4 })
  const mine = await giveCore(game, hero, { status: 'arena' })
  const foe = await giveCore(game, rival, { status: 'arena' })
  const magic = await giveCore(game, rival, { speciesId: 16 })
  await hero.goto('/chowance/arena/zwykla')
  await choose(hero, mine.id, foe.id)
  await hero.act('Walcz', 'każda walka kosztuje Cię 0,5 energii')
  await hero.set({ energy: 5 })

  const attempt = async (coreId: number, change: Parameters<typeof updateCore>[2], message: string) => {
    await updateCore(game, mine.id, { ownerId: hero.id, status: 'arena', hp: 180 })
    await updateCore(game, foe.id, { ownerId: rival.id, status: 'arena', hp: 180, speciesId: 8 })
    await hero.page.reload()
    await choose(hero, mine.id, foe.id)
    await updateCore(game, coreId, change)
    await hero.act('Walcz', message)
  }
  await attempt(mine.id, { status: 'idle' }, 'Nie masz takiego chowańca na arenie.')
  await attempt(mine.id, { ownerId: rival.id }, 'To nie Twój chowaniec!')
  await attempt(mine.id, { hp: 0 }, 'Twój chowaniec jest martwy.')
  await attempt(foe.id, { status: 'idle' }, 'Nie ma takiego przeciwnika.')
  await attempt(foe.id, { ownerId: hero.id }, 'Twoje chowańce nie mogą walczyć przeciw sobie.')
  await attempt(
    foe.id,
    { speciesId: magic.speciesId },
    'Chowańce z innych aren nie mogą walczyć przeciwko sobie.',
  )
  await attempt(foe.id, { hp: 0 }, 'Wrogi chowaniec jest martwy.')
  expect((await hero.row()).energy).toBe(5)
})

test.describe('łotrzyk na arenie', () => {
  const ROGUE: Partial<Player> = {
    class: 'rogue',
    corePass: true,
    intelligence: 200,
    willpower: 200,
    agility: 4000,
    speed: 200,
    espionage: 200,
    energy: 100,
    exp: 0,
    level: 20,
  }
  const target = async (game: Game, setup: Partial<Player> = {}) => {
    const hero = await game.play({ ...ROGUE, ...setup })
    const owner = await game.createPlayer()
    const prey = await giveCore(game, owner, {
      speciesId: 4,
      name: `Cel${owner.id}`,
      speed: 1,
      status: 'arena',
      wins: 3,
    })
    await hero.goto('/chowance/arena/zwykla')
    const row = hero.page.getByRole('row', { name: new RegExp(`Cel${owner.id} `) })
    return { hero, owner, prey, row }
  }

  test('tylko łotrzyk widzi listę celów', async ({ game }) => {
    const hero = await game.play({ corePass: true })
    await hero.goto('/chowance/arena/zwykla')
    await expect(hero.section('Walka')).toBeVisible()
    await expect(hero.section('Zakamarki areny')).toHaveCount(0)
  })

  test('udane szpiegowanie zdradza cechy chowańca', async ({ game }) => {
    const { hero, prey, row } = await target(game, { espionage: 41, blessing: 'agility', blessingValue: 5 })
    await expect(row.getByRole('link')).toBeVisible()
    // Trzy informacje: obrona, walki i życie.
    await hero.roll(1, 1, 2, 2)
    await hero.act(/Szpieguj/, 'Twoje obserwacje nie poszły na marne!', { within: row })
    await expect(hero.flash).toContainText(`Cel${prey.ownerId} (Jeleń)`)
    await expect(hero.flash).toContainText('Obrona: 45')
    await expect(hero.flash).toContainText('Stoczone walki (wygrane / przegrane): 3 / 0')
    await expect(hero.flash).toContainText('Punkty życia: 80 / 80')
    await expect(hero.flash).not.toContainText('Atak:')
    expect(await hero.row()).toMatchObject({ energy: 98, exp: 20, espionage: 41.02, blessing: null })
    expect(await lastLog(game, hero)).toContain('Obrona: 45')
  })

  test('mistrz szpiegów poznaje wszystkie cechy', async ({ game }) => {
    const { hero, row } = await target(game)
    await hero.roll(1)
    await hero.act(/Szpieguj/, 'Atak: 20', { within: row })
    await expect(hero.flash).toContainText('Szybkość: 1')
  })

  test('nieudane szpiegowanie kończy się w lochach', async ({ game }) => {
    const { hero, owner, row } = await target(game)
    await hero.roll(100)
    await hero.act(/Szpieguj/, 'niestety wylądowałeś w lochach!', { within: row })
    await expect(hero.page).toHaveURL(/\/lochy$/)
    const { jailSentences } = game.schema
    const [sentence] = await game.db.select().from(jailSentences).where(eq(jailSentences.playerId, hero.id))
    expect(sentence).toMatchObject({ verdict: 'Próba szpiegowania chowańca', duration: 2, bail: 10_000 })
    expect((await hero.row()).espionage).toBe(200.02)
    expect(await lastLog(game, owner)).toContain('wtrącili do lochów za szpiegostwo.')
    expect(await lastLog(game, hero)).toContain('Zostałeś wtrącony do więzienia na 2 resety za szpiegostwo.')
  })

  test('skrytobójstwo zabija chowańca i odbiera mu część cech', async ({ game }) => {
    const { hero, owner, prey, row } = await target(game)
    await hero.roll(1)
    await hero.act(/Zabij/, 'szybkim ruchem podciąłeś mu gardło', { within: row, confirm: true })
    // Skradanie się kosztuje 12 energii, a droga powrotna drugie tyle.
    expect(await hero.row()).toMatchObject({ energy: 76 })
    expect(await coreRow(game, prey.id)).toMatchObject({
      hp: 0,
      maxHp: 78,
      attack: 19.5,
      defence: 43.875,
      status: 'arena',
    })
    expect(await lastLog(game, owner)).toContain('Ktoś niezauważenie zabił Twojego chowańca')
    await expect(row).toHaveCount(0)
  })

  test('nieudane skrytobójstwo kończy się w lochach', async ({ game }) => {
    const { hero, owner, prey, row } = await target(game)
    await hero.roll(100)
    await hero.act(/Zabij/, 'znalazłeś się w lochach!', { within: row, confirm: true })
    const { jailSentences } = game.schema
    const [sentence] = await game.db.select().from(jailSentences).where(eq(jailSentences.playerId, hero.id))
    expect(sentence).toMatchObject({ verdict: 'Próba skrytobójstwa chowańca', bail: 200_000 })
    expect((await coreRow(game, prey.id))!.hp).toBe(80)
    expect(await lastLog(game, owner)).toContain('skrada się do Twojego chowańca z nożem w ręce')
  })

  test('odmowy', async ({ game }) => {
    const { hero, row } = await target(game, { energy: 2.5 })
    // Na szpiegowanie potrzeba 2 energii, na skrytobójstwo 12.
    await expect(row.getByRole('button', { name: /Szpieguj/ })).toBeVisible()
    await expect(row.getByRole('button', { name: /Zabij/ })).toHaveCount(0)
    await hero.set({ energy: 1 })
    await hero.act(/Szpieguj/, 'Jesteś zbyt zmęczony, odpocznij!', { within: row })
    await expect(row.getByRole('button')).toHaveCount(0)

    const refuse = async (setup: Partial<Player>, message: string) => {
      await hero.set({ energy: 100, hp: 15, immune: false, class: 'rogue' })
      await hero.page.reload()
      await expect(row.getByRole('button', { name: /Zabij/ })).toBeVisible()
      await hero.set(setup)
      await hero.act(/Zabij/, message, { within: row, confirm: true })
    }
    await refuse({ hp: 0 }, 'Nie możesz wykonać tej czynności, jesteś martwy!')
    await refuse({ immune: true }, 'Nie możesz wykonać tej czynności, posiadasz immunitet!')
    await refuse({ class: 'mage' }, 'Tylko łotrzyk potrafi takie rzeczy.')
  })

  test('własny, martwy lub zabrany z areny chowaniec', async ({ game }) => {
    const { hero, owner, prey, row } = await target(game)
    const spy = row.getByRole('button', { name: /Szpieguj/ })
    const kill = row.getByRole('button', { name: /Zabij/ })
    await expect(spy).toBeVisible()
    await updateCore(game, prey.id, { ownerId: hero.id })
    await hero.act(spy, 'Uświadamiasz sobie, że to Twój chowaniec')
    await updateCore(game, prey.id, { ownerId: owner.id })
    await hero.page.reload()
    await expect(kill).toBeVisible()
    await updateCore(game, prey.id, { ownerId: hero.id })
    await hero.act(kill, 'Nie możesz zabić własnego chowańca!', { confirm: true })
    await updateCore(game, prey.id, { ownerId: owner.id })
    await hero.page.reload()
    await expect(kill).toBeVisible()
    await updateCore(game, prey.id, { hp: 0 })
    await hero.act(kill, 'Ten chowaniec jest już martwy.', { confirm: true })
    await updateCore(game, prey.id, { hp: 80 })
    await hero.page.reload()
    await expect(kill).toBeVisible()
    await updateCore(game, prey.id, { status: 'idle' })
    await hero.act(kill, 'Nie ma takiego chowańca!', { confirm: true })
  })
})
