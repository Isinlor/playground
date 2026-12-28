import { and, eq } from 'drizzle-orm'
import { lastLog } from '../support/cores.ts'
import { expect, type Game, type PlayerSetup, test } from '../support/fixtures.ts'
import { browseOffers, MARKETS, offerRows } from '../support/market.ts'

const ROGUE = {
  class: 'rogue',
  level: 20,
  energy: 20,
  robbery: 20,
  exp: 0,
  blessing: 'agility',
  blessingValue: 5,
} as const satisfies PlayerSetup

async function sentenceOf(game: Game, rogue: { id: number }) {
  const { jailSentences } = game.schema
  const [row] = await game.db.select().from(jailSentences).where(eq(jailSentences.playerId, rogue.id))
  return row
}
async function attemptsAgainst(game: Game, rogue: { id: number }, victim: { id: number }) {
  const { rogueOffences } = game.schema
  const rows = await game.db
    .select()
    .from(rogueOffences)
    .where(and(eq(rogueOffences.rogueId, rogue.id), eq(rogueOffences.targetId, victim.id)))
  return rows.map(({ kind, times }) => [kind, times])
}

/** Surowce i mikstury znikają częścią zapasu, a przedmioty i elementy astralne po sztuce. */
const BY_SHARE = ['minerals', 'herbs', 'potions']

for (const market of MARKETS) {
  test(`${market.title}: udana i nieudana kradzież`, async ({ game }) => {
    const seller = await game.createPlayer()
    const rogue = await game.play(ROGUE)
    await market.offer(game, seller, { amount: 150, price: 1000 })
    await browseOffers(rogue, market.path, seller)
    const before = await rogue.row()

    // Drugi rzut wybiera część zapasu: 3% ze 150 sztuk to po zaokrągleniu w górę 5.
    const share = BY_SHARE.includes(market.key)
    const stolen = share ? 5 : 1
    // Z rozbitej półki z miksturami złodziej ratuje jedną butelkę.
    const taken = market.key === 'potions' ? 1 : stolen
    await rogue.roll(...(share ? [1, 3] : [1]))
    await rogue.act('Ukradnij', 'stajesz obok jednego z wielu kramów', { confirm: true })
    await expect(rogue.flash).toContainText(market.goods)
    await expect(rogue.flash).toContainText(
      `Na kradzież zużyłeś energii: 4, otrzymałeś 400 PD, a umiejętność złodziejstwo wzrosła o ${share ? '0,5' : '1,6'}.`,
    )
    expect(await market.owned(game, rogue)).toBe(taken)
    expect(await market.offers(game, seller)).toEqual([[150 - stolen, 1000]])
    expect(await rogue.row()).toMatchObject({
      energy: 16,
      robbery: share ? 20.5 : 21.6,
      blessing: null,
      blessingValue: 0,
      gold: before.gold,
    })
    const notice = await lastLog(game, seller)
    expect(notice).toContain('Ktoś prawdopodobnie Cię okradł!')
    expect(notice).toContain(market.goods)
    expect(notice).not.toContain(rogue.name)

    await rogue.roll(100)
    await rogue.act('Ukradnij', 'I tak oto znalazłeś się w lochach.', { confirm: true })
    await expect(rogue.page).toHaveURL(/\/lochy$/)
    expect(await market.offers(game, seller)).toEqual([[150 - stolen, 1000]])
    expect(await sentenceOf(game, rogue)).toMatchObject({
      verdict: 'Próba kradzieży przedmiotu z rynku',
      duration: 4,
      bail: 90_000,
      canEscape: true,
    })
    expect(await rogue.row()).toMatchObject({
      location: 'jail',
      energy: 12,
      robbery: share ? 20.6 : 21.7,
    })
    expect(await lastLog(game, rogue)).toContain(
      'Zostałeś wtrącony do więzienia na 4 resety za próbę kradzieży przedmiotu z rynku.',
    )
    expect(await lastLog(game, seller)).toMatch(/^Mieszkaniec .* próbował okraść Twój kram\./)
    // Udaną kradzież ziół ofiara pamięta tak, jakby okradziono ją samą.
    expect(await attemptsAgainst(game, rogue, seller)).toEqual(
      market.key === 'herbs'
        ? [
            ['player_theft', 1],
            ['stall_theft', 1],
          ]
        : [['stall_theft', 2]],
    )
  })

  test(`${market.title}: ostatnia sztuka i odmowy`, async ({ game }) => {
    const seller = await game.createPlayer()
    const rogue = await game.play({ ...ROGUE, gender: 'female', blessing: null, blessingValue: 0 })
    const offerId = await market.offer(game, seller)
    await browseOffers(rogue, market.path, seller)
    await rogue.set({ energy: 3.9 })
    await rogue.act('Ukradnij', 'Jesteś zbyt zmęczony, odpocznij!', { confirm: true })
    await rogue.set({ energy: 20, hp: 0 })
    await rogue.act('Ukradnij', 'jesteś martwy', { confirm: true })
    // Złodziejowi na targu nie przeszkadza nawet immunitet.
    await rogue.set({ hp: 10, immune: true })
    await rogue.page.reload()
    await expect(offerRows(rogue)).toHaveCount(1)
    await rogue.set({ class: 'mage' })
    await rogue.act('Ukradnij', 'Tylko łotrzyk potrafi takie rzeczy.', { confirm: true })
    await expect(rogue.page.getByRole('button', { name: 'Ukradnij' })).toHaveCount(0)
    await rogue.set({ class: 'rogue' })
    await rogue.page.reload()
    await expect(offerRows(rogue)).toHaveCount(1)
    await market.change(game, offerId, { ownerId: rogue.id })
    await rogue.act('Ukradnij', 'Nie możesz okraść własnego kramu!', { confirm: true })
    await expect(rogue.page.getByRole('button', { name: 'Ukradnij' })).toHaveCount(0)
    await market.change(game, offerId, { ownerId: seller.id })
    await rogue.page.reload()
    expect(await attemptsAgainst(game, rogue, seller)).toEqual([])

    await rogue.roll(...(BY_SHARE.includes(market.key) ? [1, 1] : [1]))
    await rogue.act('Ukradnij', 'Na kradzież zużyłaś energii: 4, otrzymałaś 400 PD', { confirm: true })
    expect(await market.offers(game, seller)).toEqual([])
    expect(await market.owned(game, rogue)).toBe(1)
    await expect(rogue.page.getByText('Nie ma takich ofert.')).toBeVisible()
  })
}

test('skradziony przedmiot jest u kupca prawie nic niewart', async ({ game }) => {
  const seller = await game.createPlayer()
  const rogue = await game.play(ROGUE)
  const market = MARKETS.find(({ key }) => key === 'items')!
  await market.offer(game, seller)
  await browseOffers(rogue, market.path, seller)
  await rogue.roll(1)
  await rogue.act('Ukradnij', 'jak najszybciej spieniężyć towar', { confirm: true })
  const { items } = game.schema
  const [loot] = await game.db.select().from(items).where(eq(items.ownerId, rogue.id))
  expect(loot).toMatchObject({
    name: 'Miecz',
    place: 'backpack',
    value: 1,
    durability: 40,
    marketPrice: null,
  })
})

test('szansa zależy od łotrzyka, sprzedawcy i liczby prób', async ({ game }) => {
  const master = {
    class: 'rogue',
    level: 1,
    robbery: 1000,
    energy: 50,
    speed: 50,
    agility: 50,
    intelligence: 50,
  } as const
  const rogue = await game.play(master)
  const seller = await game.createPlayer()
  const market = MARKETS.find(({ key }) => key === 'minerals')!
  await market.offer(game, seller, { amount: 1000 })
  await browseOffers(rogue, market.path, seller)
  const steal = rogue.page.getByRole('button', { name: 'Ukradnij' })
  const chanceIs = async (label: string) => {
    await steal.click()
    const dialog = rogue.page.getByRole('dialog')
    await expect(dialog).toContainText(`Szansa: ${label}. Zużyjesz energii: 0,2.`)
    await dialog.getByRole('button', { name: 'Anuluj' }).click()
  }
  await chanceIs('na dwoje babka wróżyła')
  await rogue.roll(1, 100)
  await rogue.act(steal, 'Kradniesz: Bryły węgla (100 sztuk)', { confirm: true })
  // Za drugim razem najwyżej 33%, a po trzech próbach już tylko 13%.
  await expect(offerRows(rogue)).toContainText('900')
  await chanceIs('nie będzie łatwo')
  const { players, rogueOffences } = game.schema
  await game.db.update(rogueOffences).set({ times: 3 }).where(eq(rogueOffences.rogueId, rogue.id))
  await rogue.page.reload()
  await chanceIs('nikła szansa')
  await game.db.delete(rogueOffences).where(eq(rogueOffences.rogueId, rogue.id))
  // Immunitet chroni tym lepiej, im wyższy poziom sprzedawcy.
  await game.db.update(players).set({ immune: true, level: 20 }).where(eq(players.id, seller.id))
  await rogue.page.reload()
  await chanceIs('wręcz niemożliwa')

  // Początkującemu złodziejowi śpiący sprzedawca ułatwia sprawę.
  await game.db.update(players).set({ immune: false }).where(eq(players.id, seller.id))
  await rogue.set({ level: 2, robbery: 1, speed: 3, agility: 3, intelligence: 3, energy: 50 })
  await rogue.page.reload()
  await expect(steal).toBeVisible()
  await steal.click()
  await expect(rogue.page.getByRole('dialog')).toContainText('Szansa: wręcz niemożliwa.')
  await rogue.page.getByRole('dialog').getByRole('button', { name: 'Anuluj' }).click()
  await game.db.update(players).set({ asleep: true, hp: 0 }).where(eq(players.id, seller.id))
  await rogue.page.reload()
  await steal.click()
  await expect(rogue.page.getByRole('dialog')).toContainText('Szansa: nikła szansa.')
})

test('niedawny uciekinier dostaje dłuższy wyrok', async ({ game }) => {
  const seller = await game.createPlayer()
  const rogue = await game.play(ROGUE)
  const { rogueEscapes } = game.schema
  await game.db.insert(rogueEscapes).values({ playerId: rogue.id, rememberedResets: 2, unservedResets: 6 })
  const market = MARKETS.find(({ key }) => key === 'herbs')!
  await market.offer(game, seller)
  await browseOffers(rogue, market.path, seller)
  await rogue.roll(100)
  await rogue.act('Ukradnij', 'znalazłeś się w lochach', { confirm: true })
  expect(await sentenceOf(game, rogue)).toMatchObject({ duration: 11 })
})
