import { forceRolls, pendingRolls, withRngScope } from '@orodlin/server/core/rng'
import { DECK } from '@orodlin/server/modules/casino/cards'
import { hooks } from '@orodlin/server/modules/casino/hooks'
import { eq, isNull } from 'drizzle-orm'
import { lastLog } from '../support/cores.ts'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

/** Ustala karty kolejnych dobrań. `onTable` to karty, które już leżą na stole. */
async function deal(hero: Session, onTable: string[], ...cards: string[]): Promise<void> {
  const taken = new Set(onTable)
  const rolls = cards.map((card) => {
    const index = DECK.filter((candidate) => !taken.has(candidate)).indexOf(card)
    taken.add(card)
    return index
  })
  await hero.roll(...rolls)
}

test.describe('oczko', () => {
  test.beforeEach(({ game }) => game.setSetting('blackjackBank', 10_000))
  const sitDown = async (game: Game, stake: number, setup: Parameters<Game['play']>[0] = {}) => {
    const hero = await game.play({ location: 'town3', gold: 5000, level: 1, ...setup })
    await hero.goto('/kasyno/oczko')
    await hero.page.getByLabel('Stawka', { exact: true }).fill(String(stake))
    await hero.act('Graj', 'Postawiłeś')
    return hero
  }
  const cardsOf = (hero: Session, whose: 'Karty krupiera' | 'Twoje karty') =>
    hero.page.getByRole('list', { name: whose }).getByRole('img')

  test('odmowy przyjęcia stawki', async ({ game }) => {
    const hero = await game.play({ location: 'town3', gold: 4000, level: 3 })
    await hero.goto('/kasyno/oczko')
    const stake = hero.page.getByLabel('Stawka', { exact: true })
    await expect(hero.page.getByText('Najniższa stawka to')).toContainText('3 000')
    await stake.fill('5000')
    await hero.act('Graj', 'Nie masz przy sobie wystarczającej ilości pieniędzy.')
    await stake.fill('2999')
    await hero.act('Graj', 'Musisz postawić więcej pieniędzy!')
    await game.setSetting('blackjackBank', 3500)
    await stake.fill('4000')
    await hero.act('Graj', 'Postawiłeś za dużo złota.')
    await game.setSetting('blackjackBank', 0)
    await hero.act('Graj', 'Rekinowy Drewut nie ma obecnie pieniędzy.')
    expect((await hero.row()).gold).toBe(4000)
  })

  test('wygrana po wstaniu od stołu', async ({ game }) => {
    const hero = await sitDown(game, 1000)
    expect(await game.getSetting('blackjackBank')).toBe(9000)
    await expect(hero.page.getByText('Mimo że człek to był stary')).toBeVisible()
    await expect(hero.page.getByRole('button', { name: 'Podbij' })).toHaveCount(0)
    await deal(hero, [], 'ten_clubs', 'six_hearts', 'nine_clubs', 'ten_hearts')
    await hero.act('Dobierz kartę', 'Dobrałeś kartę.')
    await expect(cardsOf(hero, 'Karty krupiera')).toHaveCount(1)
    await expect(cardsOf(hero, 'Karty krupiera')).toHaveAccessibleName('Zakryta karta')
    await hero.act('Dobierz kartę', 'Dobrałeś kartę.')
    await expect(hero.page.getByRole('heading', { name: 'Ty: 19 pkt' })).toBeVisible()
    await expect(hero.page.getByRole('heading', { name: 'Rekinowy Drewut: 10 pkt' })).toBeVisible()

    // Krupier ma 16 punktów, więc dobiera jeszcze jedną kartę i przekracza 21.
    await deal(hero, ['ten_clubs', 'six_hearts', 'nine_clubs', 'ten_hearts'], 'king_hearts')
    await hero.act('Wstań', 'Wygrałeś 2 000 sztuk złota!')
    await expect(cardsOf(hero, 'Karty krupiera')).toHaveCount(3)
    await expect(cardsOf(hero, 'Karty krupiera').first()).toHaveAccessibleName('Szóstka kier')
    await expect(hero.page.getByRole('heading', { name: 'Rekinowy Drewut: 26 pkt' })).toBeVisible()
    expect((await hero.row()).gold).toBe(6000)
    expect(await game.getSetting('blackjackBank')).toBe(9000)
    const mine = hero.page.getByLabel('Twoje statystyki').last()
    await expect(mine).toContainText('Wygrane gry1')
    await expect(mine).toContainText('Ilość wygranego złota1 000')
    await expect(hero.section('Najwyższe wygrane').getByRole('link', { name: hero.name })).toBeVisible()
  })

  test('serwer nie zdradza zakrytej karty', async ({ game }) => {
    const hero = await sitDown(game, 1000)
    await deal(hero, [], 'two_clubs', 'queen_spades')
    const response = hero.page.waitForResponse((candidate) => candidate.url().includes('blackjack.overview'))
    await hero.act('Dobierz kartę', 'Dobrałeś kartę.')
    expect(await (await response).text()).not.toContain('queen_spades')
    await expect(hero.page.getByRole('heading', { name: 'Rekinowy Drewut: 0 pkt' })).toBeVisible()
    await hero.goto('/kasyno')
    expect(await hero.page.content()).not.toContain('queen_spades')
  })

  test('oczko wygrywa od razu i z premią', async ({ game }) => {
    const hero = await sitDown(game, 1000)
    await deal(hero, [], 'ace_clubs', 'two_hearts', 'king_clubs', 'three_hearts')
    await hero.act('Dobierz kartę', 'Dobrałeś kartę.')
    await hero.act('Dobierz kartę', 'Wygrałeś 2 500 sztuk złota!')
    expect((await hero.row()).gold).toBe(6500)
    expect(await game.getSetting('blackjackBank')).toBe(8500)
  })

  test('niewypłacalny krupier nie dopłaca premii', async ({ game }) => {
    await game.setSetting('blackjackBank', 1400)
    const hero = await sitDown(game, 1000)
    await deal(hero, [], 'ace_clubs', 'two_hearts', 'king_clubs', 'three_hearts')
    await hero.act('Dobierz kartę', 'Dobrałeś kartę.')
    await hero.act('Dobierz kartę', 'Wygrałeś 2 000 sztuk złota!')
    expect(await game.getSetting('blackjackBank')).toBe(400)
  })

  test('przekroczenie 21 i oczko krupiera przegrywają', async ({ game }) => {
    const hero = await sitDown(game, 1000)
    await deal(hero, [], 'ten_clubs', 'two_hearts', 'nine_clubs', 'three_hearts', 'five_clubs')
    await hero.act('Dobierz kartę', 'Dobrałeś kartę.')
    await hero.act('Dobierz kartę', 'Dobrałeś kartę.')
    await hero.act('Dobierz kartę', 'Przegrałeś 1 000 sztuk złota.')
    expect(await game.getSetting('blackjackBank')).toBe(11_000)
    await expect(hero.page.getByLabel('Twoje statystyki').last()).toContainText('Przegrane gry1')

    await hero.page.getByLabel('Stawka', { exact: true }).fill('1000')
    await hero.act('Graj', 'Postawiłeś 1 000 sztuk złota.')
    await deal(hero, [], 'two_clubs', 'ace_hearts', 'three_clubs', 'king_hearts')
    await hero.act('Dobierz kartę', 'Dobrałeś kartę.')
    await hero.act('Dobierz kartę', 'Przegrałeś 1 000 sztuk złota.')
    await expect(cardsOf(hero, 'Karty krupiera').first()).toHaveAccessibleName('As kier')
    expect((await hero.row()).gold).toBe(3000)
  })

  test('podbicie podwaja stawkę i kończy dobieranie', async ({ game }) => {
    const hero = await sitDown(game, 1000, { gold: 1500 })
    const table = ['six_clubs', 'ten_hearts']
    await deal(hero, [], ...table)
    await hero.act('Dobierz kartę', 'Dobrałeś kartę.')
    await hero.act('Podbij', 'Nie masz tyle złota przy sobie!', { confirm: true })
    await hero.set({ gold: 1000 })
    // Krupier nie wykłada swojej części podbicia, więc pusta kasa nie przeszkadza.
    await game.setSetting('blackjackBank', 999)
    // Gracz ma 13 punktów, krupier 10 + 9 i wygrywa.
    await deal(hero, table, 'seven_clubs', 'nine_hearts')
    await hero.act('Podbij', 'Przegrałeś 2 000 sztuk złota.', { confirm: true })
    expect((await hero.row()).gold).toBe(0)
    expect(await game.getSetting('blackjackBank')).toBe(4999)
  })

  test('podbicie zakończone oczkiem', async ({ game }) => {
    const hero = await sitDown(game, 1000)
    const table = ['ten_clubs', 'two_hearts', 'five_clubs', 'four_hearts']
    await deal(hero, [], ...table)
    await hero.act('Dobierz kartę', 'Dobrałeś kartę.')
    await hero.act('Dobierz kartę', 'Dobrałeś kartę.')
    await deal(hero, table, 'six_clubs')
    await hero.act('Podbij', 'Wygrałeś 5 000 sztuk złota!', { confirm: true })
    // 5000 - 1000 - 1000 + 5000; bank wyłożył 1000 i dopłacił 1000 premii.
    expect((await hero.row()).gold).toBe(8000)
    expect(await game.getSetting('blackjackBank')).toBe(8000)
  })

  test('odejście od stołu i nieaktualna strona', async ({ game }) => {
    const hero = await sitDown(game, 1000)
    await hero.act('Poddaj się', 'Przegrałeś 1 000 sztuk złota.', { confirm: true })
    expect(await game.getSetting('blackjackBank')).toBe(11_000)

    const { blackjackGames } = game.schema
    const markAs = (outcome: 'playing' | 'lost') =>
      game.db.update(blackjackGames).set({ outcome }).where(eq(blackjackGames.playerId, hero.id))
    await hero.page.reload()
    await hero.page.getByLabel('Stawka', { exact: true }).fill('1000')
    await markAs('playing')
    await hero.act('Graj', 'Najpierw dokończ trwające rozdanie.')
    await hero.page.reload()
    await expect(hero.page.getByRole('button', { name: 'Dobierz kartę' })).toBeVisible()
    await markAs('lost')
    await hero.act('Dobierz kartę', 'Nie grasz teraz z Drewutem.')
    expect((await hero.row()).gold).toBe(4000)
  })
})

test.describe('Jednocyca Ladacznica', () => {
  test.beforeEach(({ game }) => game.setSetting('slotJackpot', 10_000))

  test('wygrana, przegrana i lista najwyższych wygranych', async ({ game }) => {
    const { lotteries, casinoRecords } = game.schema
    await game.db.update(lotteries).set({ ticketPrice: 500 }).where(isNull(lotteries.drawnAt))
    await game.db.delete(casinoRecords).where(eq(casinoRecords.game, 'slots'))
    const hero = await game.play({ gold: 1000, energy: 1, level: 10 })
    await hero.goto('/gry/jednocyca-ladacznica')
    await hero.page.getByRole('radio', { name: 'Zwykła (koszt jednego rzutu: 150 sztuk złota)' }).check()
    // Trzech książąt: 15% puli razy 60% za zwykłą kaucję.
    await hero.roll(7, 12, 10)
    await hero.act('Graj', 'Wygrałeś 900 sztuk złota!')
    await expect(hero.flash).toContainText('Twoja wygrana należy do najwyższych w tej erze!')
    await expect(hero.flash).toContainText('Zużyłeś 0,15 energii.')
    await expect(hero.page.getByRole('list', { name: 'Wylosowane symbole' }).getByRole('img')).toHaveCount(3)
    expect(await hero.row()).toMatchObject({ gold: 1750, energy: 0.85 })
    expect(await game.getSetting('slotJackpot')).toBe(9250)
    await expect(hero.section('Najwyższe wygrane').getByRole('row').nth(1)).toContainText(hero.name)

    await hero.page.getByRole('radio', { name: /Tania/ }).check()
    await hero.roll(1, 1, 40)
    await hero.act('Graj', 'Tym razem nic nie wygrałeś.')
    await expect(hero.section('Wynik losowania')).toContainText('Wygrałeś 0 sztuk złota.')
    expect(await game.getSetting('slotJackpot')).toBe(9300)
    await expect(hero.section('Najwyższe wygrane').getByRole('row')).toHaveCount(2)
  })

  test('lista mieści piętnaście wygranych', async ({ game }) => {
    const { casinoRecords } = game.schema
    await game.db.delete(casinoRecords).where(eq(casinoRecords.game, 'slots'))
    const hero = await game.play({ gold: 1000, energy: 1 })
    const best = Array.from({ length: 15 }, (_, index) => ({
      game: 'slots' as const,
      playerId: hero.id,
      gold: 100_000 + index,
    }))
    await game.db.insert(casinoRecords).values(best)
    await hero.goto('/gry/jednocyca-ladacznica')
    await hero.page.getByRole('radio', { name: /Droga/ }).check()
    await hero.roll(1, 1, 1)
    await hero.act('Graj', 'Wygrałeś 8 000 sztuk złota!')
    await expect(hero.flash).not.toContainText('w tej erze')
    await expect(hero.section('Najwyższe wygrane').getByRole('row')).toHaveCount(16)
  })

  test('odmowy', async ({ game }) => {
    const hero = await game.play({ gold: 0, energy: 0.05, level: 1 })
    await hero.goto('/gry/jednocyca-ladacznica')
    await hero.act('Graj', 'Nie wybrałeś kaucji!')
    await hero.page.getByRole('radio', { name: /Tania/ }).check()
    await hero.act('Graj', 'Nie masz wystarczającej ilości energii!')
    await hero.set({ energy: 1 })
    await hero.act('Graj', 'Nie masz wystarczającej ilości złota!')
    expect((await hero.row()).energy).toBe(1)
  })
})

test.describe('loteria', () => {
  /** Zaczyna losowanie od nowa, bez losów i poprzednich wyników. */
  async function freshLottery(game: Game, fields: { resetsLeft: number; carriedOver?: number }) {
    const { lotteries } = game.schema
    await game.db.delete(lotteries)
    await game.db.insert(lotteries).values({ ticketPrice: 500, ...fields })
  }
  const openLottery = async (game: Game) => {
    const { lotteries } = game.schema
    const [lottery] = await game.db.select().from(lotteries).where(isNull(lotteries.drawnAt))
    return lottery!
  }

  test('zakup losów', async ({ game }) => {
    await freshLottery(game, { resetsLeft: 40 })
    const hero = await game.play({ gold: 2100 })
    await hero.goto('/gry/loteria')
    const facts = hero.page.getByLabel('Loteria', { exact: true })
    await expect(facts).toContainText('Twoje losyBrak')
    await hero.page.getByLabel('Liczba losów', { exact: true }).fill('2')
    await hero.act('Kup', 'Kupiłeś losy o numerach: 1, 2.')
    await hero.page.getByLabel('Liczba losów', { exact: true }).fill('4')
    await hero.act('Kup', 'Nie możesz wykupić tylu losów. W sumie możesz mieć ich najwyżej 5.')
    await hero.page.getByLabel('Liczba losów', { exact: true }).fill('3')
    await hero.act('Kup', 'Nie masz przy sobie wystarczającej ilości pieniędzy.')
    expect((await hero.row()).gold).toBe(1100)
    await expect(facts).toContainText('Twoje losy2 (numery: 1, 2)')
    await expect(facts).toContainText('Aktualna pula1 000 sztuk złota')
    await hero.set({ gold: 1500 })
    await hero.act('Kup', 'Kupiłeś losy o numerach: 3, 4, 5.')
    await expect(hero.page.getByText('Masz już komplet losów na to losowanie.')).toBeVisible()
  })

  test('losowanie: wygrane, kumulacja i nowa cena', async ({ game }) => {
    await freshLottery(game, { resetsLeft: 1, carriedOver: 500 })
    const hero = await game.play({ gold: 5000, bank: 0 })
    const rival = await game.play({ gold: 5000, bank: 0 })
    for (const [session, amount] of [
      [hero, '3'],
      [rival, '2'],
    ] as const) {
      await session.goto('/gry/loteria')
      await session.page.getByLabel('Liczba losów', { exact: true }).fill(amount)
      await session.act('Kup', 'Kupiłeś losy')
    }
    // Pula 3000. Losuje się z numerów 1-6; powtórzona dwójka nie liczy się drugi raz, a szóstki nikt nie ma.
    forceRolls('lottery', [2, 2, 6, 5, 1])
    await withRngScope('lottery', () => game.db.transaction((tx) => hooks.every!(tx)))
    expect(pendingRolls('lottery')).toEqual([])
    expect((await hero.row()).bank).toBe(1800)
    expect((await rival.row()).bank).toBe(300)
    expect(await lastLog(game, rival)).toContain('(numer kuponu: 5)')
    expect(await openLottery(game)).toMatchObject({ ticketPrice: 600, carriedOver: 900, resetsLeft: 77 })

    await hero.page.reload()
    const results = hero.page.getByRole('table', { name: 'Ostatnio wygrane losy' }).getByRole('row')
    await expect(results.nth(1)).toContainText('I miejsce')
    await expect(results.nth(1)).toContainText('1 500')
    await expect(results.nth(1).getByRole('link', { name: hero.name })).toBeVisible()
    await expect(results.nth(2)).toContainText('wygrana przeszła do kumulacji')
    const facts = hero.page.getByLabel('Loteria', { exact: true })
    await expect(facts).toContainText('W tym kumulacja900 sztuk złota')
    await expect(facts).toContainText('Poprzednia pula3 000 sztuk złota')
    await expect(facts).toContainText('Najwyższa wygrana1 500 sztuk złota')
    await expect(facts).toContainText('Twoje losyBrak')
  })

  test('za mało losów odsuwa losowanie, a przed nim pojawia się zaproszenie', async ({ game }) => {
    await freshLottery(game, { resetsLeft: 1 })
    const hero = await game.play({ gold: 5000 })
    await hero.goto('/gry/loteria')
    await hero.page.getByLabel('Liczba losów', { exact: true }).fill('3')
    await hero.act('Kup', 'Kupiłeś losy')
    await game.reset('small')
    expect((await openLottery(game)).resetsLeft).toBe(10)
    // Zaproszenie przypomina o losowaniu tylko raz: gdy zwykłe odliczanie dojdzie do dziesięciu.
    const { unvisited } = game.schema
    const markers = () => game.db.select().from(unvisited).where(eq(unvisited.playerId, hero.id))
    expect(await markers()).toEqual([])
    const { lotteries } = game.schema
    await game.db.update(lotteries).set({ resetsLeft: 11 })
    await game.reset('small')
    expect(await markers()).toMatchObject([{ kind: 'lottery' }])
    await hero.page.reload()
    await expect.poll(markers).toEqual([])
    await game.reset('small')
    expect((await openLottery(game)).resetsLeft).toBe(9)
    expect(await markers()).toEqual([])
  })

  test('losy gracza przepadają przy pełnym restarcie postaci', async ({ game }) => {
    await freshLottery(game, { resetsLeft: 40 })
    const hero = await game.play({ gold: 5000 })
    await hero.goto('/gry/loteria')
    await hero.act('Kup', 'Kupiłeś los o numerze: 1.')
    const coupons = () => {
      const { lotteryCoupons } = game.schema
      return game.db.select().from(lotteryCoupons).where(eq(lotteryCoupons.playerId, hero.id))
    }
    await game.db.transaction((tx) => hooks.resetPlayer!(tx, hero.id, false))
    expect(await coupons()).toHaveLength(1)
    await game.db.transaction((tx) => hooks.resetPlayer!(tx, hero.id, true))
    expect(await coupons()).toHaveLength(0)
  })
})

test('reset zasila kasę krupiera, a restart postaci oddaje mu przerwane rozdanie', async ({ game }) => {
  await game.setSetting('blackjackBank', 100)
  await game.reset('small')
  expect(await game.getSetting('blackjackBank')).toBe(100 + (await game.getSetting('day')) * 1000)

  await game.setSetting('blackjackBank', 10_000)
  const hero = await game.play({ location: 'town3', gold: 5000 })
  await hero.goto('/kasyno/oczko')
  await hero.page.getByLabel('Stawka', { exact: true }).fill('1000')
  await hero.act('Graj', 'Postawiłeś 1 000 sztuk złota.')
  await game.db.transaction((tx) => hooks.resetPlayer!(tx, hero.id, false))
  expect(await game.getSetting('blackjackBank')).toBe(11_000)
  await hero.page.reload()
  await expect(hero.page.getByRole('button', { name: 'Graj' })).toBeVisible()
})
