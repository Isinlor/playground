import { and, eq } from 'drizzle-orm'
import {
  ARROWS,
  BOW,
  changeFight,
  enterArena,
  fightState,
  HERO,
  learnSpell,
  leaveArena,
  missed,
  move,
  punch,
  SWORD,
  strike,
  summoned,
  worn,
} from '../support/combat.ts'
import { expect, test } from '../support/fixtures.ts'

const WEASEL = 'Szablozębna Łasica'
/** Przy tej szybkości gracz ma pięć akcji w rundzie i zaczyna przed potworem. */
const TOUGH = { ...HERO, hp: 500, maxHp: 500 } as const
const SPARE_SWORD = { ...SWORD, name: 'Miecz zapasowy', power: 30 } as const

test('walka turowa z dwoma potworami: wybór celu, zwycięstwo i powrót na arenę', async ({ game }) => {
  const hero = await game.play(HERO)
  await hero.goto('/walka')
  await expect(hero.page.getByText('Z nikim teraz nie walczysz.')).toBeVisible()

  await hero.goto('/arena/potwory/1')
  await hero.roll(...summoned(20, 2), ...summoned(30, 1))
  await enterArena(hero, 1, 2)
  const state = hero.page.getByLabel('Stan walki')
  await expect(state).toContainText('1 / 24')
  await expect(hero.page.getByText('Nikt jeszcze nie zadał ciosu.')).toBeVisible()

  // W trakcie walki nie można robić nic innego.
  await hero.goto('/trening')
  await hero.act('Trenuj', 'Najpierw dokończ to, co zacząłeś.', { confirm: true })
  await hero.goto('/walka')

  await hero.page.getByLabel(`2. ${WEASEL}, życia: 15`).check()
  await hero.roll(...punch(30))
  await move(hero, 'Normalny atak')
  await expect(hero.page.getByRole('meter', { name: `Życie: 2. ${WEASEL}` })).toHaveAttribute(
    'aria-valuenow',
    '0',
  )
  await expect(hero.page.getByRole('meter', { name: `Życie: 1. ${WEASEL}` })).toHaveAttribute(
    'aria-valuenow',
    '15',
  )
  await expect(state).toContainText('Punkty akcji4')

  // Drugi przeciwnik padł, więc kolejny cios trafia w tego, który stoi.
  await hero.roll(...punch(30))
  await hero.act('Normalny atak', 'Zwycięstwo!')
  const summary = hero.section('Koniec walki')
  await expect(summary).toContainText(`Walczyłeś z: 2 × ${WEASEL} i zwyciężyłeś!`)
  // Złoto: (20 + 30) × 1,2; doświadczenie: tłum 39/38 × (2 + 1) × 1,2, zaokrąglone osobno.
  await expect(summary).toContainText('otrzymuje 5 PD oraz 60 sztuk złota.')
  await leaveArena(hero, 1)
  expect(await hero.row()).toMatchObject({ gold: 60, exp: 5, energy: 47.6 })
  expect(await fightState(game, hero)).toBeUndefined()
})

test('postawy bojowe z bronią i szał za dwa punkty akcji', async ({ game }) => {
  const hero = await game.play(TOUGH)
  await hero.giveItem(SWORD, { place: 'equipped' })
  await enterArena(hero, 4)
  expect((await fightState(game, hero))!.points).toBe(5)

  await hero.roll(...strike(100))
  await move(hero, 'Defensywny atak')
  await expect(hero.section('Ostatnie ciosy')).toContainText(`Ork unika ataku ${hero.name}.`)
  await hero.roll(...strike(100))
  await move(hero, 'Agresywny atak')
  // Zwykły cios zadałby 81 obrażeń: 100 siły + 20 broni + 1 poziom + 1 − 40 obrony − 1. Szał dodaje 121.
  await hero.roll(...strike())
  await hero.act('Szał bojowy', 'Zwycięstwo!')
  await expect(hero.section('Koniec walki')).toContainText('zadaje 100 obrażeń! (zostało 0)')

  await leaveArena(hero, 4)
  await enterArena(hero, 4)
  await hero.goto('/walka')
  await expect(hero.page.getByRole('button', { name: 'Szał bojowy' })).toBeEnabled()
  await changeFight(game, hero, { points: 1 })
  await hero.act('Szał bojowy', 'Masz za mało punktów akcji w tej rundzie.')
  await expect(hero.page.getByRole('button', { name: 'Szał bojowy' })).toBeDisabled()
})

test('mag rzuca wybrany czar, a bez many zostają mu pięści', async ({ game }) => {
  const mage = await game.play({ ...TOUGH, class: 'mage', intelligence: 40, mana: 3, magic: 0 })
  // Niewypały i ciosy krytyczne zdarzają się tylko temu, kto ma przygotowany jakiś czar bojowy.
  await learnSpell(game, mage, 16, true)
  await learnSpell(game, mage, 12)
  await mage.goto('/arena/potwory/4')
  await mage.roll(...summoned(40, 10))
  await enterArena(mage, 4)
  await expect(mage.page.getByRole('button', { name: 'Szał bojowy' })).toHaveCount(0)
  await expect(mage.page.getByRole('button', { name: 'Rzuć czar' })).toBeDisabled()
  await mage.page.getByLabel('Atak czarem').selectOption({ label: 'Kamienny pocisk (moc 1)' })
  // Krytyk nie, niewypał nie, premia 10, obrona 1, trafienie: 40 + 10 − 40 − 1 = 9.
  await mage.roll(1000, 100, 10, 1, 1)
  await move(mage, 'Rzuć czar')
  await expect(mage.section('Ostatnie ciosy')).toContainText('zadaje 9 obrażeń')
  expect((await mage.row()).mana).toBe(2)

  // Nieudany czar zabiera manę, którą kosztował, więc następnego już nie ma z czego rzucić.
  await mage.page.getByLabel('Atak czarem').selectOption({ label: 'Ognisty pocisk (moc 1,05)' })
  await mage.roll(1000, 1)
  await move(mage, 'Rzuć czar')
  await expect(mage.section('Ostatnie ciosy')).toContainText('nie udaje się opanować mocy')
  expect((await mage.row()).mana).toBe(0)
  await changeFight(game, mage, { points: 5 })
  await mage.goto('/walka')
  await mage.page.getByLabel('Atak czarem').selectOption({ label: 'Kamienny pocisk (moc 1)' })
  await mage.roll(30, 1, 1, 1)
  await move(mage, 'Rzuć czar')
  await expect(mage.section('Ostatnie ciosy')).toContainText('atakuje')
})

test('mikstura, zmiana broni i nowy kołczan w trakcie walki', async ({ game }) => {
  const hero = await game.play({ ...TOUGH, hp: 100 })
  await hero.givePotion({ name: 'mikstura lecznicza', type: 'healing', effect: '', power: 30 }, 2)
  await hero.giveItem(BOW, { place: 'equipped' })
  await hero.giveItem({ ...ARROWS, durability: 3 }, { place: 'equipped' })
  await hero.giveItem({ ...ARROWS, durability: 100, maxDurability: 100 })
  await hero.giveItem(SPARE_SWORD)
  await enterArena(hero, 4)
  await expect(hero.page.getByLabel('Stan walki')).toContainText('Strzał w kołczanie3')

  await hero.page.getByLabel('Mikstura').selectOption({ label: 'mikstura lecznicza (moc 30, ilość 2)' })
  await move(hero, 'Wypij miksturę')
  await expect(hero.section('Ostatnie ciosy')).toContainText('odzyskałeś 30 punktów życia')
  expect((await hero.row()).hp).toBe(130)

  // Dopóki w kołczanie coś zostało, nowego się nie zakłada; pusty mieści 35 strzał.
  await expect(hero.page.getByLabel('Strzały')).toHaveCount(0)
  const { items } = game.schema
  const mine = (type: 'arrows') => and(eq(items.ownerId, hero.id), eq(items.type, type))
  const [spare] = await game.db
    .select()
    .from(items)
    .where(and(mine('arrows'), eq(items.place, 'backpack')))
  const act = (action: object) =>
    hero.page.request.post('/api/trpc/combat.fight.act', { data: { action } }).then((reply) => reply.text())
  expect(await act({ type: 'reload', itemId: spare!.id })).toContain('napełnisz tylko pusty kołczan')
  await game.db.delete(items).where(and(mine('arrows'), eq(items.place, 'equipped')))
  await hero.goto('/walka')
  await hero.page.getByLabel('Strzały').selectOption({ label: 'Strzały próbne (siła 5, 100 szt.)' })
  await move(hero, 'Załaduj kołczan')
  await expect(hero.page.getByLabel('Stan walki')).toContainText('Strzał w kołczanie35')

  await hero.page.getByLabel(/^Broń z plecaka/).selectOption({ label: 'Miecz zapasowy (siła 30)' })
  await move(hero, 'Zmień broń')
  await expect(hero.section('Ostatnie ciosy')).toContainText('Założyłeś przedmiot: Miecz zapasowy.')
  expect((await worn(game, hero, 'weapon'))[0]).toMatchObject({ name: 'Miecz zapasowy' })
  expect(await worn(game, hero, 'bow')).toHaveLength(0)
  expect((await fightState(game, hero))!.points).toBe(1)
  await expect(hero.page.getByRole('button', { name: 'Zmień broń' })).toBeDisabled()
  // Z mieczem w ręku strzały wracają do plecaka.
  const arrows = await game.db.select().from(items).where(mine('arrows'))
  expect(arrows.map(({ place }) => place)).not.toContain('equipped')
  expect(arrows.reduce((sum, bundle) => sum + bundle.durability * bundle.amount, 0)).toBe(100)
})

test('w walce tarcza wyklucza broń dwuręczną, strzały wymagają łuku, a miecz Pierwszych bohatera', async ({
  game,
}) => {
  const hero = await game.play(TOUGH)
  await hero.giveItem({ name: 'Tarcza próbna', type: 'shield', power: 1 }, { place: 'equipped' })
  await hero.giveItem({ ...SPARE_SWORD, name: 'Miecz dwuręczny', twoHanded: true })
  await hero.giveItem({ ...SPARE_SWORD, name: 'Miecz Orodlinu' })
  await hero.giveItem(ARROWS)
  await enterArena(hero, 4)
  await hero.page.getByLabel(/^Broń z plecaka/).selectOption({ label: 'Miecz dwuręczny (siła 30)' })
  await hero.act('Zmień broń', 'Nie możesz używać broni dwuręcznej, ponieważ masz założoną tarczę!')
  await hero.page.getByLabel(/^Broń z plecaka/).selectOption({ label: 'Miecz Orodlinu (siła 30)' })
  await hero.act('Zmień broń', 'Nie możesz używać tego przedmiotu, ponieważ nie jesteś bohaterem!')
  const { items } = game.schema
  const [arrows] = await game.db
    .select()
    .from(items)
    .where(and(eq(items.ownerId, hero.id), eq(items.type, 'arrows')))
  const reply = await hero.page.request.post('/api/trpc/combat.fight.act', {
    data: { action: { type: 'reload', itemId: arrows!.id } },
  })
  expect(await reply.text()).toContain('nie masz założonego łuku')
  expect((await fightState(game, hero))!.points).toBe(5)
})

test('odpoczynek oddaje siły i kończy rundę', async ({ game }) => {
  const hero = await game.play(TOUGH)
  await enterArena(hero, 4)
  await hero.roll(...punch(30, 100))
  await move(hero, 'Normalny atak')
  await changeFight(game, hero, { exhaustion: 50 })
  await hero.roll(...missed)
  await move(hero, 'Odpocznij')
  const blows = hero.section('Ostatnie ciosy')
  await expect(blows).toContainText('Udało ci się nieco odpocząć.')
  await expect(blows).toContainText(`${hero.name} unika ataku Ork.`)
  await expect(hero.page.getByLabel('Stan walki')).toContainText('2 / 24')
  // 50 − 10% ze 100 wytrzymałości + 1 za unik.
  expect(await fightState(game, hero)).toMatchObject({ exhaustion: 41, points: 5, round: 2 })
})

test('ucieczka: nieudana oddaje rundę potworom, udana kończy walkę', async ({ game }) => {
  const hero = await game.play({ ...TOUGH, speed: 1 })
  await enterArena(hero, 4)
  await hero.roll(1, 10)
  await move(hero, 'Uciekaj')
  await expect(hero.section('Ostatnie ciosy')).toContainText('Nie udało ci się uciec przed: 1 × Ork!')
  await hero.roll(1, 1)
  await hero.act('Uciekaj', 'Udało ci się uciec!')
  await expect(hero.section('Koniec walki')).toContainText(
    'Udało ci się uciec przed: Ork! Zdobywasz za to 1 PD.',
  )
  await leaveArena(hero, 4)
  expect(await hero.row()).toMatchObject({ exp: 1, gold: 0 })
})

test('porażka, remis po 24 rundach i śmierć z innej ręki', async ({ game }) => {
  const hero = await game.play({ ...HERO, hp: 1, endurance: 1 })
  await enterArena(hero, 4)
  await hero.roll(1, 1, 1, 4)
  await hero.act('Odpocznij', 'Giniesz w walce…')
  const ending = hero.section('Koniec walki')
  await expect(ending).toContainText('Walczyłeś z: 1 × Ork i niestety przegrałeś.')
  await expect(ending).toContainText('następuje już tylko ciemność')
  expect(await hero.row()).toMatchObject({ hp: 0, strength: 100, exp: 0 })
  await leaveArena(hero, 4)
  await hero.act('Wejdź na arenę', 'Nie możesz walczyć, ponieważ jesteś martwy!')

  await hero.set({ hp: 500, maxHp: 500 })
  await enterArena(hero, 1)
  await changeFight(game, hero, { round: 24 })
  await hero.roll(...missed)
  await hero.act('Odpocznij', 'Walka nie została rozstrzygnięta!')
  await expect(ending).toContainText('jednak walka pozostała nierozstrzygnięta.')
  await leaveArena(hero, 1)

  await enterArena(hero, 1)
  await hero.set({ hp: 0 })
  await hero.goto('/walka')
  await expect(hero.page.getByText('Ktoś zadał ci śmiertelny cios.')).toBeVisible()
  await hero.act('Normalny atak', 'Giniesz w walce…')
})

test('nieaktualna strona walki: cel już padł, a walka się skończyła', async ({ game }) => {
  const hero = await game.play(TOUGH)
  await enterArena(hero, 1, 2)
  await hero.goto('/walka')
  await expect(hero.page.getByText('Nikt jeszcze nie zadał ciosu.')).toBeVisible()
  await changeFight(game, hero, {
    foes: (await fightState(game, hero))!.foes.map((foe, i) => (i ? foe : { ...foe, hp: 0 })),
  })
  await hero.act('Normalny atak', 'Ten przeciwnik już nie walczy. Wybierz innego.')
  await expect(hero.page.getByRole('group', { name: 'Atakuj potwora' })).toHaveCount(0)
  await game.db.delete(game.schema.encounters).where(eq(game.schema.encounters.playerId, hero.id))
  await hero.act('Normalny atak', 'Z nikim teraz nie walczysz.')
  await expect(hero.page.getByRole('link', { name: 'Idź na arenę' })).toBeVisible()
})
