import { coreRow, coresOf, giveCore, lastLog, updateCore } from '../support/cores.ts'
import { expect, test } from '../support/fixtures.ts'

test('licencja na chowańca', async ({ game }) => {
  const hero = await game.play({ gold: 499 })
  await hero.goto('/chowance/moje')
  await expect(hero.page.getByRole('alert')).toContainText('Najpierw kup licencję')
  await hero.goto('/chowance')
  await expect(hero.page.getByText('Licencja kosztuje 500 sztuk złota')).toBeVisible()
  await expect(hero.page.getByRole('button', { name: 'Jasne, kupuję.' })).toHaveCount(0)

  await hero.set({ gold: 600 })
  await hero.page.reload()
  await expect(hero.page.getByText('dlaczego nie kupisz licencji?')).toBeVisible()
  await hero.set({ gold: 10 })
  await hero.act('Jasne, kupuję.', 'Licencja kosztuje 500')
  await hero.set({ gold: 600 })
  await hero.page.reload()

  const buy = hero.page.getByRole('button', { name: 'Jasne, kupuję.' })
  await expect(buy).toBeVisible()
  await hero.set({ corePass: true })
  await hero.act(buy, 'Masz już licencję na chowańca.')
  await hero.set({ corePass: false })
  await hero.page.reload()
  await hero.act(buy, 'Świetnie - masz już Licencję na Chowańca.')
  expect(await hero.row()).toMatchObject({ corePass: true, gold: 100 })
  await expect(hero.page.getByText('Witaj w Sektorze!')).toBeVisible()
})

test('polana leży tylko w Altarze i Ardulith', async ({ game }) => {
  const elf = await game.play({ corePass: true, location: 'ardulith' })
  await elf.goto('/chowance')
  await expect(elf.page.getByText('Po krótkim spacerze przybywasz na Polanę Chowańców.')).toBeVisible()
  const pirate = await game.play({ corePass: true, location: 'town3' })
  await pirate.goto('/chowance')
  await expect(pirate.page.getByRole('alert')).toBeVisible()
})

test('katalog gatunków', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  await hero.goto('/chowance')
  await hero.page.getByRole('listitem').getByRole('link', { name: 'Gatunki' }).last().click()
  await expect(hero.section('Zwykłe chowańce').getByRole('link')).toHaveCount(15)
  await expect(hero.section('Magiczne chowańce').getByRole('link')).toHaveCount(15)
  await hero.page.getByRole('link', { name: 'Olifant' }).click()
  await expect(hero.page.getByRole('heading', { name: 'Olifant' })).toBeVisible()
  await expect(hero.page.getByText('Atak, Obrona')).toBeVisible()
  await hero.goto('/chowance/gatunki/999')
  await expect(hero.page.getByRole('alert')).toContainText('Nie ma takiego gatunku chowańca.')
})

test('karta chowańca i zmiana imienia', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  const wolf = await giveCore(game, hero, { wins: 7, rest: 2 })
  await hero.goto('/chowance/moje')
  await hero.page.getByRole('link', { name: 'Wilk' }).click()
  const card = hero.page.getByLabel('Cechy chowańca')
  await expect(card).toContainText('Samiec')
  await expect(card).toContainText('dojrzały (dni do możliwości rozrodu: 2)')
  await hero.page.getByLabel('Nowe imię').fill('  Burek [b]  ')
  await hero.act('Zmień imię', 'Imię zostało zmienione.')
  await expect(hero.page.getByRole('heading', { name: 'Burek [b] (Wilk)' })).toBeVisible()
  expect((await coreRow(game, wolf.id))!.name).toBe('Burek [b]')
})

test('cudza, nieistniejąca lub służąca w strażnicy karta jest niedostępna', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  const stranger = await giveCore(game, await game.createPlayer())
  const guard = await giveCore(game, hero, { status: 'outpost' })
  for (const [id, message] of [
    [stranger.id, 'To nie Twój chowaniec!'],
    [guard.id, 'znajduje się aktualnie w Strażnicy!'],
    [999_999, 'Nie ma takiego chowańca!'],
  ] as const) {
    await hero.goto(`/chowance/moje/${id}`)
    await expect(hero.page.getByRole('alert')).toContainText(message)
  }
  await hero.goto('/chowance/moje')
  await expect(hero.section('Arena Zwykła')).toContainText('Nie ma tu żadnego chowańca.')
})

test('akcje na chowańcu, który w międzyczasie zmienił właściciela', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  const other = await game.createPlayer()
  const wolf = await giveCore(game, hero)
  await hero.goto(`/chowance/moje/${wolf.id}`)
  await expect(hero.page.getByRole('button', { name: 'Zmień imię' })).toBeVisible()
  await updateCore(game, wolf.id, { ownerId: other.id })
  await hero.act('Zmień imię', 'To nie Twój chowaniec!')
})

test('leczenie', async ({ game }) => {
  const hero = await game.play({ corePass: true, gold: 900 })
  const wolf = await giveCore(game, hero, { hp: 100 })
  await hero.goto(`/chowance/moje/${wolf.id}`)
  await expect(hero.section('Zdrowie')).toContainText('950')
  await hero.act('Ulecz', 'Nie stać Cię na uleczenie chowańca.')
  await hero.set({ gold: 1000 })
  await hero.act('Ulecz', 'Twój chowaniec jest uleczony.')
  expect((await hero.row()).gold).toBe(50)
  expect((await coreRow(game, wolf.id))!.hp).toBe(180)
  await expect(hero.section('Zdrowie')).toContainText('Chowaniec jest w pełni sił.')

  await updateCore(game, wolf.id, { hp: 1 })
  await hero.page.reload()
  await expect(hero.page.getByRole('button', { name: 'Ulecz' })).toBeVisible()
  await updateCore(game, wolf.id, { hp: 180 })
  await hero.act('Ulecz', 'Chowaniec nie potrzebuje uzdrowienia.')
  await updateCore(game, wolf.id, { hp: 1 })
  await hero.page.reload()
  await expect(hero.page.getByRole('button', { name: 'Ulecz' })).toBeVisible()
  await updateCore(game, wolf.id, { hp: 0 })
  await hero.act('Ulecz', 'Chowaniec potrzebuje wskrzeszenia, a nie leczenia.')
})

test('wskrzeszenie', async ({ game }) => {
  const hero = await game.play({
    corePass: true,
    gold: 1000,
    resources: { mithril: 9, adamantium: 5, crystal: 5 },
  })
  const wolf = await giveCore(game, hero, { hp: 0 })
  await hero.goto(`/chowance/moje/${wolf.id}`)
  await expect(hero.page.getByLabel('Cechy chowańca')).toContainText('Martwy')
  await expect(hero.section('Arena')).toHaveCount(0)
  await hero.act('Wskrześ', 'Nie stać Cię na wskrzeszenie chowańca.')
  // Odmowa z powodu mithrilu cofa też pobranie złota.
  expect((await hero.row()).gold).toBe(1000)
  await hero.give('mithril', 1)
  await hero.act('Wskrześ', 'Twój chowaniec został wskrzeszony.')
  expect((await hero.row()).gold).toBe(504)
  expect(await hero.resources()).toMatchObject({ mithril: 0, adamantium: 0, crystal: 0 })
  expect((await coreRow(game, wolf.id))!.hp).toBe(180)

  await updateCore(game, wolf.id, { hp: 0 })
  await hero.page.reload()
  await expect(hero.page.getByRole('button', { name: 'Wskrześ' })).toBeVisible()
  await updateCore(game, wolf.id, { hp: 5 })
  await hero.act('Wskrześ', 'Chowaniec nie potrzebuje wskrzeszenia.')
})

test('zapisanie na arenę i wypisanie z niej', async ({ game }) => {
  const hero = await game.play({ corePass: true, gold: 1700, resources: { mithril: 16 } })
  const wolf = await giveCore(game, hero)
  await hero.goto(`/chowance/moje/${wolf.id}`)
  await hero.act('Zapisz na arenę', 'Zapisałeś swojego chowańca na arenę.')
  expect((await coreRow(game, wolf.id))!.status).toBe('arena')
  await expect(hero.page.getByLabel('Cechy chowańca')).toContainText('Gotowy do walki')
  await expect(hero.section('Sprzedaż')).toHaveCount(0)
  await hero.act('Wycofaj z areny', 'Wypisałeś swojego chowańca z areny.')
  expect(await hero.row()).toMatchObject({ gold: 100 })
  expect((await hero.resources()).mithril).toBe(0)
  await hero.act('Zapisz na arenę', 'Nie stać Cię na to.')

  const attempt = async (
    before: 'idle' | 'arena',
    change: Parameters<typeof updateCore>[2],
    button: string,
    message: string,
  ) => {
    await updateCore(game, wolf.id, { status: before })
    await hero.page.reload()
    await expect(hero.page.getByRole('button', { name: button })).toBeVisible()
    await updateCore(game, wolf.id, change)
    await hero.act(button, message)
  }
  await attempt('idle', { status: 'arena' }, 'Zapisz na arenę', 'tylko odpoczywające chowańce')
  await attempt('arena', { status: 'idle' }, 'Wycofaj z areny', 'Chowaniec nie jest zapisany na arenę.')
  await attempt('idle', { hp: 0 }, 'Zapisz na arenę', 'tylko żywe chowańce')
})

test('przekazanie jednego chowańca', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  const friend = await game.createPlayer()
  const wolf = await giveCore(game, hero, { name: 'Burek', separatePen: true })
  await hero.goto(`/chowance/moje/${wolf.id}`)
  const form = hero.section('Przekazanie')
  await form.getByLabel('Nowy właściciel').fill(String(hero.id))
  await hero.act('Przekaż', 'Dajesz swojemu stajennemu kawałek pergaminu')
  await form.getByLabel('Nowy właściciel').fill('99999999')
  await hero.act('Przekaż', 'Nie ma takiego gracza.')
  await hero.page.reload()
  await form.getByLabel('Nowy właściciel').fill(String(friend.id))
  await updateCore(game, wolf.id, { status: 'arena' })
  await hero.act('Przekaż', 'Zrobiłeś coś nie tak podczas przekazywania chowańców.')
  await updateCore(game, wolf.id, { status: 'idle' })
  await hero.page.reload()

  await hero.pickPlayer('Nowy właściciel', friend)
  await hero.act('Przekaż', `Przekazałeś następujące chowańce graczowi ${friend.name}: Wilk (Burek).`)
  await expect(hero.page).toHaveURL(/\/chowance\/moje$/)
  expect(await coreRow(game, wolf.id)).toMatchObject({ ownerId: friend.id, separatePen: true })
  expect(await lastLog(game, friend)).toContain('Dostałeś następujące chowańce od gracza')
  expect(await lastLog(game, hero)).toContain('Przekazałeś następujące chowańce')
})

test('uwolnienie jednego chowańca', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  const wolf = await giveCore(game, hero)
  await hero.goto(`/chowance/moje/${wolf.id}`)
  await hero.page.getByRole('button', { name: 'Uwolnij' }).click()
  await hero.page.getByRole('button', { name: 'Anuluj' }).click()
  expect(await coreRow(game, wolf.id)).toBeDefined()
  await hero.act('Uwolnij', 'Uwolniłeś: Wilk.', { confirm: true })
  await expect(hero.page).toHaveURL(/\/chowance\/moje$/)
  expect(await coreRow(game, wolf.id)).toBeUndefined()
})

test('akcje na wielu chowańcach naraz', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  const friend = await game.createPlayer()
  const falcon = await giveCore(game, hero, { speciesId: 2 })
  const harpy = await giveCore(game, hero, { speciesId: 16, name: 'Zmora' })
  const wolf = await giveCore(game, hero)
  const second = await giveCore(game, hero, { name: 'Burek' })
  await hero.goto('/chowance/moje')
  const mark = (name: string) => hero.page.getByRole('checkbox', { name: `Zaznacz: ${name}`, exact: true })
  await expect(hero.section('Arena Magiczna').getByRole('link', { name: 'Zmora (Harpia)' })).toBeVisible()

  await mark('Zmora (Harpia)').check()
  await mark('Sokół').check()
  await expect(hero.page.getByText('Zaznaczone: 2')).toBeVisible()
  await hero.act('Przenieś do osobnej zagrody', 'Przeniosłeś wybrane chowańce: Sokół, Harpia (Zmora).')
  await expect(hero.section('Zagroda').getByRole('link')).toHaveCount(2)
  expect((await coreRow(game, harpy.id))!.separatePen).toBe(true)
  await mark('Sokół').check()
  await hero.act('Przenieś do głównej zagrody', 'Przeniosłeś wybrane chowańce: Sokół.')
  expect((await coreRow(game, falcon.id))!.separatePen).toBe(false)

  await mark('Wilk').check()
  await updateCore(game, wolf.id, { status: 'arena' })
  await hero.act('Przenieś do osobnej zagrody', 'Możesz przenosić tylko odpoczywające chowańce.')
  await updateCore(game, wolf.id, { status: 'idle' })
  await mark('Burek (Wilk)').check()
  await hero.pickPlayer('Gracz', friend)
  await hero.act('Przekaż zaznaczone', `graczowi ${friend.name}: Wilk × 2 (Burek).`)
  expect((await coresOf(game, friend)).map((core) => core.id)).toEqual([wolf.id, second.id])

  await mark('Sokół').check()
  await mark('Zmora (Harpia)').check()
  await updateCore(game, harpy.id, { status: 'arena' })
  await hero.act('Uwolnij zaznaczone', 'Uwolniłeś: Sokół.', { confirm: true })
  expect((await coresOf(game, hero)).map((core) => core.id)).toEqual([harpy.id])
  await mark('Zmora (Harpia)').check()
  await hero.act('Uwolnij zaznaczone', 'Uwolnić razem możesz tylko odpoczywające chowańce.', {
    confirm: true,
  })
})

test('ranking najlepszych chowańców', async ({ game }) => {
  const hero = await game.play({ corePass: true })
  const champion = await giveCore(game, hero, { name: 'Mistrz', speciesId: 30, wins: 1_000_000 })
  await giveCore(game, hero, { name: 'Strażnik', speciesId: 30, wins: 1_000_001, status: 'outpost' })
  await hero.goto('/chowance/najlepsze')
  const first = hero.section('Arena Magiczna').getByRole('row').nth(1)
  await expect(first).toContainText('Mistrz (Czarny smok)')
  await expect(first.getByRole('link', { name: hero.name })).toBeVisible()
  await updateCore(game, champion.id, { wins: 0 })
})
