import { addValars, valarsOf } from '@orodlin/server/modules/pages/service'
import { eq } from 'drizzle-orm'
import { choose, fill, itemsOf } from '../support/crafting.ts'
import { expect, type Session, test } from '../support/fixtures.ts'

const SWORD = { name: 'Szabla z miedzi', type: 'weapon', minLevel: 10, power: 10 } as const

const trade = async (hero: Session, offer: string, amount: number, message: string) => {
  await choose(hero, 'Wymień na', offer)
  await fill(hero, 'Ile chcesz dostać', amount)
  await hero.act('Wymień', message, { confirm: true })
}

test('wymiana Valarów na korzyści', async ({ game }) => {
  const hero = await game.play({ level: 10, gold: 0, energy: 0, faith: 3, resources: {} })
  await addValars(game.db, hero.id, 300)
  await addValars(game.db, hero.id, 1)
  await hero.goto('/premium')
  await expect(hero.page.getByText('zebrałeś ich w tej erze 301')).toBeVisible()

  const day = await game.getSetting('day')
  const rate = 770 + 15 * day
  // Cena jest zaokrąglana do pełnych Valarów, a ilość złota do niej dopasowywana.
  await trade(hero, 'sztuk złota', Math.round(rate * 1.7), 'Wymieniłeś 2 Valary na')
  await trade(hero, 'sztuk mithrilu', 4, 'Wymieniłeś 1 Valara na 4 sztuki mithrilu.')
  await trade(hero, 'punktów wiary', 5, 'Wymieniłeś 5 Valarów na 5 punktów wiary.')
  await trade(hero, 'punktów energii', 6, 'Valarów na 6 punktów energii.')
  expect(await hero.row()).toMatchObject({ gold: 2 * rate, faith: 8, energy: 6 })
  expect((await hero.resources()).mithril).toBe(54)

  const before = (await valarsOf(game.db, hero.id)).balance
  await trade(hero, 'punktów reputacji', 1, 'Wymieniłeś 100 Valarów na 1 punkt reputacji.')
  expect(await valarsOf(game.db, hero.id)).toEqual({ balance: before - 100, era: 301, ever: 301 })
  const { reputationEntries } = game.schema
  const entries = await game.db
    .select()
    .from(reputationEntries)
    .where(eq(reputationEntries.playerId, hero.id))
  expect(entries).toMatchObject([{ points: 1, description: 'pomoc w promocji gry' }])

  await trade(hero, 'sztuk złota', 1, 'Wybrałeś za mało Valarów do wymiany.')
  await trade(hero, 'punktów reputacji', 5, 'Nie masz wystarczająco dużo Valarów')
})

test('punkty budowlane dostaje każdy dom gracza', async ({ game }) => {
  const hero = await game.play({ location: 'ardulith' })
  await addValars(game.db, hero.id, 40)
  await hero.goto('/premium')
  await trade(hero, 'punktów budowlanych', 2, 'sprawdź, czy posiadasz dom')
  expect((await valarsOf(game.db, hero.id)).balance).toBe(40)
  const { houses } = game.schema
  await game.db.insert(houses).values([
    { ownerId: hero.id, town: 'altara' },
    { ownerId: hero.id, town: 'ardulith' },
  ])
  await trade(hero, 'punktów budowlanych', 2, 'Wymieniłeś 20 Valarów na 2 punkty budowlane.')
  const owned = await game.db.select().from(houses).where(eq(houses.ownerId, hero.id)).orderBy(houses.id)
  expect(owned.map((house) => house.buildPoints)).toEqual([12, 12])
})

test('zmiana nazwy przedmiotu', async ({ game }) => {
  const hero = await game.play()
  await addValars(game.db, hero.id, 99)
  await hero.goto('/premium')
  await expect(hero.page.getByText('Brak przedmiotów, których nazwę mógłbyś zmienić!')).toBeVisible()
  await hero.giveItem(SWORD, { amount: 2 })
  await hero.page.reload()

  const rename = async (name: string, message: string) => {
    await choose(hero, 'Przedmiot', 'Szabla z miedzi')
    await fill(hero, 'Nowa nazwa', name)
    await hero.act('Zmień nazwę', message)
  }
  await rename('Admin', 'Zły format nazwy!')
  await rename(hero.name.slice(0, 25), 'Nazwa przedmiotu już zajęta!')
  await rename('Szabla z miedzi', 'Nazwa przedmiotu już zajęta!')
  const name = `Kieł ${hero.name.slice(4, 14)}`
  await rename(name, `Zmieniłeś nazwę przedmiotu na: ${name}.`)
  expect(await itemsOf(game, hero.id)).toMatchObject([
    { name, power: 10, amount: 1 },
    { name: 'Szabla z miedzi', amount: 1 },
  ])
  await rename('Miecz ze stali', 'Nie masz wystarczająco dużo Valarów')

  await hero.page.reload()
  await choose(hero, 'Przedmiot', 'Szabla z miedzi')
  await fill(hero, 'Nowa nazwa', 'Pierścionek')
  const { items } = game.schema
  await game.db.update(items).set({ type: 'ring' }).where(eq(items.ownerId, hero.id))
  await hero.act('Zmień nazwę', 'Nazwy tego przedmiotu nie można zmienić.')
})

test('każdy może przeczytać o dotacjach', async ({ game }) => {
  const guest = await game.guest()
  await guest.goto('/')
  await guest.getByRole('link', { name: 'Dotuj nas' }).click()
  await expect(guest).toHaveURL('/dotacje')
  await expect(guest.getByText('Za wszystkie wpłaty serdecznie dziękujemy!')).toBeVisible()
})
