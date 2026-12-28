import { and, eq } from 'drizzle-orm'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

const { sendMail } = await import('@orodlin/server/modules/mail/service')

/** Dostarcza list tak, jak zrobiłby to inny gracz. */
const deliver = (
  game: Game,
  from: { id: number },
  to: { id: number },
  subject: string,
  body = 'Treść listu',
) => sendMail(game.db, { from: from.id, to: to.id, subject, body, keepCopy: true })
const copiesOf = (game: Game, owner: { id: number }) =>
  game.db.select().from(game.schema.mailCopies).where(eq(game.schema.mailCopies.ownerId, owner.id))
const threads = (hero: Session) => hero.page.getByRole('table', { name: 'Wątki' })
const letter = (hero: Session, n: number) => hero.page.getByRole('group', { name: `List ${n}` })

test('list, odpowiedź i licznik nieprzeczytanych', async ({ game }) => {
  const [author, friend] = [await game.play(), await game.play()]
  await friend.goto('/miasto')
  await author.goto('/wiadomosci/nowa')
  await author.pickPlayer('Odbiorca', friend)
  await author.page.getByLabel('Temat').fill('Zaproszenie')
  await author.page.getByLabel('Treść', { exact: true }).fill('Zapraszam do [b]tawerny[/b].')
  await author.act('Napisz', 'Wiadomość wysłana')
  await expect(threads(author).getByRole('row')).toHaveCount(2)

  // Licznik w menu odświeża się bez przeładowania strony.
  await expect(friend.page.getByTestId('unread-mail')).toHaveText('1')
  await friend.goto('/wiadomosci')
  await expect(threads(friend).getByText('nowe')).toBeVisible()
  await friend.page.getByRole('link', { name: 'Zaproszenie' }).click()
  await expect(letter(friend, 1).locator('strong', { hasText: 'tawerny' })).toBeVisible()
  await expect(friend.page.getByTestId('unread-mail')).toHaveCount(0)

  await letter(friend, 1).getByRole('button', { name: 'Cytuj' }).click()
  const answer = friend.page.getByLabel('Treść odpowiedzi', { exact: true })
  await expect(answer).toHaveValue('[quote]Zapraszam do [b]tawerny[/b].[/quote]\n')
  await answer.pressSequentially('Chętnie!')
  await friend.act('Odpowiedz', 'Wiadomość wysłana')
  await expect(letter(friend, 2).locator('blockquote')).toContainText('Zapraszam')

  await author.goto('/wiadomosci')
  const row = threads(author).getByRole('row').nth(1)
  await expect(row).toContainText(friend.name)
  await expect(row.getByRole('cell').nth(2)).toHaveText('2')
})

test('pusty temat zastępuje początek listu, a odbiorca z adresu strony jest już wpisany', async ({
  game,
}) => {
  const [author, friend] = [await game.play(), await game.createPlayer()]
  await author.goto(`/wiadomosci/nowa?do=${friend.id}`)
  await expect(author.page.getByRole('combobox', { name: 'Odbiorca' })).toHaveValue(String(friend.id))
  await author.act('Napisz', 'Wiadomość: to pole nie może być puste')
  await author.page.getByLabel('Treść', { exact: true }).fill('Dawno temu w odległej krainie')
  await author.act('Napisz', 'Wiadomość wysłana')
  await expect(author.page.getByRole('link', { name: 'Dawno temu w odległe...' })).toBeVisible()
})

test('nie można pisać do siebie ani do nikogo', async ({ game }) => {
  const hero = await game.play()
  await hero.goto('/wiadomosci/nowa')
  await hero.page.getByLabel('Treść', { exact: true }).fill('Halo?')
  await hero.page.getByRole('combobox', { name: 'Odbiorca' }).fill(String(hero.id))
  await hero.act('Napisz', 'Nie możesz sam do siebie wysłać listu')
  await hero.page.getByRole('combobox', { name: 'Odbiorca' }).fill('999999999')
  await hero.act('Napisz', 'Nie ma takiego gracza')
})

test('zapisywanie, usuwanie pojedynczych listów i cudze wątki', async ({ game }) => {
  const [hero, friend, stranger] = [await game.play(), await game.play(), await game.play()]
  await deliver(game, friend, hero, 'Mapa skarbu', 'Mam mapę')
  await hero.goto('/wiadomosci')
  await hero.page.getByRole('link', { name: 'Mapa skarbu' }).click()
  await hero.act('Zapisz', 'Wiadomość zapisana')
  await expect(letter(hero, 1).getByAltText('Zapisane')).toBeVisible()
  await hero.act('Nie zapisuj', 'Wiadomość nie jest już zapisana')
  await stranger.goto(new URL(hero.page.url()).pathname)
  await expect(stranger.page.getByRole('alert')).toContainText('Nie ma takiej wiadomości')

  await hero.act('Usuń', 'Wiadomość usunięta', { confirm: true })
  expect(await copiesOf(game, hero)).toHaveLength(0)
  // Druga strona nadal ma swój egzemplarz.
  await friend.goto('/wiadomosci')
  await friend.page.getByRole('link', { name: 'Mapa skarbu' }).click()
  await expect(letter(friend, 1)).toContainText('Mam mapę')
  await friend.act('Usuń', 'Wiadomość usunięta', { confirm: true })
  const { mailMessages } = game.schema
  expect(await game.db.select().from(mailMessages).where(eq(mailMessages.senderId, friend.id))).toHaveLength(
    0,
  )
})

test('usuwanie zaznaczonych wątków i czyszczenie skrzynki', async ({ game }) => {
  const [hero, friend] = [await game.play(), await game.createPlayer()]
  for (const subject of ['Pierwszy', 'Drugi', 'Trzeci', 'Czwarty']) await deliver(game, friend, hero, subject)
  await hero.goto('/wiadomosci')
  await hero.act('Usuń zaznaczone', 'Nie zaznaczyłeś żadnego wątku', { confirm: true })
  await hero.page.getByLabel('Pierwszy').check()
  await hero.page.getByRole('button', { name: 'Odwróć zaznaczenie' }).click()
  await expect(hero.page.getByLabel('Pierwszy')).not.toBeChecked()
  await hero.page.getByRole('button', { name: 'Odwróć zaznaczenie' }).click()
  await hero.act('Usuń zaznaczone', 'Zaznaczone wątki zostały usunięte', { confirm: true })
  await expect(threads(hero).getByRole('row')).toHaveCount(4)
  await hero.page.getByRole('button', { name: 'Zaznacz wszystko' }).click()
  await expect(hero.page.getByLabel('Drugi')).toBeChecked()
  await hero.page.getByRole('button', { name: 'Odznacz wszystko' }).click()
  await expect(hero.page.getByLabel('Drugi')).not.toBeChecked()

  await hero.page.getByRole('link', { name: 'Drugi' }).click()
  await hero.act('Zapisz', 'Wiadomość zapisana')
  await hero.goto('/wiadomosci')
  await hero.page.getByRole('link', { name: 'Trzeci' }).click()
  await expect(hero.page.getByTestId('unread-mail')).toHaveText('1')
  await hero.goto('/wiadomosci')
  // Zostają: zapisany „Drugi” i nieprzeczytany „Czwarty”.
  await hero.act('Wyczyść pocztę', 'Poczta wyczyszczona', { confirm: true })
  await expect(threads(hero).getByRole('row')).toHaveCount(3)
  await expect(hero.page.getByRole('link', { name: 'Trzeci' })).toHaveCount(0)
})

test('długa skrzynka dzieli się na strony', async ({ game }) => {
  const [hero, friend] = [await game.play(), await game.createPlayer()]
  for (let i = 1; i <= 31; i++) await deliver(game, friend, hero, `Sprawa ${i}`)
  await hero.goto('/wiadomosci')
  await expect(threads(hero).getByRole('row')).toHaveCount(31)
  await hero.page.getByRole('button', { name: 'Następna' }).click()
  await expect(threads(hero).getByRole('row')).toHaveCount(2)
  await expect(hero.page.getByRole('link', { name: 'Sprawa 1', exact: true })).toBeVisible()
})

test('blokowanie nadawców i poczta urzędowa', async ({ game }) => {
  const [hero, pest] = [await game.play({ roles: [4] }), await game.play()]
  const prince = await game.createPlayer({ roles: [5] })
  await hero.goto('/wiadomosci/zbanowani')
  await hero.pickPlayer('Gracz', prince)
  await hero.act('Zbanuj', 'Nie możesz zablokować listów od władz')
  await hero.page.getByRole('combobox', { name: 'Gracz' }).fill(String(hero.id))
  await hero.act('Zbanuj', 'Nie możesz zablokować samego siebie')
  await hero.pickPlayer('Gracz', pest)
  await hero.act('Zbanuj', 'Gracz zbanowany')
  await expect(hero.page.getByRole('table', { name: 'Lista zbanowanych' })).toContainText(pest.name)

  await pest.goto(`/wiadomosci/nowa?do=${hero.id}`)
  await pest.page.getByLabel('Treść', { exact: true }).fill('Muszę coś zgłosić')
  await pest.act('Napisz', 'Ten gracz blokuje wiadomości od Ciebie')
  await pest.page.getByLabel('To jest poczta oficjalna').check()
  await pest.act('Napisz', 'Wiadomość wysłana')
  await pest.page.getByRole('link', { name: /Muszę/ }).click()
  await expect(pest.page.getByText('Urzędowe', { exact: true })).toBeVisible()
  await pest.page.getByLabel('Treść odpowiedzi', { exact: true }).fill('I jeszcze jedno')
  await pest.act('Odpowiedz', 'Wiadomość wysłana')

  const citizen = await game.createPlayer()
  await pest.goto(`/wiadomosci/nowa?do=${citizen.id}`)
  await pest.page.getByLabel('Treść', { exact: true }).fill('Urzędowo')
  await pest.page.getByLabel('To jest poczta oficjalna').check()
  await pest.act('Napisz', 'Wiadomość wysłana')
  const letter = pest.page.getByRole('row').filter({ hasText: citizen.name })
  await expect(letter).toContainText('Urzędowo')
  await expect(letter.getByText('Urzędowe', { exact: true })).toHaveCount(0)

  await hero.act('Odbanuj', 'Gracz odbanowany')
  await pest.goto(`/wiadomosci/nowa?do=${hero.id}`)
  await pest.page.getByLabel('Treść', { exact: true }).fill('Już zwyczajnie')
  await pest.act('Napisz', 'Wiadomość wysłana')
})

test('zakaz pisania listów nałożony przez władze', async ({ game }) => {
  const { banFromMail, mailBannedPlayers, unbanFromMail } = await import(
    '@orodlin/server/modules/mail/service'
  )
  const [hero, friend] = [await game.play(), await game.createPlayer()]
  await banFromMail(game.db, hero.id)
  expect(await mailBannedPlayers(game.db)).toContain(hero.id)
  await hero.goto(`/wiadomosci/nowa?do=${friend.id}`)
  await hero.page.getByLabel('Treść', { exact: true }).fill('Cześć')
  await hero.act('Napisz', 'Władze zabroniły Ci wysyłania wiadomości')
  expect(await unbanFromMail(game.db, hero.id)).toBe(true)
  await hero.act('Napisz', 'Wiadomość wysłana')
})

test('zgłoszenie listu trafia do dziennika władz', async ({ game }) => {
  const [hero, pest] = [await game.play(), await game.createPlayer()]
  const prince = await game.play({ roles: [5] })
  await deliver(game, pest, hero, 'Groźba', 'Oddaj złoto')
  await hero.goto('/wiadomosci')
  await hero.page.getByRole('link', { name: 'Groźba' }).click()
  await hero.page.getByLabel('Treść odpowiedzi', { exact: true }).fill('Nie boję się')
  await hero.act('Odpowiedz', 'Wiadomość wysłana')
  // Własnego listu nie można zgłosić, więc przycisk widać tylko przy cudzym.
  await expect(hero.page.getByRole('button', { name: 'Zgłoś złamanie prawa' })).toHaveCount(1)
  await hero.page.getByRole('button', { name: 'Zgłoś złamanie prawa' }).click()
  await hero.act('Wyślij zgłoszenie', 'To pole nie może być puste')
  await hero.page.getByLabel('Uzasadnienie').fill('Grozi mi')
  await hero.page.getByLabel('Zgłoś graczowi').selectOption({ label: prince.name })
  await hero.act('Wyślij zgłoszenie', 'Wiadomość zgłoszona')

  const { logEntries } = game.schema
  const [entry] = await game.db
    .select()
    .from(logEntries)
    .where(and(eq(logEntries.playerId, prince.id), eq(logEntries.category, 'staff')))
  for (const part of [hero.name, pest.name, 'Grozi mi', 'Groźba', 'Oddaj złoto'])
    expect(entry!.body).toContain(part)
})

test('list od usuniętego gracza zostaje, ale nie da się na niego odpowiedzieć', async ({ game }) => {
  const [hero, ghost] = [await game.play(), await game.createPlayer()]
  await deliver(game, ghost, hero, 'Pożegnanie')
  await game.db.delete(game.schema.players).where(eq(game.schema.players.id, ghost.id))
  await hero.goto('/wiadomosci')
  await expect(threads(hero)).toContainText('Martwa dusza')
  await hero.page.getByRole('link', { name: 'Pożegnanie' }).click()
  await expect(hero.page.getByText('Na tę wiadomość nie można odpowiedzieć')).toBeVisible()
})
