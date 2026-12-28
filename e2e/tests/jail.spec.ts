import { eq } from 'drizzle-orm'
import { lastLog } from '../support/cores.ts'
import { expect, test } from '../support/fixtures.ts'
import { escapesOf, lockUp, ROGUE, sentenceOf } from '../support/rogue.ts'

test('lista skazańców i wykupienie cudzej wolności', async ({ game }) => {
  const prisoner = await game.play({ hp: 3, maxHp: 50 })
  await lockUp(game, prisoner, {
    verdict: 'Obraza straży',
    duration: 23,
    bail: 5000,
    canEscape: false,
    arrestedAt: 'ardulith',
  })
  const friend = await game.play({ gold: 4999, gender: 'female' })
  await friend.goto('/lochy')
  await expect(friend.page.getByText('Skazaniec numer jeden, pod mur!')).toBeVisible()
  await expect(friend.section('Twój wyrok')).toHaveCount(0)
  const row = friend.page.getByRole('row').filter({ hasText: prisoner.name })
  await expect(row).toContainText('Obraza straży')
  await expect(row).toContainText('3 dni (23 resety)')

  await friend.act('Zapłać 5 000 sztuk złota', 'Nie masz tylu sztuk złota przy sobie!', {
    confirm: true,
    within: row,
  })
  await friend.set({ gold: 6000 })
  await friend.act('Zapłać 5 000 sztuk złota', 'Zapłaciłaś 5 000 sztuk złota kaucji za gracza', {
    confirm: true,
    within: row,
  })
  await expect(row).toHaveCount(0)
  expect((await friend.row()).gold).toBe(1000)
  expect(await sentenceOf(game, prisoner)).toBeUndefined()
  // Skatowany więzień wychodzi z ćwiercią zdrowia i wraca do miasta, w którym go pojmano.
  expect(await prisoner.row()).toMatchObject({ location: 'ardulith', hp: 13 })
  expect(await lastLog(game, prisoner)).toMatch(
    new RegExp(`${friend.name}.*wpłaciła za Ciebie kaucję w lochach`),
  )
})

test('kaucji nie da się zapłacić za kogoś, kto właśnie wyszedł', async ({ game }) => {
  const prisoner = await game.createPlayer({ hp: 50, maxHp: 50 })
  await lockUp(game, prisoner)
  const [first, second] = [await game.play({ gold: 5000 }), await game.play({ gold: 5000 })]
  await first.goto('/lochy')
  await second.goto('/lochy')
  const row = (page: typeof first) => page.page.getByRole('row').filter({ hasText: prisoner.name })
  await expect(row(second)).toBeVisible()
  await first.act(/^Zapłać/, 'Zapłaciłeś 1 001 sztuk złota', { confirm: true, within: row(first) })
  const [free] = await game.db
    .select()
    .from(game.schema.players)
    .where(eq(game.schema.players.id, prisoner.id))
  // Z celi wychodzi się z ćwiercią zdrowia, choćby więzień był zupełnie zdrowy.
  expect(free).toMatchObject({ location: 'altara', hp: 13 })
  await second.act(/^Zapłać/, 'Nie ma takiego więźnia!', { confirm: true, within: row(second) })
  expect((await second.row()).gold).toBe(5000)
})

test('zwykły więzień widzi swój wyrok, ale sam się nie wykupi ani nie ucieknie', async ({ game }) => {
  const hero = await game.play({ gold: 100_000, class: 'rogue' })
  await lockUp(game, hero, { verdict: 'Obraza władz', duration: 12, bail: 700, canEscape: false })
  await hero.goto('/miasto')
  await hero.page.getByRole('link', { name: 'Zobacz swoją celę' }).click()
  const cell = hero.section('Twój wyrok')
  await expect(cell).toContainText('Obecnie przebywasz w lochu.')
  await expect(cell).toContainText('Obraza władz')
  await expect(cell).toContainText('2 dni (12 resetów)')
  await expect(cell).toContainText('700 sztuk złota')
  await expect(cell.getByRole('term').filter({ hasText: 'Koniec wyroku' })).toBeVisible()
  await expect(
    hero
      .section('Co może więzień')
      .getByRole('listitem')
      .filter({ hasText: 'Kaucję może wpłacić za Ciebie każdy mieszkaniec' }),
  ).toBeVisible()
  await expect(hero.section('Co może więzień')).not.toContainText('ucieczki')
  await expect(cell.getByRole('button')).toHaveCount(0)
  await hero.page.getByRole('link', { name: 'Spis praw rządzących krainą' }).click()
  await expect(hero.page.getByRole('heading', { name: 'Gmach Sądu' })).toBeVisible()
})

test('łotrzyk wykupuje się sam, o jedną czwartą drożej', async ({ game }) => {
  const hero = await game.play({ ...ROGUE, gold: 1251, hp: 0, maxHp: 101 })
  await lockUp(game, hero)
  await game.db
    .insert(game.schema.rogueEscapes)
    .values({ playerId: hero.id, rememberedResets: 7, unservedResets: 5 })
  await hero.goto('/lochy')
  await hero.act('Wykup się (1 252 sztuk złota)', 'wykupienie samego siebie jest droższe o 25%', {
    confirm: true,
  })
  // Strażnicy mogli w tym czasie zaostrzyć wyrok i odebrać prawo do wykupu.
  await hero.set({ gold: 2000 })
  await hero.page.reload()
  await expect(hero.page.getByRole('button', { name: /^Wykup/ })).toBeVisible()
  await game.db
    .update(game.schema.jailSentences)
    .set({ canEscape: false })
    .where(eq(game.schema.jailSentences.playerId, hero.id))
  await hero.act('Wykup się (1 252 sztuk złota)', 'Nie możesz wpłacić sam za siebie kaucji!', {
    confirm: true,
  })
  await expect(hero.page.getByRole('button', { name: /^Wykup/ })).toHaveCount(0)
  await game.db
    .update(game.schema.jailSentences)
    .set({ canEscape: true })
    .where(eq(game.schema.jailSentences.playerId, hero.id))
  await hero.page.reload()
  await hero.act(
    'Wykup się (1 252 sztuk złota)',
    'Zapłaciłeś 1 252 sztuk złota kaucji i odzyskałeś wolność.',
    { confirm: true },
  )
  await expect(hero.page).toHaveURL(/\/miasto$/)
  expect(await hero.row()).toMatchObject({ gold: 748, location: 'altara', hp: 25 })
  expect(await sentenceOf(game, hero)).toBeUndefined()
  // Wykup zaciera też pamięć o dawnej ucieczce.
  expect(await escapesOf(game, hero)).toMatchObject({ rememberedResets: 0, unservedResets: 0 })
})

test('udana ucieczka zużywa energię, ale nie błogosławieństwo, a straż ją pamięta', async ({ game }) => {
  const hero = await game.play({ ...ROGUE, energy: 10, agility: 500, blessing: 'agility', blessingValue: 5 })
  await lockUp(game, hero, { duration: 9, arrestedAt: 'ardulith' })
  await hero.goto('/lochy')
  const cell = hero.section('Twój wyrok')
  await expect(hero.section('Co może więzień')).toContainText('Możesz próbować ucieczki, najwyżej dwa razy')
  await expect(cell).toContainText(
    'Ucieczka: na dwoje babka wróżyła. Próba kosztuje 4 energii, a pozostało Ci ich 2.',
  )
  await hero.roll(1)
  await hero.act('Spróbuj uciec', 'udało Ci się uciec z lochów!')
  await expect(hero.page).toHaveURL(/\/miasto$/)
  expect(await hero.row()).toMatchObject({
    location: 'ardulith',
    energy: 6,
    blessing: 'agility',
    blessingValue: 5,
  })
  expect(await sentenceOf(game, hero)).toBeUndefined()
  expect(await escapesOf(game, hero)).toMatchObject({
    attempts: 1,
    successes: 1,
    rememberedResets: 10,
    unservedResets: 9,
  })
})

test('nieudana ucieczka kończy się łomotem i surowszym wyrokiem, a po drugiej nie ma już następnej', async ({
  game,
}) => {
  const hero = await game.play({ ...ROGUE, energy: 10 })
  await lockUp(game, hero, { duration: 3, baseDuration: 5, bail: 1000 })
  await hero.goto('/lochy')
  await hero.roll(100)
  await hero.act('Spróbuj uciec', 'straciłeś przytomność!')
  expect(await hero.row()).toMatchObject({ location: 'jail', hp: 0, energy: 6 })
  expect(await sentenceOf(game, hero)).toMatchObject({ duration: 8, bail: 2000, escapeAttempts: 1 })
  expect(await escapesOf(game, hero)).toMatchObject({ attempts: 1, successes: 0, rememberedResets: 0 })
  await expect(hero.section('Twój wyrok')).toContainText('1 dzień (8 resetów)')

  await hero.act('Spróbuj uciec', 'Twoje zwłoki leżą w kącie ciemnej, zimnej i wilgotnej celi.')
  await hero.set({ hp: 5, energy: 3 })
  await hero.act('Spróbuj uciec', 'Dostałeś porządny łomot i nie masz siły, by wstać, a co dopiero uciec!')
  await hero.set({ energy: 4 })
  await hero.page.reload()
  await expect(hero.section('Twój wyrok')).toContainText('a pozostało Ci ich 1.')
  const { jailSentences } = game.schema
  await game.db.update(jailSentences).set({ escapeAttempts: 2 }).where(eq(jailSentences.playerId, hero.id))
  await hero.act('Spróbuj uciec', 'Znajdujesz się pod czujną obserwacją, nie możesz uciec z lochów!')
  await expect(hero.page.getByRole('button', { name: 'Spróbuj uciec' })).toHaveCount(0)
  expect(await hero.row()).toMatchObject({ hp: 5, energy: 4 })
})

test('lochy ogląda się tylko z miasta albo z celi', async ({ game }) => {
  const hero = await game.play({ location: 'forest' })
  await hero.goto('/lochy')
  await expect(hero.page.getByRole('alert')).toContainText('Nie możesz tego zrobić w tym miejscu.')
  await hero.set({ location: 'town3' })
  await hero.goto('/lochy')
  await expect(hero.section('Skazańcy')).toBeVisible()
})
