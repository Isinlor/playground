import { eq, sql } from 'drizzle-orm'
import { expect, test } from '../support/fixtures.ts'

const { sendMail } = await import('@orodlin/server/modules/mail/service')

test('po trzech tygodniach znikają przeczytane i niezapisane listy', async ({ game }) => {
  const { mailCopies, mailMessages } = game.schema
  const [hero, friend] = [await game.play(), await game.createPlayer()]
  for (const subject of ['Stary', 'Zapisany', 'Nieprzeczytany', 'Świeży']) {
    await sendMail(game.db, { from: friend.id, to: hero.id, subject, body: subject, keepCopy: true })
  }
  const messages = await game.db.select().from(mailMessages).where(eq(mailMessages.recipientId, hero.id))
  const idOf = (body: string) => messages.find((message) => message.body === body)!.id
  await game.db.update(mailCopies).set({ readAt: new Date() }).where(eq(mailCopies.ownerId, hero.id))
  await game.db
    .update(mailCopies)
    .set({ readAt: null })
    .where(eq(mailCopies.messageId, idOf('Nieprzeczytany')))
  await game.db
    .update(mailCopies)
    .set({ saved: true })
    .where(eq(mailCopies.messageId, idOf('Zapisany')))
  for (const body of ['Stary', 'Zapisany', 'Nieprzeczytany']) {
    await game.db
      .update(mailMessages)
      .set({ createdAt: sql`now() - interval '22 days'` })
      .where(eq(mailMessages.id, idOf(body)))
  }
  await game.reset('main')
  await hero.goto('/wiadomosci')
  const links = hero.page.getByRole('table', { name: 'Wątki' }).getByRole('row')
  await expect(links).toHaveCount(4)
  await expect(hero.page.getByRole('link', { name: 'Stary' })).toHaveCount(0)
  // List, którego nie ma już w żadnej skrzynce, znika też z bazy.
  expect(
    await game.db
      .select()
      .from(mailMessages)
      .where(eq(mailMessages.id, idOf('Stary'))),
  ).toHaveLength(0)
})
