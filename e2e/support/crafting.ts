import type { Locator } from '@playwright/test'
import { and, eq, inArray } from 'drizzle-orm'
import { expect, type Game, type Session } from './fixtures.ts'

type Craft = 'smithy' | 'sawmill' | 'jeweller' | 'alchemy'

/** Daje graczowi plany albo przepisy o podanych nazwach. */
export async function givePlans(game: Game, playerId: number, craft: Craft, ...names: string[]) {
  const { craftPlans, playerCraftPlans } = game.schema
  const plans = await game.db
    .select({ planId: craftPlans.id })
    .from(craftPlans)
    .where(and(eq(craftPlans.craft, craft), inArray(craftPlans.name, names)))
  if (plans.length !== names.length) throw new Error(`Brak któregoś z planów: ${names.join(', ')}`)
  await game.db.insert(playerCraftPlans).values(plans.map(({ planId }) => ({ playerId, planId })))
}
export async function losePlans(game: Game, playerId: number) {
  const { playerCraftPlans } = game.schema
  await game.db.delete(playerCraftPlans).where(eq(playerCraftPlans.playerId, playerId))
}

/** Przedmioty gracza uporządkowane według nazwy i siły. */
export async function itemsOf(game: Game, playerId: number) {
  const { items } = game.schema
  const rows = await game.db.select().from(items).where(eq(items.ownerId, playerId))
  return rows.sort((a, b) => a.name.localeCompare(b.name, 'pl') || a.power - b.power)
}

/** Wybiera opcję listy, której opis zaczyna się od podanego tekstu. */
export async function choose(hero: Session, field: string, option: string) {
  const select = hero.page.getByLabel(field, { exact: true })
  // Opis opcji może się zmienić, gdy strona odświeża się po poprzedniej akcji.
  await expect(async () => {
    const label = await select.locator('option').filter({ hasText: option }).first().innerText()
    await select.selectOption({ label }, { timeout: 500 })
  }).toPass()
}
/**
 * Zmienia świat „za plecami” gracza: strona wczytuje się od nowa, pokazuje `ready`,
 * a dopiero potem `change` sprawia, że jej treść jest nieaktualna.
 */
export async function behindBack(hero: Session, ready: Locator, change: () => Promise<unknown>) {
  await hero.page.reload()
  await ready.waitFor()
  await change()
}
export const fill = (hero: Session, field: string, value: number | string) =>
  hero.page.getByLabel(field, { exact: true }).fill(String(value))
