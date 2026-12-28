import type { Hero } from './hero.ts'
import { db } from './hero.ts'

const { GUARDIAN } = await import('@orodlin/server/modules/portal/treasure')
const { guardianOf, PLANES } = await import('@orodlin/server/modules/portal/planes')
const { knownBattleSpells } = await import('@orodlin/server/modules/combat/fighter')
const { odds } = await import('./duel.ts')

async function terms(hero: Hero) {
  const spell = hero.me.class === 'mage' ? ((await knownBattleSpells(db, hero.id)).at(-1) ?? null) : null
  const quivers = (await hero.items())
    .filter(({ type, place }) => type === 'arrows' && place === 'backpack')
    .reduce((sum, { amount }) => sum + amount, 0)
  return { spell, quivers }
}
async function rested(hero: Hero) {
  const fighter = await hero.fighter()
  const { missing } = await hero.ask<{ missing: number }>('equipment.restInfo')
  // Przed wielką walką gracz naprawia ekwipunek.
  for (const { type, maxDurability } of await hero.worn()) {
    const gear = fighter.gear[type as keyof typeof fighter.gear]
    if (gear) gear.durability = maxDurability
  }
  return { ...fighter, hp: hero.me.maxHp, mana: hero.me.mana + missing }
}
/** Szansa na pokonanie Strażnika Skarbu. */
export async function heroOdds(hero: Hero): Promise<number> {
  const { spell, quivers } = await terms(hero)
  return odds(await rested(hero), GUARDIAN, {
    spell,
    quivers: Math.max(quivers, 25),
    criticals: false,
    maxRounds: null,
  })
}
/** Szansa na pokonanie strażnika astralnego planu. */
export async function planeOdds(hero: Hero, tier: number): Promise<number> {
  const { spell, quivers } = await terms(hero)
  return odds(await rested(hero), guardianOf(PLANES[tier]!), {
    spell,
    quivers,
    criticals: true,
    maxRounds: 24,
  })
}
