import type { Beast, Fighter, MonsterSpec, SpellPower } from '@orodlin/server/modules/combat/engine'

const { attack, DEFAULT_RULES, extraTurns, fullActionPoints, refresh, summon } = await import(
  '@orodlin/server/modules/combat/engine'
)
const silent = () => {}
const QUIVER = 35

export interface DuelTerms {
  criticals: boolean
  maxRounds: number | null
  /** Najsilniejszy znany czar bojowy maga. */
  spell: SpellPower | null
  /** Pełne kołczany w plecaku. */
  quivers: number
}
/**
 * Próbna walka turowa na sucho, według tych samych zasad, co prawdziwa. Służy tylko do oceny szans:
 * właściwą walkę gracz toczy decyzja po decyzji przez API gry.
 */
export function rehearse(fighter: Fighter, spec: MonsterSpec, terms: DuelTerms): 'win' | 'loss' | 'draw' {
  const hero = structuredClone(fighter)
  const foe: Beast = summon(spec)
  const rules = { ...DEFAULT_RULES, criticals: terms.criticals, maxRounds: terms.maxRounds }
  const quiver = hero.gear.arrows && { ...hero.gear.arrows, durability: QUIVER }
  let { quivers } = terms
  const strike = () => {
    foe.actionPoints = Math.max(1, foe.values.defence)
  }
  const charge = () => {
    const blows = 1 + extraTurns(foe.values.speed, hero.values.speed)
    for (let i = 0; i < blows && hero.hp > 0; i++) {
      strike()
      attack(foe, hero, rules, silent)
    }
  }
  for (let round = 1; round <= (terms.maxRounds ?? 1500); round++) {
    const foeFirst = foe.values.speed > hero.values.speed
    if (foeFirst) charge()
    if (hero.hp <= 0) return 'loss'
    for (let points = 1 + extraTurns(hero.values.speed, foe.values.speed); points > 0; points--) {
      if (hero.actionPoints < fullActionPoints(hero) * 0.2) {
        hero.actionPoints += hero.stats.endurance * 0.1
        break
      }
      if (hero.gear.bow && !hero.gear.arrows) {
        if (!quivers--) return 'draw'
        hero.gear.arrows = { ...quiver! }
        refresh(hero)
        continue
      }
      if (hero.class === 'mage') {
        if (hero.mana <= 0) return 'draw'
        hero.casting = terms.spell
      }
      hero.spells.battle = null
      refresh(hero)
      strike()
      attack(hero, foe, rules, silent)
      hero.casting = null
      refresh(hero)
      if (foe.hp <= 0) return 'win'
      if (hero.hp <= 0) return 'loss'
    }
    if (!foeFirst) charge()
    if (hero.hp <= 0) return 'loss'
  }
  return 'draw'
}
/** Odsetek wygranych prób. */
export function odds(fighter: Fighter, spec: MonsterSpec, terms: DuelTerms, trials = 20): number {
  let wins = 0
  for (let i = 0; i < trials; i++) if (rehearse(fighter, spec, terms) === 'win') wins++
  return wins / trials
}
