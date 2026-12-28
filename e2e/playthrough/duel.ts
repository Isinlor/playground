import type { Fighter, Gear, MonsterSpec, Recruit, SpellPower } from '@orodlin/server/modules/combat/engine'

const { attack, enlist, extraTurns, fullActionPoints, summon, takeSpell, takeStance } = await import(
  '@orodlin/server/modules/combat/engine'
)
const silent = () => {}
/** Tyle ruchów bez rozstrzygnięcia znaczy, że żadna ze stron nie potrafi zranić drugiej. */
const ENDLESS = 1500

export interface DuelTerms {
  criticals: boolean
  maxRounds: number | null
  /** Najsilniejszy znany czar bojowy maga. */
  spell: SpellPower | null
  /** Pełne kołczany w plecaku, po jednym z każdego rodzaju strzał. */
  quivers: Gear[]
}
/**
 * Próbna walka turowa na sucho, według tych samych zasad, co prawdziwa. Służy tylko do oceny szans:
 * właściwą walkę gracz toczy decyzja po decyzji przez API gry.
 */
export function rehearse(recruit: Recruit, spec: MonsterSpec, terms: DuelTerms): 'win' | 'loss' | 'draw' {
  const me = structuredClone(recruit)
  const quivers = structuredClone(terms.quivers)
  const foe = summon(spec)
  let exhaustion = 0
  /** W walce turowej gracz staje do każdego ciosu od nowa, zmęczony tylko własnymi ruchami. */
  const ready = (): Fighter => ({ ...enlist(me), hp: me.hp })
  const remember = ({ hp, mana, exertion }: Fighter) => {
    Object.assign(me, { hp, mana })
    exhaustion += exertion
  }
  const pace = ready().stats.speed
  const actions = 1 + extraTurns(pace, foe.values.speed)
  const blows = 1 + extraTurns(foe.values.speed, pace)
  const charge = () => {
    const defender = ready()
    defender.actionPoints -= exhaustion
    for (let i = 0; i < blows && defender.hp > 0; i++) attack({ ...foe }, defender, false, silent)
    remember(defender)
  }
  /** Jeden ruch gracza; `false`, gdy nie ma już czym walczyć. */
  const move = (): boolean => {
    if (me.gear.bow && !me.gear.arrows?.durability) {
      me.gear.arrows = quivers.shift()
      return me.gear.arrows !== undefined
    }
    if (me.class === 'mage' && (me.mana <= 0 || !terms.spell)) return false
    const attacker = ready()
    if (me.class === 'mage') takeSpell(attacker, terms.spell!)
    else takeStance(attacker, 'normal')
    const target = { ...foe, unitHp: foe.hp, actionPoints: foe.values.defence }
    attack(attacker, target, terms.criticals, silent)
    foe.hp = target.hp
    remember(attacker)
    return true
  }
  for (let round = 1; round <= (terms.maxRounds ?? ENDLESS); round++) {
    const foeFirst = foe.values.speed > pace
    if (foeFirst) charge()
    if (me.hp <= 0) return 'loss'
    for (let points = actions; points > 0 && foe.hp > 0; points--) {
      if (exhaustion > fullActionPoints(me) * 0.8) {
        exhaustion -= me.stats.endurance * 0.1
        break
      }
      if (!move()) return 'draw'
    }
    if (foe.hp <= 0) return 'win'
    if (!foeFirst) charge()
    if (me.hp <= 0) return 'loss'
  }
  return 'draw'
}
/** Odsetek wygranych prób. */
export function odds(recruit: Recruit, spec: MonsterSpec, terms: DuelTerms, trials = 20): number {
  let wins = 0
  for (let i = 0; i < trials; i++) if (rehearse(recruit, spec, terms) === 'win') wins++
  return wins / trials
}
