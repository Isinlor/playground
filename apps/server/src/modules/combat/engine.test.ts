import { beforeEach, describe, expect, it } from 'vitest'
import { forceRolls, pendingRolls, withRngScope } from '../../core/rng.ts'
import {
  attack,
  type Beast,
  combatValues,
  DEFAULT_RULES,
  dodgeGain,
  extraTurns,
  type Fighter,
  type FighterDraft,
  fightOut,
  fullActionPoints,
  type Gear,
  hitChance,
  type MonsterSpec,
  ringBreaks,
  skillGain,
  spoils,
  statLoss,
  summon,
} from './engine.ts'

const SCOPE = 'engine-test'
const rolled = <T>(values: number[], run: () => T): T => {
  forceRolls(SCOPE, values)
  const result = withRngScope(SCOPE, run)
  expect(pendingRolls(SCOPE)).toEqual([])
  return result
}
beforeEach(() => forceRolls(SCOPE, []))

let nextId = 1
const gear = (fields: Partial<Gear> = {}): Gear => ({
  id: nextId++,
  name: 'x',
  power: 0,
  minLevel: 1,
  agilityPenalty: 0,
  speedBonus: 0,
  durability: 10,
  poison: 0,
  poisonKind: null,
  ...fields,
})
function fighter(fields: Partial<FighterDraft> = {}): Fighter {
  const draft: FighterDraft = {
    kind: 'player',
    id: 1,
    name: 'Bohater',
    level: 1,
    class: 'rogue',
    hp: 100,
    mana: 0,
    stats: { strength: 20, agility: 20, intelligence: 20, willpower: 20, speed: 20, endurance: 20 },
    skills: { attack: 0, shooting: 0, magic: 0, dodge: 0 },
    antidotes: { dynallca: 0, nutari: 0, illani: 0 },
    gear: {},
    spells: { battle: null, defence: null },
    staffRolls: { attack: 1, defence: 1 },
    stance: 'normal',
    casting: null,
    skillBonus: 0,
    misfireFactor: 1,
    weaponWearFactor: 1,
    gains: { attack: 0, shooting: 0, magic: 0 },
    dodges: 0,
    wear: {},
    poisonSpentOn: null,
    ...fields,
  }
  return { ...draft, actionPoints: fullActionPoints(draft), values: combatValues(draft) }
}
const RAT: MonsterSpec = {
  id: 1,
  name: 'Szczur',
  level: 1,
  hp: 30,
  strength: 10,
  agility: 10,
  speed: 10,
  endurance: 10,
  expMin: 5,
  expMax: 5,
  goldMin: 10,
  goldMax: 10,
}
/** Potwór dokładnie taki jak wzorzec: złoto, PD i cztery rzuty bez odchylenia. */
const beast = (fields: Partial<MonsterSpec> = {}, size = 1): Beast => {
  const spec = { ...RAT, ...fields }
  return rolled([spec.goldMin, spec.expMin, 0, 0, 0, 0], () => summon(spec, size))
}
const silent = () => {}
const NO_CRITICAL = 1000

describe('przywoływanie potworów', () => {
  it('potwór odbiega od wzorca, a strażnik jest zawsze taki sam', () => {
    const wild = rolled([10, 5, 10, -10, 0, 0], () => summon(RAT))
    expect(wild.actionPoints).toBeCloseTo(11)
    expect(wild.values).toMatchObject({ damage: 9, defence: 11 })
    const guardian = rolled([10, 5], () => summon({ ...RAT, exact: true }))
    expect(guardian.values).toMatchObject({ damage: 10, hit: 10, dodge: 10, speed: 10, defence: 10 })
  })
})

describe('wartości bojowe', () => {
  it('broń ma pierwszeństwo przed łukiem i czarem, a bez niczego zostają pięści', () => {
    const spell = { name: 'Pocisk', level: 1, power: 1 }
    const armed = { weapon: gear({ power: 5, minLevel: 3 }), bow: gear() }
    const mage = { class: 'mage' as const, mana: 10, spells: { battle: spell, defence: null } }
    expect(combatValues(fighter({ ...mage, gear: armed }))).toMatchObject({
      weapon: 'melee',
      damage: 25,
      attackCost: 3,
    })
    expect(combatValues(fighter(mage))).toMatchObject({ weapon: 'spell', damage: 20, attackCost: 0 })
    expect(combatValues(fighter({ ...mage, mana: 0 })).weapon).toBe('fists')
    expect(combatValues(fighter({ gear: { bow: gear() } })).weapon).toBe('fists')
    const archer = combatValues(fighter({ gear: { bow: gear({ power: 2 }), arrows: gear({ power: 7 }) } }))
    expect(archer).toMatchObject({ weapon: 'bow', damage: 9, damageRoll: [10, 40] })
  })
  it('wojownik dolicza poziom, a rzemieślnik traci ćwierć siły', () => {
    const weapon = { weapon: gear() }
    expect(combatValues(fighter({ class: 'warrior', level: 4, gear: weapon }))).toMatchObject({
      damage: 24,
      defence: 24,
    })
    expect(combatValues(fighter({ class: 'artisan', level: 4, gear: weapon }))).toMatchObject({
      damage: 15,
      defence: 15,
    })
  })
  it('zbroja osłabia czary, a jej kara zmniejsza zręczność', () => {
    const values = combatValues(
      fighter({
        class: 'mage',
        mana: 10,
        spells: { battle: { name: 'P', level: 1, power: 1 }, defence: { name: 'O', level: 2, power: 1 } },
        gear: { armor: gear({ minLevel: 50, power: 7, agilityPenalty: 50 }) },
      }),
    )
    expect(values).toMatchObject({ damage: 10, defence: 27, hit: 10, dodgeCost: 100, shieldLevel: 2 })
  })
  it('elfia zbroja nie męczy przy unikach, a ujemna kara jest premią', () => {
    const elven = { legs: gear({ name: 'elfie nagolenniki', minLevel: 40, agilityPenalty: -5 }) }
    expect(combatValues(fighter({ gear: elven }))).toMatchObject({ dodgeCost: 1, hit: 25 })
  })
  it('postawa zmienia obrażenia, trafienie, obronę i uniki', () => {
    const base = { gear: { weapon: gear() } }
    expect(combatValues(fighter({ ...base, stance: 'aggressive' }))).toMatchObject({
      damage: 23,
      defence: 17,
    })
    expect(combatValues(fighter({ ...base, stance: 'defensive' }))).toMatchObject({ damage: 17, defence: 23 })
    expect(combatValues(fighter({ ...base, stance: 'rage' }))).toMatchObject({ damage: 40, defence: 0 })
  })
  it('różdżka dodaje moc zależną od rzutu i swoją cenę many', () => {
    const values = combatValues(
      fighter({
        class: 'mage',
        mana: 10,
        level: 6,
        spells: { battle: { name: 'P', level: 1, power: 1 }, defence: null },
        gear: { staff: gear({ minLevel: 20 }) },
        staffRolls: { attack: 5, defence: 1 },
      }),
    )
    expect(values).toMatchObject({ damage: 80, spellCost: 21 })
  })
})

describe('cios', () => {
  it('celny odbiera życie, uczy, zużywa broń i siły', () => {
    const hero = fighter({ gear: { weapon: gear({ minLevel: 2 }) } })
    const rat = beast()
    rolled([NO_CRITICAL, 10, 1, 1], () => attack(hero, rat, DEFAULT_RULES, silent))
    // 20 siły + 10 z rzutu - 10 obrony - 1 z rzutu
    expect(rat.hp).toBe(11)
    expect(hero.gains.attack).toBeCloseTo(skillGain(rat))
    expect(hero.wear.weapon).toMatchObject({ points: 1, left: 9 })
    expect(hero.actionPoints).toBe(28)
  })
  it('chybiony daje obrońcy unik i męczy go', () => {
    const hero = fighter()
    const rat = beast()
    rolled([10, 1, 100], () => attack(rat, hero, DEFAULT_RULES, silent))
    expect(hero).toMatchObject({ hp: 100, dodges: 1, actionPoints: 29 })
  })
  it('niszczy zbroję, która od razu przestaje chronić', () => {
    const hero = fighter({ gear: { armor: gear({ power: 5, durability: 1 }) } })
    const before = hero.values.defence
    const ogre = beast({ strength: 50 })
    rolled([10, 1, 1, 0], () => attack(ogre, hero, DEFAULT_RULES, silent))
    expect(hero.gear.armor).toBeUndefined()
    expect(hero.wear.armor).toMatchObject({ points: 1, left: 0 })
    expect(hero.values.defence).toBe(before - 5)
  })
  it('krytyczny może zabić na miejscu jednego potwora ze stada', () => {
    const hero = fighter({ gear: { weapon: gear() } })
    const herd = beast({}, 3)
    hero.values = { ...hero.values, criticalChance: 50 }
    rolled([1, 100], () => attack(hero, herd, DEFAULT_RULES, silent))
    expect(herd.hp).toBe(60)
  })
  it('bez ciosów krytycznych w ogóle ich nie losuje', () => {
    const hero = fighter({ gear: { weapon: gear() } })
    const rat = beast()
    rolled([1, 1, 1], () => attack(hero, rat, { ...DEFAULT_RULES, criticals: false }, silent))
  })
  it('strzał zużywa strzałę i łuk, a po ostatniej strzale zostają pięści', () => {
    const hero = fighter({ gear: { bow: gear(), arrows: gear({ durability: 1 }) } })
    const rat = beast()
    rolled([NO_CRITICAL, 10, 1, 1], () => attack(hero, rat, DEFAULT_RULES, silent))
    expect(hero.wear).toMatchObject({ arrows: { left: 0 }, bow: { points: 1 } })
    expect(hero.values.weapon).toBe('fists')
  })
  it('trucizna z Illani zwiększa obrażenia, antidotum ją osłabia, a z Nutari wysysa manę', () => {
    const poisoned = (kind: 'illani' | 'nutari') =>
      fighter({ gear: { weapon: gear({ poison: 10, poisonKind: kind }) } })
    const target = () => fighter({ mana: 30, antidotes: { dynallca: 0, nutari: 0, illani: 50 } })
    const hit = [NO_CRITICAL, 1, 1, 1, 1, 4]
    const wounded = target()
    const envenomed = poisoned('illani')
    rolled(hit, () => attack(envenomed, wounded, DEFAULT_RULES, silent))
    expect(wounded.hp).toBe(95)
    expect(envenomed.poisonSpentOn).toBe(envenomed.gear.weapon!.id)
    const drained = target()
    rolled([NO_CRITICAL, 5, 1, 1, 2, 4], () => attack(poisoned('nutari'), drained, DEFAULT_RULES, silent))
    expect(drained).toMatchObject({ hp: 96, mana: 20 })
  })
  it('wyczerpany nie broni się i nie robi uników', () => {
    const hero = fighter()
    hero.actionPoints = 0
    const ogre = beast({ strength: 40 })
    expect(hitChance(ogre, hero)).toBe(97)
    rolled([1, 1, 4], () => attack(ogre, hero, DEFAULT_RULES, silent))
    expect(hero.hp).toBe(59)
  })
})

describe('czary', () => {
  const mage = () =>
    fighter({
      class: 'mage',
      mana: 40,
      spells: { battle: { name: 'P', level: 10, power: 1 }, defence: { name: 'O', level: 10, power: 1 } },
    })
  it('kosztują manę, a tarcza traci ją przy każdym trafieniu', () => {
    const hero = mage()
    const rat = beast()
    rolled([NO_CRITICAL, 100, 1, 1, 1], () => attack(hero, rat, DEFAULT_RULES, silent))
    expect(hero.mana).toBe(30)
    rolled([1, 1, 1, 4], () => attack(rat, hero, DEFAULT_RULES, silent))
    expect(hero.mana).toBe(25)
  })
  it('nieudany czar kosztuje podwójną manę, ale nie rani maga', () => {
    const hero = mage()
    const rat = beast()
    rolled([NO_CRITICAL, 1], () => attack(hero, rat, DEFAULT_RULES, silent))
    expect(hero).toMatchObject({ hp: 100, mana: 20 })
    expect(rat.hp).toBe(30)
  })
  it('barbarzyńca silniej uderza w tarczę maga', () => {
    const barbarian = fighter({ class: 'barbarian', level: 1, gear: { weapon: gear({ power: 19 }) } })
    const target = mage()
    target.values = { ...target.values, defence: 0 }
    rolled([NO_CRITICAL, 1, 1, 1, 4], () => attack(barbarian, target, DEFAULT_RULES, silent))
    expect(target.hp).toBe(40)
  })
})

describe('cała walka', () => {
  it('trwa najwyżej 24 rundy i wygrywa ją ten, kto przeżyje', () => {
    const strong = fighter({ stats: { ...fighter().stats, strength: 200, speed: 60, endurance: 200 } })
    const herd = beast({}, 4)
    fightOut([strong], [herd], DEFAULT_RULES, silent)
    expect(herd.hp).toBeLessThanOrEqual(0)
    expect(strong.hp).toBeGreaterThan(0)
    const lines: string[] = []
    const tough = { hp: 100_000, endurance: 100_000, strength: 1 }
    const wall = beast(tough)
    fightOut([fighter({ hp: 100_000 })], [wall], DEFAULT_RULES, (line) => lines.push(line))
    expect(wall.hp).toBeGreaterThan(0)
    expect(lines.length).toBeLessThanOrEqual(48)
  })
  it('stado słabnie, gdy giną jego członkowie', () => {
    const herd = beast({ strength: 1, speed: 1 }, 2)
    herd.hp = 30
    fightOut([fighter()], [herd], { ...DEFAULT_RULES, maxRounds: 1 }, silent)
    expect(herd.standing).toBe(1)
  })
})

describe('rozliczenie', () => {
  it('nagroda rośnie z poziomem i wielkością grupy', () => {
    expect(spoils(1, [beast()])).toEqual({ gold: 12, exp: 6 })
    expect(spoils(1, [beast({ level: 5 }, 2)])).toEqual({ gold: 40, exp: 42 })
  })
  it('uniki uczą coraz wolniej', () => {
    expect([0, 1, 2, 3, 4, 5, 8].map(dodgeGain)).toEqual([0, 0.01, 0.02, 0.03, 0.03, 0.04, 0.05])
  })
  it('śmierć odbiera cechę, ale nie poniżej 1', () => {
    const low = { strength: 1, agility: 1, intelligence: 1, willpower: 1, speed: 1.02, endurance: 1 }
    expect(rolled([0], () => statLoss(50, low))).toEqual({ stat: 'speed', amount: 0.02 })
    expect(statLoss(50, { ...low, speed: 1 })).toBeNull()
  })
  it('przewaga szybkości daje dodatkowe akcje', () => {
    expect([extraTurns(9, 10), extraTurns(10, 10), extraTurns(15, 10), extraTurns(18, 10)]).toEqual([
      0, 1, 2, 3,
    ])
    expect(extraTurns(30, 10)).toBe(4)
  })
  it('elitarny pierścień pęka dwa razy rzadziej', () => {
    expect(rolled([1], () => ringBreaks({ name: 'pierścień ucznia siły', minLevel: 1 }))).toBe(true)
    expect(rolled([2000], () => ringBreaks({ name: 'elfi pierścień siły', minLevel: 1 }))).toBe(false)
    expect(() => rolled([2000], () => ringBreaks({ name: 'pierścień siły', minLevel: 1 }))).toThrow()
  })
})
