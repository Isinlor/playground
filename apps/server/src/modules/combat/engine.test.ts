import { beforeEach, describe, expect, it } from 'vitest'
import { forceRolls, pendingRolls, withRngScope } from '../../core/rng.ts'
import {
  attack,
  type Beast,
  clash,
  dodgeGain,
  endBlessing,
  enlist,
  extraTurns,
  type Fighter,
  type Gear,
  groupSpoils,
  herdSpoils,
  hitChance,
  type MonsterSpec,
  type Recruit,
  type Ring,
  ringBreaks,
  roll,
  skillGain,
  statLoss,
  summon,
  summonAgain,
  takeGuard,
  takeSpell,
  takeStance,
  wipedWeapon,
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
const twenty = { strength: 20, agility: 20, intelligence: 20, willpower: 20, speed: 20, endurance: 20 }
const recruit = (fields: Partial<Recruit> = {}): Recruit => ({
  id: 1,
  name: 'Bohater',
  level: 1,
  class: 'rogue',
  hp: 100,
  mana: 0,
  stats: { ...twenty },
  rings: [],
  skills: { attack: 0, shooting: 0, magic: 0, dodge: 0 },
  antidotes: { dynallca: 0, nutari: 0, illani: 0 },
  gear: {},
  spells: { battle: null, defence: null },
  blessing: null,
  magicSurge: 0,
  misfireFactor: 1,
  ...fields,
})
const fighter = (fields: Partial<Recruit> = {}): Fighter => enlist(recruit(fields))
const BOLT = { name: 'Pocisk', level: 10, power: 1 }
const WARD = { name: 'Osłona', level: 10, power: 1 }
const mage = (fields: Partial<Recruit> = {}): Fighter =>
  fighter({ class: 'mage', mana: 40, spells: { battle: BOLT, defence: WARD }, ...fields })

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
/** Potwór dokładnie taki jak wzorzec. */
const beast = (fields: Partial<MonsterSpec> = {}, size = 1): Beast => {
  const spec = { ...RAT, ...fields, exact: true }
  return rolled([spec.goldMin, spec.expMin], () => summon(spec, size))
}
const silent = () => {}
const NO_CRITICAL = 1000

describe('przywoływanie potworów', () => {
  it('potwór odbiega od wzorca o 10%, a strażnik jest zawsze taki sam', () => {
    const wild = rolled([10, 5, 10, -10, 0, 0], () => summon(RAT))
    expect(wild.actionPoints).toBeCloseTo(11)
    expect(wild.values).toMatchObject({ damage: 9, defence: 11, hit: 10, dodge: 10 })
    const guardian = rolled([10, 5], () => summon({ ...RAT, agility: 30, exact: true }))
    expect(guardian.values).toMatchObject({ damage: 10, hit: 30, dodge: 30, speed: 10, defence: 10 })
  })
  it('stado ma siły wszystkich potworów, ale w kolejnych walkach serii już tylko jednego', () => {
    const herd = beast({}, 3)
    expect(herd).toMatchObject({ hp: 90, actionPoints: 30 })
    herd.hp = 0
    rolled([10, 5], () => summonAgain(herd))
    expect(herd).toMatchObject({ hp: 90, actionPoints: 10 })
  })
  it('pirat ma cechy na miarę poziomu gracza', () => {
    const pirate = rolled([90, 100, 110, 120, 10, 5, 0, 0, 0, 0], () =>
      summon({ ...RAT, level: 2, pirate: true }),
    )
    expect(pirate).toMatchObject({ unitHp: 180, hp: 180 })
    expect(pirate.values).toMatchObject({ damage: 90, speed: 110, defence: 120 })
  })
})

describe('przygotowanie do walki', () => {
  it('broń ma pierwszeństwo przed łukiem i czarem, a bez niczego zostają pięści', () => {
    const armed = { weapon: gear({ power: 5, minLevel: 3 }), bow: gear() }
    expect(mage({ gear: armed }).values).toMatchObject({
      melee: true,
      damage: 25,
      attackCost: 3,
      castCost: 0,
    })
    expect(mage().values).toMatchObject({ castCost: 10, damage: 20, attackCost: 0 })
    expect(mage({ mana: 0 }).values).toMatchObject({ unarmed: true, damage: 0, swing: [5, 10] })
    expect(fighter({ gear: { bow: gear() } }).values.unarmed).toBe(true)
    const archer = fighter({ gear: { bow: gear({ power: 2 }), arrows: gear({ power: 7 }) } })
    expect(archer.values).toMatchObject({ shooting: true, damage: 9, swing: [10, 40] })
  })
  it('wojownik dolicza poziom, a rzemieślnik traci ćwierć siły', () => {
    const weapon = { weapon: gear() }
    const warrior = fighter({ class: 'warrior', level: 4, gear: weapon })
    expect(warrior.values).toMatchObject({ damage: 24, defence: 24 })
    const artisan = fighter({ class: 'artisan', level: 4, gear: weapon })
    expect(artisan.values).toMatchObject({ damage: 15, defence: 15 })
  })
  it('zbroja osłabia czary, a jej kara zmniejsza zręczność', () => {
    const armour = { armor: gear({ minLevel: 50, power: 7, agilityPenalty: 50 }) }
    expect(mage({ gear: armour }).values).toMatchObject({
      damage: 10,
      defence: 27,
      hit: 10,
      dodgeCost: 100,
      shieldLevel: 10,
    })
  })
  it('elfia zbroja nie męczy przy unikach, a ujemna kara jest premią', () => {
    const elven = { legs: gear({ name: 'elfie nagolenniki', minLevel: 40, agilityPenalty: -5 }) }
    expect(fighter({ gear: elven }).values).toMatchObject({ dodgeCost: 1, hit: 25 })
  })
  it('różdżka dodaje losową moc do czaru i do tarczy oraz swoją cenę many', () => {
    const staff = { staff: gear({ minLevel: 20 }) }
    const { values } = rolled([5, 1], () => mage({ level: 6, gear: staff }))
    expect(values).toMatchObject({ damage: 80, castCost: 30, defence: 52 })
    expect(
      rolled([1, 1], () => mage({ level: 6, gear: { staff: gear({ minLevel: 100 }) } })).values.damage,
    ).toBe(80)
  })
  it('błogosławieństwo działa tylko w walce', () => {
    const blessed = fighter({ blessing: { kind: 'strength', value: 30 }, gear: { weapon: gear() } })
    expect(blessed.values.damage).toBe(50)
    endBlessing(blessed)
    expect(blessed.stats.strength).toBe(20)
    const healthy = fighter({ blessing: { kind: 'hp', value: 30 } })
    expect(healthy.hp).toBe(130)
  })
})

describe('postawy w walce turowej', () => {
  it('zmieniają obrażenia i trafienie, a w rundzie potwora obronę i uniki', () => {
    const swordsman = () => fighter({ gear: { weapon: gear() } })
    const bold = swordsman()
    takeStance(bold, 'aggressive')
    expect(bold.values.damage).toBeCloseTo(23)
    expect(bold.values.hit).toBeCloseTo(22)
    takeGuard(bold, 'aggressive')
    expect(bold.values.defence).toBeCloseTo(17)
    const careful = swordsman()
    takeStance(careful, 'defensive')
    takeGuard(careful, 'defensive')
    expect(careful.values.damage).toBeCloseTo(17)
    expect(careful.values.defence).toBeCloseTo(23)
    const furious = swordsman()
    takeStance(furious, 'rage')
    takeGuard(furious, 'rage')
    expect(furious.values).toMatchObject({ damage: 40, defence: 0 })
  })
  it('czar można rzucić nawet z mieczem w ręku, a bez many zostają pięści', () => {
    const hero = mage({ gear: { weapon: gear({ power: 50 }) } })
    takeSpell(hero, BOLT)
    expect(hero.values).toMatchObject({ damage: 20, castCost: 10 })
    const drained = mage({ mana: 0 })
    takeSpell(drained, BOLT)
    expect(drained.values.unarmed).toBe(true)
  })
})

describe('cios', () => {
  it('celny odbiera życie, uczy, zużywa broń i siły', () => {
    const hero = fighter({ gear: { weapon: gear({ minLevel: 2 }) } })
    const rat = beast()
    rolled([NO_CRITICAL, 10, 1, 1], () => attack(hero, rat, true, silent))
    // 20 siły + 10 z rzutu - 10 obrony - 1 z rzutu
    expect(rat.hp).toBe(11)
    expect(hero.gains.attack).toBeCloseTo(skillGain(rat))
    expect(hero.wear.weapon).toBe(1)
    expect(hero.gear.weapon!.durability).toBe(9)
    expect(hero.actionPoints).toBe(28)
  })
  it('chybiony daje obrońcy unik i męczy go', () => {
    const hero = fighter()
    const rat = beast()
    rolled([10, 1, 100], () => attack(rat, hero, true, silent))
    expect(hero).toMatchObject({ hp: 100, dodges: 1, actionPoints: 29, exertion: 1 })
  })
  it('niszczy zbroję, która od razu przestaje chronić', () => {
    const hero = fighter({ gear: { armor: gear({ power: 5, durability: 1 }) } })
    const before = hero.values.defence
    const ogre = beast({ strength: 50 })
    rolled([10, 1, 1, 0], () => attack(ogre, hero, true, silent))
    expect(hero.wear.armor).toBe(1)
    expect(hero.gear.armor!.durability).toBe(0)
    expect(hero.values.defence).toBe(before - 5)
  })
  it('krytyczny może zabić na miejscu jednego potwora ze stada', () => {
    const hero = fighter({
      skills: { attack: 500, shooting: 0, magic: 0, dodge: 0 },
      gear: { weapon: gear() },
    })
    const herd = beast({}, 3)
    rolled([1, 100], () => attack(hero, herd, true, silent))
    expect(herd.hp).toBe(60)
  })
  it('bez ciosów krytycznych, a także przy walce na pięści, w ogóle ich nie losuje', () => {
    const armed = fighter({ gear: { weapon: gear() } })
    const [first, second] = [beast(), beast()]
    rolled([1, 1, 1], () => attack(armed, first, false, silent))
    rolled([5, 1, 1, 1], () => attack(fighter(), second, true, silent))
  })
  it('strzał zużywa strzałę i łuk, a po ostatniej strzale zostają pięści', () => {
    const hero = fighter({ gear: { bow: gear({ power: 1 }), arrows: gear({ durability: 1 }) } })
    const rat = beast()
    rolled([NO_CRITICAL, 20, 10, 1, 1], () => attack(hero, rat, true, silent))
    expect(rat.hp).toBe(10)
    expect(hero.wear).toEqual({ arrows: 1, bow: 1 })
    expect(hero.values).toMatchObject({ shooting: false, unarmed: true })
  })
  it('trucizna z Illani zwiększa obrażenia, antidotum ją osłabia, a z Nutari wysysa manę', () => {
    const poisoned = (kind: 'illani' | 'nutari') =>
      fighter({ gear: { weapon: gear({ poison: 10, poisonKind: kind }) } })
    const target = () => fighter({ mana: 30, antidotes: { dynallca: 0, nutari: 0, illani: 50 } })
    const hit = [NO_CRITICAL, 1, 1, 1, 1, 4]
    const wounded = target()
    const envenomed = poisoned('illani')
    rolled(hit, () => attack(envenomed, wounded, true, silent))
    expect(wounded.hp).toBe(95)
    expect(wipedWeapon(envenomed)).toBe(envenomed.gear.weapon)
    const drained = target()
    const venom = poisoned('nutari')
    rolled([NO_CRITICAL, 5, 1, 1, 2, 4], () => attack(venom, drained, true, silent))
    expect(drained).toMatchObject({ hp: 96, mana: 20 })
    expect(wipedWeapon(venom)).toBeNull()
  })
  it('wyczerpany nie broni się i nie robi uników', () => {
    const hero = fighter()
    hero.actionPoints = 0
    const ogre = beast({ strength: 40 })
    expect(hitChance(ogre, hero)).toBe(97)
    rolled([1, 1, 4], () => attack(ogre, hero, true, silent))
    expect(hero.hp).toBe(59)
  })
  it('PHP losuje też od większej liczby do mniejszej: zręczny, ale słaby łucznik', () => {
    expect(rolled([32], () => roll(50, 30))).toBe(32)
    expect(roll(31, 30)).toBe(31)
  })
})

describe('czary', () => {
  it('kosztują manę, a tarcza traci ją przy każdym trafieniu', () => {
    const hero = mage()
    const rat = beast()
    rolled([NO_CRITICAL, 100, 1, 1, 1], () => attack(hero, rat, true, silent))
    expect(hero.mana).toBe(30)
    rolled([1, 1, 1, 4], () => attack(rat, hero, true, silent))
    expect(hero.mana).toBe(25)
  })
  it('nieudany czar kosztuje podwójną manę, ale nie rani maga', () => {
    const hero = mage()
    const rat = beast()
    rolled([NO_CRITICAL, 1], () => attack(hero, rat, true, silent))
    expect(hero).toMatchObject({ hp: 100, mana: 20 })
    expect(rat.hp).toBe(30)
  })
  it('barbarzyńca silniej uderza w tarczę maga', () => {
    const barbarian = fighter({ class: 'barbarian', gear: { weapon: gear({ power: 19 }) } })
    const target = mage()
    target.values = { ...target.values, defence: 0 }
    rolled([NO_CRITICAL, 1, 1, 1, 4], () => attack(barbarian, target, true, silent))
    expect(target.hp).toBe(40)
  })
  it('miecz maga tępi się od samych czarów w walce turowej', () => {
    const hero = mage({ gear: { weapon: gear() } })
    takeSpell(hero, BOLT)
    const rat = beast()
    rolled([NO_CRITICAL, 100, 10, 1, 1], () => attack(hero, rat, true, silent))
    expect(hero.gains).toMatchObject({ magic: expect.closeTo(0.0121, 3) })
    expect(hero.wear.weapon).toBe(1)
  })
})

describe('cała walka', () => {
  it('trwa najwyżej 24 rundy i wygrywa ją ten, kto przeżyje', () => {
    const strong = fighter({ stats: { ...twenty, strength: 200, speed: 60, endurance: 200 } })
    const herd = beast({}, 4)
    clash(strong, herd, true, silent)
    expect(herd.hp).toBeLessThanOrEqual(0)
    expect(strong.hp).toBeGreaterThan(0)
    const lines: string[] = []
    const wall = beast({ hp: 100_000, endurance: 100_000, strength: 1 })
    clash(fighter({ hp: 100_000 }), wall, true, (line) => lines.push(line))
    expect(wall.hp).toBeGreaterThan(0)
    expect(lines.length).toBeLessThanOrEqual(72)
  })
  it('zaczyna szybszy, a przy remisie ten, kto napadł', () => {
    const order = (speed: number) => {
      const lines: string[] = []
      clash(fighter(), beast({ speed }), true, (line) => lines.push(line))
      return lines[0]
    }
    expect(order(20)).toMatch(/Bohater\[\/b\] atakuje|unika ataku \[b\]Bohater/)
    expect(order(21)).toMatch(/Szczur\[\/b\] atakuje|unika ataku \[b\]Szczur/)
  })
})

describe('rozliczenie', () => {
  it('nagroda rośnie z poziomem i wielkością grupy', () => {
    expect(herdSpoils(1, beast())).toEqual({ gold: 12, exp: 6 })
    expect(herdSpoils(1, beast({ level: 5 }, 2))).toEqual({ gold: 40, exp: 42 })
    expect(groupSpoils(1, [beast({ level: 5 }), beast({ level: 5 })])).toEqual({ gold: 40, exp: 42 })
  })
  it('uniki uczą coraz wolniej', () => {
    expect([0, 1, 2, 3, 4, 5, 8].map(dodgeGain)).toEqual([0, 0.01, 0.02, 0.03, 0.03, 0.04, 0.05])
  })
  it('śmierć odbiera cechę, ale nie poniżej 1', () => {
    const ones = { strength: 1, agility: 1, intelligence: 1, willpower: 1, speed: 1.02, endurance: 1 }
    const low = recruit({ level: 50, stats: ones })
    expect(rolled([0], () => statLoss(low))).toEqual({ stat: 'speed', amount: 0.02 })
    expect(statLoss({ ...low, stats: { ...ones, speed: 1 } })).toBeNull()
    const ring: Ring = { id: 1, name: 'pierścień siły', power: 5, minLevel: 1, stat: 'strength' }
    // Cecha z pierścieniem liczy się jeszcze raz, więc strata może zepchnąć ją poniżej 1.
    const ringed = { ...low, stats: { ...ones, strength: 6, speed: 1 }, rings: [ring] }
    expect(rolled([0], () => statLoss(ringed))).toEqual({ stat: 'strength', amount: 0.5 })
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
