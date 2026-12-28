import { eq } from 'drizzle-orm'
import { changeFight, enterArena, fightState, HERO, move, punch, summoned } from '../support/combat.ts'
import { expect, type Game, type Session, test } from '../support/fixtures.ts'

/**
 * Walka jako usługa dla innych modułów (wędrówki, zadań, portalu). Jej funkcje wywołujemy tu
 * wprost, tak jak robią to akcje tych modułów: w transakcji, z zablokowanym wierszem gracza.
 */
const combat = await import('@orodlin/server/modules/combat/service')
const { actInFight, leaveFight } = await import('@orodlin/server/modules/combat/turn-fight')
const { lockPlayer } = await import('@orodlin/server/core/actor')
const { forceRolls, withRngScope } = await import('@orodlin/server/core/rng')
const { saveEncounter } = await import('@orodlin/server/core/world')

type Actor = Awaited<ReturnType<typeof lockPlayer>>
function inAction<T>(
  game: Game,
  hero: Session,
  rolls: number[],
  run: (actor: Actor) => Promise<T>,
): Promise<T> {
  const key = `api:${hero.id}`
  forceRolls(key, rolls)
  return withRngScope(key, () => game.db.transaction(async (tx) => run(await lockPlayer(tx, hero.id))))
}
const RAT = {
  id: null,
  name: 'Szczur z piwnicy',
  level: 1,
  hp: 10,
  strength: 1,
  agility: 1,
  speed: 1,
  endurance: 1,
  expMin: 10,
  expMax: 10,
  goldMin: 10,
  goldMax: 10,
}

test('szybka walka z różnymi potworami; śmierć odbiera część cechy', async ({ game }) => {
  const hero = await game.play(HERO)
  const giant = {
    ...RAT,
    name: 'Olbrzym',
    level: 9,
    strength: 900,
    agility: 90_000,
    speed: 9000,
    endurance: 900,
  }
  const win = await inAction(game, hero, [], (actor) =>
    combat.quickFight(actor, [RAT, RAT, { ...RAT, name: 'Mysz' }]),
  )
  expect(win).toMatchObject({ outcome: 'victory', fights: 1 })
  expect(win.summary[0]).toContain('[b]2 × Szczur z piwnicy[/b], [b]1 × Mysz[/b]')
  expect(await hero.row()).toMatchObject({ gold: win.gold, exp: win.exp })

  const unrewarded = await inAction(game, hero, [], (actor) =>
    combat.quickFight(actor, [RAT], { rewards: false }),
  )
  expect(unrewarded).toMatchObject({ outcome: 'victory', gold: 0, exp: 0 })

  const before = await hero.row()
  const loss = await inAction(game, hero, [], (actor) => combat.quickFight(actor, [giant]))
  expect(loss.outcome).toBe('defeat')
  expect(loss.summary.join()).toMatch(/Straciłeś \[b\]0,01\[\/b\]/)
  const after = await hero.row()
  const sum = (row: typeof before) =>
    row.strength + row.agility + row.intelligence + row.willpower + row.speed + row.endurance
  expect(sum(before) - sum(after)).toBeCloseTo(0.01, 5)
  expect(after.hp).toBe(0)
  await expect(inAction(game, hero, [], (actor) => combat.quickFight(actor, [RAT]))).rejects.toThrow('martwy')
  await hero.set({ hp: 5 })
  await expect(inAction(game, hero, [], (actor) => combat.quickFight(actor, []))).rejects.toThrow(
    'nieprawidłowa',
  )
})

test('losowanie potworów po okolicy, poziomie i numerach', async ({ game }) => {
  const hero = await game.play({ level: 7 })
  const pick = (
    ...args: [Parameters<typeof combat.pickMonsters>[2], Parameters<typeof combat.pickMonsters>[3]?]
  ) => combat.pickMonsters(game.db, { level: 7 }, ...args)
  const forest = await pick({ location: 'altara', minLevel: 2, maxLevel: 7 }, { count: 30, mixed: true })
  expect(forest).toHaveLength(30)
  for (const { level } of forest) expect(level >= 2 && level <= 7).toBe(true)
  const herd = await pick({ ids: [1, 2] }, { count: 4 })
  expect(new Set(herd.map(({ name }) => name)).size).toBe(1)
  // Nikt nie ma tysięcznego poziomu, więc przychodzi najsilniejszy z okolicy.
  const [strongest] = await pick({ location: 'altara', minLevel: 1000, maxLevel: 2000 })
  const { monsters } = game.schema
  const local = await game.db.select().from(monsters).where(eq(monsters.location, 'altara'))
  expect(strongest!.level).toBe(Math.max(...local.map(({ level }) => level)))
  await expect(pick({ ids: [] })).rejects.toThrow('żaden potwór')

  // Pirat dorównuje poziomem każdemu, kogo spotka.
  const pirate = await combat.findMonster(game.db, 131, await hero.row())
  expect(pirate).toMatchObject({ name: 'Pirat', level: 7, expMin: 35 })
  expect(pirate.strength).toBeGreaterThanOrEqual(127)
  await expect(combat.findMonster(game.db, 999_999, { level: 1 })).rejects.toThrow('Tu nie ma potwora.')
})

test('ucieczka, zanim zacznie się walka', async ({ game }) => {
  const hero = await game.play({ ...HERO, speed: 1 })
  const wolf = { ...RAT, name: 'Wilk', level: 25, speed: 900 }
  const caught = await inAction(game, hero, [1, 3], (actor) => combat.escapeBeforeFight(actor, [RAT, wolf]))
  expect(caught).toMatchObject({ escaped: false, exp: 0 })
  expect(caught.message).toContain('Nie udało ci się uciec!')
  const free = await inAction(game, hero, [1, 2], (actor) => combat.escapeBeforeFight(actor, [RAT, wolf]))
  expect(free).toMatchObject({ escaped: true, exp: 5 })
  expect((await hero.row()).exp).toBe(5)
})

test('dalszy ciąg walki należy do modułu, który ją rozpoczął', async ({ game }) => {
  const hero = await game.play(HERO)
  const ends: Parameters<Parameters<typeof combat.onFightEnd>[1]>[1][] = []
  const origin = `test:${hero.id}`
  combat.onFightEnd(origin, async (actor, end) => {
    ends.push(end)
    await saveEncounter(actor.tx, actor.id, { kind: 'quest', path: '/skarbiec', state: { step: 2 } })
    return { message: 'Droga wolna.', goto: '/skarbiec' }
  })
  expect(() => combat.onFightEnd(origin, async () => ({}))).toThrow('ma już swoją funkcję')

  const path = await inAction(game, hero, [], (actor) =>
    combat.startTurnFight(actor, [RAT], { returnTo: '/miasto', origin, data: { step: 1 } }),
  )
  expect(path).toBe('/walka')
  expect(await combat.isBusyFighting(game.db, hero.id)).toBe(true)
  await expect(inAction(game, hero, [], (actor) => leaveFight(actor))).rejects.toThrow('jeszcze trwa')
  const blow = await inAction(game, hero, punch(30), (actor) =>
    actInFight(actor, { type: 'attack', target: 0, stance: 'normal' }),
  )
  expect(blow).toEqual({ message: 'Zwycięstwo!', tone: 'success' })
  expect(await combat.isBusyFighting(game.db, hero.id)).toBe(false)
  await expect(inAction(game, hero, [], (actor) => actInFight(actor, { type: 'rest' }))).rejects.toThrow(
    'już się skończyła',
  )
  const next = await inAction(game, hero, [], (actor) => leaveFight(actor))
  expect(next).toEqual({ message: 'Droga wolna.', goto: '/skarbiec' })
  expect(ends).toHaveLength(1)
  expect(ends[0]).toMatchObject({
    outcome: 'victory',
    data: { step: 1 },
    foes: [{ id: null, name: 'Szczur z piwnicy', level: 1 }],
    gold: 12,
  })
  const { encounters } = game.schema
  const [saved] = await game.db.select().from(encounters).where(eq(encounters.playerId, hero.id))
  expect(saved).toMatchObject({ kind: 'quest', state: { step: 2 } })

  await expect(
    inAction(game, hero, [], (actor) =>
      combat.startTurnFight(actor, [RAT], { returnTo: '/miasto', origin: 'nieznany' }),
    ),
  ).rejects.toThrow('brak onFightEnd')
  await expect(
    inAction(game, hero, [], (actor) => combat.startTurnFight(actor, [], { returnTo: '/miasto' })),
  ).rejects.toThrow('brak przeciwników')
})

test('zasady walki: bez limitu rund, bez nagród i z utratą cech', async ({ game }) => {
  const hero = await game.play({ ...HERO, hp: 20, maxHp: 20 })
  await inAction(game, hero, [], (actor) =>
    combat.startTurnFight(actor, [{ ...RAT, hp: 5000, speed: 1 }], {
      returnTo: '/miasto',
      rules: { maxRounds: null, rewards: false },
    }),
  )
  await changeFight(game, hero, { round: 40 })
  await hero.goto('/walka')
  await expect(hero.page.getByLabel('Stan walki')).toContainText('Runda40')
  await hero.roll(1, 1, 100)
  await move(hero, 'Odpocznij')
  await expect(hero.page.getByLabel('Stan walki')).toContainText('Runda41')
  await hero.set({ hp: 1, endurance: 2 })
  // Trafienie szczura zabija, a ostatni rzut wybiera traconą cechę: siłę.
  await hero.roll(10, 1, 1, 4, 0)
  await hero.act('Odpocznij', 'Giniesz w walce…')
  await expect(hero.section('Koniec walki')).toContainText('Straciłeś 0,01 siły.')
  expect((await hero.row()).strength).toBe(99.99)
  await hero.page.getByRole('button', { name: 'Dalej' }).click()
  await expect(hero.page).toHaveURL('/miasto')
})

test('mikstury wypijane w trakcie walki', async ({ game }) => {
  const hero = await game.play({ ...HERO, hp: 40, mana: 0, intelligence: 10, willpower: 10 })
  const potion = (name: string, type: 'mana' | 'healing' | 'antidote', power: number) =>
    hero.givePotion({ name, type, effect: '', power })
  await potion('mikstura many', 'mana', 5)
  await potion('duża mikstura many', 'mana', 500)
  await potion('odtrutka z Nutari', 'antidote', 25)
  await potion('mikstura wskrzeszenia', 'antidote', 1)
  await potion('mikstura życia (K)', 'healing', 5)
  await potion('mikstura zdrowia (K)', 'healing', 500)
  await potion('mikstura mocy (K)', 'healing', 5)
  await hero.givePotion({ name: 'trucizna', type: 'poison', effect: '', power: 5 })
  const drink = async (label: string, message: string) => {
    await changeFight(game, hero, { points: 5 })
    await hero.page.getByLabel('Mikstura').selectOption({ label })
    await move(hero, 'Wypij miksturę')
    await expect(hero.section('Ostatnie ciosy')).toContainText(message)
  }
  await hero.roll(...summoned(20, 2))
  await enterArena(hero, 1)
  await expect(hero.page.getByLabel('Mikstura').getByRole('option')).toHaveCount(8)
  await drink('mikstura many (moc 5, ilość 1)', 'odzyskałeś 5 punktów magii')
  await drink('duża mikstura many (moc 500, ilość 1)', 'odzyskałeś wszystkie punkty magii')
  await drink('odtrutka z Nutari (moc 25, ilość 1)', 'zdobyłeś czasową odporność na truciznę z Nutari')
  await drink(
    'mikstura wskrzeszenia (moc 1, ilość 1)',
    'możliwość wskrzeszenia bez utraty Punktów Doświadczenia',
  )
  await hero.roll(50)
  await drink('mikstura życia (K) (moc 5, ilość 1)', 'Okazało się, że mikstura nie zadziałała.')
  await hero.roll(51)
  await drink('mikstura zdrowia (K) (moc 500, ilość 1)', 'odzyskałeś wszystkie punkty życia')
  expect(await hero.row()).toMatchObject({ hp: 50, mana: 20, antidoteNutari: 25, resurrectionCharm: 3 })

  // Pełnemu sił mikstura się nie przyda.
  await hero.page.getByLabel('Mikstura').selectOption({ label: 'mikstura mocy (K) (moc 5, ilość 1)' })
  await hero.act('Wypij miksturę', 'Nie musisz się leczyć, jesteś w pełni sił!')
  await hero.givePotion({ name: 'mikstura many', type: 'mana', effect: '', power: 5 })
  await hero.goto('/walka')
  await hero.page.getByLabel('Mikstura').selectOption({ label: 'mikstura many (moc 5, ilość 1)' })
  await hero.act('Wypij miksturę', 'Nie musisz regenerować punktów magii!')
  await hero.set({ hp: 10 })
  await hero.page.getByLabel('Mikstura').selectOption({ label: 'mikstura mocy (K) (moc 5, ilość 1)' })
  await hero.roll(1)
  await hero.act('Wypij miksturę', 'Giniesz w walce…')
  await expect(hero.section('Koniec walki')).toContainText('Napój okazał się trucizną!')
  expect((await fightState(game, hero))!.result!.outcome).toBe('defeat')
})
