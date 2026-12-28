import type { LegacyPlayer } from '../legacy.ts'
import type { ModernPlayer } from '../modern.ts'
import {
  awaitQuests,
  forgetQuests,
  leaveQuest,
  meetQuest,
  type QuestId,
  questProgress,
  readLegacyQuest,
  readModernQuest,
  SEWER_QUESTS,
} from '../quests.ts'
import { scenario } from '../scenario.ts'
import type { State } from '../state.ts'

/** Przygody: kiedy się zaczynają, co przynoszą i co się dzieje po rezygnacji. */

// --- początek --------------------------------------------------------------------------------------
/** Dzieli się przez wszystkie liczby od 5 do 15, więc w kanałach zawsze jest jakaś szansa na przygodę. */
const LUCKY_LOGINS = 360_360
const exploreSewers = {
  legacy: (player: LegacyPlayer) => player.open('grid.php?action=explore'),
  modern: (player: ModernPlayer) => player.act('exploration.sewers.explore'),
}
for (const [name, player, logins, refused] of [
  ['szczęśliwa liczba logowań', { energy: 5 }, LUCKY_LOGINS, false],
  ['zwykła liczba logowań', { energy: 5 }, 420, false],
  ['bez energii też można coś spotkać', { energy: 0 }, LUCKY_LOGINS, false],
  ['martwy niczego nie spotyka', { hp: 0 }, LUCKY_LOGINS, true],
] satisfies [string, State['player'], number, boolean][]) {
  scenario({
    name: `przygoda w kanałach: ${name}`,
    state: { player },
    trials: refused ? 20 : 400,
    before: (pair) => awaitQuests(pair, SEWER_QUESTS, logins),
    ...exploreSewers,
    extra: questProgress,
    after: forgetQuests,
    refused,
  })
}

const look = {
  legacy: (player: LegacyPlayer) => player.open('city.php'),
  modern: (player: ModernPlayer) => player.act('quests.visit', { path: '/miasto' }),
}
for (const [name, player, logins, starts] of [
  ['wita przy piątym logowaniu', {}, 5, true],
  ['nie wita przy szóstym logowaniu', {}, 6, false],
  ['nie wita martwego', { hp: 0 }, 1, false],
] satisfies [string, State['player'], number, boolean][]) {
  scenario({
    name: `samouczek: ${name}`,
    state: { player },
    before: (pair) => awaitQuests(pair, ['first-steps'], logins),
    ...look,
    extra: questProgress,
    after: forgetQuests,
    refused: !starts,
  })
}
for (const [name, logins, link] of [
  ['z zaproszenia przy 30. logowaniu', 30, 'city.php'],
  ['z menu po 30. logowaniu', 31, 'city.php?tutorial=launch'],
] as const) {
  scenario({
    name: `samouczek: ${name}`,
    state: { player: {} },
    before: (pair) => awaitQuests(pair, [], logins),
    legacy: async (player) => {
      await player.open(link)
      return player.open('quest.php?id=0')
    },
    modern: (player) => player.act('quests.start', { quest: 'tutorial' }),
    extra: questProgress,
    after: forgetQuests,
  })
}

// --- przebieg i zakończenia ------------------------------------------------------------------------
const HERO = { level: 12, hp: 41, maxHp: 90, gold: 300, exp: 40, intelligence: 60, agility: 100 } as const
const TALES: [name: string, quest: QuestId, options?: number[], trials?: number][] = [
  ['ciemny korytarz', 'sewer-corridor'],
  ['spadający głaz', 'sewer-boulder'],
  ['aktywator błyskawicy', 'sewer-lightning', [], 60],
  ['szkatułka pod łóżkiem', 'sewer-casket', [], 60],
  ['zagubiony wędrowiec', 'sewer-wanderer', [], 80],
  ['świątynia nekromantów', 'sewer-shrine', [], 80],
  ['pracownia pod miastem', 'sewer-study', [], 60],
  ['Śniedziad, odpowiedź „tak”', 'sniedziad', [0], 160],
  ['Śniedziad, milczenie', 'sniedziad', [1]],
  ['Śniedziad, odpowiedź „nie”', 'sniedziad', [2]],
  ['wszystkie rozdziały samouczka', 'first-steps', [0, 0, 0, 0, 1]],
  ['samouczek czytany od środka', 'tutorial', [2, 1, 3, 0, 1, 2]],
]
for (const [name, quest, options = [], trials] of TALES) {
  scenario({
    name: `przygoda: ${name}`,
    state: { player: HERO },
    trials,
    before: (pair) => meetQuest(pair, quest),
    legacy: (player) => readLegacyQuest(player, options),
    modern: async (player) => {
      await readModernQuest(player, options)
      return leaveQuest(player)
    },
    extra: questProgress,
    after: forgetQuests,
  })
}

/** Rezygnuje po obejrzeniu `pages` ekranów. */
for (const [name, quest, pages] of [
  ['na pierwszym ekranie', 'sewer-boulder', 1],
  ['tuż przed katastrofą', 'sewer-boulder', 3],
  ['po wpadnięciu w pułapkę nekromantów', 'sewer-shrine', 2],
  ['z listu Śniedziada', 'sniedziad', 4],
  ['z samouczka', 'first-steps', 1],
] as const) {
  scenario({
    name: `rezygnacja z przygody: ${name}`,
    state: { player: { ...HERO, agility: 1, intelligence: 1 } },
    before: (pair) => meetQuest(pair, quest),
    legacy: async (player) => {
      await readLegacyQuest(player, [], pages)
      return player.open('quest.php', { action: 'escape' })
    },
    modern: async (player) => {
      await readModernQuest(player, [], pages)
      await player.act('quests.forfeit')
      return leaveQuest(player)
    },
    extra: questProgress,
    after: forgetQuests,
  })
}
