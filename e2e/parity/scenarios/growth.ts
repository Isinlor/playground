import type { CharacterClass, Race, Stat } from '@orodlin/shared'
import { scenario } from '../scenario.ts'

const RACES: Race[] = ['human', 'elf', 'dwarf', 'hobbit', 'lizardman', 'gnome']
const CLASSES: CharacterClass[] = ['warrior', 'mage', 'barbarian', 'rogue', 'artisan']
const STATS = {
  strength: 'strength',
  agility: 'agility',
  intelligence: 'inteli',
  willpower: 'wisdom',
  speed: 'szyb',
  endurance: 'wytrz',
} satisfies Record<Stat, string>

for (const race of RACES) {
  for (const cls of CLASSES) {
    scenario({
      name: `trening: ${race} ${cls}`,
      state: { player: { race, class: cls, energy: 1000, level: 20 }, trained: { strength: 5 } },
      legacy: async (player) => {
        for (const [i, column] of Object.values(STATS).entries()) {
          await player.open('train.php?action=train&step=next', { train: column, rep: 3 + i })
        }
      },
      modern: async (player) => {
        for (const [i, stat] of Object.keys(STATS).entries()) {
          await player.act('combat.training.train', { stat, times: 3 + i })
        }
      },
    })
    scenario({
      name: `astralne punkty: ${race} ${cls}`,
      state: { player: { race, class: cls, ap: 40 } },
      legacy: (player) =>
        player.open('ap.php?step=add', { strength: 1, agility: 2, szyb: 3, wytrz: 4, inteli: 5, wisdom: 6 }),
      modern: (player) =>
        player.act('combat.astralPoints.spend', {
          strength: 1,
          agility: 2,
          speed: 3,
          endurance: 4,
          intelligence: 5,
          willpower: 6,
        }),
    })
  }
}
