import type { CharacterClass } from '@orodlin/shared'
import type { Actor } from '../../core/actor.ts'
import { findAstral } from '../../core/inventory.ts'
import { rng } from '../../core/rng.ts'
import { done } from '../../core/trpc.ts'
import { pickMonsters } from '../combat/service.ts'
import { startRandomQuest } from '../quests/service.ts'
import { type StoryKind, tell, type Underground } from './content.ts'
import { describeLoot, findMapPiece, type Loot } from './finds.ts'
import { meet } from './meeting.ts'

/** Tyle energii kosztuje jedno zwiedzanie podziemi. */
export const DESCENT_ENERGY = 0.3
/** Szansa 1/5, że znaleziony papier okaże się elementem astralnym. */
const ASTRAL_CHANCE = 5
const HERBS = ['illani', 'illanias', 'nutari', 'dynallca'] as const satisfies readonly Loot[]
const WOOD = ['pine', 'hazel', 'yew', 'elm'] as const satisfies readonly Loot[]
const COMMON_MONSTERS = [2, 4, 12, 14, 17, 69, 74, 79, 84]
const RARE_MONSTERS = [32, 41, 53, 88, 92, 102, 116]

const NOTHING = 'Nic nie znajdujesz.'
/** Co się wydarzyło: opowieść na stronę i krótki komunikat o zdobyczy. */
const told = (story: string, gain?: string) =>
  done(gain ? `Zdobywasz ${gain}.` : NOTHING, {
    tone: gain ? ('success' as const) : ('info' as const),
    story,
  })

const empty = (place: Underground, kind: StoryKind = 'empty') => told(tell(place, kind))

const opening: Record<CharacterClass, string> = {
  warrior: 'rozwalasz ją przy pomocy własnej broni.',
  barbarian: 'rozwalasz ją przy pomocy własnej broni.',
  mage: 'rozwalasz ją przy użyciu zaklęcia.',
  artisan:
    'przyglądając się jej uważnie, dostrzegasz na boku niewielki przycisk. Kiedy go naciskasz, wieko skrzyni unosi się.',
  rogue:
    'przyglądając się jej uważnie, dostrzegasz na boku niewielki przycisk. Kiedy go naciskasz, wieko skrzyni unosi się.',
}
/** Skrzynia kryje kawałek mapy skarbów albo tylko nadzieję na niego. */
async function openChest(actor: Actor, place: Underground) {
  if (!(await findMapPiece(actor))) return empty(place, 'trap')
  return told(
    'Wędrując korytarzami, w pewnym momencie dostrzegasz w oddali niewielką, okutą żelazem skrzynię. ' +
      `Podchodzisz do niej i ${opening[actor.row.class ?? 'artisan']}\n\n` +
      'Wewnątrz dostrzegasz zwój starego pergaminu. Ostrożnie wyciągasz go i uważnie mu się przyglądasz. ' +
      'To kawałek mapy skarbów. Delikatnie chowasz go w plecaku.',
    '[b]1[/b] kawałek mapy skarbów',
  )
}

async function findPaper(actor: Actor, place: Underground, otherwise: StoryKind) {
  const label = await findAstral(actor.tx, actor.id, ASTRAL_CHANCE)
  if (!label) return otherwise === 'trap' ? openChest(actor, place) : empty(place)
  return told(tell(place, 'astral'), label)
}
async function findGold(actor: Actor, place: Underground) {
  const gold = rng.int(1, 100)
  await actor.earn(gold)
  return told(tell(place, 'gold', gold), `[b]${gold}[/b] sztuk złota`)
}
async function findResource(actor: Actor, place: Underground, kind: StoryKind, loot: Loot, amount: number) {
  await actor.give(loot, amount)
  return told(tell(place, kind, amount), describeLoot(loot, amount))
}
async function rest(actor: Actor, place: Underground) {
  await actor.update({ energy: actor.row.energy + 1 })
  return told(tell(place, 'energy'), '[b]1[/b] punkt energii')
}

export async function exploreSewers(actor: Actor) {
  actor.requireAlive('Nie możesz zwiedzać kanałów, ponieważ jesteś martwy!')
  // Przygoda może się trafić już przy zejściu, więc nie pyta o energię.
  const quest = await startRandomQuest(actor, 'sewers')
  if (quest) return done('', { goto: quest, story: null })
  await actor.spendEnergy(DESCENT_ENERGY, 'Nie masz wystarczająco energii, aby zwiedzać kanały.')
  switch (rng.int(1, 11)) {
    case 6:
      return rest(actor, 'sewers')
    case 7:
      return findPaper(actor, 'sewers', 'trap')
    case 8:
    case 11:
      return openChest(actor, 'sewers')
    case 9:
      return findGold(actor, 'sewers')
    case 10:
      return findResource(actor, 'sewers', 'mithril', 'mithril', rng.int(1, 3))
    default:
      return empty('sewers')
  }
}

export async function exploreShaft(actor: Actor) {
  actor.requireAlive('Nie możesz zwiedzać szybu, ponieważ jesteś martwy!')
  await actor.spendEnergy(DESCENT_ENERGY, 'Nie masz wystarczająco energii, aby zwiedzać szyb.')
  const roll = rng.int(1, 97)
  if (roll < 55) return empty('shaft')
  if (roll === 55) return openChest(actor, 'shaft')
  if (roll <= 70) {
    const ids = rng.int(1, 5) < 5 ? COMMON_MONSTERS : RARE_MONSTERS
    const [foe] = await pickMonsters(actor.tx, actor.row, { ids })
    const message = await meet(actor, { ground: 'shaft', foe: foe!, count: 1 })
    return done(message, { tone: 'info' as const, story: null })
  }
  if (roll <= 76) {
    const herb = rng.pick(HERBS)
    return findResource(actor, 'shaft', 'herbs', herb, rng.int(1, 10))
  }
  if (roll <= 82) {
    const amount = rng.int(1, 5)
    return findResource(actor, 'shaft', 'wood', rng.pick(WOOD), amount)
  }
  if (roll <= 87) return findResource(actor, 'shaft', 'mithril', 'mithril', rng.int(1, 5))
  if (roll <= 90) return rest(actor, 'shaft')
  if (roll <= 95) return findGold(actor, 'shaft')
  return findPaper(actor, 'shaft', 'empty')
}
