import { LODGER_MIN_ROOMS, playerTag } from '@orodlin/shared'
import { type Actor, lockPlayer } from '../../core/actor.ts'
import { fail } from '../../core/errors.ts'
import { addLog } from '../../core/log.ts'
import { homeOf, requireHome, requireOwnHome, updateHouse } from './home.ts'
import type { House } from './schema.ts'

/** Po wyprowadzce miejsce jest zajęte przez walizki aż do następnego dnia. */
const MOVED_OUT = { lodgerId: null, lodgerMovedOut: true }

export async function evict(owner: Actor, house: House, lodgerId: number): Promise<void> {
  await updateHouse(owner.tx, house, MOVED_OUT)
  await addLog(owner.tx, lodgerId, `Zostałeś wyrzucony z domu przez [b]${playerTag(owner)}[/b].`, 'house')
}

export async function addLodger(actor: Actor, playerId: number): Promise<string> {
  const house = await requireOwnHome(actor)
  if (house.rooms < LODGER_MIN_ROOMS) fail('Twój dom jest zbyt mały, aby dodać współlokatora!')
  if (house.lodgerId) fail('Masz już współlokatora!')
  if (house.lodgerMovedOut) {
    fail(
      'Twój poprzedni współlokator jeszcze pakuje walizki, a Ty już szukasz nowego? Ogarnij się, to nie dom ' +
        'publiczny! Poczekaj do jutra, wtedy możesz przyjąć następnego.',
    )
  }
  await lockPlayer(actor.tx, playerId, 'Nie ma takiego gracza!')
  const other = await homeOf(actor.tx, playerId, house.town)
  if (other) {
    fail(
      other.ownerId === playerId
        ? 'Ten gracz nie może być współlokatorem, ponieważ posiada własny dom!'
        : 'Ten gracz mieszka już w innym domu!',
    )
  }
  await updateHouse(actor.tx, house, { lodgerId: playerId })
  await addLog(
    actor.tx,
    playerId,
    `Zostałeś zaproszony do [url=/domy/moj]domu[/url] przez [b]${playerTag(actor)}[/b].`,
    'house',
  )
  return 'Dodałeś współlokatora do domu.'
}

export async function removeLodger(actor: Actor): Promise<string> {
  const house = await requireOwnHome(actor)
  if (!house.lodgerId) fail('Nie masz współlokatora!')
  await evict(actor, house, house.lodgerId)
  return 'Usunąłeś współlokatora z domu.'
}

/** Współlokator opuszcza dom z własnej woli. */
export async function leaveHouse(actor: Actor): Promise<string> {
  const house = await requireHome(actor)
  if (house.lodgerId !== actor.id) fail('To Twój dom. Możesz go najwyżej sprzedać.')
  await updateHouse(actor.tx, house, MOVED_OUT)
  return 'Opuszczasz dom.'
}
