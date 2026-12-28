import { type OutgoingMail, sendMail } from '../../core/mailer.ts'

/**
 * Rozsyła listy po kolei, w tle: nadawca ani reset nie czekają na serwer pocztowy, a błąd
 * jednego adresu nie zatrzymuje pozostałych.
 */
export function deliver(letters: readonly OutgoingMail[]): void {
  void (async () => {
    for (const letter of letters) {
      await sendMail(letter).catch((error: unknown) => {
        console.error(`Nie udało się wysłać listu „${letter.subject}”:`, error)
      })
    }
  })()
}
