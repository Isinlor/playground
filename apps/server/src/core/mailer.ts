import { createTransport, type Transporter } from 'nodemailer'
import { env } from '../env.ts'

export interface OutgoingMail {
  to: string
  subject: string
  text: string
}

let transport: Transporter | undefined
/** Listy wysłane w trybie testowym; testy odczytują z nich linki aktywacyjne. */
export const testOutbox: OutgoingMail[] = []

/**
 * Wysyła list. Bez SMTP_URL treść trafia do logu serwera, żeby lokalna instalacja
 * działała bez konfigurowania poczty.
 */
export async function sendMail(mail: OutgoingMail): Promise<void> {
  if (env.TEST_SUPPORT) {
    testOutbox.push(mail)
    return
  }
  if (!env.SMTP_URL) {
    console.info(`[poczta] do: ${mail.to}, temat: ${mail.subject}\n${mail.text}`)
    return
  }
  transport ??= createTransport(env.SMTP_URL)
  await transport.sendMail({ from: env.MAIL_FROM, ...mail })
}
