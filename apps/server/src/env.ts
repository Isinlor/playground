import { existsSync } from 'node:fs'
import { z } from 'zod'

// Zmienne ustawione w środowisku mają pierwszeństwo przed plikiem `.env`.
if (process.env.NODE_ENV !== 'test' && existsSync('.env')) process.loadEnvFile('.env')

const flag = z
  .enum(['true', 'false', '1', '0'])
  .default('false')
  .transform((v) => v === 'true' || v === '1')

const schema = z.object({
  NODE_ENV: z.enum(['development', 'test', 'production']).default('development'),
  HOST: z.string().default('0.0.0.0'),
  PORT: z.coerce.number().int().default(3000),
  DATABASE_URL: z.string().default('postgres://orodlin:orodlin@localhost:5432/orodlin'),
  /** Publiczny adres gry; używany w linkach e-mail, OAuth i RSS. */
  PUBLIC_URL: z.url().default('http://localhost:5173'),
  WEB_DIST: z.string().optional(),
  UPLOAD_DIR: z.string().default('uploads'),
  /** Wyłącz, gdy resety uruchamia zewnętrzny harmonogram (`pnpm cli reset`). */
  SCHEDULER: flag.default(true),
  TZ_GAME: z.string().default('Europe/Warsaw'),
  TRUST_PROXY: flag,
  /** Punkty wejścia dla testów E2E. Nigdy nie włączaj na produkcji. */
  TEST_SUPPORT: flag,

  SMTP_URL: z.string().optional(),
  MAIL_FROM: z.string().default('Orodlin <noreply@localhost>'),
  /** Adres opiekunów gry pokazywany na stronie „Kontakt”. */
  CONTACT_EMAIL: z.email().optional(),

  GOOGLE_CLIENT_ID: z.string().optional(),
  GOOGLE_CLIENT_SECRET: z.string().optional(),
  FACEBOOK_CLIENT_ID: z.string().optional(),
  FACEBOOK_CLIENT_SECRET: z.string().optional(),
  /** Nadpisuje adresy dostawców OAuth (testy używają lokalnego dostawcy). */
  OAUTH_BASE_URL: z.url().optional(),

  RECAPTCHA_SITE_KEY: z.string().optional(),
  RECAPTCHA_SECRET: z.string().optional(),
})

export const env = schema.parse(process.env)
export type Env = typeof env

if (env.TEST_SUPPORT && env.NODE_ENV === 'production') {
  throw new Error('TEST_SUPPORT nie może być włączone na produkcji')
}
