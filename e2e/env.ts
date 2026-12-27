/**
 * Konfiguracja środowiska testów. Importowana przed kodem serwera, bo ten czyta
 * zmienne środowiskowe przy starcie. Osobny `E2E_PORT` daje osobną bazę danych,
 * więc kilka przebiegów może działać obok siebie.
 */
export const PORT = Number(process.env.E2E_PORT ?? 4310)
export const BASE_URL = `http://localhost:${PORT}`
export const ADMIN_DATABASE_URL =
  process.env.E2E_ADMIN_DATABASE_URL ?? 'postgres://orodlin:orodlin@localhost:5432/postgres'
export const DATABASE_NAME = `orodlin_e2e_${PORT}`

const database = new URL(ADMIN_DATABASE_URL)
database.pathname = `/${DATABASE_NAME}`

export const SERVER_ENV = {
  NODE_ENV: 'test',
  PORT: String(PORT),
  DATABASE_URL: database.toString(),
  PUBLIC_URL: BASE_URL,
  UPLOAD_DIR: new URL(`./.uploads/${PORT}`, import.meta.url).pathname,
  SCHEDULER: 'false',
  TRUST_PROXY: 'true',
  TEST_SUPPORT: 'true',
  GOOGLE_CLIENT_ID: 'test-google',
  GOOGLE_CLIENT_SECRET: 'test-google',
  FACEBOOK_CLIENT_ID: 'test-facebook',
  FACEBOOK_CLIENT_SECRET: 'test-facebook',
  OAUTH_BASE_URL: `${BASE_URL}/__test/oauth`,
}
Object.assign(process.env, SERVER_ENV)
