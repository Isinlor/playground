import { defineConfig, devices } from '@playwright/test'
import { BASE_URL, PORT } from './env.ts'

/**
 * - `parallel`: testy, z których każdy tworzy własne postacie i nie rusza świata;
 * - `global` (`*.global.spec.ts`): zmieniają cały świat (resety, ustawienia), więc idą pojedynczo.
 *
 * Pełny przebieg (`pnpm e2e`, plik `all.ts`) dzieli je na części z osobnymi bazami i na końcu sprawdza,
 * czy interfejs wykonał każdą akcję gry.
 */
const serve = 'node --import tsx prepare.ts && pnpm --filter @orodlin/server start'

export default defineConfig({
  testDir: './tests',
  outputDir: `./.results/${PORT}`,
  fullyParallel: true,
  forbidOnly: Boolean(process.env.CI),
  retries: process.env.CI ? 1 : 0,
  workers: process.env.E2E_WORKERS ? Number(process.env.E2E_WORKERS) : undefined,
  reporter: process.env.CI
    ? [['github'], ['html', { open: 'never', outputFolder: `.report/${PORT}` }]]
    : [['list']],
  timeout: 25_000,
  expect: { timeout: 6_000 },
  globalTeardown: './coverage.ts',
  use: {
    ...devices['Desktop Chrome'],
    baseURL: BASE_URL,
    actionTimeout: 6_000,
    locale: 'pl-PL',
    timezoneId: 'Europe/Warsaw',
    screenshot: 'only-on-failure',
    trace: 'retain-on-failure',
  },
  projects: [
    { name: 'parallel', testIgnore: /\.global\.spec\.ts$/ },
    { name: 'global', testMatch: /\.global\.spec\.ts$/, workers: 1 },
  ],
  webServer: {
    command: process.env.E2E_PREBUILT
      ? serve
      : `pnpm --filter @orodlin/web build --logLevel warn && ${serve}`,
    url: `${BASE_URL}/api/health`,
    timeout: 180_000,
    stdout: 'pipe',
    env: process.env as Record<string, string>,
  },
})
