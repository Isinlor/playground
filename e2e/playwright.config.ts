import { defineConfig, devices } from '@playwright/test'
import { BASE_URL } from './env.ts'

/**
 * - `parallel`: testy, z których każdy tworzy własne postacie i nie rusza świata;
 * - `global` (`*.global.spec.ts`): zmieniają cały świat (resety, ustawienia), więc idą pojedynczo.
 *
 * Pełny przebieg (`pnpm e2e`) na końcu sprawdza, czy interfejs wykonał każdą akcję gry.
 */
const full = process.env.COVERAGE === 'all'

export default defineConfig({
  testDir: './tests',
  outputDir: './.results',
  fullyParallel: true,
  forbidOnly: Boolean(process.env.CI),
  retries: process.env.CI ? 1 : 0,
  workers: process.env.E2E_WORKERS ? Number(process.env.E2E_WORKERS) : undefined,
  reporter: process.env.CI ? [['github'], ['html', { open: 'never', outputFolder: '.report' }]] : [['list']],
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
    { name: 'global', testMatch: /\.global\.spec\.ts$/, workers: 1, dependencies: full ? ['parallel'] : [] },
  ],
  webServer: {
    command:
      'pnpm --filter @orodlin/web build --logLevel warn && node --import tsx prepare.ts && pnpm --filter @orodlin/server start',
    url: `${BASE_URL}/api/health`,
    timeout: 180_000,
    stdout: 'pipe',
    env: process.env as Record<string, string>,
  },
})
