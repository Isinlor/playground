import { defineConfig } from 'vitest/config'

// Testy jednostkowe czystych reguł gry. Testy w przeglądarce leżą w e2e/ i uruchamia je Playwright.
export default defineConfig({ test: { include: ['{apps,packages}/**/src/**/*.test.ts'] } })
