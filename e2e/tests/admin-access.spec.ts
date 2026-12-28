import type { Permission } from '@orodlin/shared'
import { BASE_URL } from '../env.ts'
import { expect, type Session, test } from '../support/fixtures.ts'
import { PNG, RANK } from '../support/staff.ts'

const { appRouter } = await import('@orodlin/server')

interface Procedure {
  _def: { type: 'query' | 'mutation'; meta?: { can?: Permission | readonly Permission[] } }
}
/** Wszystkie narzędzia władz; strona „Start” jest dla każdego. */
const tools = Object.entries(appRouter._def.procedures as unknown as Record<string, Procedure>).filter(
  ([path]) => path.startsWith('admin.') && path !== 'admin.start',
)
const call = (session: Session, path: string, { _def: { type } }: Procedure) =>
  type === 'query'
    ? session.page.request.get(`${BASE_URL}/api/trpc/${path}`)
    : session.page.request.post(`${BASE_URL}/api/trpc/${path}`, { data: {} })

test('zwykły gracz nie użyje żadnego narzędzia władz', async ({ game }) => {
  const player = await game.play()
  expect(tools.length).toBeGreaterThan(50)
  for (const [path, procedure] of tools) {
    expect(procedure._def.meta?.can, `${path} wymaga uprawnienia`).toBeTruthy()
    const response = await call(player, path, procedure)
    expect(response.status(), path).toBe(403)
    expect(await response.text(), path).toContain('Nie masz uprawnień, by tu wejść.')
  }
  const upload = await player.page.request.post(`${BASE_URL}/api/panel/role/1/obrazek/male`, {
    multipart: { file: { name: 'a.png', mimeType: 'image/png', buffer: PNG } },
  })
  expect(upload.status()).toBe(403)
})

const PAGES = [
  'administracja',
  'ksiecia',
  'mistrza-gry',
  'sedziego',
  'karczmarza',
  'techniczny',
  'role',
  'role/1',
  'lochy',
  'grzywna',
  'blokada-poczty',
  'postac',
  'blokady',
  'konta',
  'nagrody',
  'dzienniki',
  'adresy-ip',
  'wielokrotne-konta',
  'poczta-gracza',
  'sklepy',
  'potwory',
  'slowa-zabronione',
  'rozsylka',
  'swiat',
  'zadania',
]
test('zwykły gracz nie zobaczy żadnej strony władz', async ({ game }) => {
  const player = await game.play()
  await player.goto('/miasto')
  await expect(player.page.getByRole('link', { name: /^Panel|Rangi i uprawnienia/ })).toHaveCount(0)
  for (const path of PAGES) {
    await player.goto(`/panel/${path}`)
    await expect(player.page.getByRole('alert'), path).toContainText('Nie masz uprawnień, by tu wejść.')
    await expect(player.page.locator('main').getByRole('button'), path).toHaveCount(0)
  }
})

const MENUS: { role: number; panels: string[] }[] = [
  {
    role: RANK.administrator,
    panels: [
      'Panel administracyjny',
      'Panel księcia',
      'Panel sędziego',
      'Panel karczmarza',
      'Panel Mistrza Gry',
      'Panel techniczny',
      'Rangi i uprawnienia',
    ],
  },
  { role: RANK.prince, panels: ['Panel księcia', 'Panel karczmarza'] },
  { role: RANK.gameMaster, panels: ['Panel karczmarza', 'Panel Mistrza Gry'] },
  { role: RANK.builder, panels: ['Panel techniczny', 'Rangi i uprawnienia'] },
]
for (const { role, panels } of MENUS) {
  test(`menu boczne rangi ${role} prowadzi do jej paneli, także z lochów`, async ({ game }) => {
    const official = await game.play({ roles: [role], location: 'jail' })
    await official.goto('/start')
    const links = official.page.getByRole('link', { name: /^Panel |^Rangi i uprawnienia$/ })
    await expect(links).toHaveText(panels)
    for (const panel of panels) {
      await official.page.getByRole('link', { name: panel, exact: true }).click()
      await expect(official.page.getByRole('heading', { level: 1 })).toContainText(new RegExp(panel, 'i'))
      await expect(official.page.locator('main').getByRole('alert')).toHaveCount(0)
    }
  })
}

test('panel administracyjny otwiera wszystkie swoje narzędzia', async ({ game }) => {
  const admin = await game.play({ roles: [RANK.administrator], location: 'forest' })
  await admin.goto('/panel/administracja')
  await expect(admin.page.getByText('Witaj w panelu administracyjnym. Co chcesz zrobić?')).toBeVisible()
  const links = admin.page.locator('main .cards').getByRole('link')
  const paths = new Set(
    await links.evaluateAll((all) => all.map((link) => new URL((link as HTMLAnchorElement).href).pathname)),
  )
  expect(paths.size).toBeGreaterThan(20)
  for (const path of paths) {
    await admin.goto(path)
    await expect(admin.page.getByRole('heading', { level: 1 }), path).toBeVisible()
    await expect(admin.page.getByText('Wczytywanie…'), path).toHaveCount(0)
    await expect(admin.page.getByRole('alert'), path).toHaveCount(0)
  }
})

test('panele pomijają to, czego ich gospodarzowi nie wolno', async ({ game }) => {
  const chief = await game.play({ roles: [RANK.chiefBuilder] })
  await chief.goto('/panel/administracja')
  const tools = chief.section('Opcje moderatora')
  await expect(tools.getByRole('link', { name: 'Wyczyść karczmę' })).toBeVisible()
  await expect(tools.getByRole('link', { name: 'Archiwum karczmy' })).toHaveCount(0)
  const viceroy = await game.play({ roles: [RANK.viceroy] })
  await viceroy.goto('/panel/ksiecia')
  await expect(viceroy.page.getByText('Witaj w panelu Księcia. Co chcesz zrobić?')).toBeVisible()
  await expect(viceroy.page.getByRole('link', { name: 'Zabierz złoto graczowi' })).toBeVisible()
})
