import { parseArgs } from 'node:util'
import { rules } from '@orodlin/shared'
import { migrate } from 'drizzle-orm/postgres-js/migrator'
import { createPlayer } from './core/new-player.ts'
import { grantRole } from './core/permissions.ts'
import { runReset } from './core/resets.ts'
import { seedWorld } from './core/seed.ts'
import { db, sqlClient } from './db/client.ts'

const ADMIN_ROLE = 1
const HELP = `Użycie: pnpm --filter @orodlin/server cli <polecenie>

  migrate                                      tworzy lub aktualizuje schemat bazy
  seed                                         zapełnia pustą bazę światem gry
  reset <small|main>                           wykonuje reset (gdy SCHEDULER=false)
  create-admin --name --email --password       zakłada konto z rangą Administratora`

const { positionals, values } = parseArgs({
  allowPositionals: true,
  options: { name: { type: 'string' }, email: { type: 'string' }, password: { type: 'string' } },
})
const [command, argument] = positionals

try {
  switch (command) {
    case 'migrate':
      await migrate(db, { migrationsFolder: new URL('../drizzle', import.meta.url).pathname })
      console.log('Schemat bazy jest aktualny.')
      break
    case 'seed':
      console.log(
        (await seedWorld(db)) ? 'Świat gry utworzony.' : 'Świat gry już istnieje; nic nie zmieniono.',
      )
      break
    case 'reset':
      if (argument !== 'small' && argument !== 'main') throw new Error('Podaj rodzaj resetu: small albo main')
      await runReset(argument)
      console.log('Reset wykonany.')
      break
    case 'create-admin': {
      const data = {
        name: rules.characterName.parse(values.name),
        email: rules.email.parse(values.email),
        password: rules.password.parse(values.password),
      }
      await db.transaction(async (tx) => {
        const player = await createPlayer(tx, data)
        await grantRole(tx, player.id, ADMIN_ROLE, true)
        console.log(`Utworzono administratora ${player.name} (ID ${player.id}).`)
      })
      break
    }
    default:
      console.log(HELP)
      process.exitCode = command ? 1 : 0
  }
} finally {
  await sqlClient.end()
}
