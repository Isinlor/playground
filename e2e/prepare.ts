/** Tworzy od zera bazę testową: schemat, świat gry i ustawienia ułatwiające testy. */
import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { ADMIN_DATABASE_URL, DATABASE_NAME, SERVER_ENV } from './env.ts'

const { createDb } = await import('@orodlin/server/db/client')
const { seedWorld } = await import('@orodlin/server/core/seed')
const { setSetting } = await import('@orodlin/server/core/settings')

const admin = createDb(ADMIN_DATABASE_URL, { max: 1 })
await admin.sql.unsafe(`drop database if exists ${DATABASE_NAME} with (force)`)
await admin.sql.unsafe(`create database ${DATABASE_NAME}`)
await admin.sql.end()

const server = new URL('../apps/server/', import.meta.url).pathname
const run = (command: string, ...args: string[]) =>
  execFileSync(command, args, {
    cwd: server,
    env: { ...process.env, ...SERVER_ENV },
    stdio: ['ignore', 'ignore', 'inherit'],
  })
if (existsSync(`${server}drizzle/meta`)) run('node', '--import', 'tsx', 'src/cli.ts', 'migrate')
else run('npx', 'drizzle-kit', 'push', '--force')

const { sql, db } = createDb(SERVER_ENV.DATABASE_URL, { max: 1 })
await seedWorld(db)
// Testy trzymają naraz więcej postaci, niż gra normalnie wpuszcza.
await setSetting(db, 'maxOnline', 1_000_000)
await sql.end()
const { sqlClient } = await import('@orodlin/server/db/client')
await sqlClient.end()
