import { mkdirSync } from 'node:fs'
import { buildApp } from './app.ts'
import { sqlClient } from './db/client.ts'
import { env } from './env.ts'
import { startScheduler } from './scheduler.ts'

mkdirSync(env.UPLOAD_DIR, { recursive: true })
const app = await buildApp()
await app.listen({ host: env.HOST, port: env.PORT })
const stopScheduler = env.SCHEDULER ? startScheduler() : () => {}

for (const signal of ['SIGINT', 'SIGTERM'] as const) {
  process.once(signal, async () => {
    stopScheduler()
    await app.close()
    await sqlClient.end({ timeout: 5 })
    process.exit(0)
  })
}
