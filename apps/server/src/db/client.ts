import { drizzle } from 'drizzle-orm/postgres-js'
import postgres from 'postgres'
import { env } from '../env.ts'
import * as schema from './schema.ts'

export function createDb(url: string, options: { max?: number } = {}) {
  const sql = postgres(url, { max: options.max ?? 20, onnotice: () => {} })
  return { sql, db: drizzle(sql, { schema, casing: 'snake_case' }) }
}

const client = createDb(env.DATABASE_URL)
export const sqlClient = client.sql
export const db = client.db

export type Db = typeof db
export type Tx = Parameters<Parameters<Db['transaction']>[0]>[0]
/** Funkcje przyjmujące `Executor` działają i w transakcji, i poza nią. */
export type Executor = Db | Tx
