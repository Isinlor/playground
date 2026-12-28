/** Publiczne funkcje modułu dla innych modułów. */
export {
  flood,
  harvestDay,
  playersWithDeposits,
  playersWithFields,
  richVein,
  shaftCollapse,
} from './events.ts'
export { addDeposit, DEPOSIT_RULES, depositsOf } from './mines.ts'
export { DEPOSITS, type Deposit } from './schema.ts'
