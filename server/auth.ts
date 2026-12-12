// =============================================================================
// Accounts and authentication (agent: server-core).
//
//  - Passwords: crypto.scrypt (N=16384, r=8, p=1, 64-byte key) with a 16-byte random salt; verified
//    with timingSafeEqual. Logins for unknown names still run one scrypt against a dummy salt so the
//    response time does not reveal which names exist.
//  - Session tokens: 24 random bytes as hex. Only their SHA-256 digest is stored in accounts.json (a
//    leaked save file does not leak live sessions). At most MAX_TOKENS per account (oldest dropped).
//  - Names are unique case-insensitively (Account.nameLower).
// =============================================================================
import { createHash, randomBytes, scrypt, timingSafeEqual } from 'node:crypto';
import type { Account } from './types';
import { MIN_PASSWORD_LEN, NAME_RE } from '../shared/protocol';

export const SCRYPT_N = 16384;
export const SCRYPT_R = 8;
export const SCRYPT_P = 1;
export const SCRYPT_KEYLEN = 64;
export const SALT_BYTES = 16;
export const TOKEN_BYTES = 24;
export const MAX_TOKENS = 5;
/** Upper bound for password length (scrypt input stays small). */
export const MAX_PASSWORD_LEN = 128;

const SCRYPT_OPTS = { N: SCRYPT_N, r: SCRYPT_R, p: SCRYPT_P, maxmem: 64 * 1024 * 1024 };

function scryptAsync(password: string, salt: Buffer): Promise<Buffer> {
  return new Promise((resolve, reject) => {
    scrypt(password.normalize('NFC'), salt, SCRYPT_KEYLEN, SCRYPT_OPTS, (err, key) => (err ? reject(err) : resolve(key)));
  });
}

/** Hashes a password with a fresh random salt. */
export async function hashPassword(password: string): Promise<{ salt: string; hash: string }> {
  const salt = randomBytes(SALT_BYTES);
  const key = await scryptAsync(password, salt);
  return { salt: salt.toString('hex'), hash: key.toString('hex') };
}

/** Constant-time check of a password against a stored salt/hash pair. */
export async function verifyPassword(password: string, saltHex: string, hashHex: string): Promise<boolean> {
  const expected = Buffer.from(hashHex, 'hex');
  const key = await scryptAsync(password, Buffer.from(saltHex, 'hex'));
  return expected.length === key.length && timingSafeEqual(expected, key);
}

const DUMMY_SALT = randomBytes(SALT_BYTES).toString('hex');
const DUMMY_HASH = randomBytes(SCRYPT_KEYLEN).toString('hex');

/** Burns the same time as a real verification (used for unknown account names). */
export async function verifyDummy(password: string): Promise<false> {
  await verifyPassword(password, DUMMY_SALT, DUMMY_HASH).catch(() => false);
  return false;
}

/** A new random session token (hex). */
export function newToken(): string {
  return randomBytes(TOKEN_BYTES).toString('hex');
}

/** What is stored for a token: its SHA-256 digest. */
export function tokenDigest(token: string): string {
  return createHash('sha256').update(token, 'utf8').digest('hex');
}

/** Validation of registration input; returns an error message or null. */
export function validateCredentials(name: string, password: string): string | null {
  if (!NAME_RE.test(name)) return 'Names are 3-16 letters, digits or underscores';
  if (password.length < MIN_PASSWORD_LEN) return `Passwords need at least ${MIN_PASSWORD_LEN} characters`;
  if (password.length > MAX_PASSWORD_LEN) return `Passwords may have at most ${MAX_PASSWORD_LEN} characters`;
  return null;
}

/**
 * In-memory indexes over the persisted account records (by lower-case name and by token digest).
 * Every mutation calls `onChange` so the accounts file gets saved.
 */
export class AccountRegistry {
  private byNameLower = new Map<string, Account>();
  private byTokenDigest = new Map<string, Account>();

  constructor(private readonly accounts: Record<string, Account>, private readonly onChange: () => void) {
    for (const a of Object.values(accounts)) {
      this.byNameLower.set(a.nameLower, a);
      for (const t of a.tokens) this.byTokenDigest.set(t, a);
    }
  }

  byName(name: string): Account | undefined {
    return this.byNameLower.get(name.toLowerCase());
  }

  nameTaken(name: string): boolean {
    return this.byNameLower.has(name.toLowerCase());
  }

  byToken(token: string): Account | undefined {
    if (typeof token !== 'string' || token.length === 0 || token.length > 256) return undefined;
    return this.byTokenDigest.get(tokenDigest(token));
  }

  byId(id: string): Account | undefined {
    return Object.prototype.hasOwnProperty.call(this.accounts, id) ? this.accounts[id] : undefined;
  }

  /** Creates and stores a new account (the caller checked the name is free). */
  create(name: string, salt: string, hash: string, now: number): Account {
    let id: string;
    do id = `a${randomBytes(6).toString('hex')}`;
    while (Object.prototype.hasOwnProperty.call(this.accounts, id));
    const account: Account = { id, name, nameLower: name.toLowerCase(), salt, hash, tokens: [], playerId: null, createdAt: now };
    this.accounts[id] = account;
    this.byNameLower.set(account.nameLower, account);
    this.onChange();
    return account;
  }

  /** Deletes an account (used to roll back a registration that could not create a player). */
  remove(account: Account): void {
    if (this.accounts[account.id] !== account) return;
    delete this.accounts[account.id];
    if (this.byNameLower.get(account.nameLower) === account) this.byNameLower.delete(account.nameLower);
    for (const t of account.tokens) if (this.byTokenDigest.get(t) === account) this.byTokenDigest.delete(t);
    this.onChange();
  }

  /** Issues a new session token (raw value returned to the client; only the digest is stored). */
  issueToken(account: Account): string {
    const token = newToken();
    const digest = tokenDigest(token);
    account.tokens.push(digest);
    this.byTokenDigest.set(digest, account);
    while (account.tokens.length > MAX_TOKENS) {
      const old = account.tokens.shift();
      if (old !== undefined) this.byTokenDigest.delete(old);
    }
    this.onChange();
    return token;
  }

  /** Revokes one token of an account (logout). */
  revokeToken(account: Account, token: string): void {
    const digest = tokenDigest(token);
    const i = account.tokens.indexOf(digest);
    if (i >= 0) account.tokens.splice(i, 1);
    if (this.byTokenDigest.get(digest) === account) this.byTokenDigest.delete(digest);
    this.onChange();
  }

  setPlayer(account: Account, playerId: string | null): void {
    account.playerId = playerId;
    this.onChange();
  }
}
