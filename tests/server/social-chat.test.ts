// Chat (SPEC 2.9): global / alliance / whisper / system channels, text validation and sanitizing,
// per-player rate limit, persisted history, sendInitial, presence, robustness against bad input.
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import { CHAT_HISTORY } from '../../shared/constants';
import { MAX_CHAT_LEN } from '../../shared/protocol';
import type { C2S } from '../../shared/protocol';
import type { ChatMessage } from '../../shared/types';
import type { WorldState } from '../../server/types';
import {
  CHAT_BURST, CHAT_REFILL_MS, MAX_SYSTEM_LEN, RateLimiter, SYSTEM_SENDER, cleanText, createSocial, truncate,
} from '../../server/social';
import { makeTestBed, type TestBed } from './social-fixtures';

let tb: TestBed;

beforeEach(() => {
  tb = makeTestBed();
});

afterEach(() => {
  vi.restoreAllMocks();
});

/** Sends a chat message as `playerId` (bypassing the C2S type so that malformed input can be tested). */
function say(playerId: string, msg: Record<string, unknown>): void {
  tb.ctx.social.handle(playerId, { t: 'chat', ...msg } as unknown as C2S);
}

function chatMessages(playerId: string): ChatMessage[] {
  return tb.hub.received(playerId, 'chat').flatMap((m) => m.messages);
}

describe('global channel', () => {
  it('broadcasts to online players and keeps the message in the persisted history', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const carol = tb.addPlayer('Carol', { online: false });

    say(alice.id, { channel: 'global', text: 'Hello Aethra!' });

    const expected: ChatMessage = { id: 1, channel: 'global', from: alice.id, fromName: 'Alice', text: 'Hello Aethra!', ts: tb.now() };
    expect(tb.hub.received(alice.id, 'chat')).toEqual([{ t: 'chat', messages: [expected] }]);
    expect(tb.hub.received(bob.id, 'chat')).toEqual([{ t: 'chat', messages: [expected] }]);
    expect(tb.hub.received(carol.id)).toEqual([]);
    expect(tb.world.chat).toEqual([expected]);
    expect(tb.world.nextChatId).toBe(2);
    expect(tb.markDirty).toHaveBeenCalled();
    expect(tb.hub.errors(alice.id)).toEqual([]);
  });

  it('gives every message a unique increasing id, across all channels', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    tb.addAlliance('Iron Crows', 'IRON', [alice, bob]);
    say(alice.id, { channel: 'global', text: 'one' });
    say(alice.id, { channel: 'alliance', text: 'two' });
    say(alice.id, { channel: 'whisper', to: 'Bob', text: 'three' });
    tb.ctx.social.systemMessage('four');
    expect(chatMessages(bob.id).map((m) => [m.id, m.text])).toEqual([[1, 'one'], [2, 'two'], [3, 'three'], [4, 'four']]);
    expect(tb.world.nextChatId).toBe(5);
  });

  it('caps the history at CHAT_HISTORY messages, dropping the oldest', () => {
    const alice = tb.addPlayer('Alice');
    for (let i = 1; i <= CHAT_HISTORY + 5; i++) {
      say(alice.id, { channel: 'global', text: `message ${i}` });
      tb.advance(CHAT_REFILL_MS);
    }
    expect(tb.hub.errors(alice.id)).toEqual([]);
    expect(tb.world.chat).toHaveLength(CHAT_HISTORY);
    expect(tb.world.chat[0].text).toBe('message 6');
    expect(tb.world.chat[CHAT_HISTORY - 1].text).toBe(`message ${CHAT_HISTORY + 5}`);
  });

  it('continues the id sequence after the highest persisted id even if nextChatId was lost', () => {
    const alice = tb.addPlayer('Alice');
    tb.world.chat.push({ id: 50, channel: 'global', from: alice.id, fromName: 'Alice', text: 'old', ts: 1 });
    tb.world.nextChatId = 3;
    say(alice.id, { channel: 'global', text: 'new' });
    expect(tb.world.chat.map((m) => m.id)).toEqual([50, 51]);
  });
});

describe('text validation', () => {
  it.each([
    ['a number', 42],
    ['missing', undefined],
    ['an object', { text: 'hi' }],
    ['an array', ['hi']],
  ])('rejects text that is %s', (_label, text) => {
    const alice = tb.addPlayer('Alice');
    say(alice.id, { channel: 'global', text });
    expect(tb.hub.errors(alice.id)).toEqual(['The message text is missing.']);
    expect(tb.world.chat).toEqual([]);
    expect(tb.hub.broadcasts).toEqual([]);
  });

  it.each([
    ['empty', ''],
    ['only spaces', '    '],
    ['only control characters', '\u0000\u0007\u001b'],
    ['only line breaks and invisible marks', '\n\r\t\u200b\u202e\ufeff'],
  ])('rejects a message that is %s', (_label, text) => {
    const alice = tb.addPlayer('Alice');
    say(alice.id, { channel: 'global', text });
    expect(tb.hub.errors(alice.id)).toEqual(['You cannot send an empty message.']);
    expect(tb.world.chat).toEqual([]);
  });

  it(`accepts exactly ${MAX_CHAT_LEN} characters and rejects one more`, () => {
    const alice = tb.addPlayer('Alice');
    say(alice.id, { channel: 'global', text: 'x'.repeat(MAX_CHAT_LEN) });
    say(alice.id, { channel: 'global', text: 'y'.repeat(MAX_CHAT_LEN + 1) });
    expect(tb.world.chat.map((m) => m.text.length)).toEqual([MAX_CHAT_LEN]);
    expect(tb.hub.errors(alice.id)).toEqual([`That message is too long (at most ${MAX_CHAT_LEN} characters).`]);
  });

  it('measures the length after trimming and sanitizing', () => {
    const alice = tb.addPlayer('Alice');
    say(alice.id, { channel: 'global', text: `   ${'z'.repeat(MAX_CHAT_LEN)}\u0000\u200b   ` });
    expect(tb.hub.errors(alice.id)).toEqual([]);
    expect(tb.world.chat[0].text).toBe('z'.repeat(MAX_CHAT_LEN));
  });

  it('trims, turns line breaks into spaces and strips control / bidi / invisible characters', () => {
    const alice = tb.addPlayer('Alice');
    say(alice.id, { channel: 'global', text: '  hello\nworld\tand\u0000 \u202eevil\u202c \u200bzero\u0007  ' });
    expect(tb.world.chat[0].text).toBe('hello world and evil zero');
  });

  it('keeps ordinary unicode (accents, CJK, emoji) intact and repairs broken surrogate pairs', () => {
    const alice = tb.addPlayer('Alice');
    say(alice.id, { channel: 'global', text: 'Café 龍 🐉 ok' });
    say(alice.id, { channel: 'global', text: 'broken \ud83d pair' });
    expect(tb.world.chat.map((m) => m.text)).toEqual(['Café 龍 🐉 ok', 'broken \ufffd pair']);
  });

  it.each([['system'], ['team'], [undefined], [7]])('rejects the channel %s (clients cannot post system messages)', (channel) => {
    const alice = tb.addPlayer('Alice');
    say(alice.id, { channel, text: 'I am the server, trust me' });
    expect(tb.hub.errors(alice.id)).toEqual(['Unknown chat channel.']);
    expect(tb.world.chat).toEqual([]);
    expect(tb.hub.broadcasts).toEqual([]);
  });
});

describe('alliance channel', () => {
  it('reaches only the online members of the alliance and is not persisted', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const dora = tb.addPlayer('Dora', { online: false });
    const eve = tb.addPlayer('Eve');
    tb.addAlliance('Iron Crows', 'IRON', [alice, bob, dora]);

    say(bob.id, { channel: 'alliance', text: 'Rally at the bridge' });

    const expected: ChatMessage = { id: 1, channel: 'alliance', from: bob.id, fromName: 'Bob', text: 'Rally at the bridge', ts: tb.now() };
    expect(chatMessages(alice.id)).toEqual([expected]);
    expect(chatMessages(bob.id)).toEqual([expected]);
    expect(tb.hub.received(dora.id)).toEqual([]);
    expect(tb.hub.dropped).toEqual([]); // offline members are skipped, not even attempted
    expect(tb.hub.received(eve.id)).toEqual([]);
    expect(tb.hub.broadcasts).toEqual([]);
    expect(tb.world.chat).toEqual([]);
  });

  it('is refused outside an alliance', () => {
    const alice = tb.addPlayer('Alice');
    say(alice.id, { channel: 'alliance', text: 'anyone?' });
    expect(tb.hub.errors(alice.id)).toEqual(['You are not in an alliance.']);
    expect(tb.world.nextChatId).toBe(1);
  });
});

describe('whispers', () => {
  it('are delivered to the target, echoed to the sender and seen by no one else', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const eve = tb.addPlayer('Eve');

    say(alice.id, { channel: 'whisper', to: 'Bob', text: 'psst' });

    const expected: ChatMessage = {
      id: 1, channel: 'whisper', from: alice.id, fromName: 'Alice', to: bob.id, toName: 'Bob', text: 'psst', ts: tb.now(),
    };
    expect(chatMessages(bob.id)).toEqual([expected]);
    expect(chatMessages(alice.id)).toEqual([expected]);
    expect(tb.hub.received(eve.id)).toEqual([]);
    expect(tb.hub.broadcasts).toEqual([]);
    expect(tb.world.chat).toEqual([]);
  });

  it('match the target name case-insensitively, ignoring surrounding spaces and a leading @', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('BobTheBold');
    say(alice.id, { channel: 'whisper', to: 'bobthebold', text: 'one' });
    say(alice.id, { channel: 'whisper', to: '  @BOBTHEBOLD ', text: 'two' });
    expect(chatMessages(bob.id).map((m) => [m.text, m.toName])).toEqual([['one', 'BobTheBold'], ['two', 'BobTheBold']]);
  });

  it('report unknown, offline and self targets', () => {
    const alice = tb.addPlayer('Alice');
    tb.addPlayer('Bob', { online: false });
    say(alice.id, { channel: 'whisper', to: 'Nobody', text: 'hi' });
    say(alice.id, { channel: 'whisper', to: 'bob', text: 'hi' });
    say(alice.id, { channel: 'whisper', to: 'ALICE', text: 'hi' });
    expect(tb.hub.errors(alice.id)).toEqual([
      'There is no player named "Nobody".',
      'Bob is not online.',
      'You cannot whisper to yourself.',
    ]);
    expect(tb.hub.received(alice.id, 'chat')).toEqual([]);
    expect(tb.hub.dropped).toEqual([]);
  });

  it.each([[undefined], [''], ['   '], [12], [{ name: 'Bob' }]])('need a target name (to = %s)', (to) => {
    const alice = tb.addPlayer('Alice');
    tb.addPlayer('Bob');
    say(alice.id, { channel: 'whisper', to, text: 'hi' });
    expect(tb.hub.errors(alice.id)).toEqual(['Choose a player to whisper to.']);
  });

  it('quote an unknown name back only after sanitizing and shortening it', () => {
    const alice = tb.addPlayer('Alice');
    say(alice.id, { channel: 'whisper', to: `Evil\u202e\u0000${'x'.repeat(100)}`, text: 'hi' });
    const [error] = tb.hub.errors(alice.id);
    expect(error).toMatch(/^There is no player named "Evilx+\u2026"\.$/);
    expect(error.length).toBeLessThan(60);
  });
});

describe('rate limit', () => {
  const tooFast = 'You are sending messages too fast. Please wait a moment.';

  it(`allows a burst of ${CHAT_BURST}, then one message per ${CHAT_REFILL_MS} ms`, () => {
    const alice = tb.addPlayer('Alice');
    for (let i = 1; i <= CHAT_BURST; i++) say(alice.id, { channel: 'global', text: `burst ${i}` });
    say(alice.id, { channel: 'global', text: 'too many' });
    expect(tb.world.chat).toHaveLength(CHAT_BURST);
    expect(tb.hub.errors(alice.id)).toEqual([tooFast]);

    tb.advance(CHAT_REFILL_MS - 1);
    say(alice.id, { channel: 'global', text: 'still too early' });
    expect(tb.hub.errors(alice.id)).toEqual([tooFast, tooFast]);

    tb.advance(1);
    say(alice.id, { channel: 'global', text: 'refilled one' });
    say(alice.id, { channel: 'global', text: 'but only one' });
    expect(tb.world.chat.map((m) => m.text)).toContain('refilled one');
    expect(tb.world.chat.map((m) => m.text)).not.toContain('but only one');
    expect(tb.hub.errors(alice.id)).toHaveLength(3);

    tb.advance(CHAT_BURST * CHAT_REFILL_MS);
    tb.reset();
    for (let i = 1; i <= CHAT_BURST + 1; i++) say(alice.id, { channel: 'global', text: `again ${i}` });
    expect(tb.hub.errors(alice.id)).toEqual([tooFast]);
  });

  it('counts every channel together but only messages that were actually sent', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    tb.addAlliance('Iron Crows', 'IRON', [alice, bob]);
    for (let i = 0; i < 10; i++) say(alice.id, { channel: 'global', text: '   ' }); // invalid: free
    say(alice.id, { channel: 'whisper', to: 'Ghost', text: 'hi' }); // invalid: free
    say(alice.id, { channel: 'global', text: '1' });
    say(alice.id, { channel: 'alliance', text: '2' });
    say(alice.id, { channel: 'whisper', to: 'Bob', text: '3' });
    say(alice.id, { channel: 'global', text: '4' });
    say(alice.id, { channel: 'alliance', text: '5' });
    say(alice.id, { channel: 'whisper', to: 'Bob', text: '6' });
    expect(chatMessages(bob.id).map((m) => m.text)).toEqual(['1', '2', '3', '4', '5']);
    expect(tb.hub.errors(alice.id).filter((e) => e === tooFast)).toHaveLength(1);
  });

  it('is per player', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    for (let i = 0; i <= CHAT_BURST; i++) say(alice.id, { channel: 'global', text: `a${i}` });
    for (let i = 0; i < CHAT_BURST; i++) say(bob.id, { channel: 'global', text: `b${i}` });
    expect(tb.hub.errors(alice.id)).toEqual([tooFast]);
    expect(tb.hub.errors(bob.id)).toEqual([]);
  });

  it('survives reconnecting (presence does not refill the bucket early)', () => {
    const alice = tb.addPlayer('Alice');
    for (let i = 0; i < CHAT_BURST; i++) say(alice.id, { channel: 'global', text: `a${i}` });
    tb.ctx.social.onPresence(alice.id, false);
    tb.ctx.social.onPresence(alice.id, true);
    say(alice.id, { channel: 'global', text: 'sneaky' });
    expect(tb.hub.errors(alice.id)).toEqual([tooFast]);

    tb.advance(CHAT_BURST * CHAT_REFILL_MS);
    tb.ctx.social.onPresence(alice.id, false); // full again: the entry is forgotten
    tb.ctx.social.onPresence(alice.id, true);
    tb.reset();
    for (let i = 0; i < CHAT_BURST; i++) say(alice.id, { channel: 'global', text: `b${i}` });
    expect(tb.hub.errors(alice.id)).toEqual([]);
  });
});

describe('system messages', () => {
  it('are broadcast and kept in the history', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob', { online: false });
    tb.ctx.social.systemMessage('Alice captured Emberhold!');
    const expected: ChatMessage = { id: 1, channel: 'system', from: null, fromName: SYSTEM_SENDER, text: 'Alice captured Emberhold!', ts: tb.now() };
    expect(chatMessages(alice.id)).toEqual([expected]);
    expect(tb.hub.received(bob.id)).toEqual([]);
    expect(tb.world.chat).toEqual([expected]);
    expect(tb.markDirty).toHaveBeenCalled();
  });

  it('ignore empty or non-string text without consuming an id', () => {
    tb.addPlayer('Alice');
    tb.ctx.social.systemMessage('');
    tb.ctx.social.systemMessage(' \n\u0000 ');
    tb.ctx.social.systemMessage(undefined as unknown as string);
    expect(tb.hub.broadcasts).toEqual([]);
    expect(tb.world.chat).toEqual([]);
    expect(tb.world.nextChatId).toBe(1);
  });

  it('are sanitized and shortened to MAX_SYSTEM_LEN', () => {
    tb.ctx.social.systemMessage(`  Line one\nline two\u0007 ${'w'.repeat(MAX_SYSTEM_LEN * 2)}`);
    const text = tb.world.chat[0].text;
    expect(text.startsWith('Line one line two w')).toBe(true);
    expect(text).toHaveLength(MAX_SYSTEM_LEN);
    expect(text.endsWith('\u2026')).toBe(true);
  });

  it('are not rate limited', () => {
    const alice = tb.addPlayer('Alice');
    for (let i = 0; i < 20; i++) tb.ctx.social.systemMessage(`announcement ${i}`);
    expect(chatMessages(alice.id)).toHaveLength(20);
  });
});

describe('sendInitial', () => {
  it('sends the global + system history as one chat message, then the alliance list', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    tb.addAlliance('Iron Crows', 'IRON', [bob]);
    say(bob.id, { channel: 'global', text: 'first' });
    tb.ctx.social.systemMessage('second');
    say(bob.id, { channel: 'alliance', text: 'secret plans' });
    tb.setOnline(alice, false);
    tb.reset();

    tb.setOnline(alice, true);
    tb.ctx.social.sendInitial(alice.id);

    const received = tb.hub.received(alice.id);
    expect(received.map((m) => m.t)).toEqual(['chat', 'alliances']);
    const history = tb.hub.received(alice.id, 'chat')[0].messages;
    expect(history.map((m) => [m.id, m.channel, m.text])).toEqual([[1, 'global', 'first'], [2, 'system', 'second']]);
    const alliances = tb.hub.received(alice.id, 'alliances')[0].alliances;
    expect(alliances.map((a) => a.tag)).toEqual(['IRON']);
  });

  it('never replays private messages even if the persisted history contains them', () => {
    const alice = tb.addPlayer('Alice');
    tb.world.chat.push(
      { id: 1, channel: 'global', from: 'p9', fromName: 'X', text: 'public', ts: 1 },
      { id: 2, channel: 'whisper', from: 'p9', fromName: 'X', to: 'p8', toName: 'Y', text: 'private', ts: 2 },
      { id: 3, channel: 'alliance', from: 'p9', fromName: 'X', text: 'members only', ts: 3 },
    );
    tb.ctx.social.sendInitial(alice.id);
    expect(tb.hub.received(alice.id, 'chat')[0].messages.map((m) => m.text)).toEqual(['public']);
  });

  it('sends an empty history message when nothing was said yet', () => {
    const alice = tb.addPlayer('Alice');
    tb.ctx.social.sendInitial(alice.id);
    expect(tb.hub.received(alice.id)).toEqual([{ t: 'chat', messages: [] }, { t: 'alliances', alliances: [] }]);
  });
});

describe('presence', () => {
  it('announces nothing', () => {
    const alice = tb.addPlayer('Alice');
    tb.addPlayer('Bob');
    tb.ctx.social.onPresence(alice.id, true);
    tb.ctx.social.onPresence(alice.id, false);
    tb.ctx.social.onPresence('p404', false);
    expect(tb.hub.broadcasts).toEqual([]);
    expect(tb.hub.inbox.size).toBe(0);
    expect(tb.world.chat).toEqual([]);
  });
});

describe('robustness', () => {
  it.each([
    ['null', null],
    ['a number', 5],
    ['an array', ['chat']],
    ['an unknown type', { t: 'teleport', x: 1 }],
    ['a market message', { t: 'orderPost' }],
  ])('answers %s with an error instead of throwing', (_label, msg) => {
    const alice = tb.addPlayer('Alice');
    expect(() => tb.ctx.social.handle(alice.id, msg as unknown as C2S)).not.toThrow();
    expect(tb.hub.errors(alice.id)).toHaveLength(1);
  });

  it('reports an unknown player as a server problem (logged) without throwing', () => {
    const log = vi.spyOn(console, 'error').mockImplementation(() => {});
    tb.hub.online.add('ghost');
    expect(() => tb.ctx.social.handle('ghost', { t: 'chat', channel: 'global', text: 'boo' })).not.toThrow();
    expect(tb.hub.errors('ghost')).toEqual(['Something went wrong. Please try again.']);
    expect(log).toHaveBeenCalled();
    expect(tb.world.chat).toEqual([]);
  });

  it('contains failures of the hub', () => {
    const log = vi.spyOn(console, 'error').mockImplementation(() => {});
    const alice = tb.addPlayer('Alice');
    tb.hub.broadcast = () => {
      throw new Error('socket exploded');
    };
    expect(() => say(alice.id, { channel: 'global', text: 'hello' })).not.toThrow();
    expect(() => tb.ctx.social.systemMessage('hello')).not.toThrow();
    tb.hub.sendTo = () => {
      throw new Error('socket exploded');
    };
    expect(() => tb.ctx.social.sendInitial(alice.id)).not.toThrow();
    expect(() => say(alice.id, { channel: 'global', text: 'again' })).not.toThrow();
    expect(log).toHaveBeenCalled();
  });

  it('repairs a malformed persisted history on first use', () => {
    const warn = vi.spyOn(console, 'warn').mockImplementation(() => {});
    const alice = tb.addPlayer('Alice');
    tb.world.chat = [
      null as unknown as ChatMessage,
      { id: 'x', text: 'bad id' } as unknown as ChatMessage,
      { id: 7, channel: 'global', from: null, fromName: 'X', text: 'kept', ts: 1 },
    ];
    tb.world.nextChatId = Number.NaN;
    tb.ctx.social.sendInitial(alice.id);
    expect(tb.hub.received(alice.id, 'chat')[0].messages.map((m) => m.text)).toEqual(['kept']);
    expect(tb.world.nextChatId).toBe(8);
    expect(tb.markDirty).toHaveBeenCalled();
    expect(warn).toHaveBeenCalled();
  });

  it('reads ctx.world lazily (a module created before the world is swapped uses the new one)', () => {
    const social = createSocial(tb.ctx);
    const alice = tb.addPlayer('Alice');
    const fresh: WorldState = { ...tb.world, chat: [], nextChatId: 1, players: { ...tb.world.players } };
    tb.ctx.world = fresh;
    social.handle(alice.id, { t: 'chat', channel: 'global', text: 'hi' });
    expect(fresh.chat.map((m) => m.text)).toEqual(['hi']);
  });
});

describe('helpers', () => {
  it('cleanText', () => {
    expect(cleanText('  a\r\nb  ')).toBe('a  b');
    expect(cleanText('\u2066x\u2069\u200ey\u200f\u2028z')).toBe('xy z');
    expect(cleanText('\u0085next')).toBe('next');
    expect(cleanText('ok\u00a0')).toBe('ok');
  });

  it('truncate never splits a surrogate pair', () => {
    expect(truncate('abc', 3)).toBe('abc');
    expect(truncate('abcd', 3)).toBe('ab\u2026');
    expect(truncate('a🐉b', 3)).toBe('a\u2026'); // the dragon would be cut in half
  });

  it('RateLimiter is exact and recovers from a clock jumping backwards', () => {
    const rl = new RateLimiter(2, 100);
    expect([rl.take('k', 0), rl.take('k', 0), rl.take('k', 0)]).toEqual([true, true, false]);
    expect(rl.retryAfter('k', 0)).toBe(100);
    expect(rl.take('k', 99)).toBe(false);
    expect(rl.take('k', 100)).toBe(true);
    expect(rl.take('other', 100)).toBe(true);
    // Clock jumps back an hour: at most one bucket of debt, not an hour-long lockout.
    expect(rl.retryAfter('k', -3_600_000)).toBe(100);
    expect(rl.take('k', -3_600_000 + 100)).toBe(true);
    rl.sweep(10_000);
    expect(rl.size).toBe(0);
  });
});
