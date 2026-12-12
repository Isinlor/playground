// Alliances (SPEC 2.9): create / invite / join / leave, every validation branch, membership limits,
// leadership hand-over, PlayerState.allianceId sync, broadcasts, notices, dirty marking, rate limiting and
// the repair of inconsistent persisted state.
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import type { C2S } from '../../shared/protocol';
import type { Alliance } from '../../shared/types';
import type { PlayerState } from '../../server/types';
import {
  ALLIANCE_ACTION_BURST, ALLIANCE_ACTION_REFILL_MS, ALLIANCE_NAME_MAX, MAX_ALLIANCE_MEMBERS,
} from '../../server/social';
import { makeTestBed, type TestBed } from './social-fixtures';

let tb: TestBed;

beforeEach(() => {
  tb = makeTestBed();
});

afterEach(() => {
  vi.restoreAllMocks();
});

function act(player: PlayerState, msg: Record<string, unknown>): void {
  tb.ctx.social.handle(player.id, msg as unknown as C2S);
}

/** allianceCreate; omitted fields default to "Iron Crows" [IRON] (an explicit undefined is sent as is). */
function create(player: PlayerState, ...fields: unknown[]): Alliance | undefined {
  const name = fields.length > 0 ? fields[0] : 'Iron Crows';
  const tag = fields.length > 1 ? fields[1] : 'IRON';
  act(player, { t: 'allianceCreate', name, tag });
  return player.allianceId ? tb.world.alliances[player.allianceId] : undefined;
}

function invite(leader: PlayerState, target: PlayerState | string): void {
  act(leader, { t: 'allianceInvite', player: typeof target === 'string' ? target : target.name });
}

function join(player: PlayerState, alliance: Alliance | string): void {
  act(player, { t: 'allianceJoin', allianceId: typeof alliance === 'string' ? alliance : alliance.id });
}

function leave(player: PlayerState): void {
  act(player, { t: 'allianceLeave' });
}

/** Invite + join in one go. */
function recruit(alliance: Alliance, ...players: PlayerState[]): void {
  const leader = tb.world.players[alliance.leader];
  for (const p of players) {
    invite(leader, p);
    join(p, alliance);
  }
}

function lastBroadcastList(): Alliance[] {
  const list = tb.hub.broadcastsOf('alliances');
  expect(list.length).toBeGreaterThan(0);
  return list[list.length - 1].alliances;
}

describe('allianceCreate', () => {
  it('founds an alliance led by its creator and tells everyone', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const alliance = create(alice);

    expect(alliance).toEqual({
      id: alice.allianceId, name: 'Iron Crows', tag: 'IRON', leader: alice.id, members: [alice.id], invites: [], createdAt: tb.now(),
    });
    expect(tb.hub.received(bob.id, 'alliances')).toEqual([{ t: 'alliances', alliances: [alliance] }]);
    expect(tb.hub.received(alice.id, 'alliances')).toHaveLength(1);
    expect(tb.hub.notices(alice.id)).toEqual([{ text: 'You founded the alliance Iron Crows [IRON].', kind: 'good' }]);
    expect(tb.markDirty).toHaveBeenCalled();
    expect(tb.markPlayerDirty).toHaveBeenCalledWith(alice.id);
    expect(tb.hub.errors(alice.id)).toEqual([]);
  });

  it('normalizes spaces in the name and upper-cases the tag', () => {
    const alice = tb.addPlayer('Alice');
    const alliance = create(alice, '  Iron   Crows ', ' iro ');
    expect(alliance?.name).toBe('Iron Crows');
    expect(alliance?.tag).toBe('IRO');
  });

  it.each([
    ['3 characters', 'Axe'],
    [`${ALLIANCE_NAME_MAX} characters`, 'A'.repeat(ALLIANCE_NAME_MAX)],
    ['digits and spaces', 'The 7 Seas'],
  ])('accepts a name of %s', (_label, name) => {
    const alice = tb.addPlayer('Alice');
    expect(create(alice, name, 'OK')?.name).toBe(name);
  });

  it.each([
    ['too short', 'Ax', 'The alliance name must be 3-24 characters long.'],
    ['too long', 'A'.repeat(ALLIANCE_NAME_MAX + 1), 'The alliance name must be 3-24 characters long.'],
    ['too short once trimmed', '   Ax   ', 'The alliance name must be 3-24 characters long.'],
    ['made of punctuation', 'Iron-Crows!', 'The alliance name may only contain letters, digits and spaces.'],
    ['using non-ASCII letters', 'Café Crew', 'The alliance name may only contain letters, digits and spaces.'],
    ['not a string', 42, 'Choose a name for your alliance.'],
    ['missing', undefined, 'Choose a name for your alliance.'],
  ])('rejects a name that is %s', (_label, name, error) => {
    const alice = tb.addPlayer('Alice');
    expect(create(alice, name, 'OK')).toBeUndefined();
    expect(tb.hub.errors(alice.id)).toEqual([error]);
    expect(tb.world.alliances).toEqual({});
    expect(tb.hub.broadcasts).toEqual([]);
    expect(tb.markDirty).not.toHaveBeenCalled();
  });

  it.each([['A'], ['ABCDE'], ['A-B'], ['  '], [''], [undefined], [1234]])('rejects the tag %s', (tag) => {
    const alice = tb.addPlayer('Alice');
    expect(create(alice, 'Iron Crows', tag)).toBeUndefined();
    expect(tb.hub.errors(alice.id)).toEqual(['The alliance tag must be 2-4 letters or digits (A-Z, 0-9).']);
    expect(alice.allianceId).toBeNull();
  });

  it('requires a unique name (ignoring case) and a unique tag', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    create(alice, 'Iron Crows', 'IRON');
    tb.reset();
    expect(create(bob, 'iron CROWS', 'NEW')).toBeUndefined();
    expect(create(bob, 'Other Name', 'iron')).toBeUndefined();
    expect(tb.hub.errors(bob.id)).toEqual(['An alliance named "Iron Crows" already exists.', 'The tag [IRON] is already taken.']);
    expect(Object.keys(tb.world.alliances)).toHaveLength(1);
    expect(tb.hub.broadcasts).toEqual([]);
  });

  it('is refused to players who already belong to an alliance', () => {
    const alice = tb.addPlayer('Alice');
    const first = create(alice, 'Iron Crows', 'IRON');
    act(alice, { t: 'allianceCreate', name: 'Second Home', tag: 'TWO' });
    expect(tb.hub.errors(alice.id)).toEqual(['You are already in an alliance. Leave it first.']);
    expect(alice.allianceId).toBe(first?.id);
    expect(Object.keys(tb.world.alliances)).toHaveLength(1);
  });

  it('voids the creator\'s pending invitations elsewhere', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const crows = create(alice, 'Iron Crows', 'IRON')!;
    invite(alice, bob);
    expect(crows.invites).toEqual([bob.id]);
    create(bob, 'Golden Owls', 'OWL');
    expect(crows.invites).toEqual([]);
    expect(lastBroadcastList().find((a) => a.id === crows.id)?.invites).toEqual([]);
  });
});

describe('allianceInvite', () => {
  it('records the invitation, tells everyone and notifies both players', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const eve = tb.addPlayer('Eve');
    const crows = create(alice)!;
    tb.reset();

    invite(alice, 'bOb');

    expect(crows.invites).toEqual([bob.id]);
    expect(bob.allianceId).toBeNull();
    expect(tb.hub.received(eve.id, 'alliances')[0].alliances[0].invites).toEqual([bob.id]);
    expect(tb.hub.notices(alice.id)).toEqual([{ text: 'Invitation sent to Bob.', kind: 'info' }]);
    expect(tb.hub.notices(bob.id)).toEqual([{
      text: 'Alice invited you to join the alliance Iron Crows [IRON]. Open the alliance window to accept.', kind: 'info',
    }]);
    expect(tb.markDirty).toHaveBeenCalled(); // persisted state changed
    expect(tb.markPlayerDirty).not.toHaveBeenCalled(); // nobody's player record changed
  });

  it('can invite offline players, who hear about it when they log in', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob', { online: false });
    const crows = create(alice)!;
    invite(alice, bob);
    expect(crows.invites).toEqual([bob.id]);
    expect(tb.hub.dropped).toEqual([]);

    tb.setOnline(bob, true);
    tb.ctx.social.sendInitial(bob.id);
    expect(tb.hub.notices(bob.id)).toEqual([{
      text: 'You have been invited to join Iron Crows [IRON]. Open the alliance window to respond.', kind: 'info',
    }]);
  });

  it('lets several alliances invite the same player', () => {
    const alice = tb.addPlayer('Alice');
    const carl = tb.addPlayer('Carl');
    const bob = tb.addPlayer('Bob');
    const crows = create(alice, 'Iron Crows', 'IRON')!;
    const owls = create(carl, 'Golden Owls', 'OWL')!;
    invite(alice, bob);
    invite(carl, bob);
    expect([crows.invites, owls.invites]).toEqual([[bob.id], [bob.id]]);
    tb.reset();
    tb.ctx.social.sendInitial(bob.id);
    expect(tb.hub.notices(bob.id)[0].text).toBe(
      'You have been invited to join Iron Crows [IRON], Golden Owls [OWL]. Open the alliance window to respond.',
    );
  });

  it('is only available to alliance leaders', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const carl = tb.addPlayer('Carl');
    invite(alice, bob);
    const crows = create(alice)!;
    recruit(crows, bob);
    tb.reset();
    invite(bob, carl);
    expect(tb.hub.errors(alice.id)).toEqual([]);
    expect(tb.hub.errors(bob.id)).toEqual(['Only the alliance leader can invite players.']);
    expect(crows.invites).toEqual([]);
    expect(tb.hub.broadcasts).toEqual([]);
  });

  it('reports invalid targets', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const carl = tb.addPlayer('Carl');
    const dave = tb.addPlayer('Dave');
    const crows = create(alice)!;
    recruit(crows, bob);
    create(carl, 'Golden Owls', 'OWL');
    invite(alice, dave);
    tb.reset();

    invite(alice, 'Zed');
    invite(alice, 'alice');
    invite(alice, bob);
    invite(alice, carl);
    invite(alice, dave);
    act(alice, { t: 'allianceInvite', player: '   ' });
    act(alice, { t: 'allianceInvite', player: 7 });
    act(alice, { t: 'allianceInvite' });

    expect(tb.hub.errors(alice.id)).toEqual([
      'There is no player named "Zed".',
      'You cannot invite yourself.',
      'Bob is already a member of your alliance.',
      'Carl is already in another alliance.',
      'Dave has already been invited.',
      'Choose a player to invite.',
      'Choose a player to invite.',
      'Choose a player to invite.',
    ]);
    expect(crows.invites).toEqual([dave.id]);
    expect(tb.hub.broadcasts).toEqual([]);
  });

  it('is refused outside an alliance', () => {
    const alice = tb.addPlayer('Alice');
    tb.addPlayer('Bob');
    invite(alice, 'Bob');
    expect(tb.hub.errors(alice.id)).toEqual(['You are not in an alliance.']);
  });

  it(`stops at ${MAX_ALLIANCE_MEMBERS} members (pending invitations do not count)`, () => {
    const players = Array.from({ length: MAX_ALLIANCE_MEMBERS + 2 }, (_, i) => tb.addPlayer(`Player${i}`));
    const [leader, ...rest] = players;
    const alliance = create(leader)!;
    // More invitations than free seats are fine...
    for (const p of rest) invite(leader, p);
    expect(alliance.invites).toHaveLength(MAX_ALLIANCE_MEMBERS + 1);
    for (const p of rest.slice(0, MAX_ALLIANCE_MEMBERS - 1)) join(p, alliance);
    expect(alliance.members).toHaveLength(MAX_ALLIANCE_MEMBERS);
    tb.reset();
    // ...but a full alliance cannot invite or admit anyone else.
    const outsider = tb.addPlayer('Outsider');
    invite(leader, outsider);
    expect(tb.hub.errors(leader.id)).toEqual([`Your alliance is full (${MAX_ALLIANCE_MEMBERS} members).`]);
    const late = rest[MAX_ALLIANCE_MEMBERS - 1];
    join(late, alliance);
    expect(tb.hub.errors(late.id)).toEqual([`Iron Crows [IRON] is full (${MAX_ALLIANCE_MEMBERS} members).`]);
    expect(alliance.members).toHaveLength(MAX_ALLIANCE_MEMBERS);
    expect(late.allianceId).toBeNull();
    expect(alliance.invites).toEqual([late.id, rest[MAX_ALLIANCE_MEMBERS].id]);

    // A seat frees up: the pending invitation works again.
    leave(rest[0]);
    join(late, alliance);
    expect(late.allianceId).toBe(alliance.id);
    expect(alliance.members).toHaveLength(MAX_ALLIANCE_MEMBERS);
  });
});

describe('allianceJoin', () => {
  it('admits an invited player, clears all their invitations and informs the members', () => {
    const alice = tb.addPlayer('Alice');
    const carl = tb.addPlayer('Carl');
    const bob = tb.addPlayer('Bob');
    const dora = tb.addPlayer('Dora');
    const crows = create(alice, 'Iron Crows', 'IRON')!;
    const owls = create(carl, 'Golden Owls', 'OWL')!;
    recruit(crows, dora);
    invite(alice, bob);
    invite(carl, bob);
    tb.reset();

    join(bob, crows);

    expect(crows.members).toEqual([alice.id, dora.id, bob.id]);
    expect(crows.invites).toEqual([]);
    expect(owls.invites).toEqual([]);
    expect(bob.allianceId).toBe(crows.id);
    expect(lastBroadcastList().map((a) => [a.tag, a.members, a.invites])).toEqual([
      ['IRON', [alice.id, dora.id, bob.id], []],
      ['OWL', [carl.id], []],
    ]);
    expect(tb.markDirty).toHaveBeenCalled(); // shared vision + ally status changed
    expect(tb.markPlayerDirty.mock.calls).toEqual([[bob.id]]);
    expect(tb.hub.notices(bob.id)).toEqual([{ text: 'You joined the alliance Iron Crows [IRON].', kind: 'good' }]);
    expect(tb.hub.notices(alice.id)).toEqual([{ text: 'Bob joined the alliance.', kind: 'good' }]);
    expect(tb.hub.notices(dora.id)).toEqual([{ text: 'Bob joined the alliance.', kind: 'good' }]);
    expect(tb.hub.notices(carl.id)).toEqual([]);
  });

  it('requires an invitation', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const crows = create(alice)!;
    tb.reset();
    join(bob, crows);
    expect(tb.hub.errors(bob.id)).toEqual(['You need an invitation to join Iron Crows [IRON].']);
    expect(crows.members).toEqual([alice.id]);
    expect(bob.allianceId).toBeNull();
    expect(tb.hub.broadcasts).toEqual([]);
  });

  it.each([['al999'], ['__proto__'], ['constructor'], ['toString'], ['hasOwnProperty'], [42], [null], [undefined]])(
    'rejects the unknown alliance id %s',
    (allianceId) => {
      const bob = tb.addPlayer('Bob');
      act(bob, { t: 'allianceJoin', allianceId });
      expect(tb.hub.errors(bob.id)).toEqual(['That alliance does not exist (any more).']);
      expect(bob.allianceId).toBeNull();
    },
  );

  it('is refused to players who already belong to an alliance', () => {
    const alice = tb.addPlayer('Alice');
    const carl = tb.addPlayer('Carl');
    const bob = tb.addPlayer('Bob');
    const crows = create(alice, 'Iron Crows', 'IRON')!;
    const owls = create(carl, 'Golden Owls', 'OWL')!;
    invite(carl, bob);
    recruit(crows, bob);
    tb.reset();
    // The Owls' invitation was voided when Bob joined the Crows.
    join(bob, owls);
    expect(tb.hub.errors(bob.id)).toEqual(['You are already in an alliance. Leave it first.']);
    expect(bob.allianceId).toBe(crows.id);
    expect(owls.members).toEqual([carl.id]);
  });

  it('fails cleanly when the alliance was disbanded after the invitation', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const crows = create(alice)!;
    invite(alice, bob);
    leave(alice);
    tb.reset();
    join(bob, crows);
    expect(tb.hub.errors(bob.id)).toEqual(['That alliance does not exist (any more).']);
    expect(bob.allianceId).toBeNull();
  });
});

describe('allianceLeave', () => {
  it('removes a member and informs the others', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const carl = tb.addPlayer('Carl');
    const crows = create(alice)!;
    recruit(crows, bob, carl);
    tb.reset();

    leave(bob);

    expect(crows.members).toEqual([alice.id, carl.id]);
    expect(crows.leader).toBe(alice.id);
    expect(bob.allianceId).toBeNull();
    expect(lastBroadcastList()[0].members).toEqual([alice.id, carl.id]);
    expect(tb.markDirty).toHaveBeenCalled();
    expect(tb.markPlayerDirty.mock.calls).toEqual([[bob.id]]);
    expect(tb.hub.notices(bob.id)).toEqual([{ text: 'You left the alliance Iron Crows [IRON].', kind: 'info' }]);
    expect(tb.hub.notices(alice.id)).toEqual([{ text: 'Bob left the alliance.', kind: 'info' }]);
    expect(tb.hub.notices(carl.id)).toEqual([{ text: 'Bob left the alliance.', kind: 'info' }]);
  });

  it('hands leadership to the longest-standing member (join order, not invitation order)', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const carl = tb.addPlayer('Carl');
    const dora = tb.addPlayer('Dora');
    const crows = create(alice)!;
    invite(alice, carl); // invited first...
    invite(alice, bob);
    join(bob, crows); // ...but Bob joined first
    join(carl, crows);
    recruit(crows, dora);
    tb.reset();

    leave(alice);

    expect(crows.leader).toBe(bob.id);
    expect(crows.members).toEqual([bob.id, carl.id, dora.id]);
    expect(tb.hub.notices(bob.id)).toEqual([
      { text: 'Alice left the alliance. You are now the leader of Iron Crows [IRON].', kind: 'info' },
    ]);
    expect(tb.hub.notices(carl.id)).toEqual([{ text: 'Alice left the alliance. Bob is the new leader.', kind: 'info' }]);
    // The new leader can invite; the old one is just a former member.
    const eve = tb.addPlayer('Eve');
    invite(bob, eve);
    expect(crows.invites).toEqual([eve.id]);
  });

  it('disbands the alliance when its last member leaves', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const crows = create(alice)!;
    invite(alice, bob);
    tb.reset();

    leave(alice);

    expect(tb.world.alliances).toEqual({});
    expect(alice.allianceId).toBeNull();
    expect(tb.hub.received(bob.id, 'alliances')).toEqual([{ t: 'alliances', alliances: [] }]);
    expect(tb.hub.notices(alice.id)).toEqual([{
      text: 'You left Iron Crows [IRON]. As its last member, the alliance has been disbanded.', kind: 'info',
    }]);
    expect(tb.markPlayerDirty).toHaveBeenCalledWith(alice.id);
    // Name and tag are free again.
    expect(create(bob, 'Iron Crows', 'IRON')?.id).not.toBe(crows.id);
  });

  it('is refused outside an alliance', () => {
    const alice = tb.addPlayer('Alice');
    leave(alice);
    expect(tb.hub.errors(alice.id)).toEqual(['You are not in an alliance.']);
    expect(tb.hub.broadcasts).toEqual([]);
  });

  it('lets a former member found or join another alliance', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const crows = create(alice)!;
    recruit(crows, bob);
    leave(bob);
    const owls = create(bob, 'Golden Owls', 'OWL')!;
    expect(bob.allianceId).toBe(owls.id);
    leave(bob);
    recruit(crows, bob);
    expect(crows.members).toEqual([alice.id, bob.id]);
  });
});

describe('the public alliance list', () => {
  it('lists every alliance, oldest first, for every player in sendInitial', () => {
    const alice = tb.addPlayer('Alice');
    const carl = tb.addPlayer('Carl');
    const eve = tb.addPlayer('Eve');
    create(alice, 'Iron Crows', 'IRON');
    tb.advance(1000);
    create(carl, 'Golden Owls', 'OWL');
    tb.reset();
    tb.ctx.social.sendInitial(eve.id);
    const list = tb.hub.received(eve.id, 'alliances')[0].alliances;
    expect(list.map((a) => [a.tag, a.leader, a.members])).toEqual([['IRON', alice.id, [alice.id]], ['OWL', carl.id, [carl.id]]]);
  });
});

describe('rate limiting', () => {
  it(`allows bursts of ${ALLIANCE_ACTION_BURST} successful changes, refilling one every ${ALLIANCE_ACTION_REFILL_MS} ms`, () => {
    const leader = tb.addPlayer('Leader');
    const targets = Array.from({ length: ALLIANCE_ACTION_BURST + 2 }, (_, i) => tb.addPlayer(`Target${i}`));
    const alliance = create(leader)!; // 1st change
    for (let i = 0; i < 5; i++) invite(leader, 'Nobody'); // failures cost nothing
    for (const t of targets.slice(0, ALLIANCE_ACTION_BURST - 1)) invite(leader, t);
    expect(alliance.invites).toHaveLength(ALLIANCE_ACTION_BURST - 1);
    tb.reset();

    invite(leader, targets[ALLIANCE_ACTION_BURST - 1]);
    expect(tb.hub.errors(leader.id)).toEqual(['You are changing alliances too often. Please wait a moment.']);
    expect(alliance.invites).toHaveLength(ALLIANCE_ACTION_BURST - 1);
    expect(tb.hub.broadcasts).toEqual([]);

    tb.advance(ALLIANCE_ACTION_REFILL_MS);
    invite(leader, targets[ALLIANCE_ACTION_BURST - 1]);
    expect(alliance.invites).toHaveLength(ALLIANCE_ACTION_BURST);
    // Other players have their own budget.
    join(targets[0], alliance);
    expect(alliance.members).toContain(targets[0].id);
  });

  it('never stops a player from leaving', () => {
    const alice = tb.addPlayer('Alice');
    for (let i = 0; i < ALLIANCE_ACTION_BURST; i++) { // every create costs one change, leaving costs nothing
      create(alice, `Short Lived ${i}`, `S${i}`);
      leave(alice);
    }
    create(alice, 'Last One', 'LAST'); // one change too many: refused
    expect(tb.hub.errors(alice.id)).toEqual(['You are changing alliances too often. Please wait a moment.']);
    expect(alice.allianceId).toBeNull();

    tb.advance(ALLIANCE_ACTION_REFILL_MS);
    const last = create(alice, 'Last One', 'LAST');
    expect(last).toBeDefined();
    leave(alice); // still allowed with an empty budget
    expect(alice.allianceId).toBeNull();
    expect(tb.world.alliances).toEqual({});
    expect(tb.hub.errors(alice.id)).toHaveLength(1);
  });
});

describe('persisted-state repair', () => {
  it('restores membership invariants on first use', () => {
    const warn = vi.spyOn(console, 'warn').mockImplementation(() => {});
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const carl = tb.addPlayer('Carl');
    const dora = tb.addPlayer('Dora');
    tb.world.alliances = {
      alA: { id: 'alA', name: 'Iron Crows', tag: 'IRON', leader: 'gone', members: ['gone', alice.id, bob.id, alice.id], invites: [bob.id, dora.id, 'gone'], createdAt: 1 },
      alB: { id: 'wrong', name: 'Golden Owls', tag: 'OWL', leader: bob.id, members: [bob.id], invites: [], createdAt: 2 },
      alC: { id: 'alC', name: 'Empty Hall', tag: 'EMP', leader: 'gone', members: ['gone'], invites: [], createdAt: 3 },
      alD: { id: 'alD', name: 42, tag: 'BAD', leader: dora.id, members: [dora.id], invites: [], createdAt: 4 } as unknown as Alliance,
    };
    alice.allianceId = 'alA';
    bob.allianceId = 'alB'; // listed by the older Crows too: the older alliance keeps him
    carl.allianceId = 'alX'; // dangling
    tb.ctx.social.sendInitial(dora.id);

    expect(tb.world.alliances).toEqual({
      alA: { id: 'alA', name: 'Iron Crows', tag: 'IRON', leader: alice.id, members: [alice.id, bob.id], invites: [dora.id], createdAt: 1 },
    });
    expect([alice.allianceId, bob.allianceId, carl.allianceId, dora.allianceId]).toEqual(['alA', 'alA', null, null]);
    expect(tb.markDirty).toHaveBeenCalled();
    expect(tb.markPlayerDirty.mock.calls.map((c) => c[0]).sort()).toEqual([bob.id, carl.id].sort());
    expect(warn).toHaveBeenCalled();
    // And the repaired state works normally.
    join(dora, 'alA');
    expect(tb.world.alliances.alA.members).toEqual([alice.id, bob.id, dora.id]);
  });

  it('never reuses the id of an existing alliance, even if the id counter was reset', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    const old = tb.addAlliance('Old Guard', 'OLD', [alice]);
    tb.world.nextId = Number(old.id.slice(2)); // ctx.newId('al') would hand out old.id again
    const fresh = create(bob, 'New Blood', 'NEW')!;
    expect(fresh.id).not.toBe(old.id);
    expect(tb.world.alliances[old.id]).toBe(old);
    expect(old.members).toEqual([alice.id]);
  });

  it('leaves a consistent world untouched', () => {
    const alice = tb.addPlayer('Alice');
    const bob = tb.addPlayer('Bob');
    tb.addAlliance('Iron Crows', 'IRON', [alice, bob]);
    const before = JSON.stringify(tb.world);
    tb.ctx.social.sendInitial(alice.id);
    expect(JSON.stringify(tb.world)).toBe(before);
    expect(tb.markDirty).not.toHaveBeenCalled();
  });
});
