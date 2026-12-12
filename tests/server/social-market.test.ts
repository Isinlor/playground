// Trading post (SPEC 2.9): posting with escrow, accepting (also with the seller offline), cancelling,
// expiry with refund, every validation branch, broadcasts / notices / dirty marking, rate limiting,
// resource conservation over random operation sequences, and robustness against bad input and data.
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import { MAX_OPEN_ORDERS, ORDER_TTL_MS } from '../../shared/constants';
import type { C2S } from '../../shared/protocol';
import { Rng } from '../../shared/rng';
import { RESOURCE_IDS } from '../../shared/types';
import type { ResourceId, Resources, TradeOrder } from '../../shared/types';
import type { PlayerState } from '../../server/types';
import { MAX_ORDER_AMOUNT, TRADE_POST_BURST, TRADE_POST_REFILL_MS, removeOrdersOf } from '../../server/market';
import { makeTestBed, type TestBed } from './social-fixtures';

let tb: TestBed;

beforeEach(() => {
  tb = makeTestBed();
});

afterEach(() => {
  vi.restoreAllMocks();
});

function act(player: PlayerState, msg: Record<string, unknown>): void {
  tb.ctx.market.handle(player.id, msg as unknown as C2S);
}

function post(player: PlayerState, give: unknown, giveAmount: unknown, want: unknown, wantAmount: unknown): TradeOrder | undefined {
  const before = new Set(Object.keys(tb.world.orders));
  act(player, { t: 'orderPost', give, giveAmount, want, wantAmount });
  const created = Object.keys(tb.world.orders).filter((id) => !before.has(id));
  return created.length === 1 ? tb.world.orders[created[0]] : undefined;
}

function accept(player: PlayerState, orderId: unknown): void {
  act(player, { t: 'orderAccept', orderId });
}

function cancel(player: PlayerState, orderId: unknown): void {
  act(player, { t: 'orderCancel', orderId });
}

function res(r: Partial<Resources>): Resources {
  return { gold: 0, wood: 0, ore: 0, aether: 0, moonstone: 0, ...r };
}

describe('orderPost', () => {
  it('escrows the offered resources and broadcasts the open orders', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ wood: 20, gold: 100 }) });
    const bob = tb.addPlayer('Bob');

    const order = post(alice, 'wood', 10, 'gold', 1500);

    expect(order).toEqual({
      id: order?.id, seller: alice.id, sellerName: 'Alice',
      give: { res: 'wood', amount: 10 }, want: { res: 'gold', amount: 1500 }, createdAt: tb.now(),
    });
    expect(alice.resources).toEqual(res({ wood: 10, gold: 100 }));
    expect(tb.hub.received(bob.id, 'orders')).toEqual([{ t: 'orders', orders: [order] }]);
    expect(tb.hub.received(alice.id, 'orders')).toEqual([{ t: 'orders', orders: [order] }]);
    expect(tb.markDirty).toHaveBeenCalled();
    expect(tb.markPlayerDirty.mock.calls).toEqual([[alice.id]]);
    expect(tb.hub.notices(alice.id)).toEqual([{
      text: 'Order posted: 10 Wood for 1,500 Gold. The 10 Wood are held until it is filled, cancelled or expires.', kind: 'good',
    }]);
    expect(tb.hub.errors(alice.id)).toEqual([]);
  });

  it(`accepts amounts from 1 to ${MAX_ORDER_AMOUNT}`, () => {
    const alice = tb.addPlayer('Alice', { resources: res({ gold: MAX_ORDER_AMOUNT, ore: 1 }) });
    expect(post(alice, 'gold', MAX_ORDER_AMOUNT, 'moonstone', 1)).toBeDefined();
    expect(post(alice, 'ore', 1, 'aether', MAX_ORDER_AMOUNT)).toBeDefined();
    expect(alice.resources).toEqual(res({}));
  });

  it.each([['diamonds'], ['constructor'], ['__proto__'], ['Gold'], [3], [null], [undefined]])('rejects the resource %s', (bad) => {
    const alice = tb.addPlayer('Alice');
    post(alice, bad, 1, 'gold', 1);
    post(alice, 'wood', 1, bad, 1);
    expect(tb.hub.errors(alice.id)).toEqual(['Unknown resource.', 'Unknown resource.']);
    expect(tb.world.orders).toEqual({});
  });

  it('rejects trading a resource for itself', () => {
    const alice = tb.addPlayer('Alice');
    post(alice, 'gold', 10, 'gold', 20);
    expect(tb.hub.errors(alice.id)).toEqual(['An order must trade two different resources.']);
  });

  it.each([
    ['zero', 0], ['negative', -5], ['fractional', 1.5], ['NaN', Number.NaN], ['infinite', Number.POSITIVE_INFINITY],
    ['a numeric string', '10'], ['too large', MAX_ORDER_AMOUNT + 1], ['huge', 2 ** 60], ['null', null], ['missing', undefined],
  ])('rejects an amount that is %s', (_label, amount) => {
    const alice = tb.addPlayer('Alice', { resources: res({ gold: 10 * MAX_ORDER_AMOUNT, wood: 10 * MAX_ORDER_AMOUNT }) });
    const before = { ...alice.resources };
    post(alice, 'gold', amount, 'wood', 10);
    post(alice, 'gold', 10, 'wood', amount);
    expect(tb.hub.errors(alice.id)).toEqual([
      'The amount offered must be a whole number from 1 to 1,000,000.',
      'The amount wanted must be a whole number from 1 to 1,000,000.',
    ]);
    expect(alice.resources).toEqual(before);
    expect(tb.world.orders).toEqual({});
    expect(tb.hub.broadcasts).toEqual([]);
    expect(tb.markDirty).not.toHaveBeenCalled();
  });

  it('requires the seller to own what they offer', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ ore: 4 }) });
    post(alice, 'ore', 5, 'gold', 100);
    expect(tb.hub.errors(alice.id)).toEqual(['Not enough Ore: you have 4, the order needs 5.']);
    expect(alice.resources.ore).toBe(4);
    expect(post(alice, 'ore', 4, 'gold', 100)).toBeDefined();
    expect(alice.resources.ore).toBe(0);
  });

  it(`allows at most ${MAX_OPEN_ORDERS} open orders per player`, () => {
    const alice = tb.addPlayer('Alice', { resources: res({ gold: 1000 }) });
    const bob = tb.addPlayer('Bob', { resources: res({ gold: 1000 }) });
    const orders = Array.from({ length: MAX_OPEN_ORDERS }, () => post(alice, 'gold', 1, 'wood', 1)!);
    expect(post(alice, 'gold', 1, 'wood', 1)).toBeUndefined();
    expect(tb.hub.errors(alice.id)).toEqual([`You already have ${MAX_OPEN_ORDERS} open orders (the maximum).`]);
    expect(alice.resources.gold).toBe(1000 - MAX_OPEN_ORDERS);
    expect(post(bob, 'gold', 1, 'wood', 1)).toBeDefined(); // the limit is per player
    cancel(alice, orders[0].id);
    expect(post(alice, 'gold', 1, 'wood', 1)).toBeDefined();
  });
});

describe('orderAccept', () => {
  it('settles the trade atomically: buyer pays and receives, seller is credited', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ wood: 20 }) });
    const bob = tb.addPlayer('Bob', { resources: res({ gold: 2000, wood: 1 }) });
    const eve = tb.addPlayer('Eve');
    const order = post(alice, 'wood', 10, 'gold', 1500)!;
    tb.reset();

    accept(bob, order.id);

    expect(bob.resources).toEqual(res({ gold: 500, wood: 11 }));
    expect(alice.resources).toEqual(res({ wood: 10, gold: 1500 }));
    expect(tb.world.orders).toEqual({});
    expect(tb.hub.received(eve.id, 'orders')).toEqual([{ t: 'orders', orders: [] }]);
    expect(tb.markDirty).toHaveBeenCalled();
    expect(tb.markPlayerDirty.mock.calls.map((c) => c[0]).sort()).toEqual([alice.id, bob.id]);
    expect(tb.hub.notices(bob.id)).toEqual([{ text: 'Trade complete: you bought 10 Wood from Alice for 1,500 Gold.', kind: 'good' }]);
    expect(tb.hub.notices(alice.id)).toEqual([{ text: 'Bob accepted your order: you sold 10 Wood for 1,500 Gold.', kind: 'good' }]);
  });

  it('works while the seller is offline', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ aether: 3 }) });
    const bob = tb.addPlayer('Bob', { resources: res({ ore: 50 }) });
    const order = post(alice, 'aether', 3, 'ore', 12)!;
    tb.setOnline(alice, false);
    tb.reset();

    accept(bob, order.id);

    expect(alice.resources).toEqual(res({ ore: 12 }));
    expect(bob.resources).toEqual(res({ ore: 38, aether: 3 }));
    expect(tb.markPlayerDirty).toHaveBeenCalledWith(alice.id); // pushed when she is back
    expect(tb.hub.received(alice.id)).toEqual([]);
    expect(tb.hub.dropped).toEqual([]);
    expect(tb.hub.errors(bob.id)).toEqual([]);
  });

  it('cannot be done twice (the second buyer gets an error and pays nothing)', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ moonstone: 2 }) });
    const bob = tb.addPlayer('Bob', { resources: res({ gold: 900 }) });
    const carol = tb.addPlayer('Carol', { resources: res({ gold: 900 }) });
    const order = post(alice, 'moonstone', 2, 'gold', 600)!;
    accept(bob, order.id);
    accept(carol, order.id);
    expect(tb.hub.errors(carol.id)).toEqual(['That order is no longer available.']);
    expect(carol.resources).toEqual(res({ gold: 900 }));
    expect(bob.resources).toEqual(res({ gold: 300, moonstone: 2 }));
    expect(alice.resources).toEqual(res({ gold: 600 }));
  });

  it('refuses your own order', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ wood: 5, gold: 5000 }) });
    const order = post(alice, 'wood', 5, 'gold', 100)!;
    tb.reset();
    accept(alice, order.id);
    expect(tb.hub.errors(alice.id)).toEqual(['You cannot accept your own order.']);
    expect(alice.resources).toEqual(res({ gold: 5000 }));
    expect(tb.world.orders[order.id]).toBeDefined();
    expect(tb.hub.broadcasts).toEqual([]);
  });

  it('requires the buyer to afford the price', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ wood: 5 }) });
    const bob = tb.addPlayer('Bob', { resources: res({ gold: 99 }) });
    const order = post(alice, 'wood', 5, 'gold', 100)!;
    tb.reset();
    accept(bob, order.id);
    expect(tb.hub.errors(bob.id)).toEqual(['You need 100 Gold to accept this order (you have 99).']);
    expect(bob.resources).toEqual(res({ gold: 99 }));
    expect(alice.resources).toEqual(res({}));
    expect(tb.world.orders[order.id]).toBeDefined();
    expect(tb.markPlayerDirty).not.toHaveBeenCalled();
  });

  it.each([['ord999'], ['__proto__'], ['constructor'], ['toString'], [12], [null], [undefined], [{ id: 'x' }]])(
    'reports the unknown order id %s',
    (orderId) => {
      const bob = tb.addPlayer('Bob');
      accept(bob, orderId);
      expect(tb.hub.errors(bob.id)).toEqual(['That order is no longer available.']);
    },
  );
});

describe('orderCancel', () => {
  it('refunds the escrow to the seller', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ gold: 5000 }) });
    const bob = tb.addPlayer('Bob');
    const order = post(alice, 'gold', 4321, 'ore', 7)!;
    expect(alice.resources.gold).toBe(679);
    tb.reset();

    cancel(alice, order.id);

    expect(alice.resources).toEqual(res({ gold: 5000 }));
    expect(tb.world.orders).toEqual({});
    expect(tb.hub.received(bob.id, 'orders')).toEqual([{ t: 'orders', orders: [] }]);
    expect(tb.markPlayerDirty.mock.calls).toEqual([[alice.id]]);
    expect(tb.hub.notices(alice.id)).toEqual([{ text: 'Order cancelled: 4,321 Gold returned to your treasury.', kind: 'info' }]);
  });

  it('only works on your own orders', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ gold: 50 }) });
    const bob = tb.addPlayer('Bob', { resources: res({ gold: 50 }) });
    const order = post(alice, 'gold', 50, 'wood', 1)!;
    tb.reset();
    cancel(bob, order.id);
    expect(tb.hub.errors(bob.id)).toEqual(['You can only cancel your own orders.']);
    expect(tb.world.orders[order.id]).toBeDefined();
    expect([alice.resources.gold, bob.resources.gold]).toEqual([0, 50]);
    expect(tb.hub.broadcasts).toEqual([]);
  });

  it('reports orders that are gone', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ gold: 50 }) });
    const bob = tb.addPlayer('Bob', { resources: res({ wood: 1 }) });
    const order = post(alice, 'gold', 50, 'wood', 1)!;
    accept(bob, order.id);
    cancel(alice, order.id);
    cancel(alice, 'nope');
    expect(tb.hub.errors(alice.id)).toEqual(['That order is no longer available.', 'That order is no longer available.']);
    expect(alice.resources).toEqual(res({ wood: 1 }));
  });
});

describe('expiry', () => {
  it(`refunds orders once ${ORDER_TTL_MS} ms have passed`, () => {
    const alice = tb.addPlayer('Alice', { resources: res({ wood: 30 }) });
    const bob = tb.addPlayer('Bob');
    const order = post(alice, 'wood', 30, 'gold', 3000)!;
    tb.reset();

    tb.ctx.market.tick(order.createdAt + ORDER_TTL_MS - 1);
    expect(tb.world.orders[order.id]).toBeDefined();
    expect(tb.hub.broadcasts).toEqual([]);

    tb.ctx.market.tick(order.createdAt + ORDER_TTL_MS);
    expect(tb.world.orders).toEqual({});
    expect(alice.resources).toEqual(res({ wood: 30 }));
    expect(tb.hub.received(bob.id, 'orders')).toEqual([{ t: 'orders', orders: [] }]);
    expect(tb.markDirty).toHaveBeenCalled();
    expect(tb.markPlayerDirty.mock.calls).toEqual([[alice.id]]);
    expect(tb.hub.notices(alice.id)).toEqual([{
      text: 'Your order 30 Wood for 3,000 Gold expired: 30 Wood returned to your treasury.', kind: 'info',
    }]);
  });

  it('expires several orders (online and offline sellers) with a single broadcast and keeps fresh ones', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ gold: 100 }) });
    const bob = tb.addPlayer('Bob', { resources: res({ ore: 10 }) });
    const carol = tb.addPlayer('Carol', { resources: res({ wood: 10 }) });
    post(alice, 'gold', 100, 'wood', 1);
    post(bob, 'ore', 10, 'wood', 1);
    tb.advance(60_000);
    const fresh = post(carol, 'wood', 10, 'ore', 1)!;
    tb.setOnline(bob, false);
    tb.reset();

    tb.ctx.market.tick(tb.now() - 60_000 + ORDER_TTL_MS);

    expect(Object.keys(tb.world.orders)).toEqual([fresh.id]);
    expect(alice.resources).toEqual(res({ gold: 100 }));
    expect(bob.resources).toEqual(res({ ore: 10 }));
    expect(tb.hub.broadcastsOf('orders')).toEqual([{ t: 'orders', orders: [fresh] }]);
    expect(tb.hub.notices(alice.id)).toHaveLength(1);
    expect(tb.hub.received(bob.id)).toEqual([]);
    expect(tb.hub.notices(carol.id)).toEqual([]);
    expect(tb.markPlayerDirty.mock.calls.map((c) => c[0]).sort()).toEqual([alice.id, bob.id]);

    tb.reset();
    tb.ctx.market.tick(tb.now() - 60_000 + ORDER_TTL_MS + 1000);
    expect(tb.hub.broadcasts).toEqual([]); // nothing changed, nothing sent
  });

  it('ignores a non-finite tick time', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ gold: 1 }) });
    post(alice, 'gold', 1, 'wood', 1);
    tb.ctx.market.tick(Number.NaN);
    tb.ctx.market.tick(Number.POSITIVE_INFINITY);
    expect(Object.keys(tb.world.orders)).toHaveLength(1);
  });
});

describe('sendInitial', () => {
  it('sends every open order, oldest first', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ gold: 10, ore: 10 }) });
    const bob = tb.addPlayer('Bob', { resources: res({ wood: 10 }) });
    const eve = tb.addPlayer('Eve');
    const first = post(alice, 'gold', 10, 'wood', 1)!;
    tb.advance(5);
    const second = post(bob, 'wood', 10, 'gold', 1)!;
    tb.advance(5);
    const third = post(alice, 'ore', 10, 'aether', 2)!;
    tb.reset();
    tb.ctx.market.sendInitial(eve.id);
    expect(tb.hub.received(eve.id)).toEqual([{ t: 'orders', orders: [first, second, third] }]);
  });
});

describe('rate limiting', () => {
  it(`allows bursts of ${TRADE_POST_BURST} successful posts, refilling one every ${TRADE_POST_REFILL_MS} ms`, () => {
    const alice = tb.addPlayer('Alice', { resources: res({ gold: 1000 }) });
    const bob = tb.addPlayer('Bob', { resources: res({ wood: 1000 }) });
    for (let i = 0; i < 5; i++) post(alice, 'gold', 0, 'wood', 1); // failures cost nothing
    const ids: string[] = [];
    for (let i = 0; i < MAX_OPEN_ORDERS; i++) ids.push(post(alice, 'gold', 1, 'wood', 1)!.id);
    const extra = TRADE_POST_BURST - MAX_OPEN_ORDERS;
    for (const id of ids.slice(0, extra + 1)) cancel(alice, id);
    for (let i = 0; i < extra; i++) expect(post(alice, 'gold', 1, 'wood', 1)).toBeDefined();
    tb.reset();

    expect(post(alice, 'gold', 1, 'wood', 1)).toBeUndefined();
    expect(tb.hub.errors(alice.id)).toEqual(['You are posting orders too quickly. Please wait a moment.']);
    expect(tb.hub.broadcasts).toEqual([]);

    // Cancelling and accepting are never limited.
    const open = Object.values(tb.world.orders).filter((o) => o.seller === alice.id);
    cancel(alice, open[0].id);
    accept(bob, open[1].id);
    expect(tb.hub.errors(alice.id)).toHaveLength(1);
    expect(tb.hub.errors(bob.id)).toEqual([]);

    tb.advance(TRADE_POST_REFILL_MS);
    expect(post(alice, 'gold', 1, 'wood', 1)).toBeDefined();
  });
});

describe('resource conservation', () => {
  function totals(players: PlayerState[]): Resources {
    const sum = res({});
    for (const p of players) for (const r of RESOURCE_IDS) sum[r] += p.resources[r];
    for (const o of Object.values(tb.world.orders)) sum[o.give.res] += o.give.amount; // escrow
    return sum;
  }

  it('holds over random sequences of posts, accepts, cancels and expiries', () => {
    const rng = new Rng(20261212);
    const players = ['Alice', 'Bob', 'Carol', 'Dave'].map((n) => tb.addPlayer(n, {
      resources: res({ gold: 5000, wood: 40, ore: 40, aether: 10, moonstone: 10 }),
    }));
    tb.setOnline(players[3], false);
    const initial = totals(players);
    const done = { post: 0, accept: 0, cancel: 0, expire: 0 };
    for (let step = 0; step < 2000; step++) {
      const actor = rng.pick(players);
      const roll = rng.next();
      const open = Object.values(tb.world.orders);
      const before = open.length;
      let kind: keyof typeof done;
      if (roll < 0.4 || open.length === 0) {
        kind = 'post';
        const give: ResourceId = rng.pick(RESOURCE_IDS);
        const want: ResourceId = rng.pick(RESOURCE_IDS);
        post(actor, give, rng.int(1, give === 'gold' ? 3000 : 30), want, rng.int(1, want === 'gold' ? 3000 : 30));
      } else if (roll < 0.7) {
        kind = 'accept';
        accept(actor, rng.pick(open).id);
      } else if (roll < 0.9) {
        kind = 'cancel';
        cancel(actor, rng.pick(open).id);
      } else {
        kind = 'expire';
        tb.ctx.market.tick(tb.now() + rng.int(0, 2) * ORDER_TTL_MS);
      }
      const after = Object.keys(tb.world.orders).length;
      if (kind === 'post' ? after > before : after < before) done[kind]++;
      tb.advance(rng.int(0, 400));
      expect(totals(players)).toEqual(initial);
      for (const p of players) for (const r of RESOURCE_IDS) expect(p.resources[r]).toBeGreaterThanOrEqual(0);
    }
    // The sequence really exercised every operation (not just validation failures).
    expect(done.post).toBeGreaterThan(200);
    expect(done.accept).toBeGreaterThan(50);
    expect(done.cancel).toBeGreaterThan(30);
    expect(done.expire).toBeGreaterThan(20);
  });
});

describe('orders changed outside the market', () => {
  it('removeOrdersOf drops (and optionally refunds) a player\'s orders; the next tick re-broadcasts once', () => {
    const alice = tb.addPlayer('Alice', { resources: res({ gold: 300 }) });
    const bob = tb.addPlayer('Bob', { resources: res({ wood: 5 }) });
    post(alice, 'gold', 100, 'wood', 1);
    post(alice, 'gold', 200, 'ore', 1);
    const kept = post(bob, 'wood', 5, 'gold', 50)!;
    tb.reset();

    expect(removeOrdersOf(tb.ctx, alice.id, true)).toBe(2);
    expect(alice.resources.gold).toBe(300);
    expect(removeOrdersOf(tb.ctx, bob.id, false)).toBe(1);
    expect(bob.resources.wood).toBe(0);
    expect(tb.hub.broadcasts).toEqual([]);

    tb.ctx.market.tick(tb.now());
    expect(tb.hub.broadcastsOf('orders')).toEqual([{ t: 'orders', orders: [] }]);
    tb.ctx.market.tick(tb.now() + 250);
    expect(tb.hub.broadcastsOf('orders')).toHaveLength(1);
    expect(kept.id in tb.world.orders).toBe(false);
  });
});

describe('robustness', () => {
  it.each([['null', null], ['a string', 'orderPost'], ['an unknown type', { t: 'orderSteal' }], ['a chat message', { t: 'chat' }]])(
    'answers %s with an error instead of throwing',
    (_label, msg) => {
      const alice = tb.addPlayer('Alice');
      expect(() => tb.ctx.market.handle(alice.id, msg as unknown as C2S)).not.toThrow();
      expect(tb.hub.errors(alice.id)).toHaveLength(1);
    },
  );

  it('reports an unknown player as a server problem (logged) without throwing', () => {
    const log = vi.spyOn(console, 'error').mockImplementation(() => {});
    tb.hub.online.add('ghost');
    expect(() => tb.ctx.market.handle('ghost', { t: 'orderPost', give: 'gold', giveAmount: 1, want: 'wood', wantAmount: 1 })).not.toThrow();
    expect(tb.hub.errors('ghost')).toEqual(['Something went wrong. Please try again.']);
    expect(log).toHaveBeenCalled();
  });

  it('drops malformed persisted orders on first use, refunding escrow where possible', () => {
    const warn = vi.spyOn(console, 'warn').mockImplementation(() => {});
    const alice = tb.addPlayer('Alice', { resources: res({}) });
    const good: TradeOrder = {
      id: 'ord1', seller: alice.id, sellerName: 'Alice', give: { res: 'ore', amount: 3 }, want: { res: 'gold', amount: 9 }, createdAt: tb.now(),
    };
    tb.world.orders = {
      ord1: good,
      ord2: { ...good, id: 'ord2', give: { res: 'wood', amount: 4 }, want: { res: 'wood', amount: 4 } }, // same resource
      ord3: { ...good, id: 'ord3', seller: 'gone' }, // seller missing: nothing to refund
      ord4: { ...good, id: 'ord4', createdAt: Number.NaN, give: { res: 'aether', amount: 2 } },
      ord5: null as unknown as TradeOrder,
      ord6: { ...good, id: 'wrong-id', give: { res: 'moonstone', amount: 1 } }, // fixable
    };
    tb.ctx.market.sendInitial(alice.id);

    const sent = tb.hub.received(alice.id, 'orders')[0].orders;
    expect(sent.map((o) => o.id)).toEqual(['ord1', 'ord6']);
    expect(alice.resources).toEqual(res({ wood: 4, aether: 2 }));
    expect(tb.markDirty).toHaveBeenCalled();
    expect(tb.markPlayerDirty).toHaveBeenCalledWith(alice.id);
    expect(warn).toHaveBeenCalledTimes(4);
  });

  it('contains failures of the hub (state stays consistent)', () => {
    const log = vi.spyOn(console, 'error').mockImplementation(() => {});
    const alice = tb.addPlayer('Alice', { resources: res({ gold: 10 }) });
    tb.hub.broadcast = () => {
      throw new Error('socket exploded');
    };
    expect(() => post(alice, 'gold', 10, 'wood', 1)).not.toThrow();
    expect(alice.resources.gold).toBe(0);
    expect(Object.values(tb.world.orders)).toHaveLength(1);
    expect(tb.markDirty).toHaveBeenCalled();
    expect(log).toHaveBeenCalled();
  });
});
