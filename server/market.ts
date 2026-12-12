// =============================================================================
// Banners of Aethra — player-to-player trading post (agent: server-social), SPEC 2.9.
//
// A seller posts "give X of A for Y of B". X is taken from the seller at once and held in escrow by the
// order, so an open order can always be filled: accepting is one synchronous step (the buyer pays Y and
// receives X, the seller is credited Y, the order disappears). That makes double-accepts impossible and
// works while the seller is offline. Cancelling (seller only) or expiry after ORDER_TTL_MS refunds X.
// Resources are conserved: players' resources plus escrow only change by what players hand over.
// Every change broadcasts the full list of open orders to online players.
// =============================================================================
import type { C2S, S2C } from '../shared/protocol';
import { MAX_OPEN_ORDERS, ORDER_TTL_MS, RESOURCE_NAMES } from '../shared/constants';
import { isResourceId } from '../shared/rules';
import type { ResourceId, Resources, TradeOrder } from '../shared/types';
import type { MarketApi, PlayerState, ServerContext, WorldState } from './types';
import { RateLimiter, UserError, asRecord, formatNumber, freshId, getOwn, guard, requirePlayer } from './social';

// ----- Tunables ----------------------------------------------------------------------------------

/** Largest amount on either side of an order (SPEC 2.9: 1..1,000,000). */
export const MAX_ORDER_AMOUNT = 1_000_000;
/** Every order change is broadcast to all online players. An order causes at most two broadcasts (its
 *  posting and its removal), so limiting how fast a player can post bounds all trading-post traffic;
 *  accepting and cancelling are never limited (server-core also cancels through handle() on restart).
 *  Only successful posts count, and the burst is above MAX_OPEN_ORDERS. */
export const TRADE_POST_BURST = 12;
export const TRADE_POST_REFILL_MS = 1000;
/** How often idle rate-limit entries are forgotten. */
const SWEEP_INTERVAL_MS = 60_000;

// ----- Helpers -------------------------------------------------------------------------------------

function isAmount(v: unknown): v is number {
  return typeof v === 'number' && Number.isSafeInteger(v) && v >= 1 && v <= MAX_ORDER_AMOUNT;
}

function isSide(v: unknown): v is { res: ResourceId; amount: number } {
  if (typeof v !== 'object' || v === null) return false;
  const side = v as Record<string, unknown>;
  return isResourceId(side.res) && isAmount(side.amount);
}

/** Structural check for persisted orders (they may come from an older build). */
function isWellFormedOrder(o: unknown): o is TradeOrder {
  if (typeof o !== 'object' || o === null) return false;
  const order = o as Record<string, unknown>;
  return typeof order.id === 'string' && typeof order.seller === 'string' && isSide(order.give) && isSide(order.want)
    && (order.give as { res: ResourceId }).res !== (order.want as { res: ResourceId }).res
    && typeof order.createdAt === 'number' && Number.isFinite(order.createdAt);
}

/** "1,500 Gold" */
function quantity(side: { res: ResourceId; amount: number }): string {
  return `${formatNumber(side.amount)} ${RESOURCE_NAMES[side.res]}`;
}

/** "10 Wood for 1,500 Gold" */
function describeOrder(o: TradeOrder): string {
  return `${quantity(o.give)} for ${quantity(o.want)}`;
}

/** res[id] += n (a corrupt non-finite balance is treated as 0). */
function credit(res: Resources, id: ResourceId, n: number): void {
  const have = res[id];
  res[id] = (Number.isFinite(have) ? have : 0) + n;
}

function balance(res: Resources, id: ResourceId): number {
  const have = res[id];
  return Number.isFinite(have) ? have : 0;
}

function compareOrders(a: TradeOrder, b: TradeOrder): number {
  return a.createdAt - b.createdAt || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0);
}

function orderList(world: WorldState): TradeOrder[] {
  return Object.values(world.orders)
    .sort(compareOrders)
    .map((o) => ({
      id: o.id,
      seller: o.seller,
      sellerName: o.sellerName,
      give: { res: o.give.res, amount: o.give.amount },
      want: { res: o.want.res, amount: o.want.amount },
      createdAt: o.createdAt,
    }));
}

/** Identity of the current set of open orders (orders never change in place, they are only added/removed). */
function listKey(world: WorldState): string {
  return Object.keys(world.orders).join('|');
}

/**
 * Drops malformed persisted orders (refunding their escrow when that is still possible). Returns the
 * players whose resources changed, or null when nothing had to be fixed.
 */
function repairOrders(world: WorldState): string[] | null {
  let fixes = 0;
  const refunded: string[] = [];
  if (typeof world.orders !== 'object' || world.orders === null) {
    world.orders = {};
    fixes++;
  }
  for (const [key, raw] of Object.entries(world.orders)) {
    const seller = getOwn(world.players, (raw as Partial<TradeOrder> | null)?.seller);
    if (isWellFormedOrder(raw) && seller) {
      if (raw.id !== key) {
        raw.id = key;
        fixes++;
      }
      if (typeof raw.sellerName !== 'string') {
        raw.sellerName = seller.name;
        fixes++;
      }
      continue;
    }
    delete world.orders[key];
    fixes++;
    const give = (raw as Partial<TradeOrder> | null)?.give;
    const refundable = seller !== undefined && isSide(give);
    if (refundable) {
      credit(seller.resources, give.res, give.amount);
      refunded.push(seller.id);
    }
    console.warn(`[market] removed malformed order ${key}${refundable ? ' (escrow refunded)' : ''}`);
  }
  return fixes > 0 ? refunded : null;
}

/**
 * Removes every open order of `playerId`, e.g. when the player restarts. Escrow goes back to the player
 * when `refund` is true. The market's next tick notices the change and broadcasts the new list (call
 * ctx.markDirty / markPlayerDirty yourself as part of the surrounding change). Returns the number removed.
 */
export function removeOrdersOf(ctx: ServerContext, playerId: string, refund: boolean): number {
  const world = ctx.world;
  const player = getOwn(world.players, playerId);
  let removed = 0;
  for (const [key, order] of Object.entries(world.orders)) {
    if (order?.seller !== playerId) continue;
    delete world.orders[key];
    if (refund && player && isSide(order.give)) credit(player.resources, order.give.res, order.give.amount);
    removed++;
  }
  return removed;
}

// ----- Module -------------------------------------------------------------------------------------------

export function createMarket(ctx: ServerContext): MarketApi {
  const limiter = new RateLimiter(TRADE_POST_BURST, TRADE_POST_REFILL_MS);
  let checkedWorld: WorldState | null = null;
  /** listKey of the last list sent to everyone; lets tick() notice changes made outside this module. */
  let broadcastKey = '';
  let nextSweepAt = 0;

  /** ctx.world, with its persisted orders checked once per world object. */
  function currentWorld(): WorldState {
    const world = ctx.world;
    if (checkedWorld !== world) {
      const refunded = repairOrders(world);
      checkedWorld = world;
      broadcastKey = listKey(world);
      if (refunded) {
        ctx.markDirty();
        for (const id of new Set(refunded)) ctx.markPlayerDirty(id);
      }
    }
    return world;
  }

  function send(playerId: string, msg: S2C): void {
    ctx.hub.sendTo(playerId, msg);
  }

  function notice(playerId: string, text: string, kind: 'info' | 'good' | 'bad'): void {
    send(playerId, { t: 'notice', text, kind });
  }

  function broadcastOrders(world: WorldState): void {
    broadcastKey = listKey(world);
    ctx.hub.broadcast({ t: 'orders', orders: orderList(world) });
  }

  /** After any order change: persist, push the affected players' resources, broadcast the list. */
  function ordersChanged(world: WorldState, affected: Iterable<string>): void {
    ctx.markDirty();
    for (const id of new Set(affected)) ctx.markPlayerDirty(id);
    broadcastOrders(world);
  }

  function takePostToken(player: PlayerState): void {
    if (!limiter.take(player.id, ctx.now())) {
      throw new UserError('You are posting orders too quickly. Please wait a moment.');
    }
  }

  function requireOrder(world: WorldState, id: unknown): TradeOrder {
    const order = getOwn(world.orders, id);
    if (!order) throw new UserError('That order is no longer available.');
    return order;
  }

  function orderAmount(v: unknown, what: string): number {
    if (!isAmount(v)) throw new UserError(`${what} must be a whole number from 1 to ${formatNumber(MAX_ORDER_AMOUNT)}.`);
    return v;
  }

  function post(world: WorldState, seller: PlayerState, msg: Record<string, unknown>): void {
    const give = msg.give;
    const want = msg.want;
    if (!isResourceId(give) || !isResourceId(want)) throw new UserError('Unknown resource.');
    if (give === want) throw new UserError('An order must trade two different resources.');
    const giveAmount = orderAmount(msg.giveAmount, 'The amount offered');
    const wantAmount = orderAmount(msg.wantAmount, 'The amount wanted');
    const open = Object.values(world.orders).filter((o) => o.seller === seller.id).length;
    if (open >= MAX_OPEN_ORDERS) throw new UserError(`You already have ${MAX_OPEN_ORDERS} open orders (the maximum).`);
    const have = balance(seller.resources, give);
    if (have < giveAmount) {
      throw new UserError(`Not enough ${RESOURCE_NAMES[give]}: you have ${formatNumber(have)}, the order needs ${formatNumber(giveAmount)}.`);
    }
    takePostToken(seller);

    seller.resources[give] = have - giveAmount; // escrow
    const order: TradeOrder = {
      id: freshId(ctx, world.orders, 'ord'),
      seller: seller.id,
      sellerName: seller.name,
      give: { res: give, amount: giveAmount },
      want: { res: want, amount: wantAmount },
      createdAt: ctx.now(),
    };
    world.orders[order.id] = order;
    ordersChanged(world, [seller.id]);
    notice(seller.id, `Order posted: ${describeOrder(order)}. The ${quantity(order.give)} are held until it is filled, cancelled or expires.`, 'good');
  }

  function accept(world: WorldState, buyer: PlayerState, msg: Record<string, unknown>): void {
    const order = requireOrder(world, msg.orderId);
    if (order.seller === buyer.id) throw new UserError('You cannot accept your own order.');
    const seller = getOwn(world.players, order.seller);
    if (!seller) throw new Error(`order ${order.id} has no seller record`); // repairOrders makes this unreachable
    const have = balance(buyer.resources, order.want.res);
    if (have < order.want.amount) {
      throw new UserError(`You need ${quantity(order.want)} to accept this order (you have ${formatNumber(have)}).`);
    }

    // One synchronous step: nothing can run between removing the order and settling it.
    delete world.orders[order.id];
    buyer.resources[order.want.res] = have - order.want.amount;
    credit(buyer.resources, order.give.res, order.give.amount);
    credit(seller.resources, order.want.res, order.want.amount);
    ordersChanged(world, [buyer.id, seller.id]);
    notice(buyer.id, `Trade complete: you bought ${quantity(order.give)} from ${seller.name} for ${quantity(order.want)}.`, 'good');
    if (ctx.hub.isOnline(seller.id)) {
      notice(seller.id, `${buyer.name} accepted your order: you sold ${quantity(order.give)} for ${quantity(order.want)}.`, 'good');
    }
  }

  function cancel(world: WorldState, player: PlayerState, msg: Record<string, unknown>): void {
    const order = requireOrder(world, msg.orderId);
    if (order.seller !== player.id) throw new UserError('You can only cancel your own orders.');

    delete world.orders[order.id];
    credit(player.resources, order.give.res, order.give.amount);
    ordersChanged(world, [player.id]);
    notice(player.id, `Order cancelled: ${quantity(order.give)} returned to your treasury.`, 'info');
  }

  function expire(world: WorldState, expired: TradeOrder[]): void {
    const sellers: string[] = [];
    for (const order of expired) {
      delete world.orders[order.id];
      const seller = getOwn(world.players, order.seller);
      if (!seller) continue;
      credit(seller.resources, order.give.res, order.give.amount);
      sellers.push(seller.id);
    }
    ordersChanged(world, sellers);
    for (const order of expired) {
      if (ctx.hub.isOnline(order.seller)) {
        notice(order.seller, `Your order ${describeOrder(order)} expired: ${quantity(order.give)} returned to your treasury.`, 'info');
      }
    }
  }

  return {
    handle(playerId: string, msg: C2S): void {
      guard(ctx, 'market', 'handle', playerId, () => {
        const world = currentWorld();
        const player = requirePlayer(world, playerId);
        const m = asRecord(msg);
        switch (m.t) {
          case 'orderPost':
            return post(world, player, m);
          case 'orderAccept':
            return accept(world, player, m);
          case 'orderCancel':
            return cancel(world, player, m);
          default:
            throw new UserError('Unsupported request.');
        }
      });
    },

    sendInitial(playerId: string): void {
      guard(ctx, 'market', 'sendInitial', null, () => {
        send(playerId, { t: 'orders', orders: orderList(currentWorld()) });
      });
    },

    tick(now: number): void {
      guard(ctx, 'market', 'tick', null, () => {
        if (!Number.isFinite(now)) return;
        const world = currentWorld();
        // `!(age < TTL)` also expires an order whose timestamp is unusable.
        const expired = Object.values(world.orders).filter((o) => !(now - o.createdAt < ORDER_TTL_MS));
        if (expired.length > 0) expire(world, expired.sort(compareOrders));
        else if (listKey(world) !== broadcastKey) broadcastOrders(world); // changed by another module
        if (now >= nextSweepAt) {
          limiter.sweep(now);
          nextSweepAt = now + SWEEP_INTERVAL_MS;
        }
      });
    },
  };
}
