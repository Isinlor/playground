// Marketplace (owner: agent "ui-modals").
//   Merchants tab: NPC exchange in a town with a Marketplace; rates from npcTradeRate/npcTradeAmount with
//   markets = number of own towns with a Marketplace -> {t:'trade'}.
//   Trading Post tab: every open player order (Accept / Cancel own) and a form to post one -> {t:'orderPost'}.
import type { ResourceId, Resources, TownObj, TradeOrder } from '../../../shared/types';
import { RESOURCE_IDS } from '../../../shared/types';
import { MAX_OPEN_ORDERS, ORDER_TTL_MS, RESOURCE_NAMES, RESOURCE_VALUE } from '../../../shared/constants';
import { buildingName } from '../../../shared/data/buildings';
import { npcTradeAmount, npcTradeRate } from '../../../shared/rules';
import { button, fmtNum, fmtShort, h, tabs, tip } from '../dom';
import { iconEl, resourceIcon } from '../icons';
import type { ModalContext } from './context';
import type { Modal } from './manager';
import { amountPicker, emptyNote } from './widgets';

type MarketTab = 'npc' | 'post';

interface MarketState {
  tab: MarketTab;
  townId: string | null;
  give: ResourceId;
  get: ResourceId;
  amount: number | null;
  post: { give: ResourceId; giveAmount: string; want: ResourceId; wantAmount: string; error: string | null };
}

const ZERO: Resources = { gold: 0, wood: 0, ore: 0, aether: 0, moonstone: 0 };
const MAX_ORDER_AMOUNT = 1_000_000;

export function openMarketDialog(ctx: ModalContext, townId?: string, tab?: MarketTab): void {
  const st: MarketState = {
    tab: tab ?? 'npc',
    townId: townId ?? null,
    give: 'wood',
    get: 'gold',
    amount: null,
    post: { give: 'wood', giveAmount: '5', want: 'gold', wantAmount: '500', error: null },
  };
  const marketTowns = () => ctx.store.myTowns().filter((t) => t.buildings.includes('market'));
  if (!marketTowns().length && !townId && !tab) st.tab = 'post';
  ctx.modals.open({
    key: 'market',
    id: 'market-dialog',
    size: 'lg',
    className: 'modal-market',
    title: 'Marketplace',
    events: ['you', 'sync', 'orders', 'time'],
    signature: () => JSON.stringify([ctx.store.me?.resources, marketTowns().map((t) => t.id), ctx.store.orders, ctx.store.players.size]),
    render: (body, modal) => {
      const t = tabs([
        { id: 'npc', label: 'Merchants', elId: 'market-tab-npc' },
        { id: 'post', label: 'Trading Post', elId: 'market-tab-post' },
      ], st.tab, (id) => {
        st.tab = id as MarketTab;
        modal.render(true);
      }, 'market-tabs');
      t.setBadge('post', ctx.store.orders.length || null);
      body.appendChild(t.el);
      const res = ctx.store.me?.resources ?? ZERO;
      body.appendChild(h('div', { class: 'market-treasury' }, RESOURCE_IDS.map((r) =>
        tip(h('span', { class: 'treasury-item', dataset: { res: r } }, iconEl(resourceIcon(r, 20)), h('b', fmtShort(res[r] ?? 0))), `${RESOURCE_NAMES[r]}: ${fmtNum(res[r] ?? 0)}`))));
      body.appendChild(st.tab === 'npc' ? npcTab(ctx, st, modal, marketTowns(), res) : postTab(ctx, st, modal, res));
    },
  });
}

// ----- merchants (NPC exchange) --------------------------------------------------------------------------------

/** Smallest amount of `give` that yields at least one `get`. */
function minGive(give: ResourceId, get: ResourceId, markets: number): number {
  const rate = npcTradeRate(give, get, markets);
  if (!(rate > 0)) return Infinity;
  let a = Math.max(1, Math.ceil(1 / rate - 1e-9));
  while (npcTradeAmount(give, get, a, markets) < 1 && a < 1e9) a++;
  return a;
}

function rateText(give: ResourceId, get: ResourceId, markets: number): string {
  if (give === get) return '—';
  const per = npcTradeAmount(give, get, 1, markets);
  if (per >= 1) return `1 : ${fmtNum(per)}`;
  return `${fmtNum(minGive(give, get, markets))} : 1`;
}

function npcTab(ctx: ModalContext, st: MarketState, modal: Modal, towns: TownObj[], res: Resources): HTMLElement {
  if (!towns.length) {
    return h('div', { class: 'market-npc' }, emptyNote(h('span',
      'Merchants only trade in a town with a Marketplace. Build one in any of your towns — every additional Marketplace improves the rates. ',
      'Meanwhile you can trade with other lords at the ', h('button', {
        type: 'button', class: 'text-link', onClick: () => {
          st.tab = 'post';
          modal.render(true);
        },
      }, 'Trading Post'), '.')));
  }
  const town = towns.find((t) => t.id === st.townId) ?? towns[0];
  const markets = towns.length;
  const pct = Math.min(50 + 10 * (markets - 1), 80);
  if (st.give === st.get) st.get = RESOURCE_IDS.find((r) => r !== st.give) ?? 'gold';
  const owned = Math.max(0, Math.floor(res[st.give] ?? 0));
  const min = minGive(st.give, st.get, markets);
  const amount = Math.max(0, Math.min(owned, st.amount ?? Math.min(owned, Number.isFinite(min) ? min : 1)));
  const tile = (side: 'give' | 'get', r: ResourceId) => {
    const active = side === 'give' ? st.give === r : st.get === r;
    const disabled = side === 'get' && r === st.give;
    return h('button', {
      type: 'button',
      class: ['res-tile', active && 'is-active', disabled && 'is-disabled'],
      dataset: { side, res: r, key: `${side}-${r}` },
      disabled,
      attrs: { 'aria-pressed': String(active), 'aria-label': `${side === 'give' ? 'Give' : 'Receive'} ${RESOURCE_NAMES[r]}` },
      onClick: () => {
        if (side === 'give') {
          st.give = r;
          if (st.get === r) st.get = r === 'gold' ? 'wood' : 'gold';
        } else st.get = r;
        st.amount = null;
        modal.render(true);
      },
    },
    iconEl(resourceIcon(r, 34), 'res-tile-icon'),
    h('span', { class: 'res-tile-name' }, RESOURCE_NAMES[r]),
    h('span', { class: 'res-tile-sub' }, side === 'give' ? fmtShort(res[r] ?? 0) : disabled ? '—' : rateText(st.give, r, markets)));
  };
  const preview = h('div', { class: 'trade-preview' });
  const tradeBtn = button('Trade', () => {
    const n = picker.get();
    if (n < 1 || npcTradeAmount(st.give, st.get, n, markets) < 1) return;
    ctx.net.send({ t: 'trade', townId: town.id, give: st.give, get: st.get, amount: n });
    st.amount = null;
  }, { id: 'trade-btn', variant: 'primary' });
  const update = (n: number) => {
    st.amount = n;
    const got = npcTradeAmount(st.give, st.get, n, markets);
    preview.replaceChildren(
      h('span', { class: 'tp-side' }, iconEl(resourceIcon(st.give, 28)), h('b', fmtNum(n)), h('span', RESOURCE_NAMES[st.give])),
      h('span', { class: 'tp-arrow', attrs: { 'aria-hidden': 'true' } }, '➜'),
      h('span', { class: ['tp-side', got < 1 && 'is-short'] }, iconEl(resourceIcon(st.get, 28)), h('b', fmtNum(got)), h('span', RESOURCE_NAMES[st.get])));
    tradeBtn.disabled = got < 1;
  };
  const picker = amountPicker({ min: owned > 0 ? 1 : 0, max: owned, value: amount, key: 'trade-amt', label: `Amount of ${RESOURCE_NAMES[st.give]} to give`, onChange: update });
  update(picker.get());
  const fair = RESOURCE_VALUE[st.give] / RESOURCE_VALUE[st.get];
  return h('div', { class: 'market-npc' },
    h('p', { class: 'market-note' },
      `Trading at ${town.name}'s ${buildingName(town.faction, 'market')}. `,
      h('b', `${markets} ${markets === 1 ? 'Marketplace' : 'Marketplaces'}`), `: merchants pay ${pct}% of the fair value${pct < 80 ? ' (more Marketplaces, better rates)' : ''}.`),
    h('div', { class: 'trade-columns' },
      h('div', { class: 'trade-col' }, h('div', { class: 'trade-col-title' }, 'You give'), h('div', { class: 'res-tiles' }, RESOURCE_IDS.map((r) => tile('give', r)))),
      h('div', { class: 'trade-mid', attrs: { 'aria-hidden': 'true' } }, h('span', { class: 'trade-mid-arrow' })),
      h('div', { class: 'trade-col' }, h('div', { class: 'trade-col-title' }, 'You receive'), h('div', { class: 'res-tiles' }, RESOURCE_IDS.map((r) => tile('get', r))))),
    h('div', { class: 'trade-bottom' },
      h('div', { class: 'trade-amount' },
        h('div', { class: 'trade-amount-label' }, `Rate ${rateText(st.give, st.get, markets)}`, h('span', { class: 'trade-fair' }, ` (fair: ${fair >= 1 ? `1 : ${fmtNum(fair)}` : `${fmtNum(1 / fair)} : 1`})`)),
        picker.el,
        Number.isFinite(min) && owned < min ? h('div', { class: 'rc-note' }, `You need at least ${fmtNum(min)} ${RESOURCE_NAMES[st.give]} for one ${RESOURCE_NAMES[st.get]}.`) : null),
      preview,
      tradeBtn));
}

// ----- trading post ----------------------------------------------------------------------------------------------

function ago(ms: number): string {
  const m = Math.max(0, Math.floor(ms / 60000));
  if (m < 1) return 'just now';
  if (m < 60) return `${m} min ago`;
  const hrs = Math.floor(m / 60);
  if (hrs < 48) return `${hrs} h ago`;
  return `${Math.floor(hrs / 24)} days ago`;
}

function resAmount(r: ResourceId, n: number): HTMLElement {
  return tip(h('span', { class: 'order-res', dataset: { res: r } }, iconEl(resourceIcon(r, 18)), h('b', fmtNum(n))), `${fmtNum(n)} ${RESOURCE_NAMES[r]}`);
}

function postTab(ctx: ModalContext, st: MarketState, modal: Modal, res: Resources): HTMLElement {
  const me = ctx.store.playerId;
  const now = ctx.store.serverNow();
  const orders = [...ctx.store.orders].sort((a, b) => b.createdAt - a.createdAt);
  const mine = orders.filter((o) => o.seller === me).length;
  const rows = orders.map((o) => orderRow(ctx, o, res, now));
  const table = orders.length
    ? h('div', { class: 'orders-wrap', dataset: { scroll: 'orders' } }, h('table', { class: 'orders-table' },
      h('thead', h('tr', h('th', 'Merchant'), h('th', 'Offers'), h('th', 'Wants'), h('th', { title: 'What you get, compared to its fair value' }, 'Deal'), h('th', 'Listed'), h('th', ''))),
      h('tbody', rows)))
    : emptyNote('No open orders. Be the first to post one!');
  return h('div', { class: 'market-post' },
    h('div', { class: 'post-head' }, h('span', 'Orders posted by lords across Aethra. Accepting pays what they want and gives you what they offer.'),
      h('span', { class: ['post-count', mine >= MAX_OPEN_ORDERS && 'is-full'] }, `Your orders: ${mine} / ${MAX_OPEN_ORDERS}`)),
    table,
    postForm(ctx, st, modal, res, mine));
}

function orderRow(ctx: ModalContext, o: TradeOrder, res: Resources, now: number): HTMLElement {
  const own = o.seller === ctx.store.playerId;
  const deal = (RESOURCE_VALUE[o.give.res] * o.give.amount) / Math.max(1, RESOURCE_VALUE[o.want.res] * o.want.amount);
  const dealCls = own ? '' : deal >= 1.05 ? 'is-good' : deal <= 0.95 ? 'is-bad' : 'is-fair';
  const short = (res[o.want.res] ?? 0) < o.want.amount;
  const left = o.createdAt + ORDER_TTL_MS - now;
  const action = own
    ? button('Cancel', () => ctx.net.send({ t: 'orderCancel', orderId: o.id }), { size: 'small', class: 'order-cancel', dataset: { order: o.id, key: `cancel-${o.id}` }, title: 'Withdraw the order and get your goods back' })
    : button('Accept', () => void acceptOrder(ctx, o), {
      size: 'small', variant: 'primary', class: 'order-accept', dataset: { order: o.id, key: `accept-${o.id}` }, disabled: short,
      title: short ? `You need ${fmtNum(o.want.amount)} ${RESOURCE_NAMES[o.want.res]}` : 'Accept this trade',
    });
  return h('tr', { class: [own && 'is-own'], dataset: { order: o.id } },
    h('td', { class: 'order-seller' }, own ? h('span', { class: 'own-tag' }, 'You') : o.sellerName),
    h('td', resAmount(o.give.res, o.give.amount)),
    h('td', resAmount(o.want.res, o.want.amount)),
    h('td', { class: ['order-deal', dealCls] }, own ? '—' : `×${deal.toFixed(2)}`),
    h('td', { class: 'order-age', title: left > 0 ? `Expires in ${Math.ceil(left / 3600000)} h` : 'Expiring' }, ago(now - o.createdAt)),
    h('td', { class: 'order-action' }, action));
}

async function acceptOrder(ctx: ModalContext, o: TradeOrder): Promise<void> {
  const ok = await ctx.modals.confirm({
    title: 'Accept order',
    message: h('div', { class: 'accept-msg' },
      h('p', `Trade with ${o.sellerName}:`),
      h('div', { class: 'trade-preview' },
        h('span', { class: 'tp-side' }, h('span', 'You pay'), iconEl(resourceIcon(o.want.res, 28)), h('b', fmtNum(o.want.amount)), h('span', RESOURCE_NAMES[o.want.res])),
        h('span', { class: 'tp-arrow', attrs: { 'aria-hidden': 'true' } }, '⇄'),
        h('span', { class: 'tp-side' }, h('span', 'You get'), iconEl(resourceIcon(o.give.res, 28)), h('b', fmtNum(o.give.amount)), h('span', RESOURCE_NAMES[o.give.res])))),
    okText: 'Accept',
  });
  if (ok) ctx.net.send({ t: 'orderAccept', orderId: o.id });
}

function postForm(ctx: ModalContext, st: MarketState, modal: Modal, res: Resources, mine: number): HTMLElement {
  const p = st.post;
  const select = (id: string, value: ResourceId, onChange: (r: ResourceId) => void) => h('select', {
    id, class: 'res-select',
    onChange: (ev: Event) => onChange((ev.target as HTMLSelectElement).value as ResourceId),
  }, RESOURCE_IDS.map((r) => h('option', { value: r, selected: r === value }, RESOURCE_NAMES[r])));
  const num = (id: string, value: string, onInput: (v: string) => void) => h('input', {
    id, type: 'number', class: 'num-input', min: '1', max: String(MAX_ORDER_AMOUNT), step: '1', value,
    attrs: { inputmode: 'numeric' },
    onInput: (ev: Event) => onInput((ev.target as HTMLInputElement).value),
  });
  const err = h('div', { class: 'post-error', attrs: { role: 'alert' } }, p.error ?? '');
  const validate = (): string | null => {
    const ga = Number(p.giveAmount);
    const wa = Number(p.wantAmount);
    if (p.give === p.want) return 'Offer and request must be different resources.';
    if (!Number.isInteger(ga) || ga < 1 || ga > MAX_ORDER_AMOUNT) return `Offer between 1 and ${fmtNum(MAX_ORDER_AMOUNT)}.`;
    if (!Number.isInteger(wa) || wa < 1 || wa > MAX_ORDER_AMOUNT) return `Request between 1 and ${fmtNum(MAX_ORDER_AMOUNT)}.`;
    if ((res[p.give] ?? 0) < ga) return `You only have ${fmtNum(res[p.give] ?? 0)} ${RESOURCE_NAMES[p.give]}.`;
    if (mine >= MAX_OPEN_ORDERS) return `You may keep at most ${MAX_OPEN_ORDERS} open orders.`;
    return null;
  };
  const post = () => {
    const e = validate();
    p.error = e;
    err.textContent = e ?? '';
    if (e) return;
    ctx.net.send({ t: 'orderPost', give: p.give, giveAmount: Number(p.giveAmount), want: p.want, wantAmount: Number(p.wantAmount) });
    p.error = null;
  };
  const ratio = h('span', { class: 'post-ratio' });
  const updateRatio = () => {
    const ga = Number(p.giveAmount);
    const wa = Number(p.wantAmount);
    if (ga > 0 && wa > 0 && p.give !== p.want) {
      const v = (RESOURCE_VALUE[p.want] * wa) / (RESOURCE_VALUE[p.give] * ga);
      ratio.textContent = `Fair-value ratio ×${v.toFixed(2)} for you`;
      ratio.className = `post-ratio ${v >= 1.05 ? 'is-good' : v <= 0.95 ? 'is-bad' : 'is-fair'}`;
    } else {
      ratio.textContent = '';
    }
  };
  updateRatio();
  return h('form', {
    class: 'post-form',
    onSubmit: (ev: Event) => {
      ev.preventDefault();
      post();
    },
  },
  h('div', { class: 'post-form-title' }, 'Post an order'),
  h('div', { class: 'post-fields' },
    h('label', { class: 'post-field' }, h('span', 'Offer'), num('order-give-amount', p.giveAmount, (v) => {
      p.giveAmount = v;
      updateRatio();
    }), select('order-give-res', p.give, (r) => {
      p.give = r;
      modal.render(true);
    })),
    h('span', { class: 'post-for' }, 'for'),
    h('label', { class: 'post-field' }, h('span', 'Request'), num('order-want-amount', p.wantAmount, (v) => {
      p.wantAmount = v;
      updateRatio();
    }), select('order-want-res', p.want, (r) => {
      p.want = r;
      modal.render(true);
    })),
    button('Post order', null, { id: 'order-post-btn', variant: 'primary', type: 'submit', disabled: mine >= MAX_OPEN_ORDERS })),
  h('div', { class: 'post-foot' }, ratio, h('span', { class: 'post-escrow' }, 'Offered goods are held in escrow until the order is accepted, cancelled or expires (3 days).')),
  err);
}
