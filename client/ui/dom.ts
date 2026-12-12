// =============================================================================
// client/ui/dom.ts — small DOM helpers shared by every UI module (owner: agent "ui-core").
//
// STABLE API. Other UI modules import these in parallel: exports are only ever ADDED, signatures never
// change. Summary:
//   h(tag, props?, ...children)        element builder (class, style, dataset, attrs, text, on<Event>, props)
//   text(s) / clear(el)                text node / remove all children
//   fmtNum(n) / fmtShort(n)            "12,345" / "12.3k"
//   fmtTime(ms) / fmtClock(ts)         "2:05" countdown (rounded up) / "14:07" local wall clock
//   costView(cost, have?, opts?)       resource cost row with icons (items turn red when unaffordable)
//   gainView(gain, opts?)              "+500 gold +2 wood" row (income, pickups)
//   button(label, onClick, opts?)      beveled gold-framed `.btn`
//   panel / parchment / sectionTitle / divider / meter / iconText / kbd   themed building blocks
//   tabs(items, initial, onChange)     accessible tab strip (role=tablist, arrow keys)
//   tip(el, content)                   themed hover tooltip (#ui-tip)
//   isTyping(target?)                  true while focus is in an input/textarea/select/contenteditable
//
// SECURITY: nothing here uses innerHTML. String children become text nodes, `text` sets textContent and the
// keys 'innerHTML' / 'outerHTML' are ignored by h(), so user-provided text (chat, player names, alliance
// names) is always safe to pass.
// =============================================================================
import { RESOURCE_IDS, type ResourceCost, type Resources } from '../../shared/types';
import { RESOURCE_NAMES } from '../../shared/constants';
import { iconEl, resourceIcon } from './icons';

/** Anything h() accepts as a child. Strings/numbers become text nodes; null/undefined/booleans are skipped. */
export type Child = Node | string | number | boolean | null | undefined | readonly Child[];

/** Inline style map: camelCase or kebab-case CSS properties, or '--custom' properties.
 *  Numbers get 'px' appended, except for unitless properties (opacity, zIndex, flex, lineHeight, ...). */
export type StyleMap = Record<string, string | number | null | undefined>;

export interface Props {
  /** Class name(s): a string or a list (falsy entries are skipped). `className` is accepted too. */
  class?: string | readonly (string | false | null | undefined)[];
  style?: StyleMap;
  /** data-* attributes with camelCase keys (like element.dataset). null/undefined/false are skipped. */
  dataset?: Record<string, string | number | boolean | null | undefined>;
  /** Explicit attributes (setAttribute). true -> present (""), false/null/undefined -> skipped. */
  attrs?: Record<string, string | number | boolean | null | undefined>;
  /** Sets textContent (safe for user text). Children passed to h() are appended after it. */
  text?: string | number;
  /**
   * Any other key is, in order:
   *  - `on<Event>` with a function value: addEventListener(event lowercased) — onClick, onDblClick, onKeyDown,
   *    onInput, onContextMenu, onPointerDown, onMouseEnter, ...
   *  - a DOM property when the element has it: id, title, type, value, disabled, checked, tabIndex,
   *    placeholder, hidden, src, width, height, maxLength, autocomplete, htmlFor, ...
   *  - otherwise an attribute: role, aria-*, for, ... (true -> "", false/null/undefined -> skipped).
   */
  [key: string]: unknown;
}

const UNITLESS = new Set([
  'opacity', 'zIndex', 'z-index', 'flex', 'flexGrow', 'flex-grow', 'flexShrink', 'flex-shrink', 'fontWeight',
  'font-weight', 'lineHeight', 'line-height', 'order', 'zoom', 'scale', 'gridColumn', 'grid-column', 'gridRow',
  'grid-row', 'columnCount', 'column-count',
]);

/** Properties that exist on elements but must not be assigned (read-only or dangerous). */
const NO_PROP = new Set(['innerHTML', 'outerHTML', 'list', 'form', 'style', 'dataset', 'classList']);

/** Apply a style map to an element. */
export function applyStyle(el: HTMLElement | SVGElement, style: StyleMap): void {
  for (const [k, raw] of Object.entries(style)) {
    if (raw == null) continue;
    const v = typeof raw === 'number' && !UNITLESS.has(k) ? `${raw}px` : String(raw);
    if (k.startsWith('--') || k.includes('-')) el.style.setProperty(k, v);
    else (el.style as unknown as Record<string, string>)[k] = v;
  }
}

function classString(c: unknown): string {
  if (typeof c === 'string') return c;
  if (Array.isArray(c)) return c.filter((x) => typeof x === 'string' && x).join(' ');
  return '';
}

function isPropsObject(p: unknown): p is Props {
  return !!p && typeof p === 'object' && !Array.isArray(p) && !(p instanceof Node);
}

/** Append children (flattening arrays; strings/numbers as text nodes). */
export function append(parent: Node, ...children: Child[]): void {
  for (const c of children) {
    if (c == null || c === false || c === true) continue;
    if (Array.isArray(c)) append(parent, ...(c as Child[]));
    else if (c instanceof Node) parent.appendChild(c);
    else parent.appendChild(document.createTextNode(String(c)));
  }
}

/**
 * Element builder. `h('div', { class: 'row', onClick: fn }, 'label', otherEl)`.
 * Props may be omitted: `h('b', 'bold text')`.
 */
export function h<K extends keyof HTMLElementTagNameMap>(tag: K, props?: Props | Child, ...children: Child[]): HTMLElementTagNameMap[K];
export function h(tag: string, props?: Props | Child, ...children: Child[]): HTMLElement;
export function h(tag: string, props?: Props | Child, ...children: Child[]): HTMLElement {
  const el = document.createElement(tag);
  if (isPropsObject(props)) {
    for (const [key, value] of Object.entries(props)) {
      if (value === undefined) continue;
      switch (key) {
        case 'class':
        case 'className': {
          const cls = classString(value);
          if (cls) el.className = cls;
          break;
        }
        case 'style':
          if (value && typeof value === 'object') applyStyle(el, value as StyleMap);
          else if (typeof value === 'string') el.setAttribute('style', value);
          break;
        case 'dataset':
          for (const [dk, dv] of Object.entries(value as Record<string, unknown>)) {
            if (dv == null || dv === false) continue;
            el.dataset[dk] = String(dv);
          }
          break;
        case 'attrs':
          for (const [ak, av] of Object.entries(value as Record<string, unknown>)) {
            if (av == null || av === false) continue;
            el.setAttribute(ak, av === true ? '' : String(av));
          }
          break;
        case 'text':
          el.textContent = value == null ? '' : String(value);
          break;
        case 'innerHTML':
        case 'outerHTML':
          break; // never: see SECURITY note at the top
        default:
          if (/^on[A-Z]/.test(key) && typeof value === 'function') {
            el.addEventListener(key.slice(2).toLowerCase(), value as EventListener);
          } else if (key in el && !NO_PROP.has(key) && !key.startsWith('aria') && !key.startsWith('data')) {
            (el as unknown as Record<string, unknown>)[key] = value;
          } else if (value !== null && value !== false) {
            el.setAttribute(key, value === true ? '' : String(value));
          }
      }
    }
  } else if (props !== undefined) {
    append(el, props as Child);
  }
  append(el, ...children);
  return el;
}

/** A text node (always safe for user text). */
export function text(s: string | number): Text {
  return document.createTextNode(String(s));
}

/** Remove all children of `el`; returns `el`. */
export function clear<T extends Node>(el: T): T {
  while (el.firstChild) el.removeChild(el.firstChild);
  return el;
}

// ----- formatting ---------------------------------------------------------------------------------

const NUM = new Intl.NumberFormat('en-US', { maximumFractionDigits: 2 });

/** Thousands separators: 12345 -> "12,345" (up to 2 decimals). Infinity -> "∞", NaN -> "–". */
export function fmtNum(n: number): string {
  if (n === Infinity) return '∞';
  if (n === -Infinity) return '-∞';
  if (typeof n !== 'number' || !Number.isFinite(n)) return '–';
  return NUM.format(n === 0 ? 0 : n);
}

/** Compact number: 950 -> "950", 12500 -> "12.5k", 3400000 -> "3.4M" (values < 10,000 stay exact). */
export function fmtShort(n: number): string {
  if (typeof n !== 'number' || !Number.isFinite(n)) return fmtNum(n);
  const a = Math.abs(n);
  if (a < 10_000) return fmtNum(Math.round(n));
  if (a < 1_000_000) return `${trimZero((n / 1000).toFixed(a < 100_000 ? 1 : 0))}k`;
  return `${trimZero((n / 1_000_000).toFixed(a < 100_000_000 ? 1 : 0))}M`;
}

function trimZero(s: string): string {
  return s.endsWith('.0') ? s.slice(0, -2) : s;
}

/** Countdown format "m:ss" (or "h:mm:ss"), rounded UP to the whole second; negatives show "0:00". */
export function fmtTime(ms: number): string {
  const total = Math.max(0, Math.ceil((Number.isFinite(ms) ? ms : 0) / 1000));
  const hh = Math.floor(total / 3600);
  const mm = Math.floor((total % 3600) / 60);
  const ss = String(total % 60).padStart(2, '0');
  return hh > 0 ? `${hh}:${String(mm).padStart(2, '0')}:${ss}` : `${mm}:${ss}`;
}

/** Local wall-clock time "HH:MM" for an epoch-ms timestamp (chat, logs). */
export function fmtClock(ts: number): string {
  const d = new Date(ts);
  if (Number.isNaN(d.getTime())) return '--:--';
  return `${String(d.getHours()).padStart(2, '0')}:${String(d.getMinutes()).padStart(2, '0')}`;
}

// ----- resource costs -------------------------------------------------------------------------------

export interface CostViewOptions {
  /** Icon size in CSS px (default 16). */
  iconSize?: number;
  /** Text shown when the cost is empty (default "Free"). */
  freeLabel?: string;
  /** Use compact numbers ("12.5k"). */
  compact?: boolean;
}

/**
 * Resource cost row: `span.cost > span.cost-item[data-res] (icon + span.cost-amt)` in RESOURCE_IDS order.
 * When `have` is given, items the player cannot afford get the class `short` (red) and the whole row gets
 * `cost-short`. Empty costs render `span.cost-free`.
 */
export function costView(cost: ResourceCost, have?: Resources | null, opts: CostViewOptions = {}): HTMLElement {
  const size = opts.iconSize ?? 16;
  const wrap = h('span', { class: 'cost' });
  let anyShort = false;
  for (const r of RESOURCE_IDS) {
    const amt = cost[r];
    if (!amt) continue;
    const owned = have ? have[r] ?? 0 : Infinity;
    const short = owned < amt;
    anyShort ||= short;
    const item = h('span', { class: ['cost-item', short && 'short'], dataset: { res: r } },
      iconEl(resourceIcon(r, size), 'cost-icon'),
      h('span', { class: 'cost-amt' }, opts.compact ? fmtShort(amt) : fmtNum(amt)));
    tip(item, short ? `${RESOURCE_NAMES[r]}: ${fmtNum(amt)} (you have ${fmtNum(owned)})` : `${RESOURCE_NAMES[r]}: ${fmtNum(amt)}`);
    wrap.appendChild(item);
  }
  if (!wrap.firstChild) wrap.appendChild(h('span', { class: 'cost-free' }, opts.freeLabel ?? 'Free'));
  if (anyShort) wrap.classList.add('cost-short');
  return wrap;
}

/**
 * Resource gains row ("+500 gold, +2 wood"): `span.cost.gain > span.cost-item[data-res]` with a leading "+".
 * Negative amounts show "−" and get the class `loss`. Empty gains render nothing (empty span).
 */
export function gainView(gain: ResourceCost, opts: CostViewOptions = {}): HTMLElement {
  const size = opts.iconSize ?? 16;
  const wrap = h('span', { class: 'cost gain' });
  for (const r of RESOURCE_IDS) {
    const amt = gain[r];
    if (!amt) continue;
    const item = h('span', { class: ['cost-item', amt < 0 && 'loss'], dataset: { res: r } },
      iconEl(resourceIcon(r, size), 'cost-icon'),
      h('span', { class: 'cost-amt' }, `${amt < 0 ? '\u2212' : '+'}${opts.compact ? fmtShort(Math.abs(amt)) : fmtNum(Math.abs(amt))}`));
    tip(item, `${RESOURCE_NAMES[r]}: ${amt < 0 ? '\u2212' : '+'}${fmtNum(Math.abs(amt))}`);
    wrap.appendChild(item);
  }
  return wrap;
}

// ----- buttons --------------------------------------------------------------------------------------

export interface ButtonOptions {
  /** default = carved wood with gold frame; primary = gold; danger = red lacquer; ghost = flat. */
  variant?: 'default' | 'primary' | 'danger' | 'ghost';
  size?: 'small' | 'normal' | 'large';
  id?: string;
  /** Extra class names. */
  class?: string;
  /** Tooltip text (themed tooltip, also used as aria-label when the label is not text). */
  title?: string;
  disabled?: boolean;
  /** Node shown before the label, e.g. iconEl(miscIcon('mana', 16)). */
  icon?: Node | null;
  dataset?: Record<string, string | number>;
  /** Small key hint shown at the right edge, e.g. "H". */
  hotkey?: string;
  type?: 'button' | 'submit';
}

/** Beveled gold-framed button (`button.btn` + `btn-<variant>` / `btn-small` / `btn-large`). */
export function button(label: string | Node, onClick: ((ev: MouseEvent) => void) | null, opts: ButtonOptions = {}): HTMLButtonElement {
  const variant = opts.variant ?? 'default';
  const b = h('button', {
    type: opts.type ?? 'button',
    class: ['btn', variant !== 'default' && `btn-${variant}`, opts.size === 'small' && 'btn-small',
      opts.size === 'large' && 'btn-large', opts.class],
    id: opts.id,
    disabled: !!opts.disabled,
    dataset: opts.dataset,
  });
  if (opts.icon) b.appendChild(h('span', { class: 'btn-ico' }, opts.icon));
  if (typeof label === 'string') {
    if (label) b.appendChild(h('span', { class: 'btn-label' }, label));
  } else {
    b.appendChild(label);
  }
  if (opts.hotkey) b.appendChild(kbd(opts.hotkey));
  if (opts.title) {
    tip(b, opts.title);
    if (typeof label !== 'string' || !label) b.setAttribute('aria-label', opts.title);
  }
  if (onClick) b.addEventListener('click', (ev) => {
    if (!b.disabled) onClick(ev);
  });
  return b;
}

/** Small keyboard hint chip (`kbd.kbd`). */
export function kbd(key: string): HTMLElement {
  return h('kbd', { class: 'kbd', attrs: { 'aria-hidden': 'true' } }, key);
}

// ----- panels & building blocks -------------------------------------------------------------------

export interface PanelOptions {
  title?: string | Node;
  id?: string;
  class?: string;
  /** Use a parchment body instead of dark wood. */
  parchment?: boolean;
}

/** Carved-wood panel with a gold frame (`.panel`) and an optional small-caps title (`.panel-title`). */
export function panel(opts: PanelOptions | null, ...children: Child[]): HTMLElement {
  const o = opts ?? {};
  const el = h('section', { class: ['panel', o.parchment && 'panel-parchment', o.class], id: o.id });
  if (o.title != null) el.appendChild(h('h2', { class: 'panel-title' }, o.title));
  append(el, ...children);
  return el;
}

/** Parchment text area (`.parchment`) for text-heavy content. */
export function parchment(...children: Child[]): HTMLElement {
  return h('div', { class: 'parchment' }, ...children);
}

/** Small-caps section heading with gold ornaments (`h3.section-title`). */
export function sectionTitle(label: string | Node): HTMLElement {
  return h('h3', { class: 'section-title' }, h('span', label));
}

/** Ornamental gold rule (`div.divider`). */
export function divider(): HTMLElement {
  return h('div', { class: 'divider', attrs: { role: 'separator' } });
}

export interface MeterOptions {
  /** Fill color theme: movement (green), mana (blue), xp (gold), hp (red), neutral (bronze). */
  kind?: 'movement' | 'mana' | 'xp' | 'hp' | 'neutral';
  /** Label drawn at the left inside the bar. */
  label?: string;
  /** Show "value / max" text inside the bar (default true). */
  showText?: boolean;
  /** Custom text instead of "value / max". */
  textOverride?: string;
  title?: string;
}

/** Thin themed progress bar: `div.meter.meter-<kind> > div.meter-fill + span.meter-text`. */
export function meter(value: number, max: number, opts: MeterOptions = {}): HTMLElement {
  const kind = opts.kind ?? 'neutral';
  const frac = max > 0 ? Math.max(0, Math.min(1, value / max)) : 0;
  const el = h('div', {
    class: ['meter', `meter-${kind}`],
    attrs: { role: 'meter', 'aria-valuemin': 0, 'aria-valuemax': Math.max(0, max), 'aria-valuenow': Math.max(0, value), 'aria-label': opts.label ?? kind },
  }, h('div', { class: 'meter-fill', style: { width: `${(frac * 100).toFixed(1)}%` } }));
  if (opts.label) el.appendChild(h('span', { class: 'meter-label' }, opts.label));
  if (opts.showText !== false) el.appendChild(h('span', { class: 'meter-text' }, opts.textOverride ?? `${fmtNum(Math.max(0, value))} / ${fmtNum(max)}`));
  if (opts.title) tip(el, opts.title);
  return el;
}

/** Inline icon + label (`span.icon-text`). The canvas is copied with iconEl, so cached icons are fine. */
export function iconText(icon: HTMLCanvasElement, label: string | number, cls?: string): HTMLElement {
  return h('span', { class: ['icon-text', cls] }, iconEl(icon), h('span', label));
}

// ----- tabs -----------------------------------------------------------------------------------------

export interface TabItem {
  id: string;
  label: string | Node;
  /** Element id for the tab button (stable e2e hooks, e.g. "tab-login"). */
  elId?: string;
  title?: string;
}

export interface TabsHandle {
  el: HTMLElement;
  active(): string;
  /** Select a tab; `emit` (default true) calls onChange. */
  select(id: string, emit?: boolean): void;
  /** Show a small count badge on a tab (null/0/'' hides it). */
  setBadge(id: string, n: number | string | null): void;
}

/** Accessible tab strip (`div.tabs[role=tablist] > button.tab[role=tab][data-tab]`, `.active` on the selected). */
export function tabs(items: TabItem[], initial: string, onChange: (id: string) => void, cls?: string): TabsHandle {
  const el = h('div', { class: ['tabs', cls], attrs: { role: 'tablist' } });
  const buttons = new Map<string, HTMLButtonElement>();
  let current = initial;
  const select = (id: string, emit = true) => {
    if (!buttons.has(id)) return;
    current = id;
    for (const [bid, b] of buttons) {
      const on = bid === id;
      b.classList.toggle('active', on);
      b.setAttribute('aria-selected', String(on));
      b.tabIndex = on ? 0 : -1;
    }
    if (emit) onChange(id);
  };
  for (const it of items) {
    const b = h('button', {
      type: 'button', class: 'tab', id: it.elId, dataset: { tab: it.id },
      attrs: { role: 'tab', 'aria-selected': 'false' },
      onClick: () => select(it.id),
      onKeyDown: (ev: KeyboardEvent) => {
        if (ev.key !== 'ArrowRight' && ev.key !== 'ArrowLeft') return;
        ev.preventDefault();
        const ids = items.map((i) => i.id);
        const next = ids[(ids.indexOf(it.id) + (ev.key === 'ArrowRight' ? 1 : ids.length - 1)) % ids.length];
        select(next);
        buttons.get(next)?.focus();
      },
    }, h('span', { class: 'tab-label' }, it.label), h('span', { class: 'tab-badge', hidden: true }));
    if (it.title) tip(b, it.title);
    buttons.set(it.id, b);
    el.appendChild(b);
  }
  select(initial, false);
  return {
    el,
    active: () => current,
    select,
    setBadge(id, n) {
      const badge = buttons.get(id)?.querySelector('.tab-badge') as HTMLElement | null;
      if (!badge) return;
      const show = n !== null && n !== 0 && n !== '';
      badge.hidden = !show;
      badge.textContent = show ? String(n) : '';
    },
  };
}

// ----- tooltips -------------------------------------------------------------------------------------

type TipContent = string | Node | (() => string | Node | null);
const tipContent = new WeakMap<HTMLElement, TipContent>();
let tipEl: HTMLElement | null = null;
let tipOwner: HTMLElement | null = null;
let tipTimer: ReturnType<typeof setTimeout> | null = null;
let tipX = 0;
let tipY = 0;

function tipNode(): HTMLElement {
  if (!tipEl || !tipEl.isConnected) {
    tipEl = h('div', { id: 'ui-tip', class: 'ui-tip', attrs: { role: 'tooltip' }, hidden: true });
    document.body.appendChild(tipEl);
  }
  return tipEl;
}

function placeTip(): void {
  if (!tipEl || tipEl.hidden) return;
  const pad = 14;
  const w = tipEl.offsetWidth;
  const hgt = tipEl.offsetHeight;
  let x = tipX + pad;
  let y = tipY + pad + 4;
  if (x + w > window.innerWidth - 6) x = Math.max(6, tipX - w - pad);
  if (y + hgt > window.innerHeight - 6) y = Math.max(6, tipY - hgt - pad);
  tipEl.style.left = `${Math.round(x)}px`;
  tipEl.style.top = `${Math.round(y)}px`;
}

/** Hide the shared tooltip (e.g. when a dialog closes). */
export function hideTip(): void {
  if (tipTimer) clearTimeout(tipTimer);
  tipTimer = null;
  tipOwner = null;
  if (tipEl) tipEl.hidden = true;
}

function showTip(owner: HTMLElement): void {
  const content = tipContent.get(owner);
  if (!content || !owner.isConnected) return;
  const value = typeof content === 'function' ? content() : content;
  if (value == null || value === '') return;
  const node = tipNode();
  clear(node);
  if (typeof value === 'string') node.textContent = value;
  else node.appendChild(value instanceof Node && value.parentNode ? value.cloneNode(true) : value);
  node.hidden = false;
  tipOwner = owner;
  placeTip();
}

/**
 * Attach a themed tooltip to `el` (shown after a short hover delay, follows the mouse, hidden on press).
 * `content` may be a string (text), a Node, or a function evaluated each time the tooltip opens.
 * Calling tip() again on the same element replaces the content. Returns `el`.
 */
export function tip<T extends HTMLElement>(el: T, content: TipContent): T {
  const had = tipContent.has(el);
  tipContent.set(el, content);
  if (typeof content === 'string' && !el.hasAttribute('aria-label') && !el.textContent?.trim()) el.setAttribute('aria-label', content);
  if (had) return el;
  el.addEventListener('mouseenter', (ev) => {
    tipX = ev.clientX;
    tipY = ev.clientY;
    if (tipTimer) clearTimeout(tipTimer);
    tipTimer = setTimeout(() => showTip(el), 280);
  });
  el.addEventListener('mousemove', (ev) => {
    tipX = ev.clientX;
    tipY = ev.clientY;
    if (tipOwner === el) placeTip();
  });
  el.addEventListener('mouseleave', hideTip);
  el.addEventListener('mousedown', hideTip);
  el.addEventListener('focus', () => {
    const r = el.getBoundingClientRect();
    tipX = r.left;
    tipY = r.bottom - 8;
    if (tipTimer) clearTimeout(tipTimer);
    tipTimer = setTimeout(() => showTip(el), 500);
  });
  el.addEventListener('blur', hideTip);
  return el;
}

// ----- input helpers --------------------------------------------------------------------------------

/** True when keyboard input should go to a text field (keyboard shortcuts must ignore the key). */
export function isTyping(target?: EventTarget | null): boolean {
  const el = (target ?? document.activeElement) as HTMLElement | null;
  if (!el || !(el instanceof HTMLElement)) return false;
  if (el.isContentEditable) return true;
  const tag = el.tagName;
  if (tag === 'TEXTAREA' || tag === 'SELECT') return true;
  if (tag !== 'INPUT') return false;
  const type = (el as HTMLInputElement).type;
  return !['button', 'checkbox', 'radio', 'range', 'submit', 'reset', 'color', 'file', 'image'].includes(type);
}
