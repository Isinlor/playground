// Shared building blocks for the dialogs (owner: agent "ui-modals"): sprite images, army slots, creature
// stat blocks, amount pickers, count descriptors and strength estimates.
import type { ArmyStack, CreatureDef, CreatureId, FactionId, Hero } from '../../../shared/types';
import { ABILITY_NAMES, getCreature } from '../../../shared/data/creatures';
import { FACTIONS } from '../../../shared/data/factions';
import { heroTotalStats, toRoman } from '../../../shared/rules';
import { creatureSprite } from '../../render/creatures';
import { heroPortrait } from '../../render/heroes';
import { button, fmtNum, h, tip, type Child } from '../dom';
import { iconEl, miscIcon, type MiscIconName } from '../icons';

// ----- canvas -> <img> ----------------------------------------------------------------------------------

const urlCache = new WeakMap<HTMLCanvasElement, string>();

/** An <img> showing a (cached) canvas. The data URL is computed once per canvas object, so the same
 *  sprite can appear many times and dialogs can re-render cheaply. */
export function canvasImg(canvas: HTMLCanvasElement, cls?: string, alt = '', cssSize?: number): HTMLImageElement {
  let url = urlCache.get(canvas);
  if (!url) {
    try {
      url = canvas.toDataURL('image/png');
    } catch {
      url = '';
    }
    urlCache.set(canvas, url);
  }
  const img = h('img', { class: cls, src: url, alt, draggable: false, attrs: { decoding: 'async' } });
  if (cssSize) {
    img.width = cssSize;
    img.height = cssSize;
  }
  return img;
}

/** Device-pixel-aware size for procedural art drawn at `css` CSS pixels. */
export function dpr(css: number): number {
  return Math.round(css * Math.min(2, Math.max(1, window.devicePixelRatio || 1)));
}

/** Creature idle sprite as an <img> whose box is `box` CSS px square (feet at the bottom). Small creatures are
 *  zoomed so every figure fills its frame similarly (see fittedSprite). */
export function creatureImg(id: CreatureId, box: number, cls = 'creature-img', facing: 1 | -1 = 1): HTMLImageElement {
  let canvas: HTMLCanvasElement;
  try {
    canvas = fittedSprite(id, dpr(box), facing);
  } catch {
    canvas = document.createElement('canvas');
  }
  const img = canvasImg(canvas, cls, getCreatureSafe(id)?.name ?? '', box);
  return img;
}

interface Bounds { x0: number; y0: number; x1: number; y1: number }
const boundsCache = new WeakMap<HTMLCanvasElement, Bounds | null>();
const fitCache = new Map<string, HTMLCanvasElement>();

let scratch: CanvasRenderingContext2D | null = null;

/** RGBA pixels of a canvas, read through one reusable scratch canvas created with `willReadFrequently`
 *  (reading the art canvases themselves would make the browser keep them on the CPU and warn). */
export function readPixels(src: HTMLCanvasElement): Uint8ClampedArray | null {
  const w = src.width, hh = src.height;
  if (!w || !hh) return null;
  try {
    if (!scratch) scratch = document.createElement('canvas').getContext('2d', { willReadFrequently: true });
    if (!scratch) return null;
    const c = scratch.canvas;
    if (c.width < w || c.height < hh) {
      c.width = Math.max(c.width, w);
      c.height = Math.max(c.height, hh);
    }
    scratch.clearRect(0, 0, w, hh);
    scratch.drawImage(src, 0, 0);
    return scratch.getImageData(0, 0, w, hh).data;
  } catch {
    return null;
  }
}

/** Bounding box of the visible pixels of a canvas (null when fully transparent). */
function alphaBounds(c: HTMLCanvasElement): Bounds | null {
  if (boundsCache.has(c)) return boundsCache.get(c) ?? null;
  let out: Bounds | null = null;
  try {
    const w = c.width, hh = c.height;
    const data = readPixels(c);
    if (data) {
      let x0 = w, y0 = hh, x1 = -1, y1 = -1;
      for (let y = 0; y < hh; y++) {
        for (let x = 0; x < w; x++) {
          if (data[(y * w + x) * 4 + 3] > 40) {
            if (x < x0) x0 = x;
            if (x > x1) x1 = x;
            if (y < y0) y0 = y;
            if (y > y1) y1 = y;
          }
        }
      }
      if (x1 >= 0) out = { x0, y0, x1: x1 + 1, y1: y1 + 1 };
    }
  } catch {
    out = null;
  }
  boundsCache.set(c, out);
  return out;
}

/** A `px`-square canvas with the creature's idle figure standing on the bottom edge, zoomed (up to 1.9x) so
 *  that it fills ~90% of the height without being cut at the sides. The renderer draws figures in proportion
 *  to their art scale (a militiaman is about half the square, a colossus fills it), which reads well on the
 *  battlefield but leaves small creatures lost in a slot. */
function fittedSprite(id: CreatureId, px: number, facing: 1 | -1): HTMLCanvasElement {
  const key = `${id}|${px}|${facing}`;
  const hit = fitCache.get(key);
  if (hit) return hit;
  const base = creatureSprite(id, px / 1.6, facing);
  const b = alphaBounds(base);
  const side = base.width;
  let z = 1;
  if (b) {
    const half = Math.max(side / 2 - b.x0, b.x1 - side / 2, 1);
    z = Math.min(1.9, (0.9 * side) / Math.max(1, side - b.y0), (0.49 * side) / half);
  }
  let out = base;
  if (z > 1.04) {
    const big = creatureSprite(id, Math.round(px * z) / 1.6, facing);
    out = document.createElement('canvas');
    out.width = out.height = side;
    const g = out.getContext('2d');
    // keep the feet on the bottom edge and the figure centred
    g?.drawImage(big, Math.round((side - big.width) / 2), side - big.height);
  }
  if (fitCache.size > 400) fitCache.clear();
  fitCache.set(key, out);
  return out;
}

/** Hero portrait as an <img> (`box` CSS px square). */
export function portraitImg(hero: { portrait: number; faction: FactionId; heroClass: string }, box: number, cls = 'portrait-img'): HTMLImageElement {
  return canvasImg(heroPortrait(hero, dpr(box)), cls, '', box);
}

export function getCreatureSafe(id: CreatureId): CreatureDef | null {
  try {
    return getCreature(id);
  } catch {
    return null;
  }
}

// ----- numbers & descriptors -------------------------------------------------------------------------------

const DESCRIPTORS: [number, string, string][] = [
  [500, 'Legion', '500+'], [250, 'Swarm', '250-499'], [100, 'Throng', '100-249'], [50, 'Horde', '50-99'],
  [20, 'Lots', '20-49'], [10, 'Pack', '10-19'], [5, 'Several', '5-9'], [1, 'Few', '1-4'],
];

/** Genre-style vague army size: Few 1-4, Several 5-9, Pack 10-19, Lots 20-49, Horde 50-99, Throng 100-249,
 *  Swarm 250-499, Legion 500+. */
export function countDescriptor(n: number): { word: string; range: string } {
  for (const [min, word, range] of DESCRIPTORS) if (n >= min) return { word, range };
  return { word: 'None', range: '0' };
}

export type StrengthLevel = 'trivial' | 'weak' | 'even' | 'strong' | 'deadly';

/** Rough threat of `enemy` army value against `own` army value. */
export function strengthEstimate(enemy: number, own: number): { level: StrengthLevel; label: string } {
  if (!(own > 0)) return { level: 'deadly', label: enemy > 0 ? 'Deadly' : 'Trivial' };
  const r = enemy / own;
  if (r < 0.25) return { level: 'trivial', label: 'Trivial' };
  if (r < 0.6) return { level: 'weak', label: 'Weak' };
  if (r < 1.25) return { level: 'even', label: 'Even match' };
  if (r < 2.5) return { level: 'strong', label: 'Strong' };
  return { level: 'deadly', label: 'Deadly' };
}

export function signed(n: number): string {
  return n > 0 ? `+${n}` : String(n);
}

export function roman(n: number): string {
  try {
    return toRoman(n);
  } catch {
    return String(n);
  }
}

// ----- creatures ------------------------------------------------------------------------------------------

/** Name of a stack: "12 Militia" / "1 Lancer". */
export function stackName(stack: ArmyStack): string {
  const def = getCreatureSafe(stack.creature);
  if (!def) return `${stack.count} ${stack.creature}`;
  return `${fmtNum(stack.count)} ${stack.count === 1 ? def.name : def.plural}`;
}

interface StatLine {
  stat: 'attack' | 'defense' | 'damage' | 'hp' | 'speed' | 'shots' | 'growth';
  label: string;
  value: string;
  bonus?: number;
}

const STAT_ICON: Record<StatLine['stat'], MiscIconName> = {
  attack: 'attack', defense: 'defense', damage: 'damage', hp: 'hp', speed: 'speed', shots: 'shots', growth: 'clock',
};

/** Creature stat grid (attack, defense, damage, health, speed, shots[, growth]); hero bonuses shown in green. */
export function creatureStats(def: CreatureDef, opts: { hero?: Hero | null; growth?: number | null } = {}): HTMLElement {
  const t = opts.hero ? heroTotalStats(opts.hero) : null;
  const lines: StatLine[] = [
    { stat: 'attack', label: 'Attack', value: String(def.attack + (t?.attack ?? 0)), bonus: t?.attack },
    { stat: 'defense', label: 'Defense', value: String(def.defense + (t?.defense ?? 0)), bonus: t?.defense },
    { stat: 'damage', label: 'Damage', value: def.minDamage === def.maxDamage ? String(def.minDamage) : `${def.minDamage}–${def.maxDamage}` },
    { stat: 'hp', label: 'Health', value: String(def.hp) },
    { stat: 'speed', label: 'Speed', value: String(def.speed) },
  ];
  if (def.shots > 0) lines.push({ stat: 'shots', label: 'Shots', value: String(def.shots) });
  if (opts.growth != null) lines.push({ stat: 'growth', label: 'Growth', value: `${opts.growth}/wk` });
  return h('dl', { class: 'cstats' }, lines.map((l) => h('div', { class: ['cstat', `cstat-${l.stat}`] },
    h('dt', iconEl(miscIcon(STAT_ICON[l.stat], 14), 'cstat-ico'), h('span', l.label)),
    h('dd', l.value, l.bonus ? h('span', { class: 'cstat-bonus' }, ` (${signed(l.bonus)})`) : null))));
}

/** Ability chips ("Ranged", "Flying", ...). Empty list renders nothing. */
export function abilityList(def: CreatureDef): HTMLElement | null {
  if (!def.abilities.length) return null;
  return h('ul', { class: 'ability-list', attrs: { 'aria-label': 'Abilities' } },
    def.abilities.map((a) => h('li', { class: 'ability-chip' }, ABILITY_NAMES[a] ?? a)));
}

/** "Tier III · Dominion" line. */
export function creatureTierLine(def: CreatureDef): string {
  const fac = def.faction === 'neutral' ? 'Neutral' : FACTIONS[def.faction]?.short ?? def.faction;
  return `Tier ${roman(def.tier)} · ${fac}`;
}

// ----- army slots -----------------------------------------------------------------------------------------

export interface SlotOptions {
  stack: ArmyStack | null;
  /** Show the exact count (default) or a vague descriptor (enemy armies). */
  exact?: boolean;
  selected?: boolean;
  /** Highlight as a possible drop/transfer target. */
  target?: boolean;
  disabled?: boolean;
  /** CSS box size of the slot sprite (default 56). */
  box?: number;
  /** Accessible label prefix, e.g. "Garrison slot 3". */
  label?: string;
  key?: string;
  dataset?: Record<string, string | number>;
  extraTip?: string;
  onClick?: (ev: MouseEvent) => void;
  /** Right-click / info action. */
  onInfo?: () => void;
  facing?: 1 | -1;
}

/** One army slot button (`button.army-slot`, `.is-empty`, `.is-selected`, `.is-target`). */
export function armySlot(o: SlotOptions): HTMLButtonElement {
  const s = o.stack && o.stack.count > 0 ? o.stack : null;
  const box = o.box ?? 56;
  const def = s ? getCreatureSafe(s.creature) : null;
  const exact = o.exact !== false;
  const countText = s ? (exact ? fmtNum(s.count) : countDescriptor(s.count).word) : '';
  const name = s ? (exact ? stackName(s) : `${countDescriptor(s.count).word} ${def?.plural ?? s.creature}`) : 'Empty slot';
  const b = h('button', {
    type: 'button',
    class: ['army-slot', !s && 'is-empty', o.selected && 'is-selected', o.target && 'is-target', !exact && 'is-vague'],
    disabled: !!o.disabled,
    dataset: { key: o.key, ...(o.dataset ?? {}) },
    style: o.box ? { '--slot-box': `${o.box}px` } : undefined,
    attrs: { 'aria-label': `${o.label ? `${o.label}: ` : ''}${name}`, 'aria-pressed': o.selected ? 'true' : null },
  });
  if (s) {
    b.appendChild(creatureImg(s.creature, box, 'slot-sprite', o.facing ?? 1));
    b.appendChild(h('span', { class: 'slot-count' }, countText));
  } else {
    b.appendChild(h('span', { class: 'slot-empty-mark', attrs: { 'aria-hidden': 'true' } }));
  }
  if (o.onClick) b.addEventListener('click', (ev) => o.onClick!(ev));
  if (o.onInfo && s) {
    b.addEventListener('contextmenu', (ev) => {
      ev.preventDefault();
      o.onInfo!();
    });
  }
  if (s) tip(b, () => h('div', { class: 'tip-stack' }, h('b', name), def ? h('div', creatureTierLine(def)) : null, o.extraTip ? h('div', { class: 'tip-hint' }, o.extraTip) : null));
  else if (o.extraTip) tip(b, o.extraTip);
  return b;
}

// ----- amount picker ------------------------------------------------------------------------------------------

export interface AmountPickerOptions {
  min?: number;
  max: number;
  value: number;
  /** data-key prefix so focus survives re-renders. */
  key: string;
  label?: string;
  onChange(v: number): void;
  /** Label of the max button (default "Max"). */
  maxLabel?: string;
}

export interface AmountPicker {
  el: HTMLElement;
  get(): number;
  set(v: number, emit?: boolean): void;
}

/** [−] [slider] [+] [number] [Max] (`div.amount-picker`). */
export function amountPicker(o: AmountPickerOptions): AmountPicker {
  const min = Math.max(0, Math.floor(o.min ?? 0));
  const max = Math.max(min, Math.floor(Number.isFinite(o.max) ? o.max : min));
  let value = clampInt(o.value, min, max);
  const off = max <= min;
  const range = h('input', {
    type: 'range', class: 'amt-range', min: String(min), max: String(max), step: '1', value: String(value), disabled: off,
    dataset: { key: `${o.key}-range` }, attrs: { 'aria-label': o.label ?? 'Amount' },
  });
  const num = h('input', {
    type: 'number', class: 'num-input amt-num', min: String(min), max: String(max), step: '1', value: String(value), disabled: off,
    dataset: { key: `${o.key}-num` }, attrs: { 'aria-label': o.label ?? 'Amount', inputmode: 'numeric' },
  });
  const set = (v: number, emit = true, from?: 'range' | 'num') => {
    value = clampInt(v, min, max);
    if (from !== 'range') range.value = String(value);
    if (from !== 'num') num.value = String(value);
    range.style.setProperty('--fill', `${max > min ? ((value - min) / (max - min)) * 100 : 0}%`);
    if (emit) o.onChange(value);
  };
  range.addEventListener('input', () => set(Number(range.value), true, 'range'));
  num.addEventListener('input', () => {
    if (num.value !== '') set(Number(num.value), true, 'num');
  });
  num.addEventListener('change', () => set(Number(num.value)));
  const dec = button('−', () => set(value - 1), { size: 'small', class: 'amt-step', title: 'One less', disabled: off, dataset: { key: `${o.key}-dec` } });
  const inc = button('+', () => set(value + 1), { size: 'small', class: 'amt-step', title: 'One more', disabled: off, dataset: { key: `${o.key}-inc` } });
  const mx = button(o.maxLabel ?? 'Max', () => set(max), { size: 'small', class: 'amt-max', disabled: off, dataset: { key: `${o.key}-max` } });
  set(value, false);
  const el = h('div', { class: ['amount-picker', off && 'is-off'] }, dec, range, inc, num, mx);
  return { el, get: () => value, set: (v, emit = true) => set(v, emit) };
}

function clampInt(v: number, min: number, max: number): number {
  const n = Math.floor(Number.isFinite(v) ? v : min);
  return Math.min(max, Math.max(min, n));
}

// ----- misc --------------------------------------------------------------------------------------------------

/** Small colored banner swatch for a player color. */
export function colorSwatch(main: string, dark: string, title?: string): HTMLElement {
  const el = h('span', { class: 'color-swatch', style: { '--sw-main': main, '--sw-dark': dark }, attrs: { 'aria-hidden': title ? null : 'true' } });
  if (title) {
    el.setAttribute('role', 'img');
    el.setAttribute('aria-label', title);
  }
  return el;
}

/** Dim " (you)" marker after the player's own name (omitted when the name already reads "You"). */
export function youTag(name: string | null | undefined): HTMLElement | null {
  return (name ?? '').trim().toLowerCase() === 'you' ? null : h('span', { class: 'you-tag' }, ' (you)');
}

/** Empty-state message box. */
export function emptyNote(text: Child, cls?: string): HTMLElement {
  return h('div', { class: ['empty-note', cls] }, text);
}

/** A labelled key/value row for info lists. */
export function kv(label: string, value: Child, cls?: string): HTMLElement {
  return h('div', { class: ['kv', cls] }, h('span', { class: 'kv-k' }, label), h('span', { class: 'kv-v' }, value));
}
