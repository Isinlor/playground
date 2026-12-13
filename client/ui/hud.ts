// =============================================================================
// client/ui/hud.ts — in-game HUD (owner: agent "ui-core").
//
// Stable element hooks (e2e):
//   #top-bar
//     .tb-player                                  own crest + name (player color)
//     .res[data-res=<gold|wood|ore|aether|moonstone>] > .res-amt   resource amounts
//     #tb-date > #tb-day ("Week W, Day D") + #tb-countdown ("m:ss" to the next day)
//     #btn-kingdom #btn-market #btn-alliance #btn-ranking #btn-menu
//     #tb-menu dropdown: #btn-help, #btn-logout; when the player holds no town also .menu-faction[data-faction] + #btn-restart
//   #side-content
//     #hero-card (selected hero; .portrait-frame opens the hero screen)   #btn-levelup (pending level-ups)
//     #btn-next-hero #btn-hero #btn-spellbook #btn-town
//     #hero-list > .hero-row[data-hero=<id>]      click: select + center map, double click: hero screen
//     #town-list > .town-row[data-town=<id>]      click: center map, double click: town screen
//     #online-list > .player-row[data-player=<id>] click: whisper to that player
//   #bottom-bar > #ticker (latest event/notice; click toggles #event-log > .event-row, repeats folded into .event-count)
//   #chat-root (see client/ui/chat.ts: #chat-input, #chat-log, #chat-tab-*, #chat-toggle)
//   #toast-root > .toast.toast-<info|good|bad>    (bridge.toast is implemented here)
//   #reconnect-banner                              shown while the connection is lost after having been up
// Keyboard (ignored while typing or while a dialog is open): H hero screen, T town, M market, K kingdom,
//   L leaderboard, C chat, N / Space next hero, Esc closes dialogs / menus.
// =============================================================================
import type { UIBridge } from '../bridge';
import type { Net } from '../net';
import type { Store } from '../store';
import type {
  BuildingId, FactionId, GameEvent, Hero, PlayerPublic, PrimaryStat, ResourceId, Resources, TerrainId, TownObj,
} from '../../shared/types';
import { FACTION_IDS, PRIMARY_STATS, RESOURCE_IDS, TERRAIN_IDS } from '../../shared/types';
import { NO_REALM_TEXT } from '../../shared/protocol';
import { BASE_MANA_PER_KNOWLEDGE, MAX_LEVEL, RESOURCE_NAMES, playerColor } from '../../shared/constants';
import { FACTIONS, HERO_CLASSES } from '../../shared/data/factions';
import { getCreature } from '../../shared/data/creatures';
import { buildingName } from '../../shared/data/buildings';
import {
  dailyIncome, dayOfWeek, heroMaxMana, heroMaxMovement, heroTotalStats, townLevel, weekOfDay, xpForLevel,
} from '../../shared/rules';
import { creatureSprite } from '../render/creatures';
import { heroPortrait } from '../render/heroes';
import { buildingIcon } from '../render/town';
import {
  append, button, clear, fmtClock, fmtNum, fmtShort, fmtTime, gainView, h, isTyping, kbd, meter, sectionTitle, tip,
} from './dom';
import {
  artifactIcon, factionCrest, iconEl, installThemeTextures, miscIcon, resourceIcon, type MiscIconName,
} from './icons';
import { mountChat, type ChatApi } from './chat';

type Kind = 'info' | 'good' | 'bad';

const $ = (id: string) => document.getElementById(id) as HTMLElement | null;

/** Mount the HUD into the static layout of index.html (#top-bar, #side-content, #bottom-bar, #chat-root, #toast-root). */
export function mountHud(store: Store, net: Net, bridge: UIBridge): void {
  installThemeTextures();
  const toasts = new Toasts($('toast-root') ?? document.body);
  bridge.toast = (text: string, kind: Kind = 'info') => toasts.show({ text: String(text ?? ''), kind });

  const ticker = new BottomBar($('bottom-bar'), store);
  const chatRoot = $('chat-root');
  const chat: ChatApi | null = chatRoot ? mountChat(chatRoot, store, net) : null;
  const top = new TopBar($('top-bar'), store, net, bridge);
  const side = new SidePanel($('side-content'), store, bridge, (name) => chat?.whisper(name));
  const banner = new ReconnectBanner(store, bridge);
  void banner;

  // ----- events -> toasts + ticker -----
  // World news (game events) that arrives while the battle overlay is up waits until it closes: a toast there
  // would cover the enemy's top ranks and the result dialog. Notices and errors show at once: they answer the
  // player's orders or concern the battle or the session (the switch to auto battle, the kick when the account
  // is opened in another window).
  const battleRoot = $('battle-root');
  const overlayUp = () => !!battleRoot && !battleRoot.hidden;
  if (battleRoot && typeof MutationObserver !== 'undefined') {
    new MutationObserver(() => {
      if (battleRoot.hidden) toasts.release();
    }).observe(battleRoot, { attributes: true, attributeFilter: ['hidden'] });
  }
  const announce = (t: ToastSpec, holdInBattle = false) => {
    if (holdInBattle && overlayUp()) toasts.hold(t);
    else toasts.show(t);
    ticker.push(t.text, t.kind ?? 'info', t.icon ?? null);
  };
  store.on('notice', (p: { text: string; kind: Kind }) => announce({ text: p.text, kind: p.kind ?? 'info' }));
  store.on('error', (msg: string) => announce({ text: String(msg), kind: 'bad', icon: miscIcon('damage', 22) }));
  store.on('event', (ev: GameEvent) => {
    const t = eventToast(ev, store, bridge);
    if (t) announce(t, true);
    else ticker.push(ev.text, 'info', null);
  });
  // held news belongs to the session that received it: a kick, a logout or an expired session drops it
  store.on('auth', (p: { ok: boolean }) => {
    if (!p?.ok) toasts.clearHeld();
  });
  store.on('battle', () => {
    top.closeMenu();
    ticker.closeLog();
  });
  // the login notice for a player without a realm goes away once they hold a town or lead a hero again
  const realmBack = () => {
    if (store.myTowns().length || store.myHeroes().length) toasts.drop(NO_REALM_TEXT);
  };
  store.on('init', realmBack);
  store.on('sync', realmBack);

  // ----- keyboard -----
  // A battle owns the keyboard from its first message (the overlay may still wait for the walk to end)
  // until its result dialog is closed (store.battle is already cleared while the result shows).
  const battleVisible = () => {
    const b = $('battle-root');
    return !!store.battle || (!!b && !b.hidden);
  };
  window.addEventListener('keydown', (ev) => {
    if (ev.ctrlKey || ev.metaKey || ev.altKey) return;
    const game = $('game-root');
    if (!game || game.hidden) return;
    if (ev.key === 'Escape') {
      if (top.closeMenu() || ticker.closeLog()) return;
      if (isTyping(ev.target)) {
        (ev.target as HTMLElement).blur();
        return;
      }
      if (!ev.defaultPrevented && bridge.isModalOpen()) bridge.closeModals();
      return;
    }
    if (ev.defaultPrevented || ev.repeat || isTyping(ev.target) || battleVisible() || bridge.isModalOpen()) return;
    const hero = store.selectedHero();
    switch (ev.key.toLowerCase()) {
      case 'h':
        if (hero) bridge.openHero(hero.id);
        break;
      case 't': {
        const town = townForHotkey(store);
        if (town) bridge.openTown(town.id);
        else bridge.toast('You hold no town.', 'info');
        break;
      }
      case 'm':
        bridge.openMarket(marketTown(store)?.id);
        break;
      case 'k':
        bridge.openKingdom();
        break;
      case 'l':
        net.send({ t: 'requestLeaderboard' });
        bridge.openLeaderboard();
        break;
      case 'c':
        chat?.focus();
        break;
      case 'n':
      case ' ':
        side.nextHero();
        break;
      case '?':
        bridge.openHelp();
        break;
      default:
        return;
    }
    ev.preventDefault();
  });

  // ----- render scheduling -----
  let pending = false;
  const renderAll = () => {
    if (pending) return;
    pending = true;
    requestAnimationFrame(() => {
      pending = false;
      side.render();
      top.renderPlayer();
    });
  };
  for (const e of ['sync', 'select', 'init', 'alliances', 'leaderboard'] as const) store.on(e, renderAll);
  store.on('you', () => {
    top.renderResources(true);
    renderAll();
  });
  store.on('time', () => top.renderTime());
  store.on('init', () => top.renderResources(false));
  top.renderResources(false);
  top.renderTime();
  side.render();
  top.renderPlayer();
}

// ----- helpers ----------------------------------------------------------------------------------------------

function townForHotkey(store: Store): TownObj | undefined {
  const hero = store.selectedHero();
  if (hero) {
    const t = store.townOfHero(hero.id);
    if (t && t.owner === store.playerId) return t;
  }
  return store.myTowns()[0];
}

function marketTown(store: Store): TownObj | undefined {
  const hero = store.selectedHero();
  const here = hero ? store.townOfHero(hero.id) : undefined;
  if (here && here.owner === store.playerId && here.buildings.includes('market')) return here;
  const towns = store.myTowns();
  return towns.find((t) => t.buildings.includes('market')) ?? (here && here.owner === store.playerId ? here : towns[0]);
}

const PORTRAIT_SIZE = 72;
const ARMY_SPRITE_SIZE = 32;
const STAT_GLYPH: Record<PrimaryStat, MiscIconName> = { attack: 'attack', defense: 'defense', power: 'power', knowledge: 'knowledge' };
const STAT_LABEL: Record<PrimaryStat, string> = { attack: 'Attack', defense: 'Defense', power: 'Spell power', knowledge: 'Knowledge' };
const STAT_HINT: Record<PrimaryStat, string> = {
  attack: 'Added to the attack of every creature in the army.',
  defense: 'Added to the defense of every creature in the army.',
  power: 'Strength and duration of the spells the hero casts.',
  knowledge: `Each point holds ${BASE_MANA_PER_KNOWLEDGE} mana.`,
};
const TERRAIN_LABEL: Record<TerrainId, string> = {
  grass: 'Grassland', dirt: 'Dirt road', sand: 'Sands', snow: 'Snowfield', swamp: 'Swamp', rough: 'Rough land', lava: 'Ashlands', water: 'Shore',
};
const HALL_IDS: readonly BuildingId[] = ['hall1', 'hall2', 'hall3', 'hall4'];
const FORT_IDS: readonly BuildingId[] = ['fort1', 'fort2', 'fort3'];

function heroClassName(hero: { heroClass: string }): string {
  return HERO_CLASSES[hero.heroClass]?.name ?? hero.heroClass;
}

/** Creature sprite whose figure is about `height` px tall whatever the creature's art scale (null if unknown). */
function safeSprite(creature: string, height: number): HTMLCanvasElement | null {
  try {
    const scale = getCreature(creature).art.scale || 1;
    const size = Math.round(Math.max(height * 0.7, Math.min(height * 1.25, height / scale)));
    return creatureSprite(creature, size, 1);
  } catch {
    return null;
  }
}

/** Replace `container`'s keyed children with rows for `items`, reusing existing row elements by key. */
function syncRows<T>(container: HTMLElement, items: T[], key: (t: T) => string, create: (t: T) => HTMLElement, update: (el: HTMLElement, t: T) => void, empty: string): void {
  const existing = new Map<string, HTMLElement>();
  for (const child of Array.from(container.children) as HTMLElement[]) {
    const k = child.dataset.key;
    if (k) existing.set(k, child);
    else child.remove();
  }
  let prev: Element | null = null;
  for (const it of items) {
    const k = key(it);
    let el = existing.get(k);
    if (el) existing.delete(k);
    else {
      el = create(it);
      el.dataset.key = k;
    }
    update(el, it);
    const want: Element | null = prev ? prev.nextElementSibling : container.firstElementChild;
    if (want !== el) container.insertBefore(el, want);
    prev = el;
  }
  for (const el of existing.values()) el.remove();
  if (!items.length) container.appendChild(h('div', { class: 'list-empty' }, empty));
}

/** Click vs double click on one element without re-render races (`dblclick` alone is unreliable here). */
function clicks(el: HTMLElement, single: () => void, double: () => void): void {
  let last = 0;
  el.addEventListener('click', () => {
    const now = performance.now();
    if (now - last < 380) {
      last = 0;
      double();
    } else {
      last = now;
      single();
    }
  });
  el.addEventListener('keydown', (ev) => {
    if (ev.key === 'Enter') {
      ev.preventDefault();
      double();
    } else if (ev.key === ' ') {
      ev.preventDefault();
      single();
    }
  });
}

// ----- top bar ----------------------------------------------------------------------------------------------

class TopBar {
  private amounts = new Map<ResourceId, HTMLElement>();
  private boxes = new Map<ResourceId, HTMLElement>();
  private prev: Resources | null = null;
  private dayEl = h('span', { id: 'tb-day', class: 'tb-day' }, 'Week 1, Day 1');
  private clockEl = h('span', { id: 'tb-countdown' }, '0:00');
  private clockBox = h('span', { class: 'tb-clock' }, iconEl(miscIcon('clock', 14)), this.clockEl);
  private progFill = h('div');
  private playerBox = h('div', { class: 'tb-player' });
  private menu: HTMLElement | null = null;
  private menuBtn: HTMLButtonElement;

  constructor(private root: HTMLElement | null, private store: Store, private net: Net, private bridge: UIBridge) {
    this.menuBtn = button('Menu', () => this.toggleMenu(), { id: 'btn-menu', icon: menuGlyph(), title: 'Game menu' });
    if (!root) return;
    clear(root);
    const res = h('div', { class: 'tb-res', attrs: { role: 'group', 'aria-label': 'Resources' } });
    for (const r of RESOURCE_IDS) {
      const amt = h('span', { class: 'res-amt num' }, '0');
      const box = h('div', { class: 'res', dataset: { res: r } }, iconEl(resourceIcon(r, 22)), amt);
      tip(box, () => this.resourceTip(r));
      this.amounts.set(r, amt);
      this.boxes.set(r, box);
      res.appendChild(box);
    }
    const date = h('div', { id: 'tb-date', class: 'tb-date' },
      h('div', { class: 'tb-date-main' }, this.dayEl, this.clockBox),
      h('div', { class: 'tb-dayprog' }, this.progFill));
    tip(date, () => this.timeTip());
    const btns = h('div', { class: 'tb-buttons' },
      button('Kingdom', () => bridge.openKingdom(), { id: 'btn-kingdom', icon: iconEl(miscIcon('crown', 18)), title: 'Kingdom overview (K)' }),
      button('Market', () => bridge.openMarket(marketTown(store)?.id), { id: 'btn-market', icon: iconEl(resourceIcon('gold', 18)), title: 'Marketplace and trading post (M)' }),
      button('Alliance', () => bridge.openAlliance(), { id: 'btn-alliance', icon: iconEl(miscIcon('morale', 18)), title: 'Alliance' }),
      button('Ranking', () => {
        net.send({ t: 'requestLeaderboard' });
        bridge.openLeaderboard();
      }, { id: 'btn-ranking', icon: iconEl(miscIcon('xp', 18)), title: 'Leaderboard (L)' }),
      h('div', { class: 'tb-menu-wrap' }, this.menuBtn));
    root.append(this.playerBox, h('div', { class: 'tb-sep' }), res, h('div', { class: 'tb-sep' }), date, h('div', { class: 'tb-spacer' }), btns);
    setInterval(() => this.renderTime(), 1000);
    document.addEventListener('pointerdown', (ev) => {
      if (this.menu && !this.menu.contains(ev.target as Node) && !this.menuBtn.contains(ev.target as Node)) this.closeMenu();
    });
  }

  renderPlayer(): void {
    const me = this.store.me;
    if (!me) return;
    const key = `${me.name}|${me.faction}|${me.color}`;
    if (this.playerBox.dataset.key === key) return;
    this.playerBox.dataset.key = key;
    clear(this.playerBox);
    const color = playerColor(me.color);
    this.playerBox.append(
      iconEl(factionCrest(me.faction, 30)),
      h('span', { class: 'tb-player-name', style: { color: color.light } }, me.name));
    tip(this.playerBox, `${me.name} — ${FACTIONS[me.faction]?.name ?? me.faction}\nBanner color: ${color.name}`);
  }

  renderResources(animate: boolean): void {
    const res = this.store.me?.resources;
    if (!res) return;
    for (const r of RESOURCE_IDS) {
      const v = res[r] ?? 0;
      const el = this.amounts.get(r);
      if (!el) continue;
      el.textContent = v >= 1_000_000 ? fmtShort(v) : fmtNum(v);
      const before = this.prev?.[r];
      if (animate && before !== undefined && before !== v) this.flash(r, v - before);
    }
    this.prev = { ...res };
  }

  private flash(r: ResourceId, delta: number): void {
    const box = this.boxes.get(r);
    if (!box) return;
    box.classList.remove('flash-up', 'flash-down');
    void box.offsetWidth; // restart the animation
    box.classList.add(delta > 0 ? 'flash-up' : 'flash-down');
    const d = h('span', { class: ['res-delta', delta > 0 ? 'up' : 'down'] }, `${delta > 0 ? '+' : '−'}${fmtShort(Math.abs(delta))}`);
    box.appendChild(d);
    setTimeout(() => d.remove(), 1700);
  }

  private resourceTip(r: ResourceId): string {
    const have = this.store.me?.resources[r] ?? 0;
    let line = `${RESOURCE_NAMES[r]}: ${fmtNum(have)}`;
    if (this.store.playerId) {
      const inc = dailyIncome(this.store.playerId, this.store.objects.values(), this.store.myHeroes())[r] ?? 0;
      if (inc) line += `\nIncome: +${fmtNum(inc)} per day`;
    }
    return line;
  }

  private timeTip(): string {
    const t = this.store.time;
    if (!t) return 'The calendar of the realm';
    const len = t.dayLengthMs;
    return `Day ${t.day} of the realm (day ${dayOfWeek(t.day)} of week ${weekOfDay(t.day)}).\nA new day dawns in ${fmtTime(this.store.msToNextDay())} — income is paid and heroes rest.\nEach day lasts ${fmtTime(len)}.`;
  }

  renderTime(): void {
    const t = this.store.time;
    if (!t) return;
    this.dayEl.textContent = `Week ${weekOfDay(t.day)}, Day ${dayOfWeek(t.day)}`;
    const left = this.store.msToNextDay();
    this.clockEl.textContent = fmtTime(left);
    this.clockBox.classList.toggle('soon', left < 15_000);
    const frac = t.dayLengthMs > 0 ? 1 - left / t.dayLengthMs : 0;
    this.progFill.style.width = `${(Math.max(0, Math.min(1, frac)) * 100).toFixed(1)}%`;
  }

  private toggleMenu(): void {
    if (this.closeMenu()) return;
    const logout = button('Log out', () => this.logout(), { id: 'btn-logout', variant: 'danger', title: 'Leave the realm (you stay logged out on this device)' });
    const keys: [string, string][] = [
      ['H', 'Hero screen'], ['T', 'Town screen'], ['M', 'Market'], ['K', 'Kingdom overview'], ['L', 'Leaderboard'],
      ['C', 'Chat'], ['N', 'Next hero'], ['?', 'How to play'], ['Esc', 'Close dialogs'],
    ];
    const help = button('How to play', () => {
      this.closeMenu();
      this.bridge.openHelp();
    }, { id: 'btn-help', title: 'The rules in short, and every keyboard shortcut' });
    const grid = h('div', { class: 'menu-keys' });
    for (const [k, label] of keys) grid.append(kbd(k), h('span', label));
    this.menu = h('div', { id: 'tb-menu', class: 'panel dropdown tb-menu', attrs: { role: 'menu' } },
      h('h2', { class: 'panel-title' }, 'Menu'),
      help,
      sectionTitle('Shortcuts'), grid,
      this.store.me && this.store.myTowns().length === 0 ? this.restartSection() : null,
      logout);
    this.menuBtn.parentElement?.appendChild(this.menu);
    this.menuBtn.classList.add('is-active');
    this.menuBtn.setAttribute('aria-expanded', 'true');
    logout.focus();
  }

  /** "Begin anew" (SPEC 2.2 restart): only offered while the player holds no town. */
  private restartSection(): HTMLElement {
    let pick: FactionId = this.store.me?.faction ?? FACTION_IDS[0];
    const picks = h('div', { class: 'menu-factions', attrs: { role: 'radiogroup', 'aria-label': 'Faction for the new start' } });
    const mark = () => {
      for (const c of Array.from(picks.children) as HTMLElement[]) {
        const on = c.dataset.faction === pick;
        c.classList.toggle('selected', on);
        c.setAttribute('aria-checked', String(on));
      }
    };
    for (const f of FACTION_IDS) {
      const b = h('button', { type: 'button', class: 'menu-faction', dataset: { faction: f }, attrs: { role: 'radio' } },
        iconEl(factionCrest(f, 24)), h('span', FACTIONS[f]?.short ?? f));
      tip(b, FACTIONS[f]?.name ?? f);
      b.addEventListener('click', () => {
        pick = f;
        mark();
      });
      picks.appendChild(b);
    }
    mark();
    const go = button('Begin anew', () => {
      // Success shows as the herald's announcement and the new town; a refusal as an error toast.
      this.net.send({ t: 'restart', faction: pick });
      this.closeMenu();
    }, { id: 'btn-restart', variant: 'primary', size: 'small', title: 'Claim a fresh start site with a new hero' });
    return h('div', { class: 'menu-restart' },
      sectionTitle('Begin anew'),
      h('p', { class: 'menu-note' }, 'You hold no town. Raise your banner over a fresh start site; your heroes, mines and trade orders are given up.'),
      picks, go);
  }

  /** Close the menu dropdown; returns true if it was open. */
  closeMenu(): boolean {
    if (!this.menu) return false;
    this.menu.remove();
    this.menu = null;
    this.menuBtn.classList.remove('is-active');
    this.menuBtn.setAttribute('aria-expanded', 'false');
    return true;
  }

  private logout(): void {
    this.closeMenu();
    try {
      this.net.send({ t: 'logout' });
    } catch {
      /* ignore */
    }
    this.store.setToken(null);
    this.bridge.toast('Farewell, my liege…', 'info');
    setTimeout(() => location.reload(), 200);
  }
}

function menuGlyph(): HTMLElement {
  return h('span', { class: 'menu-glyph', attrs: { 'aria-hidden': 'true' } }, h('i'), h('i'), h('i'));
}

// ----- side panel -------------------------------------------------------------------------------------------

class SidePanel {
  private card = h('div', { id: 'hero-card', class: 'hero-card' });
  private heroList = h('div', { id: 'hero-list', class: 'list', attrs: { role: 'listbox', 'aria-label': 'Your heroes' } });
  private townList = h('div', { id: 'town-list', class: 'list', attrs: { role: 'list', 'aria-label': 'Your towns' } });
  private onlineList = h('div', { id: 'online-list', class: 'list', attrs: { role: 'list', 'aria-label': 'Players online' } });
  private heroCount = h('span', { class: 'chip' }, '0');
  private townCount = h('span', { class: 'chip' }, '0');
  private onlineCount = h('span', { class: 'chip' }, '0');
  private btnHero: HTMLButtonElement;
  private btnSpell: HTMLButtonElement;
  private btnTown: HTMLButtonElement;
  private btnNext: HTMLButtonElement;

  constructor(private root: HTMLElement | null, private store: Store, private bridge: UIBridge, private whisper: (name: string) => void) {
    this.btnNext = button('Next', () => this.nextHero(), { id: 'btn-next-hero', size: 'small', icon: iconEl(miscIcon('movement', 15)), title: 'Select the next hero (N)' });
    this.btnHero = button('Hero', () => {
      const hero = store.selectedHero();
      if (hero) bridge.openHero(hero.id);
    }, { id: 'btn-hero', size: 'small', icon: iconEl(miscIcon('attack', 15)), title: 'Hero screen (H)' });
    this.btnSpell = button('Spells', () => {
      const hero = store.selectedHero();
      if (hero) bridge.openSpellbook(hero.id, 'adventure');
    }, { id: 'btn-spellbook', size: 'small', icon: iconEl(miscIcon('mana', 15)), title: 'Spellbook' });
    this.btnTown = button('Town', () => {
      const t = townForHotkey(store);
      if (t) bridge.openTown(t.id);
    }, { id: 'btn-town', size: 'small', icon: iconEl(miscIcon('crown', 15)), title: 'Town screen (T)' });
    if (!root) return;
    clear(root);
    root.append(
      h('div', { class: 'side-section' }, this.card,
        h('div', { class: 'side-actions' }, this.btnNext, this.btnHero, this.btnSpell, this.btnTown)),
      h('div', { class: 'side-section' }, sectionTitle(h('span', 'Heroes ', this.heroCount)), this.heroList),
      h('div', { class: 'side-section' }, sectionTitle(h('span', 'Towns ', this.townCount)), this.townList),
      h('div', { class: 'side-section' }, sectionTitle(h('span', 'Online ', this.onlineCount)), this.onlineList));
  }

  /** Display name of the terrain under (x, y) for the hero card status line. */
  private terrainAt(x: number, y: number): string {
    const map = this.store.map;
    if (!map || x < 0 || y < 0 || x >= map.width || y >= map.height) return 'Wilds';
    return TERRAIN_LABEL[TERRAIN_IDS[map.terrain[y * map.width + x]] ?? 'grass'] ?? 'Wilds';
  }

  nextHero(): void {
    const heroes = this.store.myHeroes();
    if (!heroes.length) return;
    const i = heroes.findIndex((x) => x.id === this.store.selectedHeroId);
    const next = heroes[(i + 1) % heroes.length];
    this.bridge.selectHero(next.id);
    this.bridge.centerMap(next.x, next.y);
  }

  render(): void {
    if (!this.root) return;
    const hero = this.store.selectedHero();
    this.renderCard(hero);
    this.btnHero.disabled = !hero;
    this.btnSpell.disabled = !hero;
    this.btnNext.disabled = this.store.myHeroes().length < 2;
    this.btnTown.disabled = !townForHotkey(this.store);
    this.renderHeroes();
    this.renderTowns();
    this.renderOnline();
  }

  private renderCard(hero: Hero | null): void {
    const card = this.card;
    if (!hero) {
      if (card.dataset.sig === 'none') return;
      card.dataset.sig = 'none';
      clear(card);
      const msg = this.store.myHeroes().length
        ? 'Select a hero.'
        : this.store.myTowns().length ? 'No heroes. Hire one at a tavern.' : 'Your realm has fallen. Open the Menu to begin anew.';
      card.appendChild(h('div', { class: 'hero-card-empty' }, msg));
      return;
    }
    const maxMove = heroMaxMovement(hero);
    const maxMana = heroMaxMana(hero);
    const town = this.store.townOfHero(hero.id);
    const stats = heroTotalStats(hero);
    const terrain = this.terrainAt(hero.x, hero.y);
    const sig = JSON.stringify([hero.id, hero.name, hero.level, hero.xp, hero.movement, maxMove, hero.mana, maxMana, hero.army,
      hero.levelUps.length, hero.inBattle, town?.id ?? null, hero.portrait, stats, hero.x, hero.y]);
    if (card.dataset.sig === sig) return;
    card.dataset.sig = sig;
    clear(card);
    card.dataset.hero = hero.id;

    const portrait = h('div', { class: 'portrait-frame', tabIndex: 0, attrs: { role: 'button', 'aria-label': `Open ${hero.name}` } },
      iconEl(heroPortrait(hero, PORTRAIT_SIZE)),
      h('span', { class: 'lvl-badge' }, String(hero.level)));
    portrait.addEventListener('click', () => this.bridge.openHero(hero.id));
    portrait.addEventListener('keydown', (ev) => {
      if (ev.key === 'Enter' || ev.key === ' ') {
        ev.preventDefault();
        this.bridge.openHero(hero.id);
      }
    });
    const lvl = hero.level;
    const xp0 = xpForLevel(lvl);
    const xp1 = xpForLevel(Math.min(MAX_LEVEL, lvl + 1));
    tip(portrait, lvl >= MAX_LEVEL ? `${hero.name}\nLevel ${lvl} (max)` : `${hero.name}\nLevel ${lvl} — ${fmtNum(hero.xp)} / ${fmtNum(xp1)} xp\nClick for the hero screen (H)`);

    // primary stats (totals incl. artifacts), as reported by the shared rules the server uses
    const statRow = h('div', { class: 'hc-stats' });
    for (const st of PRIMARY_STATS) {
      const total = stats[st];
      const bonus = total - hero[st];
      const chip = h('span', { class: 'hc-stat', dataset: { stat: st } }, iconEl(miscIcon(STAT_GLYPH[st], 14)),
        h('span', { class: ['num', bonus > 0 && 'boosted'] }, String(total)));
      tip(chip, `${STAT_LABEL[st]} ${total}${bonus > 0 ? ` (${hero[st]} + ${bonus} from artifacts)` : ''}\n${STAT_HINT[st]}`);
      statRow.appendChild(chip);
    }
    const status = hero.inBattle
      ? { icon: 'attack' as const, text: 'In battle!', cls: 'is-battle' }
      : town
        ? { icon: 'castle' as const, text: `In ${town.name}`, cls: 'is-town' }
        : hero.movement <= 0
          ? { icon: 'clock' as const, text: 'Resting until dawn', cls: 'is-tired' }
          : { icon: 'movement' as const, text: `${terrain} · ${hero.x}, ${hero.y}`, cls: '' };
    const info = h('div', { class: 'hero-card-info' },
      h('div', { class: 'hero-card-name' }, hero.name),
      h('div', { class: 'hero-card-class' }, `Level ${lvl} ${heroClassName(hero)}`),
      statRow,
      h('div', { class: ['hero-card-status', status.cls] }, iconEl(miscIcon(status.icon, 13)), h('span', status.text)));
    card.append(h('div', { class: 'hero-card-top' }, portrait, info));

    const xpFrac = lvl >= MAX_LEVEL ? 1 : (hero.xp - xp0) / Math.max(1, xp1 - xp0);
    const bar = (icon: MiscIconName, m: HTMLElement, cls?: string) => h('div', { class: ['bar-row', cls] }, iconEl(miscIcon(icon, 15)), m);
    card.append(h('div', { class: 'hero-card-bars' },
      bar('movement', meter(hero.movement, maxMove, {
        kind: 'movement', title: `Movement points: ${fmtNum(hero.movement)} of ${fmtNum(maxMove)} today\nRefilled every new day`,
      }), 'bar-move'),
      h('div', { class: 'bar-pair' },
        bar('mana', meter(hero.mana, maxMana, { kind: 'mana', title: `Mana: ${fmtNum(hero.mana)} of ${fmtNum(maxMana)}` })),
        bar('xp', meter(Math.round(xpFrac * 100), 100, {
          kind: 'xp', textOverride: lvl >= MAX_LEVEL ? 'Max' : `${fmtShort(hero.xp)} / ${fmtShort(xp1)}`,
          title: lvl >= MAX_LEVEL ? `Experience: ${fmtNum(hero.xp)} (max level)` : `Experience: ${fmtNum(hero.xp)}\nLevel ${lvl + 1} at ${fmtNum(xp1)} xp`,
        })))));

    const strip = h('div', { class: 'army-strip', attrs: { 'aria-label': 'Army' } });
    for (let i = 0; i < 7; i++) {
      const stack = hero.army[i];
      if (!stack || stack.count <= 0) {
        strip.appendChild(h('div', { class: 'army-mini empty' }));
        continue;
      }
      const sprite = safeSprite(stack.creature, ARMY_SPRITE_SIZE);
      let name = stack.creature;
      try {
        const def = getCreature(stack.creature);
        name = stack.count === 1 ? def.name : def.plural;
      } catch {
        /* unknown creature id: show the raw id */
      }
      const slot = h('div', { class: 'army-mini' }, sprite ? iconEl(sprite) : null, h('span', { class: 'cnt' }, fmtShort(stack.count)));
      tip(slot, `${fmtNum(stack.count)} ${name}`);
      slot.addEventListener('click', () => this.bridge.openHero(hero.id));
      strip.appendChild(slot);
    }
    card.appendChild(strip);

    if (hero.levelUps.length) {
      const n = hero.levelUps.length;
      card.appendChild(button(n > 1 ? `Level up! (${n})` : 'Level up!', () => this.bridge.openLevelUp(hero.id), {
        id: 'btn-levelup', variant: 'primary', size: 'small', class: 'levelup-btn', icon: iconEl(miscIcon('xp', 16)),
        title: 'Choose a new skill for this hero',
      }));
    }
  }

  private renderHeroes(): void {
    const heroes = this.store.myHeroes();
    this.heroCount.textContent = `${heroes.length}/${this.store.config?.maxHeroes ?? 4}`;
    const selected = this.store.selectedHeroId;
    syncRows(this.heroList, heroes, (x) => x.id, (x) => {
      const row = h('div', { class: 'list-row hero-row', dataset: { hero: x.id }, tabIndex: 0, attrs: { role: 'option' } });
      clicks(row, () => {
        const cur = this.store.hero(row.dataset.hero);
        this.bridge.selectHero(row.dataset.hero ?? null);
        if (cur) this.bridge.centerMap(cur.x, cur.y);
      }, () => {
        if (row.dataset.hero) this.bridge.openHero(row.dataset.hero);
      });
      return row;
    }, (row, x) => {
      const maxMove = heroMaxMovement(x);
      const sig = JSON.stringify([x.name, x.level, x.heroClass, x.portrait, x.faction, x.movement, maxMove, x.levelUps.length, x.inBattle]);
      row.classList.toggle('selected', x.id === selected);
      row.setAttribute('aria-selected', String(x.id === selected));
      if (row.dataset.sig === sig) return;
      row.dataset.sig = sig;
      clear(row);
      const frac = maxMove > 0 ? Math.max(0, Math.min(1, x.movement / maxMove)) : 0;
      append(row,
        h('span', { class: 'mini-frame' }, iconEl(heroPortrait(x, 30))),
        h('span', { class: 'list-row-main' },
          h('span', { class: 'list-row-name' }, x.name),
          h('span', { class: 'list-row-sub' }, `Lv ${x.level} ${heroClassName(x)}${x.inBattle ? ' · in battle' : ''}`),
          h('span', { class: 'mini-meter' }, h('div', { style: { width: `${(frac * 100).toFixed(0)}%` } }))),
        x.levelUps.length ? h('span', { class: 'lu-star' }, iconEl(miscIcon('xp', 16))) : null);
      tip(row, `${x.name} — level ${x.level} ${heroClassName(x)}\nMovement ${fmtNum(x.movement)} / ${fmtNum(maxMove)}${x.levelUps.length ? '\nA level-up awaits!' : ''}\nClick: select · double click: hero screen`);
    }, 'No heroes');
  }

  private renderTowns(): void {
    const towns = this.store.myTowns();
    this.townCount.textContent = String(towns.length);
    syncRows(this.townList, towns, (t) => t.id, (t) => {
      const row = h('div', { class: 'list-row town-row', dataset: { town: t.id }, tabIndex: 0, attrs: { role: 'listitem' } });
      clicks(row, () => {
        const cur = this.store.object(row.dataset.town);
        if (cur) this.bridge.centerMap(cur.x, cur.y);
      }, () => {
        if (row.dataset.town) this.bridge.openTown(row.dataset.town);
      });
      return row;
    }, (row, t) => {
      const hall = Math.max(1, townLevel(t, 'hall'));
      const fort = townLevel(t, 'fort');
      const visitor = this.store.heroInTown(t.id);
      const sig = JSON.stringify([t.name, t.faction, hall, fort, t.builtToday, visitor?.id ?? null]);
      if (row.dataset.sig === sig) return;
      row.dataset.sig = sig;
      clear(row);
      const hallId = HALL_IDS[Math.min(HALL_IDS.length, hall) - 1];
      const fortId = fort > 0 ? FORT_IDS[Math.min(FORT_IDS.length, fort) - 1] : null;
      const sub = [buildingName(t.faction, hallId), fortId ? buildingName(t.faction, fortId) : null].filter(Boolean).join(' · ');
      append(row,
        h('span', { class: 'mini-frame' }, iconEl(buildingIcon(t.faction, fortId === 'fort3' ? 'fort3' : hallId, 30))),
        h('span', { class: 'list-row-main' },
          h('span', { class: 'list-row-name' }, t.name),
          h('span', { class: 'list-row-sub' }, sub)),
        visitor ? h('span', { class: 'row-visitor' }, iconEl(heroPortrait(visitor, 20))) : null,
        !t.builtToday ? h('span', { class: 'row-build' }, iconEl(miscIcon('hammer', 16))) : null);
      tip(row, `${t.name} (${FACTIONS[t.faction]?.short ?? t.faction})\n${sub}${visitor ? `\n${visitor.name} is in town` : ''}${t.builtToday ? '\nAlready built today' : '\nA building can be raised today'}\nClick: center · double click: town screen`);
    }, 'No towns');
  }

  private renderOnline(): void {
    const tags = new Map<string, string>();
    for (const a of this.store.alliances) tags.set(a.id, a.tag);
    const list: PlayerPublic[] = [];
    for (const p of this.store.players.values()) if (p.online && p.id !== this.store.playerId) list.push(p);
    list.sort((a, b) => a.name.localeCompare(b.name));
    if (this.store.me) list.unshift(this.store.me);
    this.onlineCount.textContent = String(list.length);
    syncRows(this.onlineList, list, (p) => p.id, (p) => {
      const row = h('div', { class: 'list-row player-row', dataset: { player: p.id }, tabIndex: 0, attrs: { role: 'listitem' } });
      const go = () => {
        const cur = this.store.player(row.dataset.player);
        if (cur && cur.id !== this.store.playerId) this.whisper(cur.name);
      };
      row.addEventListener('click', go);
      row.addEventListener('keydown', (ev) => {
        if (ev.key === 'Enter' || ev.key === ' ') {
          ev.preventDefault();
          go();
        }
      });
      return row;
    }, (row, p) => {
      const me = p.id === this.store.playerId;
      const tag = p.allianceId ? tags.get(p.allianceId) ?? null : null;
      const sig = JSON.stringify([p.name, p.color, tag, p.score, me, this.store.isAlly(p.id)]);
      if (row.dataset.sig === sig) return;
      row.dataset.sig = sig;
      clear(row);
      const col = playerColor(p.color);
      append(row,
        h('span', { class: 'swatch', style: { background: `linear-gradient(180deg, ${col.light}, ${col.main} 55%, ${col.dark})` } }),
        tag ? h('span', { class: 'pl-tag' }, `[${tag}]`) : null,
        h('span', { class: 'list-row-name', style: { color: col.light } }, p.name),
        me ? h('span', { class: 'pl-you' }, '(you)') : null,
        h('span', { class: 'score' }, fmtShort(p.score)));
      row.classList.toggle('is-me', me);
      tip(row, `${p.name}${tag ? ` [${tag}]` : ''} — ${FACTIONS[p.faction]?.short ?? p.faction}\nScore ${fmtNum(p.score)}${me ? '' : this.store.isAlly(p.id) ? '\nAlly · click to whisper' : '\nClick to whisper'}`);
    }, 'Nobody else is online');
  }
}

// ----- bottom bar (status ticker + event log) -------------------------------------------------------------------

interface LogEntry { ts: number; text: string; kind: Kind; icon: HTMLCanvasElement | null; count: number }

class BottomBar {
  private entries: LogEntry[] = [];
  private tickTime = h('span', { class: 'ticker-time' }, '');
  private tickText = h('span', { class: 'ticker-text' }, 'Welcome to the realm of Aethra.');
  private ticker = h('button', { id: 'ticker', type: 'button', class: 'ticker', attrs: { 'aria-label': 'Event log', 'aria-expanded': 'false' } });
  private log: HTMLElement | null = null;
  private online = h('span', { class: 'bb-online' });
  private dot = h('span', { class: 'conn-dot ok' });
  private mapName = h('span', { class: 'bb-map' });

  constructor(private root: HTMLElement | null, private store: Store) {
    if (!root) return;
    clear(root);
    this.ticker.append(iconEl(miscIcon('scroll', 17)), this.tickTime, this.tickText, h('span', { class: 'ticker-more' }, 'Chronicle ▴'));
    this.ticker.addEventListener('click', () => (this.log ? this.closeLog() : this.openLog()));
    const info = h('div', { class: 'bb-info' }, this.mapName, h('span', { class: 'icon-text' }, this.dot, this.online));
    root.append(this.ticker, info);
    const refresh = () => this.renderInfo();
    for (const e of ['sync', 'init', 'connection', 'you'] as const) store.on(e, refresh);
    document.addEventListener('pointerdown', (ev) => {
      if (this.log && !this.log.contains(ev.target as Node) && !this.ticker.contains(ev.target as Node)) this.closeLog();
    });
    this.renderInfo();
  }

  private renderInfo(): void {
    let n = 0;
    for (const p of this.store.players.values()) if (p.online) n++;
    if (this.store.me && !this.store.players.has(this.store.me.id)) n++;
    this.online.textContent = `${n} online`;
    this.dot.className = `conn-dot ${this.store.connected ? 'ok' : 'bad'}`;
    this.mapName.textContent = this.store.mapStatic?.name ?? '';
  }

  push(text: string, kind: Kind, icon: HTMLCanvasElement | null): void {
    if (!text) return;
    const now = Date.now();
    const last = this.entries[this.entries.length - 1];
    let e: LogEntry;
    if (last && last.text === text && last.kind === kind && now - last.ts < 10_000) {
      // the same message again (e.g. repeated server errors): count it instead of flooding the log
      e = last;
      e.count++;
      e.ts = now;
    } else {
      e = { ts: now, text, kind, icon, count: 1 };
      this.entries.push(e);
      if (this.entries.length > 60) this.entries.shift();
    }
    this.tickTime.textContent = fmtClock(e.ts);
    this.tickText.textContent = e.count > 1 ? `${text} (×${e.count})` : text;
    this.tickText.className = `ticker-text ${kind === 'info' ? '' : kind}`;
    void this.tickText.offsetWidth;
    this.tickText.classList.add('fresh');
    if (this.log) this.fillLog();
  }

  private openLog(): void {
    const list = h('div', { class: 'event-log-list' });
    this.log = h('div', { id: 'event-log', class: 'panel dropdown event-log', attrs: { role: 'log' } }, h('h2', { class: 'panel-title' }, 'Chronicle'), list);
    this.root?.appendChild(this.log);
    this.ticker.setAttribute('aria-expanded', 'true');
    this.fillLog();
  }

  private fillLog(): void {
    const list = this.log?.querySelector('.event-log-list');
    if (!list) return;
    clear(list);
    if (!this.entries.length) list.appendChild(h('div', { class: 'list-empty' }, 'Nothing has happened yet.'));
    for (const e of [...this.entries].reverse()) {
      list.appendChild(h('div', { class: ['event-row', e.kind] },
        h('span', { class: 'ticker-time' }, fmtClock(e.ts)),
        h('span', { class: 'event-ico' }, iconEl(e.icon ?? miscIcon('scroll', 16))),
        h('span', { class: `ticker-text ${e.kind === 'info' ? '' : e.kind}` }, e.text),
        e.count > 1 ? h('span', { class: 'chip event-count' }, `×${e.count}`) : null));
    }
  }

  /** Close the event log; returns true if it was open. */
  closeLog(): boolean {
    if (!this.log) return false;
    this.log.remove();
    this.log = null;
    this.ticker.setAttribute('aria-expanded', 'false');
    return true;
  }
}

// ----- toasts -----------------------------------------------------------------------------------------------

interface ToastSpec {
  text: string;
  kind?: Kind;
  title?: string;
  icon?: HTMLCanvasElement | null;
  extra?: Node | null;
  onClick?: () => void;
  duration?: number;
}

class Toasts {
  private last: { text: string; kind: Kind; at: number; el: HTMLElement; count: number } | null = null;
  private watched: Element | null = null;
  private resizeObs: ResizeObserver | null = null;
  /** Toasts kept back while the battle overlay is up (newest last). */
  private held: ToastSpec[] = [];

  constructor(private root: HTMLElement) {
    root.setAttribute('aria-live', 'polite');
    // keep the stack clear of the top dialog's title bar and close button (re-checked when dialogs open,
    // close or change size)
    const modalRoot = $('modal-root');
    if (modalRoot && typeof MutationObserver !== 'undefined') new MutationObserver(() => this.place()).observe(modalRoot, { childList: true });
    if (typeof ResizeObserver !== 'undefined') this.resizeObs = new ResizeObserver(() => this.place());
    window.addEventListener('resize', () => this.place());
  }

  /** Moves the stack below the top dialog's title bar / close button when it would cover them. */
  private place(): void {
    const layers = document.querySelectorAll('#modal-root > .modal-layer');
    const dialog = layers.length ? layers[layers.length - 1].querySelector('.modal') : null;
    if (dialog !== this.watched) {
      this.resizeObs?.disconnect();
      if (dialog) this.resizeObs?.observe(dialog);
      this.watched = dialog;
    }
    this.root.style.top = '';
    if (!dialog || !this.root.childElementCount) return;
    const col = this.root.getBoundingClientRect(); // the stack at its usual spot
    let below = 0;
    for (const el of dialog.querySelectorAll(':scope > .modal-head, :scope > .modal-close')) {
      const r = el.getBoundingClientRect();
      if (r.width > 0 && r.right > col.left && r.left < col.right && r.top < col.bottom && r.bottom > col.top) below = Math.max(below, r.bottom);
    }
    if (below > 0) {
      const parent = this.root.offsetParent;
      const top = parent ? parent.getBoundingClientRect().top : 0;
      this.root.style.top = `${Math.round(below - top + 8)}px`;
    }
    // a dialog still sliding in reports a shifted rect: settle again once it stands still
    const moving = dialog.getAnimations ? dialog.getAnimations() : [];
    if (moving.length) Promise.all(moving.map((a) => a.finished)).then(() => this.place(), () => undefined);
  }

  /** Removes the shown and held toasts with this text. */
  drop(text: string): void {
    this.held = this.held.filter((t) => t.text !== text);
    for (const el of Array.from(this.root.children)) {
      if (el.querySelector('.toast-text')?.textContent === text && !el.classList.contains('leaving')) {
        el.classList.add('leaving');
        setTimeout(() => el.remove(), 300);
      }
    }
    if (this.last?.text === text) this.last = null;
  }

  /** Keeps a toast for later (see release); only the last few are kept. */
  hold(spec: ToastSpec): void {
    this.held.push(spec);
    if (this.held.length > 4) this.held.shift();
  }

  /** Forgets the held toasts without showing them. */
  clearHeld(): void {
    this.held = [];
  }

  /** Shows the held toasts, oldest first, so the newest ends on top. */
  release(): void {
    const held = this.held;
    this.held = [];
    for (const spec of held) this.show(spec);
  }

  show(spec: ToastSpec): void {
    const kind = spec.kind ?? 'info';
    if (!spec.text) return;
    const now = Date.now();
    // collapse identical toasts fired in quick succession ("x2")
    if (this.last && this.last.text === spec.text && this.last.kind === kind && now - this.last.at < 2500 && this.last.el.isConnected) {
      this.last.count++;
      this.last.at = now;
      let badge = this.last.el.querySelector('.toast-count');
      if (!badge) {
        badge = h('span', { class: 'chip toast-count' });
        this.last.el.querySelector('.toast-body')?.appendChild(badge);
      }
      badge.textContent = `×${this.last.count}`;
      return;
    }
    const icon = spec.icon ?? defaultToastIcon(kind);
    const body = h('div', { class: 'toast-body' },
      spec.title ? h('div', { class: 'toast-title' }, spec.title) : null,
      h('div', { class: 'toast-text' }, spec.text),
      spec.extra ?? null);
    const timer = h('div', { class: 'toast-timer' });
    const el = h('div', { class: ['toast', `toast-${kind}`], attrs: { role: kind === 'bad' ? 'alert' : 'status' } },
      h('div', { class: 'toast-ico' }, iconEl(icon)), body, timer);
    const duration = spec.duration ?? (kind === 'bad' ? 6500 : kind === 'good' ? 5200 : 4500);
    let remaining = duration;
    let started = performance.now();
    let handle: ReturnType<typeof setTimeout> | null = null;
    const dismiss = () => {
      if (handle) clearTimeout(handle);
      el.classList.add('leaving');
      setTimeout(() => el.remove(), 300);
    };
    const run = () => {
      started = performance.now();
      handle = setTimeout(dismiss, remaining);
      timer.animate([{ transform: `scaleX(${remaining / duration})` }, { transform: 'scaleX(0)' }], { duration: remaining, fill: 'forwards' });
    };
    el.addEventListener('mouseenter', () => {
      if (handle) clearTimeout(handle);
      remaining = Math.max(400, remaining - (performance.now() - started));
      timer.getAnimations().forEach((a) => a.pause());
    });
    el.addEventListener('mouseleave', run);
    el.addEventListener('click', () => {
      spec.onClick?.();
      dismiss();
    });
    this.root.prepend(el);
    while (this.root.childElementCount > 5) this.root.lastElementChild?.remove();
    this.place();
    this.last = { text: spec.text, kind, at: now, el, count: 1 };
    run();
  }
}

function defaultToastIcon(kind: Kind): HTMLCanvasElement {
  return miscIcon(kind === 'good' ? 'xp' : kind === 'bad' ? 'damage' : 'scroll', 22);
}

/** Toast for a structured game event (null = log it in the ticker only). */
function eventToast(ev: GameEvent, store: Store, bridge: UIBridge): ToastSpec | null {
  const me = store.playerId;
  const icon = (n: MiscIconName) => miscIcon(n, 22);
  switch (ev.type) {
    case 'pickup': {
      const res = ev.resources ?? {};
      const first = RESOURCE_IDS.find((r) => (res[r] ?? 0) > 0);
      const extra = h('div', { class: 'toast-extra' });
      if (first) extra.appendChild(gainView(res, { iconSize: 16 }));
      if (ev.xp) extra.appendChild(h('span', { class: 'icon-text' }, iconEl(miscIcon('xp', 14)), `+${fmtNum(ev.xp)} xp`));
      return {
        text: ev.text, kind: 'good',
        icon: ev.artifact ? artifactIcon(ev.artifact, 26) : first ? resourceIcon(first, 24) : icon('xp'),
        extra: extra.childNodes.length ? extra : null,
      };
    }
    case 'levelUp':
      return { text: ev.text, kind: 'good', title: 'Level up!', icon: icon('xp'), onClick: () => bridge.openLevelUp(ev.heroId), duration: 7000 };
    case 'newDay': {
      const inc = ev.income ?? {};
      const any = RESOURCE_IDS.some((r) => inc[r]);
      return { text: ev.text, kind: 'info', icon: icon('clock'), extra: any ? gainView(inc, { iconSize: 16, compact: true }) : null };
    }
    case 'newWeek':
      return { text: ev.text, kind: 'good', title: `Week ${ev.week}`, icon: icon('crown') };
    case 'townCaptured':
      if (ev.by === me) return { text: ev.text, kind: 'good', title: 'Town captured', icon: icon('crown') };
      if (ev.from === me) return { text: ev.text, kind: 'bad', title: 'Town lost', icon: icon('damage') };
      return { text: ev.text, kind: 'info', icon: icon('morale') };
    case 'mineCaptured': {
      const mine = store.object(ev.mineId);
      const ico = mine && mine.kind === 'mine' ? resourceIcon(mine.resource, 24) : icon('morale');
      return ev.by === me ? { text: ev.text, kind: 'good', icon: ico } : { text: ev.text, kind: 'bad', icon: ico };
    }
    case 'attacked':
      return { text: ev.text, kind: 'bad', title: 'Under attack!', icon: icon('attack') };
    case 'heroDefeated':
      return { text: ev.text, kind: 'bad', icon: icon('damage') };
    case 'world':
      return { text: ev.text, kind: 'info', title: 'Herald', icon: icon('morale'), duration: 6000 };
    case 'visit':
      return { text: ev.text, kind: 'info', icon: icon('xp') };
    default:
      return null; // dwelling / townEntered / meet open dialogs instead
  }
}

// ----- reconnect banner ---------------------------------------------------------------------------------------

class ReconnectBanner {
  private el: HTMLElement | null = null;
  private wasConnected: boolean;
  /** Logged in: false after the server ended the session (account opened in another window, session expired). */
  private session = true;

  constructor(private store: Store, private bridge: UIBridge) {
    this.wasConnected = store.connected || !!store.me;
    store.on('connection', (c: boolean) => this.update(c));
    store.on('auth', (p: { ok: boolean }) => {
      this.session = !!p?.ok;
      if (!this.session) this.update(store.connected);
    });
    if (!store.connected && this.wasConnected) this.update(false);
  }

  private update(connected: boolean): void {
    // Without a session there is nothing to restore: the login form shows the connection state itself.
    if (!this.session) {
      this.el?.remove();
      this.el = null;
      this.wasConnected = connected;
      return;
    }
    if (connected) {
      const had = !!this.el;
      this.el?.remove();
      this.el = null;
      if (had) this.bridge.toast('Connection restored.', 'good');
      this.wasConnected = true;
      return;
    }
    if (!this.wasConnected || this.el) return;
    this.el = h('div', { id: 'reconnect-banner', attrs: { role: 'alert' } }, h('span', { class: 'spinner' }), 'Connection lost — reconnecting…');
    ($('app') ?? document.body).appendChild(this.el);
  }
}
