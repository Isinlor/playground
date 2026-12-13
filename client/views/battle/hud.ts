// Battle view DOM chrome (agent: client-battle): hero panels in the top corners, the status pill (round,
// whose turn, PvP timer), the center banner, the bottom console (combat log, turn-order bar, action
// buttons), the hover tooltip, the retreat confirmation, the fallback spell picker and the result dialog.
// The canvas battlefield underneath is drawn by scene.ts; this module only builds and updates DOM.
//
// Stable ids: #battle-btn-wait #battle-btn-defend #battle-btn-spell #battle-btn-auto #battle-btn-retreat
// #battle-btn-speed #battle-btn-skip (auto battles: skip to the result) #battle-result-close #battle-retreat-ok
// #battle-retreat-cancel #battle-log #battle-queue #battle-status; classes .bv-qitem[data-uid]
// .bv-spell-pick[data-spell]
import type { ArmyStack, BattleHero, BattleSide, BattleSummary, CreatureId, SpellId } from '../../../shared/types';
import { playerColor } from '../../../shared/constants';
import { getCreature } from '../../../shared/data/creatures';
import { HERO_CLASSES } from '../../../shared/data/factions';
import { SPELLS } from '../../../shared/data/spells';
import { skillValue } from '../../../shared/data/skills';
import { creatureSprite } from '../../render/creatures';
import { heroPortrait } from '../../render/heroes';
import { button, clear, fmtNum, h, tip } from '../../ui/dom';
import { iconEl, miscIcon, spellIcon, statIcon } from '../../ui/icons';
import { resultText, type LogLine } from './text';

export type ActionId = 'wait' | 'defend' | 'spell' | 'auto' | 'retreat' | 'speed' | 'skip';

export interface HudCallbacks {
  action(id: ActionId): void;
  /** Hovering a turn-order entry (null when the pointer leaves). */
  hoverUnit(uid: number | null): void;
  closeResult(): void;
  confirmRetreat(ok: boolean): void;
  pickSpell(spell: SpellId | null): void;
}

export interface QueueItem {
  uid: number;
  creature: CreatureId;
  count: number;
  side: 0 | 1;
  color: string;
  round: 0 | 1;
  active: boolean;
  waited: boolean;
  label: string;
}

export interface SideView {
  side: BattleSide;
  mana: number | null;
  mine: boolean;
  acting: boolean;
}

const MAX_LOG = 250;

/** Copy of a (cached) canvas as a fresh DOM canvas. */
function copyCanvas(src: HTMLCanvasElement, cssW: number, cssH: number, cls: string): HTMLCanvasElement {
  const c = document.createElement('canvas');
  c.width = src.width;
  c.height = src.height;
  c.style.width = `${cssW}px`;
  c.style.height = `${cssH}px`;
  c.className = cls;
  c.getContext('2d')?.drawImage(src, 0, 0);
  return c;
}

function dpr(): number {
  return Math.max(1, Math.min(2, window.devicePixelRatio || 1));
}

/**
 * Creature thumbnail: the idle sprite scaled so the figure fills `fill` of the box height, feet `foot`
 * (fraction of the height) above the bottom edge; wide creatures are cropped at the sides.
 */
export function creatureThumb(id: CreatureId, boxW: number, boxH: number, facing: 1 | -1, cls: string, fill = 0.8, foot = 0.06): HTMLCanvasElement {
  const r = dpr();
  const W = Math.round(boxW * r), H = Math.round(boxH * r);
  const spr = creatureSprite(id, Math.max(8, Math.round(H * fill)), facing);
  const c = document.createElement('canvas');
  c.width = W;
  c.height = H;
  c.style.width = `${boxW}px`;
  c.style.height = `${boxH}px`;
  c.className = cls;
  c.getContext('2d')?.drawImage(spr, Math.round((W - spr.width) / 2), Math.round(H - spr.height - H * foot));
  return c;
}

function heroMaxMana(hero: BattleHero): number {
  return Math.max(0, Math.round((hero.knowledge * 10 * (100 + skillValue(hero.skills, 'wisdom'))) / 100));
}

class HeroPanel {
  readonly el: HTMLElement;
  private sig = '';
  private manaFill: HTMLElement | null = null;
  private manaText: HTMLElement | null = null;
  private autoChip: HTMLElement | null = null;
  private lastMana = -1;

  constructor(readonly index: 0 | 1) {
    this.el = h('section', { class: ['bv-hero', `bv-hero-${index}`], attrs: { 'aria-label': index === 0 ? 'Attacker' : 'Defender' } });
  }

  update(v: SideView, armyLead: CreatureId | null): void {
    const s = v.side;
    const hero = s.hero;
    const sig = JSON.stringify([s.name, s.color, hero?.id, hero?.level, hero?.attack, hero?.defense, hero?.power, hero?.knowledge, armyLead, v.mine]);
    if (sig !== this.sig) {
      this.sig = sig;
      this.build(v, armyLead);
    }
    this.el.classList.toggle('is-acting', v.acting);
    this.el.classList.toggle('is-auto', s.auto);
    if (this.autoChip) this.autoChip.hidden = !s.auto || !s.playerId;
    if (hero && v.mana !== null && v.mana !== this.lastMana && this.manaFill && this.manaText) {
      const max = Math.max(heroMaxMana(hero), v.mana, 1);
      if (this.lastMana >= 0 && v.mana < this.lastMana) {
        this.el.classList.remove('is-casting');
        void this.el.offsetWidth;
        this.el.classList.add('is-casting');
      }
      this.lastMana = v.mana;
      this.manaFill.style.width = `${Math.max(0, Math.min(100, (v.mana / max) * 100)).toFixed(1)}%`;
      this.manaText.textContent = `${fmtNum(v.mana)} / ${fmtNum(max)}`;
    }
  }

  private build(v: SideView, lead: CreatureId | null): void {
    const s = v.side;
    const hero = s.hero;
    const col = playerColor(s.color);
    clear(this.el);
    this.el.style.setProperty('--side', col.main);
    this.el.style.setProperty('--side-dark', col.dark);
    this.el.style.setProperty('--side-light', col.light);
    this.lastMana = -1;
    this.manaFill = null;
    this.manaText = null;
    const portrait = h('div', { class: 'bv-portrait' });
    if (hero) {
      portrait.appendChild(copyCanvas(heroPortrait(hero, Math.round(64 * dpr())), 64, 64, 'bv-portrait-img'));
    } else if (lead) {
      portrait.classList.add('is-creature');
      portrait.appendChild(creatureThumb(lead, 64, 64, this.index === 0 ? 1 : -1, 'bv-portrait-img', 1.15, -0.3));
    }
    this.autoChip = h('span', { class: 'bv-auto-chip', hidden: !s.auto || !s.playerId }, 'Auto');
    const info = h('div', { class: 'bv-hero-info' });
    const owner = v.mine ? 'You' : s.playerId ? s.name : 'Neutral';
    if (hero) {
      const cls = HERO_CLASSES[hero.heroClass]?.name ?? 'Hero';
      info.append(
        h('div', { class: 'bv-hero-name' }, hero.name, this.autoChip),
        h('div', { class: 'bv-hero-sub' }, `Level ${hero.level} ${cls}`, h('span', { class: 'bv-owner' }, ` · ${owner}`)),
        h('div', { class: 'bv-hero-stats' },
          stat('attack', hero.attack, 'Attack'),
          stat('defense', hero.defense, 'Defense'),
          stat('power', hero.power, 'Spell power'),
          stat('knowledge', hero.knowledge, 'Knowledge')),
      );
      this.manaFill = h('div', { class: 'meter-fill' });
      this.manaText = h('span', { class: 'meter-text' }, '');
      info.appendChild(h('div', { class: 'meter meter-mana bv-mana', attrs: { 'aria-label': 'Mana' } },
        this.manaFill, h('span', { class: 'meter-label' }, iconEl(miscIcon('mana', 11))), this.manaText));
    } else {
      info.append(
        h('div', { class: 'bv-hero-name' }, s.name, this.autoChip),
        h('div', { class: 'bv-hero-sub' }, s.playerId ? `${owner} · no hero` : s.defenseBonus > 0 ? 'Garrison' : 'Wandering creatures'),
      );
      if (s.defenseBonus > 0) info.appendChild(h('div', { class: 'bv-hero-stats' }, stat('defense', s.defenseBonus, 'Fortification defense bonus', '+')));
    }
    if (this.index === 0) this.el.append(portrait, info);
    else this.el.append(info, portrait);
  }
}

function stat(id: 'attack' | 'defense' | 'power' | 'knowledge', value: number, title: string, prefix = ''): HTMLElement {
  return tip(h('span', { class: 'bv-stat' }, iconEl(statIcon(id, 18)), h('b', `${prefix}${value}`)), `${title}: ${prefix}${value}`);
}

export class BattleHud {
  readonly root: HTMLElement;
  readonly canvas: HTMLCanvasElement;
  readonly console: HTMLElement;
  private heroes: [HeroPanel, HeroPanel];
  private statusRound: HTMLElement;
  private statusText: HTMLElement;
  private statusTimer: HTMLElement;
  private status: HTMLElement;
  private banner: HTMLElement;
  private bannerTimer: ReturnType<typeof setTimeout> | null = null;
  private logBox: HTMLElement;
  private queueTrack: HTMLElement;
  private queueSig = '';
  private buttons: Record<ActionId, HTMLButtonElement>;
  private tip: HTMLElement;
  private tipSig = '';
  private overlay: HTMLElement;
  private timerText = '';
  private skipBtn: HTMLButtonElement;

  constructor(root: HTMLElement, private cb: HudCallbacks) {
    this.root = root;
    root.classList.add('bv');
    clear(root);
    this.canvas = h('canvas', { class: 'bv-canvas', attrs: { 'aria-label': 'Battlefield' } });
    this.heroes = [new HeroPanel(0), new HeroPanel(1)];
    this.statusRound = h('span', { class: 'bv-round' }, 'Round 1');
    this.statusText = h('span', { class: 'bv-turn' }, '');
    this.statusTimer = h('span', { class: 'bv-timer', hidden: true }, iconEl(miscIcon('clock', 14)), h('b', ''));
    this.status = h('div', { class: 'bv-status', id: 'battle-status', attrs: { role: 'status', 'aria-live': 'polite' } }, this.statusRound, this.statusText, this.statusTimer);
    this.banner = h('div', { class: 'bv-banner', attrs: { 'aria-hidden': 'true' } });
    this.logBox = h('div', { class: 'bv-log-lines' });
    const log = h('div', { class: 'bv-log', id: 'battle-log', attrs: { role: 'log', 'aria-label': 'Combat log' } }, this.logBox);
    this.queueTrack = h('div', { class: 'bv-queue-track' });
    const queue = h('div', { class: 'bv-queue', id: 'battle-queue', attrs: { 'aria-label': 'Turn order' } }, this.queueTrack);
    queue.addEventListener('mouseleave', () => this.cb.hoverUnit(null));
    const mk = (id: ActionId, label: string, icon: HTMLCanvasElement, key: string | undefined, title: string, variant?: 'danger') => {
      const b = button(label, () => {
        b.blur();
        this.cb.action(id);
      }, { id: `battle-btn-${id}`, icon: iconEl(icon), hotkey: key, title, class: `bv-act bv-act-${id}`, variant });
      return b;
    };
    this.skipBtn = button('Skip to result', () => {
      this.skipBtn.blur();
      this.cb.action('skip');
    }, { id: 'battle-btn-skip', icon: iconEl(miscIcon('speed', 16)), hotkey: 'Space', class: 'bv-skip', size: 'small', title: 'Skip the rest of the animation and show the result' });
    this.skipBtn.hidden = true;
    this.buttons = {
      wait: mk('wait', 'Wait', miscIcon('clock', 18), 'W', 'Wait: act later this round'),
      defend: mk('defend', 'Defend', miscIcon('defense', 18), 'D', 'Defend: +30% defense until the next turn'),
      spell: mk('spell', 'Spells', miscIcon('mana', 18), 'S', 'Open the spellbook'),
      auto: mk('auto', 'Auto', miscIcon('attack', 18), 'A', 'Let your captains fight on their own'),
      retreat: mk('retreat', 'Retreat', miscIcon('morale', 18), 'R', 'Flee the battle with the surviving troops'),
      speed: mk('speed', '1×', miscIcon('speed', 18), undefined, 'Animation speed (auto battles play faster)'),
      skip: this.skipBtn,
    };
    const bar = (Object.keys(this.buttons) as ActionId[]).filter((id) => id !== 'skip').map((id) => this.buttons[id]);
    const actions = h('div', { class: 'bv-actions' }, bar);
    this.console = h('div', { class: 'bv-console' }, log, queue, actions);
    this.tip = h('div', { class: 'bv-tip', hidden: true, attrs: { role: 'tooltip' } });
    this.overlay = h('div', { class: 'bv-overlay', hidden: true });
    const center = h('div', { class: 'bv-center' }, this.status, this.skipBtn);
    const top = h('div', { class: 'bv-top' }, this.heroes[0].el, center, this.heroes[1].el);
    root.append(this.canvas, top, this.banner, this.console, this.tip, this.overlay);
  }

  // ----- panels & status ------------------------------------------------------------------------------

  updateSides(views: [SideView, SideView], leads: [CreatureId | null, CreatureId | null]): void {
    this.heroes[0].update(views[0], leads[0]);
    this.heroes[1].update(views[1], leads[1]);
  }

  setStatus(round: number, text: string, tone: 'mine' | 'enemy' | 'neutral' | 'spell' | 'over'): void {
    const r = `Round ${round}`;
    if (this.statusRound.textContent !== r) this.statusRound.textContent = r;
    if (this.statusText.textContent !== text) this.statusText.textContent = text;
    if (this.status.dataset.tone !== tone) this.status.dataset.tone = tone;
  }

  /** Remaining PvP turn time (null hides the timer). */
  setTimer(ms: number | null): void {
    if (ms === null) {
      if (!this.statusTimer.hidden) this.statusTimer.hidden = true;
      return;
    }
    const s = Math.max(0, Math.ceil(ms / 1000));
    const text = `${Math.floor(s / 60)}:${String(s % 60).padStart(2, '0')}`;
    if (text !== this.timerText) {
      this.timerText = text;
      (this.statusTimer.lastChild as HTMLElement).textContent = text;
      this.statusTimer.classList.toggle('is-low', s <= 10);
    }
    if (this.statusTimer.hidden) this.statusTimer.hidden = false;
  }

  /** Shows or hides the "Skip to result" button (auto battles). */
  setSkip(visible: boolean): void {
    if (this.skipBtn.hidden === visible) this.skipBtn.hidden = !visible;
  }

  /** Stops the center banner at once (e.g. when the result dialog opens over it). */
  hideBanner(): void {
    if (this.bannerTimer) clearTimeout(this.bannerTimer);
    this.bannerTimer = null;
    this.banner.classList.remove('is-on');
  }

  showBanner(text: string, kind: 'round' | 'good' | 'bad' | 'info'): void {
    this.banner.textContent = text;
    this.banner.dataset.kind = kind;
    this.banner.classList.remove('is-on');
    void this.banner.offsetWidth;
    this.banner.classList.add('is-on');
    if (this.bannerTimer) clearTimeout(this.bannerTimer);
    this.bannerTimer = setTimeout(() => this.banner.classList.remove('is-on'), kind === 'round' ? 1300 : 1900);
  }

  // ----- console --------------------------------------------------------------------------------------

  /** Appends a combat-log line; `color` tints its marker, `sideColor` the names of each side's stacks. */
  addLog(line: LogLine, color: string | null, sideColor?: (side: 0 | 1) => string): void {
    const box = this.logBox.parentElement as HTMLElement;
    const stick = box.scrollTop + box.clientHeight >= box.scrollHeight - 6;
    const row = h('div', { class: ['bv-log-line', `is-${line.kind}`] });
    if (line.kind === 'round') {
      row.appendChild(h('span', { class: 'bv-log-round' }, line.text));
    } else {
      row.appendChild(h('span', { class: 'bv-log-dot', style: { background: color ?? '#8c8c8c' } }));
      const text = h('span');
      for (const p of line.parts ?? [line.text]) {
        if (typeof p === 'string') text.append(p);
        else text.appendChild(h('b', { class: 'bv-log-name', style: sideColor ? { color: sideColor(p.side) } : undefined }, p.text));
      }
      row.appendChild(text);
    }
    this.logBox.appendChild(row);
    while (this.logBox.childElementCount > MAX_LOG) this.logBox.firstElementChild?.remove();
    if (stick) box.scrollTop = box.scrollHeight;
  }

  clearLog(): void {
    clear(this.logBox);
  }

  updateQueue(items: QueueItem[]): void {
    const sig = items.map((i) => `${i.uid}:${i.count}:${i.round}:${i.active ? 1 : 0}:${i.waited ? 1 : 0}:${i.color}`).join(',');
    if (sig === this.queueSig) return;
    this.queueSig = sig;
    clear(this.queueTrack);
    let round: 0 | 1 = 0;
    items.forEach((it, i) => {
      if (it.round !== round || (i === 0 && it.round === 1)) {
        round = it.round;
        this.queueTrack.appendChild(h('div', { class: 'bv-qsep', title: 'Next round' }, h('span', 'Next')));
      }
      const bw = it.active ? 58 : 46, bh = it.active ? 76 : 60;
      const el = h('div', {
        class: ['bv-qitem', `side-${it.side}`, it.active && 'is-active', it.round === 1 && 'is-next', it.waited && 'is-waited'],
        dataset: { uid: it.uid },
        style: { '--side': it.color },
        onMouseEnter: () => this.cb.hoverUnit(it.uid),
      },
      creatureThumb(it.creature, bw, bh, it.side === 0 ? 1 : -1, 'bv-qsprite', 0.74, 0.17),
      h('span', { class: 'bv-qcount' }, fmtCount(it.count)),
      it.waited ? h('span', { class: 'bv-qwait' }, iconEl(miscIcon('clock', 11))) : null);
      tip(el, it.label);
      this.queueTrack.appendChild(el);
    });
  }

  setButtons(state: Partial<Record<ActionId, { enabled: boolean; active?: boolean; label?: string; title?: string }>>): void {
    for (const [id, s] of Object.entries(state) as [ActionId, { enabled: boolean; active?: boolean; label?: string; title?: string }][]) {
      const b = this.buttons[id];
      if (!b || !s) continue;
      if (b.disabled === s.enabled) b.disabled = !s.enabled;
      b.classList.toggle('is-active', !!s.active);
      if (s.label !== undefined) {
        const l = b.querySelector('.btn-label');
        if (l && l.textContent !== s.label) l.textContent = s.label;
      }
    }
  }

  // ----- tooltip --------------------------------------------------------------------------------------

  showTip(sig: string, build: () => Node | null, x: number, y: number): void {
    if (sig !== this.tipSig) {
      this.tipSig = sig;
      clear(this.tip);
      const n = build();
      if (!n) {
        this.tip.hidden = true;
        return;
      }
      this.tip.appendChild(n);
    }
    if (!this.tip.firstChild) return;
    this.tip.hidden = false;
    const pad = 18;
    const w = this.tip.offsetWidth, hh = this.tip.offsetHeight;
    const rw = this.root.clientWidth, rh = this.root.clientHeight;
    let left = x + pad, top = y + pad;
    if (left + w > rw - 6) left = Math.max(6, x - w - pad);
    if (top + hh > rh - this.console.offsetHeight - 4) top = Math.max(6, y - hh - pad);
    this.tip.style.transform = `translate(${Math.round(left)}px, ${Math.round(top)}px)`;
  }

  hideTip(): void {
    if (!this.tip.hidden) this.tip.hidden = true;
    this.tipSig = '';
  }

  // ----- dialogs --------------------------------------------------------------------------------------

  get dialogOpen(): boolean {
    return !this.overlay.hidden;
  }

  closeDialog(): void {
    clear(this.overlay);
    this.overlay.hidden = true;
    this.overlay.className = 'bv-overlay';
  }

  showConfirmRetreat(heroName: string): void {
    this.closeDialog();
    const ok = button('Retreat', () => this.cb.confirmRetreat(true), { id: 'battle-retreat-ok', variant: 'danger' });
    const cancel = button('Stay and fight', () => this.cb.confirmRetreat(false), { id: 'battle-retreat-cancel' });
    const box = h('section', { class: ['panel', 'bv-dialog', 'bv-confirm'], attrs: { role: 'alertdialog', 'aria-modal': 'true', 'aria-label': 'Retreat' } },
      h('h2', { class: 'panel-title' }, 'Sound the Retreat?'),
      h('div', { class: 'bv-dialog-body' },
        h('p', `${heroName} will flee the field with the surviving troops and ride for the nearest town. The enemy claims the victory.`),
        h('div', { class: 'bv-dialog-buttons' }, cancel, ok)));
    this.overlay.appendChild(box);
    this.overlay.hidden = false;
    this.overlay.classList.add('is-confirm');
    cancel.focus();
  }

  showSpellPicker(hero: BattleHero, castable: SpellId[]): void {
    this.closeDialog();
    const list = h('div', { class: 'bv-spell-list' });
    const known = [...new Set(hero.spells)].filter((s) => SPELLS[s] && SPELLS[s].target !== 'adventure');
    for (const id of known) {
      const def = SPELLS[id];
      const ok = castable.includes(id);
      list.appendChild(h('button', {
        type: 'button', class: ['bv-spell-pick', !ok && 'is-blocked'], dataset: { spell: id }, disabled: !ok,
        onClick: () => this.cb.pickSpell(id),
      }, iconEl(spellIcon(id, 36)), h('span', { class: 'bv-spell-name' }, def.name), h('span', { class: 'bv-spell-mana' }, iconEl(miscIcon('mana', 12)), String(def.mana))));
    }
    if (!known.length) list.appendChild(h('p', { class: 'bv-empty' }, `${hero.name} knows no battle spells.`));
    const box = h('section', { class: ['panel', 'bv-dialog', 'bv-picker'], attrs: { role: 'dialog', 'aria-modal': 'true', 'aria-label': 'Spells' } },
      h('h2', { class: 'panel-title' }, `Spells of ${hero.name}`),
      h('div', { class: 'bv-dialog-body' }, list,
        h('div', { class: 'bv-dialog-buttons' }, button('Close', () => this.cb.pickSpell(null), { id: 'battle-spell-cancel' }))));
    this.overlay.appendChild(box);
    this.overlay.hidden = false;
  }

  showResult(summary: BattleSummary, sideNames: [string, string], crest: HTMLCanvasElement): void {
    this.closeDialog();
    this.hideBanner();
    this.setSkip(false);
    const you = summary.yourSide;
    const won = you !== null && summary.winner === you;
    const fled = you !== null && summary.retreated === you;
    const enemyFled = you !== null && summary.retreated !== null && summary.retreated !== you;
    const title = you === null ? 'Battle Over' : fled ? 'Retreat' : won ? (enemyFled ? 'The Enemy Flees!' : 'Victory!') : 'Defeat';
    const tone = you === null ? 'neutral' : won ? 'victory' : 'defeat';
    const mineIdx: 0 | 1 = you ?? 0;
    const otherIdx: 0 | 1 = mineIdx === 0 ? 1 : 0;
    const col = (idx: 0 | 1, label: string) => h('div', { class: 'bv-result-col' },
      h('h3', { class: 'section-title' }, h('span', label)),
      lossGrid(summary.sides[idx].losses, idx === 0 ? 1 : -1));
    const rewards: HTMLElement[] = [];
    if (summary.xpGained > 0) rewards.push(h('div', { class: 'bv-reward' }, iconEl(miscIcon('xp', 22)), h('span', h('b', `+${fmtNum(summary.xpGained)}`), ' experience')));
    if (summary.raised) {
      const def = getCreature(summary.raised.creature);
      rewards.push(h('div', { class: 'bv-reward' }, creatureThumb(summary.raised.creature, 44, 44, 1, 'bv-reward-sprite', 0.78, 0.04),
        h('span', h('b', String(summary.raised.count)), ` ${summary.raised.count === 1 ? def.name : def.plural} rise to join your army`)));
    }
    const close = button('Continue', () => this.cb.closeResult(), { id: 'battle-result-close', variant: 'primary', size: 'large' });
    const box = h('section', { class: ['panel', 'bv-dialog', 'bv-result', `is-${tone}`], attrs: { role: 'dialog', 'aria-modal': 'true', 'aria-label': title } },
      h('div', { class: 'bv-result-head' },
        copyCanvas(crest, 96, 96, 'bv-result-crest'),
        h('h2', { class: 'bv-result-title' }, title),
        h('p', { class: 'bv-result-text' }, resultText(summary.text, { titled: you !== null, xpShown: summary.xpGained > 0, raisedShown: !!summary.raised }))),
      h('div', { class: 'bv-dialog-body' },
        h('div', { class: 'bv-result-cols' },
          col(mineIdx, you === null ? `${sideNames[0]} losses` : 'Your losses'),
          col(otherIdx, you === null ? `${sideNames[1]} losses` : 'Enemy losses')),
        rewards.length ? h('div', { class: 'bv-rewards' }, rewards) : null,
        h('div', { class: 'bv-dialog-buttons' }, close)));
    this.overlay.appendChild(box);
    this.overlay.hidden = false;
    this.overlay.classList.add('is-result');
    setTimeout(() => close.focus(), 30);
  }
}

function fmtCount(n: number): string {
  return n >= 10000 ? `${Math.round(n / 1000)}k` : String(n);
}

function lossGrid(losses: ArmyStack[], facing: 1 | -1): HTMLElement {
  const grid = h('div', { class: 'bv-loss-grid' });
  const list = losses.filter((l) => l.count > 0);
  if (!list.length) {
    grid.appendChild(h('p', { class: 'bv-empty' }, 'No losses'));
    return grid;
  }
  for (const l of list) {
    const def = getCreature(l.creature);
    grid.appendChild(h('div', { class: 'bv-loss', title: `${l.count} ${l.count === 1 ? def.name : def.plural}` },
      creatureThumb(l.creature, 62, 54, facing, 'bv-loss-sprite', 0.78, 0.05),
      h('span', { class: 'bv-loss-count' }, fmtNum(l.count)),
      h('span', { class: 'bv-loss-name' }, l.count === 1 ? def.name : def.plural)));
  }
  return grid;
}
