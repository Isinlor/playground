// Battle screen (agent: client-battle). Full-screen overlay in #battle-root, shown while the store has a
// battle. The heavy lifting lives in client/views/battle/*:
//   layout.ts (hex size/origin), model.ts (display model + rewind), director.ts (event animation queue),
//   scene.ts (canvas), fx.ts (particles/projectiles/text), intent.ts (hover/click intent + estimates),
//   hud.ts (DOM chrome), text.ts (combat log wording), order.ts (turn order), cursors.ts (CSS cursors).
// This file wires them to the store, the network and the input devices, and runs the render loop.
import './battle/battle.css';
import type { UIBridge } from '../bridge';
import type { Net } from '../net';
import type { Store } from '../store';
import type {
  BattleAction, BattleEvent, BattleHero, BattleState, BattleSummary, BattleUnit, CreatureId, Hex, HeroPublic, SpellId,
} from '../../shared/types';
import { playerColor, type PlayerColor } from '../../shared/constants';
import { ABILITY_NAMES, getCreature } from '../../shared/data/creatures';
import { SPELLS } from '../../shared/data/spells';
import { activeUnit, castableSpells, effectiveStats, getUnit, validTargets, validateAction } from '../../shared/battle/engine';
import { drawCreature, type CreaturePose } from '../render/creatures';
import { clear, h, hideTip, isTyping } from '../ui/dom';
import { factionCrest, iconEl, miscIcon, spellIcon } from '../ui/icons';
import { cursorFor, type CursorKind } from './battle/cursors';
import { Director, type BattleMessage, type Stage } from './battle/director';
import { Fx } from './battle/fx';
import { BattleHud, type ActionId, type QueueItem, type SideView } from './battle/hud';
import {
  actionIntent, passiveIntent, spellIntent, turnInfo, type DamageRange, type Intent, type TurnInfo,
} from './battle/intent';
import { computeLayout, defaultInsets, hexAtPoint, hexCenter, type BattleLayout } from './battle/layout';
import { rewindUnits, sameLayout, snapshotUnits, type UnitMap } from './battle/model';
import { turnOrder } from './battle/order';
import { BattleScene, emptyOverlay, heroCastPoint, type HeroFigure, type Overlay } from './battle/scene';
import { assignInfo, createSprite, placeSprite, unitSize, type Sprite } from './battle/sprites';
import { describeEvent, stackLabel, type TextContext } from './battle/text';
import { viewState } from './adventure/shared';

const SPEED_KEY = 'aethra.battleSpeed';
/** Delay between the last animation and the result dialog (ms). */
const RESULT_DELAY = 700;
/** Hide the view if a reconnect does not bring the battle back within this time (ms). */
const RECONNECT_GRACE = 4000;
/** Give up waiting for the server's answer to an action after this long (ms). */
const AWAIT_TIMEOUT = 8000;
/** A new battle waits at most this long for the heroes' walk on the adventure map before covering it (ms). */
const REVEAL_MAX_WAIT = 2500;
/** Short beat between the end of that walk and the overlay, so the arrival is seen (ms). */
const REVEAL_BEAT = 150;
/** Playback rate of battles the viewer does not command (their side is on auto, or they only watch). */
const FAST_SPEED = 4;
/** Floating numbers and icons never age faster than this, so they stay readable in fast playback. */
const TEXT_MAX_RATE = 2;
/** Delay before the result dialog after "Skip to result" (ms). */
const SKIP_RESULT_DELAY = 200;

/** Messages of a battle that arrived while the attacker was still walking on the map (overlay not shown yet). */
interface DeferredReveal {
  id: string;
  msgs: BattleMessage[];
  summary: BattleSummary | null;
  heroes: string[];
  deadline: number;
  timer: ReturnType<typeof setTimeout> | null;
}

type Tone = 'mine' | 'enemy' | 'neutral' | 'spell' | 'over';

function readSpeed(): 1 | 2 {
  try {
    return localStorage.getItem(SPEED_KEY) === '2' ? 2 : 1;
  } catch {
    return 1;
  }
}

function fmtRange(min: number, max: number): string {
  return min === max ? String(min) : `${min}–${max}`;
}

/** Small procedural skull for the curse flourish. */
let skullCanvas: HTMLCanvasElement | null = null;
function skullIcon(): HTMLCanvasElement {
  if (skullCanvas) return skullCanvas;
  const c = document.createElement('canvas');
  c.width = c.height = 64;
  const x = c.getContext('2d')!;
  x.translate(32, 30);
  x.fillStyle = '#e9e2f6';
  x.strokeStyle = '#2a1036';
  x.lineWidth = 3;
  x.beginPath();
  x.arc(0, -4, 19, Math.PI * 0.95, Math.PI * 2.05);
  x.lineTo(13, 12);
  x.lineTo(8, 22);
  x.lineTo(-8, 22);
  x.lineTo(-13, 12);
  x.closePath();
  x.fill();
  x.stroke();
  x.fillStyle = '#4a1460';
  for (const sx of [-7.5, 7.5]) {
    x.beginPath();
    x.ellipse(sx, -1, 5.5, 6.5, 0, 0, Math.PI * 2);
    x.fill();
  }
  x.beginPath();
  x.moveTo(0, 6);
  x.lineTo(3, 11);
  x.lineTo(-3, 11);
  x.closePath();
  x.fill();
  x.strokeStyle = '#4a1460';
  x.lineWidth = 1.6;
  for (const tx of [-4, 0, 4]) {
    x.beginPath();
    x.moveTo(tx, 15);
    x.lineTo(tx, 21);
    x.stroke();
  }
  skullCanvas = c;
  return c;
}

/** Minimal HeroPublic for drawing a battle hero's figure when the store does not know the hero. */
function figureHero(hero: BattleHero, side: 0 | 1, known: HeroPublic | undefined): HeroPublic {
  return {
    id: hero.id,
    owner: known?.owner ?? '',
    name: hero.name,
    faction: hero.faction,
    heroClass: hero.heroClass,
    portrait: hero.portrait,
    x: 0,
    y: 0,
    level: hero.level,
    army: [],
    inBattle: null,
    facing: side === 0 ? 1 : -1,
  };
}

export class BattleView {
  private hud: BattleHud;
  private scene: BattleScene;
  private fx = new Fx();
  private director: Director;
  private units = new Map<number, Sprite>();
  /** Adopted (authoritative) state; lags behind the newest message while animations run. */
  private state: BattleState | null = null;
  /** Message currently animating (its state is the target of the running steps). */
  private animMsg: BattleMessage | null = null;
  private side: 0 | 1 | null = null;
  private battleId: string | null = null;
  private visible = false;
  private layout: BattleLayout = computeLayout(1280, 720, defaultInsets(1280, 720, 110));
  private dpr = 1;
  private clockS = 0;
  private timeS = 0;
  private raf = 0;
  private lastFrame = 0;
  private activeUid: number | null = null;
  private round = 1;
  private mana: [number | null, number | null] = [null, null];
  private figures: [HeroFigure | null, HeroFigure | null] = [null, null];
  private turn: TurnInfo | null = null;
  private turnFor: BattleState | null = null;
  private reachFor: TurnInfo | null = null;
  private reachList: number[] = [];
  private overlay: Overlay = emptyOverlay();
  private mouse = { x: 0, y: 0, cx: 0, cy: 0, inside: false };
  private hoverDirty = true;
  private hudDirty = true;
  /** State of the newest battle message received (animation may lag behind it). */
  private latest: BattleState | null = null;
  private hoverQueue: number | null = null;
  private spellMode: SpellId | null = null;
  private awaiting = false;
  private awaitTimer: ReturnType<typeof setTimeout> | null = null;
  private summary: BattleSummary | null = null;
  private resultShown = false;
  private lastBusyAt = 0;
  private finishedIds = new Set<string>();
  private reconnectTimer: ReturnType<typeof setTimeout> | null = null;
  private speed: 1 | 2 = readSpeed();
  private cursor = '';
  private prewarm: Generator<void, void, void> | null = null;
  private resizeObs: ResizeObserver | null = null;
  private unsubs: (() => void)[] = [];
  private stage: Stage;
  /** A battle whose overlay waits for the walk animation on the map (see deferReveal). */
  private deferred: DeferredReveal | null = null;
  /** Creatures present on both sides of the current battle (see noteSharedCreatures). */
  private sharedCreatures = new Set<CreatureId>();
  /** "Skip to result" was chosen: every animation is completed at once until the battle is over. */
  private skipToEnd = false;
  /** Event of the animation step shown last frame (the status pill describes it). */
  private lastStepEv: BattleEvent | null = null;
  private speedLabel = '';

  constructor(readonly root: HTMLElement, readonly store: Store, readonly net: Net, readonly bridge: UIBridge) {
    this.hud = new BattleHud(root, {
      action: (id) => this.onAction(id),
      hoverUnit: (uid) => {
        this.hoverQueue = uid;
        this.hoverDirty = true;
      },
      closeResult: () => this.closeResult(),
      confirmRetreat: (ok) => this.onConfirmRetreat(ok),
      pickSpell: (spell) => {
        this.hud.closeDialog();
        if (spell) this.beginTargeting(spell);
        this.hudDirty = true;
      },
    });
    this.scene = new BattleScene(this.hud.canvas);
    this.stage = this.makeStage();
    this.director = new Director(this.stage);
    this.updateSpeedLabel(false, this.speed);

    const c = this.hud.canvas;
    c.addEventListener('mousemove', this.onMouseMove);
    c.addEventListener('mouseleave', this.onMouseLeave);
    c.addEventListener('click', this.onClick);
    c.addEventListener('contextmenu', this.onContextMenu);
    window.addEventListener('keydown', this.onKey, true);
    if (typeof ResizeObserver !== 'undefined') {
      this.resizeObs = new ResizeObserver(() => this.resize());
      this.resizeObs.observe(root);
    }
    window.addEventListener('resize', this.onWindowResize);
    document.addEventListener('visibilitychange', this.onVisibility);

    this.unsubs.push(
      store.on('battle', (p: BattleMessage) => this.onBattle(p)),
      store.on('battleOver', (s: BattleSummary) => this.onBattleOver(s)),
      store.on('error', () => this.clearAwaiting()),
      store.on('init', () => this.onInit()),
      // the session ended (the account was opened in another window): the login form takes over the screen;
      // a battle still running shows again after the next login
      store.on('auth', (p: { ok: boolean }) => {
        if (!p?.ok && this.visible) this.hide();
      }),
      // a dropped connection loses any action in flight; the resumed state corrects the board
      store.on('connection', () => this.clearAwaiting()),
    );
    root.hidden = true;
    // debugging / test hook (like window.__game): the live battle view
    (window as unknown as { __battleView?: BattleView }).__battleView = this;
    // a battle that was already running when the view was created (reconnect)
    if (store.battle) this.onBattle({ state: store.battle.state, side: store.battle.side, events: [] });
  }

  destroy(): void {
    this.stopLoop();
    for (const u of this.unsubs) u();
    this.unsubs = [];
    const c = this.hud.canvas;
    c.removeEventListener('mousemove', this.onMouseMove);
    c.removeEventListener('mouseleave', this.onMouseLeave);
    c.removeEventListener('click', this.onClick);
    c.removeEventListener('contextmenu', this.onContextMenu);
    window.removeEventListener('keydown', this.onKey, true);
    window.removeEventListener('resize', this.onWindowResize);
    document.removeEventListener('visibilitychange', this.onVisibility);
    this.resizeObs?.disconnect();
    if (this.awaitTimer) clearTimeout(this.awaitTimer);
    if (this.reconnectTimer) clearTimeout(this.reconnectTimer);
    if (this.deferred?.timer) clearTimeout(this.deferred.timer);
    this.deferred = null;
    clear(this.root);
    this.root.hidden = true;
  }

  // ----- store -------------------------------------------------------------------------------------

  private onBattle(msg: BattleMessage): void {
    if (!msg || !msg.state) return;
    const id = msg.state.id;
    if (this.reconnectTimer) {
      clearTimeout(this.reconnectTimer);
      this.reconnectTimer = null;
    }
    const d = this.deferred;
    if (d) {
      if (d.id === id) {
        d.msgs.push(msg); // keeps the order; replayed by reveal()
        return;
      }
      this.reveal(); // another battle (should not happen): show the waiting one first
    }
    if (id !== this.battleId || !this.visible) {
      // a late message of a battle whose result was already closed
      if (this.finishedIds.has(id)) return;
      if (this.deferReveal(msg)) return;
      this.latest = msg.state;
      this.begin(msg);
      return;
    }
    this.latest = msg.state;
    this.clearAwaiting();
    this.director.enqueue(msg);
  }

  // ----- deferred reveal: let the attack walk play out on the map first ---------------------------------

  /** Longest remaining walk animation (ms) of the given heroes on the adventure map. */
  private walkLeft(heroes: readonly string[]): number {
    let ms = 0;
    for (const id of heroes) ms = Math.max(ms, viewState.walkRemainingMs(id) || 0);
    return ms;
  }

  /** The server starts a battle the moment the hero bumps into its foe, but the map is still animating the
   *  walk there. Hold the overlay (and every message of that battle, in order) until the walk ends. */
  private deferReveal(msg: BattleMessage): boolean {
    const heroes: string[] = [];
    for (const side of msg.state.sides) if (side.hero) heroes.push(side.hero.id);
    if (this.walkLeft(heroes) <= 0) return false;
    this.deferred = { id: msg.state.id, msgs: [msg], summary: null, heroes, deadline: performance.now() + REVEAL_MAX_WAIT, timer: null };
    this.armReveal();
    return true;
  }

  private armReveal(): void {
    const d = this.deferred;
    if (!d) return;
    if (d.timer) clearTimeout(d.timer);
    d.timer = null;
    const walk = this.walkLeft(d.heroes);
    const cap = d.deadline - performance.now();
    if (cap <= 0) {
      this.reveal();
      return;
    }
    if (walk <= 20) {
      // the walk is over: one short beat to see the hero arrive, then the battle
      d.timer = setTimeout(() => this.reveal(), Math.min(REVEAL_BEAT, cap));
      return;
    }
    d.timer = setTimeout(() => this.armReveal(), Math.min(walk, cap));
  }

  /** Shows a deferred battle and replays its queued messages (and an early result) in arrival order. */
  private reveal(): void {
    const d = this.deferred;
    if (!d) return;
    this.deferred = null;
    if (d.timer) clearTimeout(d.timer);
    const [first, ...rest] = d.msgs;
    this.latest = d.msgs[d.msgs.length - 1].state;
    this.begin(first);
    for (const m of rest) this.director.enqueue(m);
    if (d.summary) this.onBattleOver(d.summary);
  }

  private onBattleOver(s: BattleSummary): void {
    if (!s) return;
    if (this.deferred && this.deferred.id === s.battleId) {
      this.deferred.summary = s; // shown once the deferred battle has played
      return;
    }
    if (this.visible && this.battleId && s.battleId !== this.battleId) return;
    if (this.finishedIds.has(s.battleId) && !this.visible) return;
    this.finishedIds.add(s.battleId);
    this.summary = s;
    this.clearAwaiting();
    this.cancelTargeting();
    if (!this.visible) {
      // the battle was never shown (resolved instantly or while away): show just the result
      this.battleId = s.battleId;
      this.show();
      this.root.classList.add('bv-result-only');
      this.showResult();
    }
    this.hudDirty = true;
  }

  private onInit(): void {
    // A reconnect re-initializes the store (and stops every walk on the map): show a waiting battle now.
    if (this.deferred) this.reveal();
    // The server re-sends a running battle. If it does not, the battle ended while we were away.
    if (!this.visible || this.resultShown) return;
    if (this.reconnectTimer) clearTimeout(this.reconnectTimer);
    this.reconnectTimer = setTimeout(() => {
      this.reconnectTimer = null;
      if (this.visible && !this.resultShown && !this.store.battle) this.hide();
    }, RECONNECT_GRACE);
  }

  // ----- lifecycle ---------------------------------------------------------------------------------

  private begin(msg: BattleMessage): void {
    this.resetBattle();
    this.battleId = msg.state.id;
    this.side = msg.side;
    this.hud.clearLog();
    this.noteSharedCreatures(msg.state);
    this.setupFigures(msg.state);
    this.show();
    const first = msg.events[0];
    const fresh = !first || first.type === 'round' || msg.events.length < 40;
    this.director.enqueue(msg);
    if (!fresh) {
      // joining a battle with a long history (reconnect): log it, do not replay it
      this.director.skip();
    }
    this.prewarm = this.prewarmFrames(msg.state);
  }

  private resetBattle(): void {
    this.director.reset();
    this.fx.clear();
    this.scene.reset();
    this.units.clear();
    this.state = null;
    this.animMsg = null;
    this.turn = null;
    this.turnFor = null;
    this.activeUid = null;
    this.round = 1;
    this.mana = [null, null];
    this.summary = null;
    this.resultShown = false;
    this.spellMode = null;
    this.overlay = emptyOverlay();
    this.hoverQueue = null;
    this.skipToEnd = false;
    this.lastStepEv = null;
    this.clearAwaiting();
    this.hud.closeDialog();
    this.hud.hideTip();
    this.hud.hideBanner();
    this.hud.setSkip(false);
    this.root.classList.remove('bv-result-only');
  }

  private show(): void {
    if (!this.visible) {
      this.visible = true;
      this.root.hidden = false;
      hideTip();
    }
    this.resize();
    this.hudDirty = true;
    this.hoverDirty = true;
    this.startLoop();
  }

  private hide(): void {
    this.visible = false;
    this.root.hidden = true;
    this.stopLoop();
    this.resetBattle();
    this.battleId = null;
    this.side = null;
    this.figures = [null, null];
    this.prewarm = null;
    this.setCursor('default');
  }

  private closeResult(): void {
    if (this.battleId) this.finishedIds.add(this.battleId);
    this.hud.closeDialog();
    this.hide();
  }

  private showResult(): void {
    const s = this.summary;
    if (!s || this.resultShown) return;
    this.resultShown = true;
    this.hud.hideTip();
    this.setCursor('default');
    const names: [string, string] = [s.sides[0].heroName ?? s.sides[0].name, s.sides[1].heroName ?? s.sides[1].name];
    const mine = s.yourSide;
    let crest: HTMLCanvasElement;
    const hero = mine !== null ? this.state?.sides[mine].hero ?? null : null;
    if (hero) crest = factionCrest(hero.faction, 96);
    else crest = miscIcon(mine !== null && s.winner === mine ? 'crown' : 'morale', 96);
    this.hud.showResult(s, names, crest);
  }

  // ----- render loop -------------------------------------------------------------------------------

  private startLoop(): void {
    if (this.raf) return;
    this.lastFrame = performance.now();
    this.raf = requestAnimationFrame(this.frame);
  }

  private stopLoop(): void {
    if (this.raf) cancelAnimationFrame(this.raf);
    this.raf = 0;
  }

  private frame = (now: number): void => {
    this.raf = requestAnimationFrame(this.frame);
    const dt = Math.min(0.1, Math.max(0, (now - this.lastFrame) / 1000));
    this.lastFrame = now;
    const fast = this.fastMode();
    if (!fast) this.skipToEnd = false;
    // Battles the viewer does not command play fast (deaths and the end are slowed down again by the
    // director); a backlog of server messages (e.g. an AI turn burst) also plays faster.
    const base = this.playbackSpeed(fast);
    const backlog = !fast && this.director.pending > 2 ? 2.5 : 1;
    this.director.speed = base * backlog;
    this.director.capFloor = this.speed;
    this.updateSpeedLabel(fast, base);
    if (this.skipToEnd && this.director.busy) {
      this.director.skip();
      this.hoverDirty = true;
    }
    this.timeS += dt;
    try {
      this.director.update(dt);
    } catch (e) {
      console.error('[battle] animation step failed', e);
      this.director.skip();
    }
    const rate = this.director.rate();
    this.clockS += dt * rate;
    this.fx.update(dt * rate, dt * Math.min(rate, Math.max(TEXT_MAX_RATE, this.speed)));
    const stepEv = this.director.currentEvent();
    if (stepEv !== this.lastStepEv) {
      this.lastStepEv = stepEv;
      this.hudDirty = true;
    }
    if (this.director.busy) {
      this.lastBusyAt = now;
      if (this.overlay.reach || this.overlay.path) this.hoverDirty = true;
    }
    this.hud.setSkip(fast && this.director.busy && !this.resultShown && !this.hud.dialogOpen);
    if (this.hoverDirty) this.refreshHover();
    if (this.hudDirty) this.updateHud();
    this.updateTimer();
    const resultDelay = this.skipToEnd ? SKIP_RESULT_DELAY : RESULT_DELAY;
    if (this.summary && !this.resultShown && !this.director.busy && now - this.lastBusyAt > resultDelay) this.showResult();
    this.runPrewarm();
    const st = this.animMsg?.state ?? this.state;
    if (st && this.layout.width > 0) {
      this.scene.draw({
        layout: this.layout,
        dpr: this.dpr,
        state: st,
        sprites: Array.from(this.units.values()),
        clock: this.clockS,
        time: this.timeS,
        activeUid: this.activeUid,
        myTurn: this.canAct(),
        overlay: this.overlay,
        fx: this.fx,
        heroes: this.figures,
        sideColors: this.sideColors(st),
      });
    }
  };

  /** True when the viewer does not command this battle: their side is on auto, or they only watch it. */
  private fastMode(): boolean {
    if (!this.battleId) return false;
    return this.side === null || this.autoOn(this.side);
  }

  /** Base playback rate: the chosen speed, or a fast rate for battles the viewer only watches. */
  private playbackSpeed(fast: boolean): number {
    return fast ? Math.max(FAST_SPEED, this.speed * 2.5) : this.speed;
  }

  private updateSpeedLabel(fast: boolean, base: number): void {
    const label = `${base}×`;
    const key = `${label}|${fast}`;
    if (key === this.speedLabel) return;
    this.speedLabel = key;
    this.hud.setButtons({ speed: { enabled: true, label, active: fast || this.speed === 2 } });
  }

  private onWindowResize = (): void => this.resize();

  /** Back from a hidden tab with several turns queued up: jump to the present instead of replaying them. */
  private onVisibility = (): void => {
    if (document.visibilityState === 'visible' && this.visible && this.director.pending > 1) {
      this.director.skip();
      this.hoverDirty = true;
    }
    this.lastFrame = performance.now();
  };

  private resize(): void {
    if (!this.visible) return;
    const w = this.root.clientWidth;
    const hgt = this.root.clientHeight;
    if (w <= 0 || hgt <= 0) return;
    const dpr = Math.max(1, Math.min(2, window.devicePixelRatio || 1));
    const c = this.hud.canvas;
    const W = Math.round(w * dpr), H = Math.round(hgt * dpr);
    if (c.width !== W || c.height !== H) {
      c.width = W;
      c.height = H;
    }
    this.dpr = dpr;
    this.layout = computeLayout(w, hgt, defaultInsets(w, hgt, this.hud.console.offsetHeight || 110));
    this.hoverDirty = true;
  }

  // ----- stage (services for the director) --------------------------------------------------------------

  private makeStage(): Stage {
    // eslint-disable-next-line @typescript-eslint/no-this-alias
    const view = this;
    return {
      get fx() {
        return view.fx;
      },
      get units() {
        return view.units;
      },
      clock: () => this.clockS,
      mySide: () => this.side,
      prepare: (msg) => this.prepare(msg),
      adopt: (msg) => this.adopt(msg),
      log: (ev) => this.logEvent(ev),
      setActive: (uid) => {
        this.activeUid = uid;
        this.hudDirty = true;
      },
      setRound: (n) => {
        this.round = n;
        this.hudDirty = true;
      },
      heroCast: (side, _spell) => {
        const f = this.figures[side];
        if (f) f.castAt = this.clockS;
        const target = this.animMsg?.state.sides[side].hero;
        if (target) this.mana[side] = target.mana;
        this.hudDirty = true;
      },
      castPoint: (side) => heroCastPoint(this.layout, side),
      banner: (text, kind) => this.hud.showBanner(text, kind),
      changed: () => {
        this.hudDirty = true;
      },
      icon: (name) => {
        switch (name) {
          case 'hourglass': return miscIcon('clock', 48);
          case 'clover': return miscIcon('luck', 48);
          case 'shield': return miscIcon('defense', 48);
          case 'banner': return miscIcon('morale', 48);
          case 'skull': return skullIcon();
          default: return null;
        }
      },
    };
  }

  /** Aligns the sprites with the state before `msg`'s events. */
  private prepare(msg: BattleMessage): void {
    this.animMsg = msg;
    this.side = msg.side;
    const after = snapshotUnits(msg.state);
    const current: UnitMap | null = this.units.size ? (this.units as UnitMap) : null;
    const before = rewindUnits(after, msg.events, current);
    if (!current || !sameLayout(current, before)) {
      for (const [uid, info] of before) {
        const s = this.units.get(uid);
        if (s) {
          assignInfo(s, info, true);
          if (!info.alive) s.deathAt = -1;
          s.fade = 1;
        } else {
          const ns = createSprite(info);
          this.units.set(uid, ns);
        }
      }
      for (const uid of [...this.units.keys()]) if (!before.has(uid)) this.units.delete(uid);
    }
    // mana before the batch: the batch's casts are refunded
    for (const side of [0, 1] as const) {
      const hero = msg.state.sides[side].hero;
      if (!hero) {
        this.mana[side] = null;
        continue;
      }
      let m = hero.mana;
      for (const ev of msg.events) if (ev.type === 'cast' && ev.side === side) m += SPELLS[ev.spell]?.mana ?? 0;
      this.mana[side] = m;
    }
    if (!this.state) {
      this.round = msg.events.find((e): e is Extract<BattleEvent, { type: 'round' }> => e.type === 'round')?.round ?? msg.state.round;
      if (!msg.events.some((e) => e.type === 'turn')) this.activeUid = msg.state.active;
    }
    if (this.spellMode) this.cancelTargeting();
    this.hudDirty = true;
    this.hoverDirty = true;
  }

  /** Adopts a message's final state once its animation is over (or skipped). */
  private adopt(msg: BattleMessage): void {
    this.animMsg = null;
    this.state = msg.state;
    this.side = msg.side;
    const snap = snapshotUnits(msg.state);
    for (const [uid, info] of snap) {
      const s = this.units.get(uid);
      if (!s) {
        this.units.set(uid, createSprite(info));
        continue;
      }
      if (s.alive && !info.alive && s.deathAt < 0) s.deathAt = this.clockS;
      assignInfo(s, info, false);
      placeSprite(s);
      // a side that fled stays off the field
      s.fade = msg.state.retreated === s.side && info.alive ? 0 : 1;
    }
    for (const uid of [...this.units.keys()]) if (!snap.has(uid)) this.units.delete(uid);
    for (const side of [0, 1] as const) this.mana[side] = msg.state.sides[side].hero?.mana ?? null;
    this.activeUid = msg.state.status === 'active' ? msg.state.active : null;
    this.round = msg.state.round;
    this.turn = null;
    this.turnFor = null;
    this.setupFigures(msg.state);
    this.hudDirty = true;
    this.hoverDirty = true;
  }

  private setupFigures(state: BattleState): void {
    for (const side of [0, 1] as const) {
      const s = state.sides[side];
      const hero = s.hero;
      const prev = this.figures[side];
      if (!hero) {
        this.figures[side] = null;
        continue;
      }
      if (prev && prev.hero.id === hero.id) {
        prev.color = playerColor(s.color);
        continue;
      }
      const known = this.store.hero(hero.id) as HeroPublic | undefined;
      this.figures[side] = { hero: figureHero(hero, side, known), color: playerColor(s.color), castAt: -1, fleeAt: -1 };
    }
  }

  private textContext(): TextContext {
    const st = this.animMsg?.state ?? this.state;
    return {
      unit: (uid) => this.units.get(uid),
      sideName: (side) => {
        const s = st?.sides[side];
        if (!s) return side === 0 ? 'the attackers' : 'the defenders';
        return s.hero?.name ?? s.name;
      },
      heroName: (side) => st?.sides[side].hero?.name ?? null,
      mySide: this.side,
      bothSides: (creature) => this.sharedCreatures.has(creature),
    };
  }

  /** Creatures that fight on both sides: the combat log then says whose stack it means. */
  private noteSharedCreatures(state: BattleState): void {
    const seen: [Set<CreatureId>, Set<CreatureId>] = [new Set(), new Set()];
    for (const u of state.units) seen[u.side].add(u.creature);
    this.sharedCreatures = new Set([...seen[0]].filter((c) => seen[1].has(c)));
  }

  private logEvent(ev: BattleEvent): void {
    if (ev.type === 'retreat') {
      const f = this.figures[ev.side];
      if (f && f.fleeAt < 0) f.fleeAt = this.clockS;
    }
    let line;
    try {
      line = describeEvent(ev, this.textContext());
    } catch (e) {
      console.error('[battle] log line failed', e);
      return;
    }
    if (!line) return;
    const st = this.animMsg?.state ?? this.state;
    const color = line.side !== null && st ? playerColor(st.sides[line.side].color).main : null;
    this.hud.addLog(line, color, (side) => (st ? playerColor(st.sides[side].color).light : '#e8d8b0'));
  }

  // ----- turn & input state -------------------------------------------------------------------------

  /** True when the viewer may give an order right now. */
  private canAct(): boolean {
    const st = this.state;
    if (!this.visible || !st || st.status !== 'active' || this.side === null || !this.store.connected) return false;
    if (this.director.busy || this.awaiting || this.hud.dialogOpen || this.summary) return false;
    if (this.autoOn(this.side)) return false;
    const u = activeUnit(st);
    return !!u && u.side === this.side;
  }

  /** Auto-battle flag from the newest state received (the board may still be animating older ones). */
  private autoOn(side: 0 | 1): boolean {
    const st = this.latest && (!this.state || this.latest.id === this.state.id) ? this.latest : this.state;
    return !!st && st.sides[side].auto;
  }

  private turnInfo(): TurnInfo | null {
    if (!this.canAct() || !this.state) return null;
    if (this.turnFor !== this.state) {
      this.turnFor = this.state;
      this.turn = turnInfo(this.state, this.side);
    }
    return this.turn;
  }

  private send(action: BattleAction): void {
    if (!this.battleId) return;
    this.net.send({ t: 'battleAction', battleId: this.battleId, action });
    if (action.type === 'auto') {
      this.hudDirty = true;
      return;
    }
    this.awaiting = true;
    this.spellMode = null;
    if (this.awaitTimer) clearTimeout(this.awaitTimer);
    this.awaitTimer = setTimeout(() => this.clearAwaiting(), AWAIT_TIMEOUT);
    this.overlay = emptyOverlay();
    this.hud.hideTip();
    this.hudDirty = true;
    this.hoverDirty = true;
  }

  private clearAwaiting(): void {
    this.awaiting = false;
    if (this.awaitTimer) clearTimeout(this.awaitTimer);
    this.awaitTimer = null;
    this.hudDirty = true;
    this.hoverDirty = true;
  }

  private onAction(id: ActionId): void {
    if (id === 'speed') {
      this.speed = this.speed === 1 ? 2 : 1;
      try {
        localStorage.setItem(SPEED_KEY, String(this.speed));
      } catch {
        /* ignore */
      }
      const fast = this.fastMode();
      this.updateSpeedLabel(fast, this.playbackSpeed(fast));
      return;
    }
    if (id === 'skip') {
      // auto battle / watching: jump to the end, and keep skipping whatever else arrives until it is over
      if (!this.visible || this.resultShown || !this.fastMode()) return;
      this.skipToEnd = true;
      if (this.director.busy) this.director.skip();
      this.hud.setSkip(false);
      this.hoverDirty = true;
      this.hudDirty = true;
      return;
    }
    if (id === 'auto') {
      // The toggle needs no board state: it must also work while the opening moves are still animating
      // (the displayed state is only adopted after the first message has played).
      const cur = this.latest && this.latest.id === this.battleId ? this.latest : this.state;
      if (!cur || this.side === null || cur.status !== 'active' || this.summary) return;
      this.send({ type: 'auto', on: !this.autoOn(this.side) });
      return;
    }
    const st = this.state;
    if (!st || this.side === null) return;
    if (!this.canAct()) return;
    switch (id) {
      case 'wait':
      case 'defend': {
        const action: BattleAction = { type: id };
        const err = validateAction(st, this.side, action);
        if (err) this.bridge.toast(err, 'bad');
        else this.send(action);
        break;
      }
      case 'spell':
        this.openSpells();
        break;
      case 'retreat': {
        const err = validateAction(st, this.side, { type: 'retreat' });
        if (err) {
          this.bridge.toast(err, 'bad');
          return;
        }
        this.cancelTargeting();
        this.hud.hideTip();
        this.hud.showConfirmRetreat(st.sides[this.side].hero?.name ?? 'Your army');
        this.hudDirty = true;
        break;
      }
    }
  }

  private onConfirmRetreat(ok: boolean): void {
    this.hud.closeDialog();
    this.hudDirty = true;
    if (ok && this.canAct()) this.send({ type: 'retreat' });
  }

  private openSpells(): void {
    const st = this.state;
    if (!st || this.side === null || !this.canAct()) return;
    const sideState = st.sides[this.side];
    const hero = sideState.hero;
    if (!hero) {
      this.bridge.toast('No hero leads this army', 'bad');
      return;
    }
    if (sideState.castThisRound) {
      this.bridge.toast('A spell was already cast this round', 'bad');
      return;
    }
    if (this.spellMode) this.cancelTargeting();
    let opened = false;
    try {
      this.bridge.openSpellbook(hero.id, 'battle', (spell) => this.beginTargeting(spell));
      opened = this.bridge.isModalOpen();
    } catch (e) {
      console.error('[battle] spellbook failed', e);
    }
    if (!opened) {
      this.hud.hideTip();
      this.hud.showSpellPicker(hero, castableSpells(st, this.side));
      this.hudDirty = true;
    }
  }

  private beginTargeting(spell: SpellId): void {
    const st = this.state;
    if (!st || this.side === null || !this.canAct()) return;
    const def = SPELLS[spell];
    if (!def) return;
    const err = castableSpells(st, this.side).includes(spell) ? null : 'This spell cannot be cast now';
    if (err) {
      this.bridge.toast(err, 'bad');
      return;
    }
    this.spellMode = spell;
    this.hoverDirty = true;
    this.hudDirty = true;
  }

  private cancelTargeting(): void {
    if (!this.spellMode) return;
    this.spellMode = null;
    this.hoverDirty = true;
    this.hudDirty = true;
  }

  // ----- pointer -----------------------------------------------------------------------------------

  private localPoint(ev: MouseEvent): { x: number; y: number } {
    const r = this.hud.canvas.getBoundingClientRect();
    return { x: ev.clientX - r.left, y: ev.clientY - r.top };
  }

  private onMouseMove = (ev: MouseEvent): void => {
    const p = this.localPoint(ev);
    const rr = this.root.getBoundingClientRect();
    this.mouse = { x: p.x, y: p.y, cx: ev.clientX - rr.left, cy: ev.clientY - rr.top, inside: true };
    this.hoverDirty = true;
  };

  private onMouseLeave = (): void => {
    this.mouse.inside = false;
    this.hoverDirty = true;
  };

  private onContextMenu = (ev: MouseEvent): void => {
    ev.preventDefault();
    if (this.spellMode) this.cancelTargeting();
  };

  private onClick = (ev: MouseEvent): void => {
    if (!this.visible || this.hud.dialogOpen || ev.button !== 0) return;
    const p = this.localPoint(ev);
    if (this.director.busy) {
      this.director.skip();
      this.hoverDirty = true;
      return;
    }
    if (!this.canAct() || !this.state || this.side === null) return;
    const hex = hexAtPoint(this.layout, p.x, p.y);
    if (!hex) return;
    const intent = this.intentAt(hex, p.x, p.y);
    switch (intent.kind) {
      case 'move':
        this.send({ type: 'move', to: intent.to });
        break;
      case 'melee':
        this.send({ type: 'attack', target: intent.target, from: intent.from });
        break;
      case 'shoot':
        this.send({ type: 'shoot', target: intent.target });
        break;
      case 'spell':
        this.send({ type: 'cast', spell: intent.spell, target: intent.target });
        break;
      case 'blocked':
        if (this.spellMode) this.fxNope(hex);
        break;
      default:
        break;
    }
  };

  private fxNope(hex: Hex): void {
    const c = hexCenter(this.layout, hex.c, hex.r);
    this.fx.text((c.x - this.layout.ox) / this.layout.size, (c.y - this.layout.oy) / this.layout.size - 0.4, 'Invalid target', 'bad', { life: 0.9, scale: 0.8 });
  }

  /** Intent of the hex at canvas point (x, y) in the current input mode. */
  private intentAt(hex: Hex, x: number, y: number): Intent {
    const st = this.state;
    if (!st) return { kind: 'none' };
    const info = this.turnInfo();
    if (info && this.side !== null) {
      if (this.spellMode) return spellIntent(st, this.side, this.spellMode, hex);
      const c = hexCenter(this.layout, hex.c, hex.r);
      return actionIntent(st, info, hex, Math.atan2(y - c.y, x - c.x));
    }
    const s = this.spriteAt(hex);
    if (s) return { kind: 'info', uid: s.uid };
    return this.director.busy ? { kind: 'none' } : passiveIntent(st, hex);
  }

  private spriteAt(hex: Hex): Sprite | null {
    for (const s of this.units.values()) if (s.alive && s.c === hex.c && s.r === hex.r) return s;
    return null;
  }

  private setCursor(kind: CursorKind, dir = 0): void {
    const css = cursorFor(kind, dir);
    if (css !== this.cursor) {
      this.cursor = css;
      this.hud.canvas.style.cursor = css;
    }
  }

  private refreshHover(): void {
    this.hoverDirty = false;
    const o = emptyOverlay();
    const st = this.state;
    const info = this.turnInfo();
    if (info && !this.spellMode) {
      if (this.reachFor !== info) {
        this.reachFor = info;
        this.reachList = [...info.reach.keys()];
      }
      o.reach = this.reachList;
    }
    if (this.spellMode && st && this.side !== null && info) {
      const def = SPELLS[this.spellMode];
      o.spellColor = def?.icon.color ?? '#b48cff';
      if (def && def.target !== 'hex') o.spellTargets = validTargets(st, this.side, this.spellMode);
    }
    let intent: Intent = { kind: 'none' };
    let hex: Hex | null = null;
    if (this.mouse.inside && st && !this.hud.dialogOpen && !this.summary) {
      hex = hexAtPoint(this.layout, this.mouse.x, this.mouse.y);
      if (hex) intent = this.intentAt(hex, this.mouse.x, this.mouse.y);
    }
    o.hover = hex;
    switch (intent.kind) {
      case 'move':
        o.path = intent.path;
        o.pathFly = intent.fly;
        o.moveTo = intent.to;
        break;
      case 'melee': {
        const t = st ? getUnit(st, intent.target) : undefined;
        if (t) o.target = { c: t.c, r: t.r };
        o.targetKind = 'melee';
        o.strike = intent.from;
        o.path = intent.path;
        o.pathFly = !!info?.fly;
        o.hoverUid = intent.target;
        break;
      }
      case 'shoot': {
        const t = st ? getUnit(st, intent.target) : undefined;
        if (t) o.target = { c: t.c, r: t.r };
        o.targetKind = 'shoot';
        o.hoverUid = intent.target;
        break;
      }
      case 'spell': {
        const def = SPELLS[intent.spell];
        if (def?.target === 'ally') o.strike = intent.target;
        else o.target = intent.target;
        o.targetKind = 'shoot';
        if (intent.area.length) o.area = intent.area;
        if (intent.spell === 'storm_chain') o.chain = intent.hits.map((x) => x.uid);
        o.hoverUid = intent.uid;
        break;
      }
      case 'blocked':
        if (intent.uid !== null && hex) {
          o.target = hex;
          o.targetKind = 'blocked';
        }
        o.hoverUid = intent.uid;
        break;
      case 'info':
        o.hoverUid = intent.uid;
        break;
      default:
        break;
    }
    if (!this.mouse.inside && this.hoverQueue !== null) o.hoverUid = this.hoverQueue;
    this.overlay = o;
    // cursor
    if (!this.mouse.inside || this.hud.dialogOpen) {
      this.hud.hideTip();
      return;
    }
    switch (intent.kind) {
      case 'move': this.setCursor(intent.fly ? 'fly' : 'move'); break;
      case 'melee': this.setCursor('melee', intent.dir); break;
      case 'shoot': this.setCursor(intent.far ? 'shootFar' : 'shoot'); break;
      case 'spell': this.setCursor('spell'); break;
      case 'blocked': this.setCursor('blocked'); break;
      case 'info': this.setCursor('info'); break;
      default: this.setCursor(this.awaiting ? 'wait' : 'default'); break;
    }
    this.updateTip(intent);
  }

  // ----- tooltip -----------------------------------------------------------------------------------

  private updateTip(intent: Intent): void {
    const st = this.state;
    if (!st || intent.kind === 'none' || intent.kind === 'move' || this.director.busy) {
      this.hud.hideTip();
      return;
    }
    const sig = JSON.stringify(intent) + `|${this.round}|${st.active}`;
    this.hud.showTip(sig, () => this.tipContent(intent), this.mouse.cx, this.mouse.cy);
  }

  private tipContent(intent: Intent): Node | null {
    const st = this.state;
    if (!st) return null;
    const unitName = (uid: number) => {
      const s = this.units.get(uid);
      return s ? stackLabel(s.creature, s.count) : '';
    };
    const dmgRows = (est: DamageRange) => [
      h('div', { class: 'bv-tip-row' }, iconEl(miscIcon('damage', 14)), h('span', 'Damage'), h('b', fmtRange(est.min, est.max))),
      h('div', { class: 'bv-tip-row' }, iconEl(skullMini()), h('span', 'Kills'), h('b', fmtRange(est.killsMin, est.killsMax))),
    ];
    switch (intent.kind) {
      case 'melee': {
        const rows: Node[] = [h('div', { class: 'bv-tip-title is-attack' }, 'Attack ', h('b', unitName(intent.target))), ...dmgRows(intent.est)];
        if (intent.retaliation) {
          const r = intent.retaliation;
          rows.push(h('div', { class: 'bv-tip-row is-bad' }, iconEl(miscIcon('defense', 14)), h('span', 'Retaliation'),
            h('b', `${fmtRange(r.min, r.max)} (${fmtRange(r.killsMin, r.killsMax)} lost)`)));
          if (r.maybe) rows.push(h('div', { class: 'bv-tip-note' }, 'Only if the stack survives your strike'));
        } else {
          const t = getUnit(st, intent.target);
          if (t && t.count > 0) rows.push(h('div', { class: 'bv-tip-note' }, intent.est.killsMax >= t.count && intent.est.killsMin >= t.count ? 'The stack will be destroyed' : 'No retaliation'));
        }
        return h('div', { class: 'bv-tip-body' }, rows);
      }
      case 'shoot': {
        const shooter = this.state ? activeUnit(this.state) : null;
        const rows: Node[] = [h('div', { class: 'bv-tip-title is-attack' }, 'Shoot ', h('b', unitName(intent.target))), ...dmgRows(intent.est)];
        if (intent.far) rows.push(h('div', { class: 'bv-tip-note is-bad' }, 'Long range: half damage'));
        if (shooter) rows.push(h('div', { class: 'bv-tip-note' }, `${shooter.shots} shot${shooter.shots === 1 ? '' : 's'} left`));
        return h('div', { class: 'bv-tip-body' }, rows);
      }
      case 'spell': {
        const def = SPELLS[intent.spell];
        const rows: Node[] = [h('div', { class: 'bv-tip-title is-spell' }, iconEl(spellIcon(intent.spell, 18)), h('b', def?.name ?? intent.spell),
          intent.uid !== null && intent.spell !== 'starfall' ? h('span', { class: 'bv-tip-sub' }, ` \u2192 ${unitName(intent.uid)}`) : null)];
        if ((intent.spell === 'firebolt' || intent.spell === 'frost_lance') && intent.hits.length === 1) {
          const hit = intent.hits[0];
          rows.push(...dmgRows({ min: hit.damage, max: hit.damage, killsMin: hit.kills, killsMax: hit.kills }));
        } else {
          rows.push(h('div', { class: 'bv-tip-note' }, intent.text));
          intent.hits.slice(0, 6).forEach((hit, i) => {
            const label = (intent.spell === 'storm_chain' ? `${i + 1}. ` : '') + unitName(hit.uid) + (hit.friendly ? ' (yours!)' : '');
            rows.push(h('div', { class: ['bv-tip-row', hit.friendly && 'is-bad'] }, h('span', label),
              h('b', `${hit.damage}${hit.kills ? ` \u00b7 \u2212${hit.kills}` : ''}`)));
          });
          if (intent.spell === 'starfall' && intent.hits.length === 0) rows.push(h('div', { class: 'bv-tip-note' }, 'No stack in the area'));
        }
        if (intent.hits.some((x) => x.friendly)) rows.push(h('div', { class: 'bv-tip-note is-bad' }, 'Your own troops are in the blast'));
        return h('div', { class: 'bv-tip-body' }, rows);
      }
      case 'blocked':
        if (intent.uid !== null) {
          const card = this.unitCard(intent.uid);
          if (card) {
            card.appendChild(h('div', { class: 'bv-tip-note is-bad' }, intent.reason));
            return card;
          }
        }
        // an empty hex out of reach: the forbidden cursor says enough, except while aiming a spell
        return this.spellMode ? h('div', { class: 'bv-tip-body' }, h('div', { class: 'bv-tip-note is-bad' }, intent.reason)) : null;
      case 'info':
        return this.unitCard(intent.uid);
      default:
        return null;
    }
  }

  /** Stats card of a stack (hover info). */
  private unitCard(uid: number): HTMLElement | null {
    const st = this.state;
    const s = this.units.get(uid);
    if (!st || !s) return null;
    const u: BattleUnit | null = getUnit(st, uid);
    const def = getCreature(s.creature);
    const col = playerColor(st.sides[s.side].color);
    const body = h('div', { class: 'bv-tip-body bv-card' });
    body.appendChild(h('div', { class: 'bv-tip-title' }, h('span', { class: 'bv-card-dot', style: { background: col.main } }), h('b', stackLabel(s.creature, s.count)),
      s.side === this.side ? h('span', { class: 'bv-tip-sub' }, ' · yours') : null));
    if (u) {
      const e = effectiveStats(st, u);
      const stat = (icon: 'attack' | 'defense' | 'damage' | 'speed' | 'hp' | 'shots', label: string, value: string, base?: number, now?: number) =>
        h('div', { class: ['bv-card-stat', base !== undefined && now !== undefined && now > base && 'is-up', base !== undefined && now !== undefined && now < base && 'is-down'] },
          iconEl(miscIcon(icon, 14)), h('span', label), h('b', value));
      const grid = h('div', { class: 'bv-card-grid' },
        stat('attack', 'Attack', String(e.attack), def.attack, e.attack),
        stat('defense', 'Defense', String(e.defense), def.defense, e.defense),
        stat('damage', 'Damage', fmtRange(e.minDamage, e.maxDamage)),
        stat('speed', 'Speed', String(e.speed), def.speed, e.speed),
        stat('hp', 'Health', `${u.hpTop}/${def.hp}`),
        def.shots > 0 ? stat('shots', 'Shots', String(u.shots)) : null);
      body.appendChild(grid);
      if (u.effects.length) {
        body.appendChild(h('div', { class: 'bv-card-effects' }, u.effects.map((fx) =>
          h('span', { class: 'bv-card-effect' }, fx.id === 'curse' ? 'Cursed' : SPELLS[fx.id]?.name ?? fx.id, h('i', ` ${fx.rounds}r`)))));
      }
      const flags: string[] = [];
      if (u.defending) flags.push('Defending');
      if (u.waited) flags.push('Waiting');
      if (u.retaliations <= 0 && !def.abilities.includes('unlimitedRetaliation')) flags.push('No retaliation left');
      if (flags.length) body.appendChild(h('div', { class: 'bv-tip-note' }, flags.join(' · ')));
    }
    const abilities = def.abilities.filter((a) => a !== 'ranged').map((a) => ABILITY_NAMES[a]);
    if (abilities.length) body.appendChild(h('div', { class: 'bv-card-abilities' }, abilities.join(' · ')));
    return body;
  }

  // ----- keyboard ----------------------------------------------------------------------------------

  private onKey = (ev: KeyboardEvent): void => {
    if (!this.visible || ev.ctrlKey || ev.metaKey || ev.altKey) return;
    if (isTyping(ev.target)) return;
    if (this.bridge.isModalOpen()) return;
    const key = ev.key;
    if (key === 'Escape') {
      if (this.resultShown) {
        ev.preventDefault();
        this.closeResult();
      } else if (this.hud.dialogOpen) {
        ev.preventDefault();
        this.hud.closeDialog();
        this.hudDirty = true;
        this.hoverDirty = true;
      } else if (this.spellMode) {
        ev.preventDefault();
        this.cancelTargeting();
      }
      return;
    }
    if (this.hud.dialogOpen || this.resultShown) {
      // keep the adventure hotkeys from firing behind the dialog
      if (key.length === 1) ev.preventDefault();
      return;
    }
    if (key === ' ' || key === 'Spacebar') {
      ev.preventDefault();
      if (this.director.busy && this.fastMode()) this.onAction('skip');
      else if (this.director.busy) this.director.skip();
      return;
    }
    if (key.length !== 1) return;
    ev.preventDefault();
    if (ev.repeat) return;
    switch (key.toLowerCase()) {
      case 'w': this.onAction('wait'); break;
      case 'd': this.onAction('defend'); break;
      case 's': this.onAction('spell'); break;
      case 'a': this.onAction('auto'); break;
      case 'r': this.onAction('retreat'); break;
      default: break;
    }
  };

  // ----- HUD ---------------------------------------------------------------------------------------

  private sideColors(st: BattleState): [PlayerColor, PlayerColor] {
    return [playerColor(st.sides[0].color), playerColor(st.sides[1].color)];
  }

  private updateTimer(): void {
    const st = this.state;
    if (!st || st.status !== 'active' || st.turnDeadline == null || this.summary) {
      this.hud.setTimer(null);
      return;
    }
    this.hud.setTimer(st.turnDeadline - this.store.serverNow());
  }

  private updateHud(): void {
    this.hudDirty = false;
    const st = this.animMsg?.state ?? this.state;
    if (!st) return;
    const adopted = this.state ?? st;
    const activeSprite = this.activeUid !== null ? this.units.get(this.activeUid) : undefined;
    const activeSide = activeSprite && activeSprite.alive ? activeSprite.side : null;
    // hero panels
    const views = ([0, 1] as const).map((i): SideView => ({
      side: { ...st.sides[i], auto: this.autoOn(i) },
      mana: this.mana[i],
      mine: i === this.side,
      acting: activeSide === i && !this.summary,
    })) as [SideView, SideView];
    const lead = (side: 0 | 1): CreatureId | null => {
      let best: Sprite | null = null;
      for (const s of this.units.values()) {
        if (s.side !== side) continue;
        const tier = getCreature(s.creature).tier;
        if (!best || tier > getCreature(best.creature).tier || (tier === getCreature(best.creature).tier && s.count > best.count)) best = s;
      }
      return best?.creature ?? null;
    };
    this.hud.updateSides(views, [lead(0), lead(1)]);
    // status
    let text = '';
    let tone: Tone = 'neutral';
    const mine = this.side;
    if (!this.director.busy && (this.summary || st.status === 'finished')) {
      text = 'The battle is over';
      tone = 'over';
    } else if (this.spellMode) {
      text = `${SPELLS[this.spellMode]?.name ?? 'Spell'}: choose a target · Esc cancels`;
      tone = 'spell';
    } else if (activeSide === null) {
      text = '';
    } else if (mine === null) {
      text = `${st.sides[activeSide].hero?.name ?? st.sides[activeSide].name} to act`;
    } else if (activeSide === mine && !this.store.connected) {
      text = 'Connection lost · waiting…';
    } else if (activeSide === mine) {
      if (this.autoOn(mine)) {
        text = 'Auto battle';
        tone = 'mine';
      } else if (this.canAct() || this.hud.dialogOpen) {
        text = activeSprite ? `Your turn · ${stackLabel(activeSprite.creature, activeSprite.count)}` : 'Your turn';
        tone = 'mine';
      } else {
        // the order was given: the unit is carrying it out (or the server has not answered yet)
        text = this.actingText(activeSprite ?? null);
      }
    } else {
      text = st.sides[activeSide].playerId ? "Opponent's turn" : 'Enemy turn';
      tone = 'enemy';
    }
    this.hud.setStatus(this.round, text, tone);
    // turn order
    const items: QueueItem[] = [];
    const colors = this.sideColors(adopted);
    for (const e of turnOrder(adopted, 20)) {
      const s = this.units.get(e.uid);
      if (!s || !s.alive) continue;
      const active = e.round === 0 && e.uid === this.activeUid;
      items.push({
        uid: e.uid, creature: s.creature, count: s.count, side: s.side, color: colors[s.side].main, round: e.round,
        active, waited: e.round === 0 && s.waited, label: `${stackLabel(s.creature, s.count)}${e.round === 1 ? ' (next round)' : ''}`,
      });
    }
    // while animating, the stack about to act moves to the front of this round
    const ai = items.findIndex((i) => i.active);
    if (ai > 0) items.unshift(...items.splice(ai, 1));
    this.hud.updateQueue(items);
    // buttons
    const can = this.canAct();
    const side = this.side;
    const hero = side !== null ? adopted.sides[side].hero : null;
    const err = (a: BattleAction) => (can && side !== null ? validateAction(adopted, side, a) : 'unavailable');
    const spellOk = can && !!hero && !adopted.sides[side!].castThisRound && hero.spells.some((sp) => SPELLS[sp] && SPELLS[sp].target !== 'adventure');
    const active = side !== null && adopted.status === 'active' && !this.summary;
    this.hud.setButtons({
      wait: { enabled: err({ type: 'wait' }) === null },
      defend: { enabled: err({ type: 'defend' }) === null },
      spell: { enabled: spellOk, active: !!this.spellMode },
      auto: { enabled: active, active: side !== null && this.autoOn(side) },
      retreat: { enabled: err({ type: 'retreat' }) === null },
    });
    this.root.classList.toggle('is-my-turn', can);
    this.root.classList.toggle('is-targeting', !!this.spellMode);
  }

  /** Status text while the viewer's own unit carries out its order. */
  private actingText(active: Sprite | null): string {
    const ev = this.director.busy ? this.director.currentEvent() : null;
    const name = active ? `Your ${stackLabel(active.creature, active.count)}` : 'Your troops';
    const many = !active || active.count !== 1;
    if (!ev) return this.awaiting ? 'Carrying out your orders…' : name;
    switch (ev.type) {
      case 'move': return `${name} ${many ? 'advance' : 'advances'}`;
      case 'attack': return ev.retaliation ? 'The enemy strikes back' : `${name} ${many ? 'attack' : 'attacks'}`;
      case 'shoot': return `${name} ${many ? 'shoot' : 'shoots'}`;
      case 'wait': return `${name} ${many ? 'wait' : 'waits'}`;
      case 'defend': return `${name} ${many ? 'defend' : 'defends'}`;
      case 'cast': {
        const hero = (this.animMsg?.state ?? this.state)?.sides[ev.side].hero?.name ?? 'Your hero';
        return `${hero} casts ${SPELLS[ev.spell]?.name ?? 'a spell'}`;
      }
      case 'retreat': return 'Retreating…';
      default: return name;
    }
  }

  // ----- creature frame prewarm -------------------------------------------------------------------------

  private runPrewarm(): void {
    if (!this.prewarm) return;
    const t0 = performance.now();
    try {
      while (performance.now() - t0 < 3) {
        if (this.prewarm.next().done) {
          this.prewarm = null;
          return;
        }
      }
    } catch (e) {
      console.warn('[battle] prewarm stopped', e);
      this.prewarm = null;
    }
  }

  /** Paints the animation frames of every creature on the field ahead of time, a few per frame. */
  private *prewarmFrames(state: BattleState): Generator<void, void, void> {
    const c = document.createElement('canvas');
    c.width = c.height = 8;
    const ctx = c.getContext('2d');
    if (!ctx) return;
    const kinds = new Map<string, { id: CreatureId; facing: 1 | -1 }>();
    for (const u of state.units) {
      const facing: 1 | -1 = u.side === 0 ? 1 : -1;
      kinds.set(`${u.creature}|${facing}`, { id: u.creature, facing });
    }
    const draw = (id: CreatureId, facing: 1 | -1, pose: CreaturePose, poseT: number, t: number) => {
      ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
      drawCreature(ctx, id, 4, 4, unitSize(getCreature(id).art.scale) * this.layout.size, { facing, pose, poseT, t, shadow: false });
    };
    // idle loops first (every stack plays them right away), then the one-shot poses
    for (const k of kinds.values()) {
      for (let t = 0; t < 3.7; t += 0.05) {
        draw(k.id, k.facing, 'idle', 0, t);
        yield;
      }
    }
    const poses: CreaturePose[] = ['hit', 'attack', 'dead', 'move'];
    for (const pose of poses) {
      for (const k of kinds.values()) {
        const def = getCreature(k.id);
        const list: CreaturePose[] = pose === 'attack' && def.shots > 0 ? ['attack', 'shoot'] : [pose];
        for (const p of list) {
          for (let i = 0; i <= 17; i++) {
            draw(k.id, k.facing, p, i / 17, 0);
            yield;
          }
        }
      }
    }
  }
}

let skullMiniCanvas: HTMLCanvasElement | null = null;
function skullMini(): HTMLCanvasElement {
  if (skullMiniCanvas) return skullMiniCanvas;
  const c = document.createElement('canvas');
  const r = Math.max(1, Math.min(3, Math.round((window.devicePixelRatio || 1) * 2) / 2));
  c.width = c.height = Math.round(14 * r);
  c.style.width = c.style.height = '14px';
  c.className = 'icon';
  c.getContext('2d')?.drawImage(skullIcon(), 0, 0, c.width, c.height);
  skullMiniCanvas = c;
  return c;
}
