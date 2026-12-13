// Battle animation director (agent: client-battle).
// Server 'battle' messages are queued; each message's events become a list of timed steps that animate
// one after the other (moves along their path or a flight arc, lunging attacks with hit flashes and
// floating numbers, missiles, spell effects, deaths, morale/luck flourishes...). Every step has a
// once-only `logic` part (combat log line + display-model change) that also runs when the animation is
// skipped, so skipping always ends in exactly the same place. When a message's steps are done, the view
// adopts the message's authoritative state.
import type { BattleEvent, BattleState, SpellId } from '../../../shared/types';
import { getCreature } from '../../../shared/data/creatures';
import { SPELLS } from '../../../shared/data/spells';
import { hexDistance, hexIndex } from '../../../shared/hex';
import { STARFALL_RADIUS } from '../../../shared/battle/engine';
import type { Fx, ProjectileKind } from './fx';
import { hexUnit } from './layout';
import { applyEvent, type UnitMap } from './model';
import { bodyPoint, defaultFacing, feetPoint, headPoint, launchPoint, placeSprite, type Sprite } from './sprites';

export interface BattleMessage {
  state: BattleState;
  side: 0 | 1 | null;
  events: BattleEvent[];
}

/** Services the director needs from the view. */
export interface Stage {
  readonly fx: Fx;
  /** Sprites keyed by uid; also the display model (UnitInfo fields). */
  readonly units: Map<number, Sprite>;
  /** Battle clock (seconds, scaled by speed). */
  clock(): number;
  /** Viewer side (null = spectator). */
  mySide(): 0 | 1 | null;
  /** Called before a message animates: align the sprites with the state before its events. */
  prepare(msg: BattleMessage): void;
  /** Called after a message's steps (or a skip): adopt its final state. */
  adopt(msg: BattleMessage): void;
  /** Combat log line for an event (formatted with the model as it is right now). */
  log(ev: BattleEvent): void;
  setActive(uid: number | null): void;
  setRound(round: number): void;
  /** A hero casts: mana, panel flash, figure glow. */
  heroCast(side: 0 | 1, spell: SpellId): void;
  /** Spell origin in grid units for a side's hero. */
  castPoint(side: 0 | 1): { x: number; y: number };
  banner(text: string, kind: 'round' | 'good' | 'bad' | 'info'): void;
  /** Something the HUD shows changed. */
  changed(): void;
  /** Icons for small flourishes (hourglass, clover, shield...). */
  icon(name: 'hourglass' | 'clover' | 'shield' | 'banner' | 'skull'): HTMLCanvasElement | null;
}

interface Step {
  /** Seconds at 1x speed; may be updated by begin(). */
  dur: number;
  begin?: () => void;
  tick?: (u: number, t: number) => void;
  /** Always runs exactly once: on completion or when skipped. */
  end: () => void;
  /** The event this step animates. */
  ev?: BattleEvent;
  /** Highest playback rate for this step when the battle plays fast (deaths, the end): see Director.rateOf. */
  cap?: number;
}

/** Fast playback (auto battles) slows down to at most these rates for the moments that must stay readable. */
const STEP_CAPS: Partial<Record<BattleEvent['type'], number>> = { death: 1.6, end: 1, retreat: 1.5, round: 2.5 };

const once = (fn: () => void): (() => void) => {
  let done = false;
  return () => {
    if (done) return;
    done = true;
    fn();
  };
};

const clamp01 = (v: number): number => (v < 0 ? 0 : v > 1 ? 1 : v);
const easeInOut = (t: number): number => (t < 0.5 ? 2 * t * t : 1 - Math.pow(-2 * t + 2, 2) / 2);

/** Missile of a ranged creature. */
function missileOf(creature: string): { kind: ProjectileKind; color: string; fletch: string } {
  const def = getCreature(creature);
  const art = def.art;
  if (art.weapon === 'bow') return { kind: def.faction === 'sylvan' ? 'thorn' : 'arrow', color: '#ffe6b0', fletch: art.secondary };
  if (def.abilities.includes('curse') || def.faction === 'covenant') return { kind: 'hex', color: art.accent || '#c06bff', fletch: '#ffffff' };
  return { kind: 'light', color: art.accent || '#fff3a0', fletch: '#ffffff' };
}

/** Breath flavor of a creature with `breath`. */
function breathOf(creature: string): 'fire' | 'frost' {
  const art = getCreature(creature).art;
  return art.traits.includes('crystal') ? 'frost' : 'fire';
}

const SPELL_IMPACT: Partial<Record<SpellId, string>> = {
  firebolt: '#ff7a2a', frost_lance: '#8fe3ff', storm_chain: '#a9d4ff', starfall: '#ffb347',
};

export class Director {
  private queue: BattleMessage[] = [];
  private current: BattleMessage | null = null;
  private steps: Step[] = [];
  private index = 0;
  private stepTime = 0;
  private begun = false;
  /** Playback rate (1 = normal). */
  speed = 1;
  /** Steps with a cap (deaths, the end...) never play faster than max(cap, capFloor): the speed the player
   *  chose. Only a faster playback (auto battle, a backlog of turns) is slowed down for them. */
  capFloor = 1;

  constructor(private stage: Stage) {}

  /** Event of the step being animated right now (null when idle). */
  currentEvent(): BattleEvent | null {
    if (!this.current) return null;
    return this.steps[this.index]?.ev ?? null;
  }

  /** Effective playback rate of the current step (the battle clock and effects follow it). */
  rate(): number {
    const step = this.current ? this.steps[this.index] : undefined;
    return step ? this.rateOf(step) : this.speed;
  }

  private rateOf(step: Step): number {
    const r = step.cap !== undefined ? Math.min(this.speed, Math.max(step.cap, this.capFloor)) : this.speed;
    return Math.max(0.05, r);
  }

  /** True while a message is animating or waiting. */
  get busy(): boolean {
    return this.current !== null || this.queue.length > 0;
  }

  get pending(): number {
    return this.queue.length + (this.current ? 1 : 0);
  }

  enqueue(msg: BattleMessage): void {
    this.queue.push(msg);
  }

  /** Drops everything (new battle / view closed). */
  reset(): void {
    this.queue = [];
    this.current = null;
    this.steps = [];
    this.index = 0;
    this.begun = false;
  }

  /** Advances the animation by dt real seconds (each step plays at its own rate, see rateOf). */
  update(dt: number): void {
    let real = dt;
    for (let guard = 0; guard < 500; guard++) {
      if (!this.current && !this.startNext()) return;
      const step = this.steps[this.index];
      if (!step) {
        this.finishCurrent();
        continue;
      }
      if (!this.begun) {
        this.begun = true;
        this.stepTime = 0;
        step.begin?.();
      }
      const rate = this.rateOf(step);
      const need = Math.max(0, step.dur - this.stepTime) / rate; // real seconds to finish this step
      if (real >= need) {
        real -= need;
        step.tick?.(1, step.dur);
        step.end();
        this.index++;
        this.begun = false;
        if (real <= 0 && this.index < this.steps.length) return;
        continue;
      }
      this.stepTime += real * rate;
      step.tick?.(step.dur > 0 ? clamp01(this.stepTime / step.dur) : 1, this.stepTime);
      return;
    }
  }

  /** Completes every queued animation immediately (logic only), ending on the latest state. */
  skip(): void {
    for (let guard = 0; guard < 10_000; guard++) {
      if (!this.current && !this.startNext()) break;
      for (; this.index < this.steps.length; this.index++) this.steps[this.index].end();
      this.finishCurrent();
    }
    this.stage.fx.flush();
    this.stage.fx.clear();
    for (const s of this.stage.units.values()) {
      s.pose = null;
      s.hitAt = -1;
      s.flashAt = -1;
      if (!s.alive) s.deathAt = -1;
    }
  }

  private startNext(): boolean {
    const msg = this.queue.shift();
    if (!msg) return false;
    this.current = msg;
    this.stage.prepare(msg);
    this.steps = this.buildSteps(msg.events);
    this.index = 0;
    this.begun = false;
    this.stepTime = 0;
    return true;
  }

  private finishCurrent(): void {
    const msg = this.current;
    this.current = null;
    this.steps = [];
    this.index = 0;
    this.begun = false;
    if (msg) this.stage.adopt(msg);
  }

  // ----- event -> steps -----------------------------------------------------------------------------

  private buildSteps(events: readonly BattleEvent[]): Step[] {
    const steps: Step[] = [];
    const ctx: CastContext = { spell: null, side: 0, prev: null, lastStrike: null };
    events.forEach((ev, i) => {
      const last = i === events.length - 1;
      const s = this.stepFor(ev, ctx, last);
      if (!s) return;
      s.ev = ev;
      const cap = STEP_CAPS[ev.type];
      if (cap !== undefined) s.cap = cap;
      steps.push(s);
    });
    return steps;
  }

  private unit(uid: number): Sprite | undefined {
    return this.stage.units.get(uid);
  }

  /** Logic shared by every step: combat log, then the display-model change. */
  private logic(ev: BattleEvent): () => void {
    return once(() => {
      this.stage.log(ev);
      applyEvent(this.stage.units as UnitMap, ev);
      this.stage.changed();
    });
  }

  private hit(s: Sprite, color = '#ff3a24'): void {
    const now = this.stage.clock();
    s.hitAt = now;
    s.flashAt = now;
    s.flashColor = color;
  }

  private numbers(s: Sprite, damage: number, kills: number, delay = 0): void {
    const p = headPoint(s);
    this.stage.fx.text(p.x, p.y - 0.3, String(damage), 'damage', { delay });
    if (kills > 0) this.stage.fx.text(p.x, p.y + 0.5, `−${kills}`, 'kills', { delay: delay + 0.1 });
  }

  private stepFor(ev: BattleEvent, ctx: CastContext, last: boolean): Step | null {
    const fx = this.stage.fx;
    const logic = this.logic(ev);
    switch (ev.type) {
      case 'round':
        return {
          dur: ev.round === 1 ? 0.7 : 0.6,
          begin: () => {
            this.stage.setRound(ev.round);
            this.stage.banner(ev.round === 1 ? 'The battle begins' : `Round ${ev.round}`, 'round');
            logic();
          },
          end: () => {
            this.stage.setRound(ev.round);
            logic();
          },
        };

      case 'turn':
        return {
          dur: last ? 0 : 0.16,
          begin: () => {
            this.stage.setActive(ev.uid);
            logic();
          },
          end: () => {
            this.stage.setActive(ev.uid);
            logic();
          },
        };

      case 'move':
        return this.moveStep(ev, logic);

      case 'attack':
        return this.attackStep(ev, ctx, logic);

      case 'shoot':
        return this.shootStep(ev, ctx, logic);

      case 'splash': {
        return {
          dur: 0.32,
          begin: () => {
            const a = this.unit(ev.uid);
            const t = this.unit(ev.target);
            if (t) {
              const flavor = a ? breathOf(a.creature) : 'fire';
              this.hit(t, flavor === 'frost' ? '#9fe8ff' : '#ff7a2a');
              const b = bodyPoint(t);
              fx.burst(b.x, b.y, { count: 16, color: flavor === 'frost' ? '#bdf2ff' : '#ff9a40', speed: [0.8, 2.6], life: [0.3, 0.6], size: [0.06, 0.14] });
              this.numbers(t, ev.damage, ev.kills);
            }
            logic();
          },
          end: logic,
        };
      }

      case 'death': {
        return {
          dur: 0.55,
          begin: () => {
            const s = this.unit(ev.uid);
            if (s) {
              s.deathAt = this.stage.clock();
              s.pose = null;
              const f = feetPoint(s);
              fx.burst(f.x, f.y - 0.1, { count: 14, color: '#8a7a62', kind: 'dust', speed: [0.3, 1.1], size: [0.08, 0.18], life: [0.5, 0.9], grow: 0.25, angle: -Math.PI / 2, spread: 1.4, grav: 0.4, alpha: 0.6 });
            }
            logic();
          },
          end: logic,
        };
      }

      case 'wait': {
        return {
          dur: 0.42,
          begin: () => {
            const s = this.unit(ev.uid);
            if (s) {
              const p = headPoint(s);
              const ic = this.stage.icon('hourglass');
              if (ic) fx.icon(p.x, p.y - 0.1, ic, 0.62, 1);
              fx.text(p.x, p.y + 0.35, 'Wait', 'info', { life: 1 });
            }
            logic();
          },
          end: logic,
        };
      }

      case 'defend': {
        return {
          dur: 0.48,
          begin: () => {
            const s = this.unit(ev.uid);
            if (s) {
              const f = feetPoint(s);
              const p = headPoint(s);
              fx.ring(f.x, f.y, '#8fb6ff', { r0: 0.3, r1: 0.95, life: 0.6, width: 0.1 });
              const ic = this.stage.icon('shield');
              if (ic) fx.icon(p.x, p.y - 0.05, ic, 0.62, 1);
              fx.text(p.x, p.y + 0.35, 'Defend', 'magic', { life: 1 });
            }
            logic();
          },
          end: logic,
        };
      }

      case 'morale': {
        return {
          dur: 0.8,
          begin: () => {
            const s = this.unit(ev.uid);
            if (s) {
              const p = headPoint(s);
              const b = bodyPoint(s);
              if (ev.good) {
                fx.burst(b.x, b.y, { count: 22, color: '#ffd86a', kind: 'star', speed: [0.6, 1.8], size: [0.05, 0.1], life: [0.6, 1.1], angle: -Math.PI / 2, spread: 1.2, drag: 1.2 });
                fx.column(feetPoint(s).x, feetPoint(s).y, '#ffd86a', { width: 0.7, height: 2.2, life: 0.8 });
                fx.text(p.x, p.y, 'High morale!', 'good', { life: 1.3 });
              } else {
                for (let i = 0; i < 10; i++) {
                  fx.particle({ kind: 'smoke', x: p.x + (Math.random() - 0.5) * 0.7, y: p.y - 0.25 + (Math.random() - 0.5) * 0.15, vx: (Math.random() - 0.5) * 0.3, vy: 0.05, size: 0.16, grow: 0.12, max: 1, color: [70, 70, 90], alpha: 0.55, additive: false, drag: 1 });
                }
                fx.text(p.x, p.y + 0.3, 'Low morale', 'bad', { life: 1.3 });
              }
            }
            logic();
          },
          end: logic,
        };
      }

      case 'regen': {
        return {
          dur: 0.45,
          begin: () => {
            const s = this.unit(ev.uid);
            if (s) {
              const b = bodyPoint(s);
              fx.burst(b.x, b.y + 0.2, { count: 14, color: '#8cff7a', kind: 'leaf', speed: [0.3, 1], size: [0.05, 0.09], life: [0.6, 1], angle: -Math.PI / 2, spread: 1.1, additive: false, drag: 1.4 });
              fx.text(headPoint(s).x, headPoint(s).y, `+${ev.amount}`, 'heal', { life: 1.1 });
            }
            logic();
          },
          end: logic,
        };
      }

      case 'drain': {
        return {
          dur: 0.6,
          begin: () => {
            const s = this.unit(ev.uid);
            const from = ctx.lastStrike !== null ? this.unit(ctx.lastStrike) : undefined;
            if (s) {
              const b = bodyPoint(s);
              if (from) {
                const a = bodyPoint(from);
                for (let i = 0; i < 18; i++) {
                  const k = Math.random();
                  fx.particle({ kind: 'glow', x: a.x + (b.x - a.x) * k * 0.3, y: a.y + (Math.random() - 0.5) * 0.4, vx: (b.x - a.x) * (1.2 + Math.random()), vy: (b.y - a.y) * 1.4 + (Math.random() - 0.5), size: 0.08, max: 0.55, color: [220, 40, 70], drag: 2.4 });
                }
              }
              fx.flash(b.x, b.y, '#ff4060', 0.9, 0.5, 0.25);
              if (ev.revived > 0) fx.text(headPoint(s).x, headPoint(s).y, `+${ev.revived}`, 'heal', { delay: 0.3, color: '#ff8aa0' });
            }
            logic();
          },
          end: logic,
        };
      }

      case 'cast':
        return this.castStep(ev, ctx, logic);

      case 'spellDamage': {
        const chain = ctx.spell === 'storm_chain';
        return {
          dur: chain ? 0.24 : 0.34,
          begin: () => {
            const s = this.unit(ev.uid);
            if (s) {
              const b = bodyPoint(s);
              const color = SPELL_IMPACT[ctx.spell ?? 'firebolt'] ?? '#ffffff';
              if (chain && ctx.prev) {
                fx.lightning([ctx.prev, b], '#a9d4ff', 0.4, 0.07);
                fx.burst(b.x, b.y, { count: 14, color: '#d8ecff', kind: 'spark', speed: [1.5, 4], life: [0.2, 0.4], size: [0.04, 0.08] });
                fx.flash(b.x, b.y, '#9fd0ff', 0.9, 0.3);
              } else if (ctx.spell === 'frost_lance') {
                fx.burst(b.x, b.y, { count: 22, color: '#d4f6ff', kind: 'shard', speed: [1, 3.2], life: [0.4, 0.8], size: [0.05, 0.11], grav: 2 });
              }
              this.hit(s, color);
              this.numbers(s, ev.damage, ev.kills);
              ctx.prev = b;
            }
            logic();
          },
          end: logic,
        };
      }

      case 'heal': {
        return {
          dur: 0.55,
          begin: () => {
            const s = this.unit(ev.uid);
            if (s) {
              const f = feetPoint(s);
              fx.column(f.x, f.y, '#9dffb0', { width: 0.8, height: 2.4, life: 0.9 });
              fx.burst(f.x, f.y - 0.3, { count: 24, color: '#c8ffb8', kind: 'star', speed: [0.4, 1.4], size: [0.04, 0.08], life: [0.6, 1.1], angle: -Math.PI / 2, spread: 0.9, drag: 1 });
              const p = headPoint(s);
              fx.text(p.x, p.y, `+${ev.amount} hp`, 'heal');
              if (ev.revived > 0) fx.text(p.x, p.y + 0.45, `+${ev.revived} revived`, 'heal', { delay: 0.15 });
            }
            logic();
          },
          end: logic,
        };
      }

      case 'effect': {
        return {
          dur: 0.55,
          begin: () => {
            const s = this.unit(ev.uid);
            if (s) {
              const f = feetPoint(s);
              const p = headPoint(s);
              if (ev.effect === 'curse') {
                const ic = this.stage.icon('skull');
                if (ic) fx.icon(p.x, p.y - 0.1, ic, 0.6, 1.1);
                fx.burst(bodyPoint(s).x, bodyPoint(s).y, { count: 16, color: '#9a4ad0', speed: [0.3, 1.1], life: [0.5, 0.9], size: [0.06, 0.12], angle: -Math.PI / 2, spread: 1.4 });
                fx.text(p.x, p.y + 0.35, 'Cursed', 'bad');
              } else {
                const def = SPELLS[ev.effect];
                const color = def?.icon.color ?? '#ffffff';
                const hostile = def?.target === 'enemy';
                fx.ring(f.x, f.y, color, { r0: 0.2, r1: 1.0, life: 0.7, width: 0.09 });
                fx.ring(f.x, f.y, color, { r0: 0.1, r1: 0.8, life: 0.7, fill: true });
                if (hostile) {
                  fx.burst(f.x, f.y - 1.2, { count: 22, color, speed: [0.2, 0.8], life: [0.6, 1], size: [0.06, 0.12], angle: Math.PI / 2, spread: 0.8, drag: 0.8 });
                } else {
                  fx.column(f.x, f.y, color, { width: 0.75, height: 2.5, life: 0.85 });
                  fx.burst(f.x, f.y - 0.2, { count: 18, color, kind: 'star', speed: [0.4, 1.3], life: [0.6, 1], size: [0.04, 0.08], angle: -Math.PI / 2, spread: 0.9 });
                }
                fx.text(p.x, p.y + 0.3, def?.name ?? ev.effect, hostile ? 'bad' : 'magic');
              }
            }
            logic();
          },
          end: logic,
        };
      }

      case 'effectEnd': {
        return {
          dur: 0.14,
          begin: () => {
            const s = this.unit(ev.uid);
            if (s && s.alive) {
              const p = headPoint(s);
              fx.text(p.x, p.y + 0.4, `${ev.effect === 'curse' ? 'Curse' : SPELLS[ev.effect]?.name ?? ev.effect} fades`, 'info', { life: 1 });
            }
            logic();
          },
          end: logic,
        };
      }

      case 'retreat': {
        const fleeing = [...this.stage.units.values()].filter((s) => s.side === ev.side && s.alive);
        return {
          dur: 1.1,
          begin: () => {
            logic();
            const me = this.stage.mySide();
            this.stage.banner(ev.side === me ? 'Retreat!' : 'The enemy flees!', ev.side === me ? 'bad' : 'good');
            for (const s of fleeing) {
              s.pose = 'move';
              s.facing = ev.side === 0 ? -1 : 1;
            }
          },
          tick: (u) => {
            for (const s of fleeing) {
              s.dx = (ev.side === 0 ? -1 : 1) * u * 2.2;
              s.fade = 1 - u;
            }
          },
          end: () => {
            logic();
            for (const s of fleeing) {
              s.fade = 0;
              s.pose = null;
            }
          },
        };
      }

      case 'end': {
        return {
          dur: 0.5,
          begin: () => {
            logic();
            const me = this.stage.mySide();
            if (me === null) this.stage.banner('The battle is over', 'info');
            else this.stage.banner(ev.winner === me ? 'Victory!' : 'Defeat', ev.winner === me ? 'good' : 'bad');
            this.stage.setActive(null);
          },
          end: () => {
            logic();
            this.stage.setActive(null);
          },
        };
      }
      default:
        return { dur: 0, end: logic };
    }
  }

  private moveStep(ev: Extract<BattleEvent, { type: 'move' }>, logic: () => void): Step {
    const pts = ev.path.map((h) => hexUnit(h.c, h.r));
    const unit = this.unit(ev.uid);
    const fly = !!unit && getCreature(unit.creature).abilities.includes('flying');
    const dist = ev.path.length >= 2 ? hexDistance(ev.path[0], ev.path[ev.path.length - 1]) : 0;
    const segs = Math.max(1, pts.length - 1);
    const dur = fly ? 0.38 + 0.075 * dist : 0.19 * segs;
    let fx0 = 0;
    return {
      dur: pts.length < 2 ? 0 : dur,
      begin: () => {
        const s = this.unit(ev.uid);
        if (!s || pts.length < 2) return;
        s.pose = 'move';
        s.x = pts[0].x;
        s.y = pts[0].y;
        fx0 = this.stage.clock();
        if (fly) {
          const f = feetPoint(s);
          this.stage.fx.burst(f.x, f.y, { count: 10, color: '#c8b896', kind: 'dust', speed: [0.4, 1.2], size: [0.06, 0.12], life: [0.4, 0.7], grow: 0.2, alpha: 0.5 });
        }
      },
      tick: (u) => {
        const s = this.unit(ev.uid);
        if (!s || pts.length < 2) return;
        if (fly) {
          const a = pts[0], b = pts[pts.length - 1];
          const k = easeInOut(u);
          s.x = a.x + (b.x - a.x) * k;
          s.y = a.y + (b.y - a.y) * k;
          s.lift = Math.sin(u * Math.PI) * Math.min(2.2, 0.8 + dist * 0.18);
          if (Math.abs(b.x - a.x) > 0.01) s.facing = b.x > a.x ? 1 : -1;
        } else {
          const pos = u * segs;
          const i = Math.min(segs - 1, Math.floor(pos));
          const k = pos - i;
          const a = pts[i], b = pts[i + 1];
          s.x = a.x + (b.x - a.x) * k;
          s.y = a.y + (b.y - a.y) * k;
          if (Math.abs(b.x - a.x) > 0.01) s.facing = b.x > a.x ? 1 : -1;
          // a light bob per stride keeps walking from looking like sliding
          s.dy = -Math.abs(Math.sin(pos * Math.PI)) * 0.04;
        }
        s.poseT = (this.stage.clock() - fx0) * 0.1;
      },
      end: () => {
        logic();
        const s = this.unit(ev.uid);
        if (s) {
          const landed = s.lift > 0 || fly;
          placeSprite(s);
          if (landed && pts.length >= 2) {
            const f = feetPoint(s);
            this.stage.fx.burst(f.x, f.y, { count: 8, color: '#c8b896', kind: 'dust', speed: [0.3, 1], size: [0.05, 0.11], life: [0.35, 0.6], grow: 0.2, alpha: 0.45 });
          }
        }
      },
    };
  }

  private attackStep(ev: Extract<BattleEvent, { type: 'attack' }>, ctx: CastContext, logic: () => void): Step {
    const fx = this.stage.fx;
    let impacted = false;
    let dirX = 1, dirY = 0;
    const impact = () => {
      if (impacted) return;
      impacted = true;
      const a = this.unit(ev.uid);
      const t = this.unit(ev.target);
      if (t) {
        const b = bodyPoint(t);
        const flaming = !!a && getCreature(a.creature).art.traits.includes('flaming');
        this.hit(t, flaming ? '#ff7a2a' : '#ff3a24');
        fx.burst(b.x - dirX * 0.15, b.y, { count: ev.lucky ? 22 : 12, color: flaming ? '#ffae5a' : '#fff0c8', kind: 'spark', speed: [1.6, 4.2], life: [0.15, 0.35], size: [0.04, 0.08], angle: Math.atan2(dirY, dirX), spread: 1.1 });
        fx.flash(b.x, b.y, ev.lucky ? '#ffe680' : '#ffd0a0', 0.55, 0.22);
        this.numbers(t, ev.damage, ev.kills);
        if (ev.kills > 0 && ev.damage > 150) fx.shake = Math.max(fx.shake, 0.12);
        if (a && getCreature(a.creature).abilities.includes('breath')) this.breath(a, t);
      }
      ctx.lastStrike = ev.target;
      logic();
    };
    return {
      dur: 0.64,
      begin: () => {
        const a = this.unit(ev.uid);
        const t = this.unit(ev.target);
        if (!a) return;
        if (t) {
          const dx = t.x - a.x, dy = t.y - a.y;
          const len = Math.hypot(dx, dy) || 1;
          dirX = dx / len;
          dirY = dy / len;
          if (Math.abs(dx) > 0.01) a.facing = dx > 0 ? 1 : -1;
        }
        a.pose = 'attack';
        a.poseT = 0;
        if (ev.retaliation) {
          const p = headPoint(a);
          fx.text(p.x, p.y + 0.35, 'Retaliation', 'info', { life: 0.9 });
        }
        if (ev.lucky) this.luck(a);
      },
      tick: (u) => {
        const a = this.unit(ev.uid);
        if (!a) return;
        a.poseT = u;
        const reach = 0.3;
        const k = u < 0.46 ? easeInOut(u / 0.46) : 1 - easeInOut((u - 0.46) / 0.54);
        a.dx = dirX * reach * k;
        a.dy = dirY * reach * k;
        if (u >= 0.48) impact();
      },
      end: () => {
        impact();
        const a = this.unit(ev.uid);
        if (a) {
          a.pose = null;
          a.dx = 0;
          a.dy = 0;
          a.facing = defaultFacing(a.side);
        }
      },
    };
  }

  private shootStep(ev: Extract<BattleEvent, { type: 'shoot' }>, ctx: CastContext, logic: () => void): Step {
    const fx = this.stage.fx;
    const WINDUP = 0.36;
    let launched = false;
    let impacted = false;
    const step: Step = { dur: 1, end: () => undefined };
    const impact = () => {
      if (impacted) return;
      impacted = true;
      const t = this.unit(ev.target);
      const a = this.unit(ev.uid);
      if (t) {
        const b = bodyPoint(t);
        const m = a ? missileOf(a.creature) : null;
        this.hit(t, m && m.kind !== 'arrow' && m.kind !== 'thorn' ? m.color : '#ff3a24');
        if (m && (m.kind === 'light' || m.kind === 'hex')) {
          fx.flash(b.x, b.y, m.color, 0.9, 0.35);
          fx.burst(b.x, b.y, { count: 16, color: m.color, speed: [1, 2.8], life: [0.25, 0.5], size: [0.05, 0.1] });
        } else {
          fx.burst(b.x, b.y, { count: 8, color: '#f6e6c0', kind: 'spark', speed: [1, 2.6], life: [0.12, 0.28], size: [0.03, 0.06] });
        }
        this.numbers(t, ev.damage, ev.kills);
      }
      ctx.lastStrike = ev.target;
      logic();
    };
    step.begin = () => {
      const a = this.unit(ev.uid);
      const t = this.unit(ev.target);
      if (!a || !t) return;
      if (Math.abs(t.x - a.x) > 0.01) a.facing = t.x > a.x ? 1 : -1;
      a.pose = 'shoot';
      a.poseT = 0;
      const from = launchPoint(a);
      const to = bodyPoint(t);
      const m = missileOf(a.creature);
      const speed = m.kind === 'arrow' || m.kind === 'thorn' ? 15 : 9;
      step.dur = WINDUP + Math.max(0.12, Math.hypot(to.x - from.x, to.y - from.y) / speed) + 0.18;
      if (ev.lucky) this.luck(a);
    };
    step.tick = (u, t) => {
      const a = this.unit(ev.uid);
      const target = this.unit(ev.target);
      if (!a) return;
      a.poseT = clamp01(t / (WINDUP * 1.6));
      if (!launched && t >= WINDUP && target) {
        launched = true;
        const m = missileOf(a.creature);
        const from = launchPoint(a);
        const to = bodyPoint(target);
        fx.projectile(m.kind, from.x, from.y, to.x, to.y, { color: m.color, fletch: m.fletch, onArrive: impact });
        if (m.kind === 'light' || m.kind === 'hex') fx.flash(from.x, from.y, m.color, 0.5, 0.25);
      }
      if (u >= 1) impact();
    };
    step.end = () => {
      impact();
      const a = this.unit(ev.uid);
      if (a) {
        a.pose = null;
        a.facing = defaultFacing(a.side);
      }
    };
    return step;
  }

  private castStep(ev: Extract<BattleEvent, { type: 'cast' }>, ctx: CastContext, logic: () => void): Step {
    const fx = this.stage.fx;
    const step: Step = { dur: 0.4, end: () => undefined };
    step.begin = () => {
      ctx.spell = ev.spell;
      ctx.side = ev.side;
      ctx.prev = null;
      this.stage.heroCast(ev.side, ev.spell);
      logic();
      const origin = this.stage.castPoint(ev.side);
      const first = ev.targets.length ? this.unit(ev.targets[0]) : undefined;
      fx.flash(origin.x, origin.y, '#d8c0ff', 1.1, 0.5);
      switch (ev.spell) {
        case 'firebolt':
        case 'frost_lance': {
          if (!first) break;
          const to = bodyPoint(first);
          const kind = ev.spell === 'firebolt' ? 'fireball' : 'ice';
          const flight = fx.projectile(kind, origin.x, origin.y, to.x, to.y, {
            speed: kind === 'fireball' ? 10 : 17,
            arc: kind === 'fireball' ? 1.2 : 0.3,
            onArrive: () => {
              if (kind === 'fireball') {
                fx.flash(to.x, to.y, '#ff8a30', 1.5, 0.45);
                fx.burst(to.x, to.y, { count: 34, color: '#ffb050', speed: [1, 3.4], life: [0.3, 0.7], size: [0.08, 0.2] });
                fx.burst(to.x, to.y, { count: 10, color: '#4a3020', kind: 'smoke', speed: [0.3, 1], life: [0.7, 1.2], size: [0.14, 0.24], grow: 0.4, angle: -Math.PI / 2, spread: 1.2, alpha: 0.45 });
                fx.ring(to.x, to.y + 0.5, '#ff9a40', { r0: 0.2, r1: 1.3, life: 0.5 });
                fx.shake = Math.max(fx.shake, 0.1);
              } else {
                fx.flash(to.x, to.y, '#bfefff', 1.2, 0.4);
                fx.burst(to.x, to.y, { count: 8, color: '#eefbff', kind: 'smoke', speed: [0.2, 0.7], life: [0.6, 1], size: [0.12, 0.2], grow: 0.35, alpha: 0.35 });
                fx.ring(to.x, to.y + 0.5, '#bfefff', { r0: 0.2, r1: 1.1, life: 0.5 });
                fx.shake = Math.max(fx.shake, 0.06);
              }
            },
          });
          step.dur = 0.1 + flight;
          break;
        }
        case 'storm_chain': {
          if (!first) break;
          const to = bodyPoint(first);
          fx.lightning([{ x: to.x + 0.8, y: to.y - 7 }, { x: to.x + 0.3, y: to.y - 3.5 }, to], '#b4dcff', 0.5, 0.1);
          fx.flash(to.x, to.y, '#cfe8ff', 1.6, 0.4);
          fx.burst(to.x, to.y, { count: 20, color: '#e0f0ff', kind: 'spark', speed: [2, 5], life: [0.2, 0.45], size: [0.04, 0.08] });
          fx.shake = Math.max(fx.shake, 0.12);
          ctx.prev = null; // the first spellDamage is the struck target itself
          step.dur = 0.3;
          break;
        }
        case 'starfall': {
          const center = ev.target ? hexUnit(ev.target.c, ev.target.r) : first ? { x: first.x, y: first.y } : { x: 7, y: 8 };
          const area: { x: number; y: number }[] = [];
          if (ev.target) {
            for (let dc = -2; dc <= 2; dc++) {
              for (let dr = -1; dr <= 1; dr++) {
                const h = { c: ev.target.c + dc, r: ev.target.r + dr };
                if (h.c < 0 || h.r < 0 || h.c > 14 || h.r > 10) continue;
                if (hexDistance(h, ev.target) <= STARFALL_RADIUS) area.push(hexUnit(h.c, h.r));
              }
            }
          }
          if (!area.length) area.push(center);
          const n = Math.min(7, area.length + 1);
          let latest = 0;
          for (let i = 0; i < n; i++) {
            const p = i === 0 ? center : area[(i * 3) % area.length];
            const land = { x: p.x + (Math.random() - 0.5) * 0.4, y: p.y + 0.3 + (Math.random() - 0.5) * 0.3 };
            const delay = i * 0.09;
            const t = fx.projectile('meteor', land.x - 2.6, land.y - 7.5, land.x, land.y, {
              delay,
              speed: 12,
              onArrive: () => {
                fx.flash(land.x, land.y, '#ffb050', 1.3, 0.4);
                fx.burst(land.x, land.y, { count: 18, color: '#ffc070', speed: [1, 3.2], life: [0.3, 0.6], size: [0.07, 0.16] });
                fx.burst(land.x, land.y, { count: 6, color: '#5a4030', kind: 'smoke', speed: [0.2, 0.8], life: [0.8, 1.2], size: [0.14, 0.22], grow: 0.4, angle: -Math.PI / 2, spread: 1.3, alpha: 0.45 });
                fx.ring(land.x, land.y + 0.2, '#ff9a40', { r0: 0.1, r1: 1, life: 0.5 });
                fx.shake = Math.max(fx.shake, 0.16);
              },
            });
            latest = Math.max(latest, t);
          }
          step.dur = latest + 0.05;
          break;
        }
        default: {
          // buffs, debuffs and mending: a streak of light from the hero to the stack
          if (!first) break;
          const to = bodyPoint(first);
          const color = SPELLS[ev.spell]?.icon.color ?? '#ffffff';
          // curses on the enemy travel as a darker, swirling hex; blessings as a streak of light
          const hostile = SPELLS[ev.spell]?.target === 'enemy';
          const flight = fx.projectile(hostile ? 'hex' : 'light', origin.x, origin.y, to.x, to.y, { color, speed: hostile ? 14 : 16, arc: 0.6 });
          step.dur = flight;
          break;
        }
      }
    };
    step.end = () => logic();
    return step;
  }

  // ----- flourishes ---------------------------------------------------------------------------------

  private luck(s: Sprite): void {
    const fx = this.stage.fx;
    const p = headPoint(s);
    const ic = this.stage.icon('clover');
    if (ic) fx.icon(p.x, p.y - 0.15, ic, 0.7, 1.2);
    fx.burst(p.x, p.y, { count: 16, color: '#9dff7a', kind: 'star', speed: [0.6, 1.8], life: [0.5, 0.9], size: [0.04, 0.08] });
    fx.text(p.x, p.y + 0.35, 'Lucky!', 'good', { life: 1.1 });
  }

  private breath(a: Sprite, t: Sprite): void {
    const fx = this.stage.fx;
    const flavor = breathOf(a.creature);
    const from = launchPoint(a);
    const to = bodyPoint(t);
    const dx = to.x - from.x, dy = to.y - from.y;
    const len = Math.hypot(dx, dy) || 1;
    const ux = dx / len, uy = dy / len;
    const color: [number, number, number] = flavor === 'frost' ? [190, 240, 255] : [255, 140, 40];
    const hot: [number, number, number] = flavor === 'frost' ? [240, 252, 255] : [255, 220, 120];
    fx.emitter(0.32, 140, (f) => {
      const sp = 4 + Math.random() * 2.5;
      const spread = (Math.random() - 0.5) * 0.5;
      f.particle({
        kind: flavor === 'frost' && Math.random() < 0.3 ? 'shard' : 'glow',
        x: from.x, y: from.y,
        vx: (ux - uy * spread) * sp, vy: (uy + ux * spread) * sp,
        size: 0.1 + Math.random() * 0.12, grow: 0.25, max: 0.42 + Math.random() * 0.2,
        color: Math.random() < 0.4 ? hot : color, drag: 1.2,
      });
    });
  }
}

interface CastContext {
  spell: SpellId | null;
  side: 0 | 1;
  /** Previous storm-chain target (grid units). */
  prev: { x: number; y: number } | null;
  /** Last unit struck (for drain wisps). */
  lastStrike: number | null;
}

