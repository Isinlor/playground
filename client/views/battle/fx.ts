// Battle effects (agent: client-battle): particles, projectiles, lightning, rings, light columns,
// floating combat text and icons. Everything lives in GRID UNITS (1 = hex radius, origin = grid
// top-left), so effects scale with the board and survive window resizes. Glows are drawn from cached
// radial-gradient sprites with additive blending; the particle count is capped.
import type { BattleLayout } from './layout';

const TAU = Math.PI * 2;
const MAX_PARTICLES = 900;

export type RGB = [number, number, number];

export function rgbOf(hex: string): RGB {
  let h = hex.replace('#', '');
  if (h.length === 3) h = h.split('').map((c) => c + c).join('');
  const n = parseInt(h, 16);
  return [(n >> 16) & 255, (n >> 8) & 255, n & 255];
}

function rgbaStr(c: RGB, a: number): string {
  return `rgba(${c[0]},${c[1]},${c[2]},${a < 0 ? 0 : a > 1 ? 1 : a})`;
}

function rand(a: number, b: number): number {
  return a + Math.random() * (b - a);
}

function lerp(a: number, b: number, t: number): number {
  return a + (b - a) * t;
}

function ease(t: number): number {
  return t < 0.5 ? 2 * t * t : 1 - Math.pow(-2 * t + 2, 2) / 2;
}

// ----- cached glow sprites ---------------------------------------------------------------------------

const glowCache = new Map<string, HTMLCanvasElement>();

/** Soft radial glow (white-hot core fading to the color), 64 px, cached per color. */
function glowSprite(c: RGB, core = true): HTMLCanvasElement {
  const key = `${c.join(',')}|${core ? 1 : 0}`;
  let s = glowCache.get(key);
  if (!s) {
    s = document.createElement('canvas');
    s.width = s.height = 64;
    const x = s.getContext('2d')!;
    const g = x.createRadialGradient(32, 32, 0, 32, 32, 32);
    if (core) {
      g.addColorStop(0, 'rgba(255,255,255,1)');
      g.addColorStop(0.18, rgbaStr(c, 0.95));
    } else {
      g.addColorStop(0, rgbaStr(c, 0.9));
    }
    g.addColorStop(0.45, rgbaStr(c, 0.38));
    g.addColorStop(1, rgbaStr(c, 0));
    x.fillStyle = g;
    x.fillRect(0, 0, 64, 64);
    glowCache.set(key, s);
  }
  return s;
}

// ----- effect records --------------------------------------------------------------------------------

export type ParticleKind = 'glow' | 'spark' | 'smoke' | 'shard' | 'star' | 'leaf' | 'dust';

interface Particle {
  kind: ParticleKind;
  x: number; y: number; vx: number; vy: number;
  life: number; max: number;
  size: number; grow: number;
  color: RGB;
  drag: number; grav: number;
  rot: number; vr: number;
  alpha: number;
  additive: boolean;
}

export type TextStyle = 'damage' | 'kills' | 'heal' | 'good' | 'bad' | 'info' | 'magic' | 'big';

interface FloatText {
  x: number; y: number; vy: number;
  text: string; style: TextStyle; color: string | null;
  life: number; max: number; delay: number; scale: number;
}

interface Ring {
  x: number; y: number; r0: number; r1: number; squash: number;
  life: number; max: number; color: RGB; width: number; delay: number; fill: boolean;
}

interface Flash {
  x: number; y: number; radius: number; color: RGB; life: number; max: number; delay: number;
}

interface Column {
  x: number; y: number; width: number; height: number; color: RGB; life: number; max: number;
}

interface Bolt {
  pts: { x: number; y: number }[];
  jag: { x: number; y: number }[];
  color: RGB; life: number; max: number; width: number; reseed: number; delay: number;
}

interface IconFloat {
  x: number; y: number; vy: number; icon: HTMLCanvasElement; size: number; life: number; max: number;
}

export type ProjectileKind = 'arrow' | 'thorn' | 'light' | 'hex' | 'fireball' | 'ice' | 'meteor';

interface Projectile {
  kind: ProjectileKind;
  x0: number; y0: number; x1: number; y1: number;
  t: number; dur: number; arc: number; delay: number;
  color: RGB; fletch: RGB;
  emit: number;
  x: number; y: number; angle: number;
  onArrive: (() => void) | null;
}

interface Emitter {
  life: number;
  rate: number;
  acc: number;
  spawn: (fx: Fx) => void;
}

export interface BurstOptions {
  count: number;
  color: string | RGB;
  kind?: ParticleKind;
  speed?: [number, number];
  size?: [number, number];
  life?: [number, number];
  /** Direction (radians) and spread; default = all around. */
  angle?: number;
  spread?: number;
  grav?: number;
  drag?: number;
  grow?: number;
  additive?: boolean;
  /** Random start offset radius. */
  jitter?: number;
  alpha?: number;
}

const TEXT_STYLES: Record<TextStyle, { fill: string; stroke: string; size: number; weight: string }> = {
  damage: { fill: '#fff3d0', stroke: '#4a1206', size: 0.64, weight: 'bold' },
  kills: { fill: '#ff6a52', stroke: '#2a0503', size: 0.6, weight: 'bold' },
  heal: { fill: '#9dffac', stroke: '#0d3a14', size: 0.6, weight: 'bold' },
  good: { fill: '#ffe08a', stroke: '#3a2604', size: 0.52, weight: 'bold' },
  bad: { fill: '#d9c8ff', stroke: '#1d0f33', size: 0.52, weight: 'bold' },
  info: { fill: '#f6ecd2', stroke: '#2a1a0a', size: 0.46, weight: 'bold' },
  magic: { fill: '#bfe6ff', stroke: '#0c2340', size: 0.52, weight: 'bold' },
  big: { fill: '#fff6dc', stroke: '#3a2008', size: 0.85, weight: 'bold' },
};

export class Fx {
  private particles: Particle[] = [];
  private texts: FloatText[] = [];
  private rings: Ring[] = [];
  private flashes: Flash[] = [];
  private columns: Column[] = [];
  private bolts: Bolt[] = [];
  private icons: IconFloat[] = [];
  private projectiles: Projectile[] = [];
  private emitters: Emitter[] = [];
  /** Screen shake strength (grid units), decays over time. */
  shake = 0;

  clear(): void {
    this.particles.length = 0;
    this.texts.length = 0;
    this.rings.length = 0;
    this.flashes.length = 0;
    this.columns.length = 0;
    this.bolts.length = 0;
    this.icons.length = 0;
    this.projectiles.length = 0;
    this.emitters.length = 0;
    this.shake = 0;
  }

  /** True while projectiles are still flying. */
  busy(): boolean {
    return this.projectiles.length > 0;
  }

  // ----- spawning ----------------------------------------------------------------------------------

  particle(p: Partial<Particle> & { x: number; y: number }): void {
    if (this.particles.length >= MAX_PARTICLES) this.particles.shift();
    this.particles.push({
      kind: 'glow', vx: 0, vy: 0, life: 0, max: 0.6, size: 0.12, grow: 0, color: [255, 220, 150], drag: 1.5,
      grav: 0, rot: 0, vr: 0, alpha: 1, additive: true, ...p,
    });
  }

  burst(x: number, y: number, o: BurstOptions): void {
    const color = typeof o.color === 'string' ? rgbOf(o.color) : o.color;
    const [s0, s1] = o.speed ?? [0.8, 2.4];
    const [z0, z1] = o.size ?? [0.06, 0.16];
    const [l0, l1] = o.life ?? [0.35, 0.8];
    for (let i = 0; i < o.count; i++) {
      const a = o.angle !== undefined ? o.angle + rand(-(o.spread ?? Math.PI), o.spread ?? Math.PI) : rand(0, TAU);
      const sp = rand(s0, s1);
      const j = o.jitter ?? 0;
      this.particle({
        kind: o.kind ?? 'glow',
        x: x + rand(-j, j), y: y + rand(-j, j) * 0.6,
        vx: Math.cos(a) * sp, vy: Math.sin(a) * sp,
        size: rand(z0, z1), max: rand(l0, l1), color,
        grav: o.grav ?? 0, drag: o.drag ?? 1.6, grow: o.grow ?? 0,
        additive: o.additive ?? (o.kind !== 'smoke' && o.kind !== 'dust' && o.kind !== 'leaf'),
        rot: rand(0, TAU), vr: rand(-6, 6), alpha: o.alpha ?? 1,
      });
    }
  }

  text(x: number, y: number, text: string, style: TextStyle, opts: { delay?: number; color?: string; life?: number; scale?: number } = {}): void {
    // Keep simultaneous numbers on one stack from overlapping: nudge new ones above recent ones nearby.
    let yy = y;
    for (const t of this.texts) {
      if (Math.abs(t.x - x) < 0.6 && t.life < 0.35 + (opts.delay ?? 0) && Math.abs(t.y - yy) < 0.45) yy = t.y - 0.45;
    }
    this.texts.push({
      x, y: yy, vy: -0.75, text, style, color: opts.color ?? null, life: 0, max: opts.life ?? 1.35,
      delay: opts.delay ?? 0, scale: opts.scale ?? 1,
    });
  }

  ring(x: number, y: number, color: string | RGB, o: { r0?: number; r1?: number; life?: number; width?: number; squash?: number; delay?: number; fill?: boolean } = {}): void {
    this.rings.push({
      x, y, r0: o.r0 ?? 0.2, r1: o.r1 ?? 1.1, squash: o.squash ?? 0.45, life: 0, max: o.life ?? 0.6,
      color: typeof color === 'string' ? rgbOf(color) : color, width: o.width ?? 0.08, delay: o.delay ?? 0, fill: !!o.fill,
    });
  }

  flash(x: number, y: number, color: string | RGB, radius = 1, life = 0.35, delay = 0): void {
    this.flashes.push({ x, y, radius, color: typeof color === 'string' ? rgbOf(color) : color, life: 0, max: life, delay });
  }

  column(x: number, y: number, color: string | RGB, o: { width?: number; height?: number; life?: number } = {}): void {
    this.columns.push({
      x, y, width: o.width ?? 0.75, height: o.height ?? 2.6, color: typeof color === 'string' ? rgbOf(color) : color,
      life: 0, max: o.life ?? 0.9,
    });
  }

  lightning(points: { x: number; y: number }[], color: string | RGB, life = 0.45, width = 0.09, delay = 0): void {
    const b: Bolt = { pts: points, jag: [], color: typeof color === 'string' ? rgbOf(color) : color, life: 0, max: life, width, reseed: 0, delay };
    b.jag = jagged(points);
    this.bolts.push(b);
  }

  icon(x: number, y: number, icon: HTMLCanvasElement, size = 0.7, life = 1.1): void {
    this.icons.push({ x, y, vy: -0.6, icon, size, life: 0, max: life });
  }

  emitter(life: number, rate: number, spawn: (fx: Fx) => void): void {
    this.emitters.push({ life, rate, acc: 0, spawn });
  }

  /**
   * Launches a projectile; returns its flight time in seconds. `onArrive` runs when it lands (also if
   * the effects are cleared, so game logic tied to it is never lost).
   */
  projectile(kind: ProjectileKind, x0: number, y0: number, x1: number, y1: number, o: { color?: string; fletch?: string; speed?: number; arc?: number; delay?: number; onArrive?: () => void } = {}): number {
    const dist = Math.hypot(x1 - x0, y1 - y0);
    const speed = o.speed ?? (kind === 'arrow' || kind === 'thorn' ? 15 : kind === 'meteor' ? 11 : 9);
    const dur = Math.max(0.12, dist / speed);
    const arc = o.arc ?? (kind === 'arrow' || kind === 'thorn' ? Math.min(1.6, dist * 0.09) : kind === 'fireball' ? dist * 0.04 : 0);
    this.projectiles.push({
      kind, x0, y0, x1, y1, t: 0, dur, arc, delay: o.delay ?? 0,
      color: rgbOf(o.color ?? '#ffd27a'), fletch: rgbOf(o.fletch ?? '#f2efe6'),
      emit: 0, x: x0, y: y0, angle: Math.atan2(y1 - y0, x1 - x0), onArrive: o.onArrive ?? null,
    });
    return dur + (o.delay ?? 0);
  }

  // ----- update ------------------------------------------------------------------------------------

  /** Advances every effect by dt (battle-clock seconds); floating text and icons by `textDt`, so they stay
   *  readable when the battle plays fast. */
  update(dt: number, textDt = dt): void {
    if (dt <= 0) return;
    this.shake = Math.max(0, this.shake - dt * 2.5 * Math.max(0.3, this.shake));
    for (let i = this.emitters.length - 1; i >= 0; i--) {
      const e = this.emitters[i];
      e.life -= dt;
      e.acc += dt * e.rate;
      while (e.acc >= 1) {
        e.acc -= 1;
        e.spawn(this);
      }
      if (e.life <= 0) this.emitters.splice(i, 1);
    }
    for (let i = this.projectiles.length - 1; i >= 0; i--) {
      const p = this.projectiles[i];
      if (p.delay > 0) {
        p.delay -= dt;
        continue;
      }
      p.t += dt;
      const u = Math.min(1, p.t / p.dur);
      const px = lerp(p.x0, p.x1, u);
      const py = lerp(p.y0, p.y1, u) - Math.sin(u * Math.PI) * p.arc;
      p.angle = Math.atan2(py - p.y, px - p.x) || p.angle;
      p.x = px;
      p.y = py;
      this.trail(p, dt);
      if (u >= 1) {
        this.projectiles.splice(i, 1);
        p.onArrive?.();
      }
    }
    for (let i = this.particles.length - 1; i >= 0; i--) {
      const p = this.particles[i];
      p.life += dt;
      if (p.life >= p.max) {
        this.particles.splice(i, 1);
        continue;
      }
      const k = Math.exp(-p.drag * dt);
      p.vx *= k;
      p.vy = p.vy * k + p.grav * dt;
      p.x += p.vx * dt;
      p.y += p.vy * dt;
      p.rot += p.vr * dt;
      p.size = Math.max(0.005, p.size + p.grow * dt);
    }
    ageList(this.texts, textDt, (t) => {
      if (t.delay > 0) return;
      t.y += t.vy * textDt;
      t.vy *= Math.exp(-1.6 * textDt);
    });
    ageList(this.rings, dt);
    ageList(this.flashes, dt);
    ageList(this.columns, dt);
    ageList(this.icons, textDt, (ic) => {
      ic.y += ic.vy * textDt;
      ic.vy *= Math.exp(-1.2 * textDt);
    });
    for (let i = this.bolts.length - 1; i >= 0; i--) {
      const b = this.bolts[i];
      if (b.delay > 0) {
        b.delay -= dt;
        continue;
      }
      b.life += dt;
      b.reseed -= dt;
      if (b.reseed <= 0) {
        b.jag = jagged(b.pts);
        b.reseed = 0.05;
      }
      if (b.life >= b.max) this.bolts.splice(i, 1);
    }
  }

  /** Finish every projectile now (their landing callbacks run) and drop the visuals. */
  flush(): void {
    const ps = this.projectiles;
    this.projectiles = [];
    for (const p of ps) p.onArrive?.();
    this.emitters.length = 0;
  }

  private trail(p: Projectile, dt: number): void {
    p.emit += dt;
    const step = p.kind === 'arrow' || p.kind === 'thorn' ? 0.03 : 0.012;
    while (p.emit >= step) {
      p.emit -= step;
      switch (p.kind) {
        case 'arrow':
        case 'thorn':
          this.particle({ kind: 'glow', x: p.x, y: p.y, size: 0.05, max: 0.18, color: [255, 245, 220], alpha: 0.35, drag: 4 });
          break;
        case 'light':
          this.particle({ kind: 'glow', x: p.x + rand(-0.05, 0.05), y: p.y + rand(-0.05, 0.05), size: rand(0.1, 0.18), max: 0.35, color: p.color, drag: 3 });
          break;
        case 'hex':
          this.particle({ kind: 'glow', x: p.x + rand(-0.08, 0.08), y: p.y + rand(-0.08, 0.08), vx: rand(-0.4, 0.4), vy: rand(-0.4, 0.4), size: rand(0.08, 0.16), max: 0.45, color: p.color, drag: 2 });
          // dark wisps keep the hex readable over bright ground
          if (Math.random() < 0.3) {
            const c = p.color;
            this.particle({ kind: 'smoke', x: p.x, y: p.y, vx: rand(-0.3, 0.3), vy: rand(-0.3, 0.1), size: rand(0.08, 0.13), grow: 0.3, max: rand(0.45, 0.7), color: [c[0] * 0.3, c[1] * 0.3, c[2] * 0.3], alpha: 0.4, additive: false, drag: 1.5 });
          }
          break;
        case 'fireball':
          this.particle({ kind: 'glow', x: p.x + rand(-0.08, 0.08), y: p.y + rand(-0.08, 0.08), vx: rand(-0.3, 0.3), vy: rand(-0.9, -0.2), size: rand(0.14, 0.26), grow: -0.25, max: rand(0.3, 0.55), color: Math.random() < 0.5 ? [255, 140, 40] : [255, 210, 90], drag: 2 });
          if (Math.random() < 0.3) this.particle({ kind: 'smoke', x: p.x, y: p.y, vy: -0.4, size: 0.12, grow: 0.35, max: 0.7, color: [60, 40, 30], alpha: 0.35, additive: false, drag: 1 });
          break;
        case 'ice':
          this.particle({ kind: Math.random() < 0.4 ? 'shard' : 'glow', x: p.x + rand(-0.06, 0.06), y: p.y + rand(-0.06, 0.06), vx: rand(-0.4, 0.4), vy: rand(-0.2, 0.5), size: rand(0.05, 0.11), max: 0.5, color: [190, 240, 255], drag: 2.5 });
          break;
        case 'meteor':
          this.particle({ kind: 'glow', x: p.x + rand(-0.1, 0.1), y: p.y + rand(-0.1, 0.1), vx: rand(-0.3, 0.3), vy: rand(-0.6, 0), size: rand(0.18, 0.32), grow: -0.3, max: rand(0.35, 0.6), color: Math.random() < 0.6 ? [255, 150, 50] : [255, 230, 140], drag: 2 });
          if (Math.random() < 0.4) this.particle({ kind: 'smoke', x: p.x, y: p.y, size: 0.16, grow: 0.4, max: 0.9, color: [70, 50, 40], alpha: 0.3, additive: false, drag: 1 });
          break;
      }
    }
  }

  // ----- drawing -----------------------------------------------------------------------------------

  /** Effects that lie on the ground (under the units): rings. */
  drawGround(ctx: CanvasRenderingContext2D, l: BattleLayout): void {
    const S = l.size;
    for (const r of this.rings) {
      if (r.delay > 0) continue;
      const k = r.life / r.max;
      const rad = lerp(r.r0, r.r1, ease(Math.min(1, k * 1.15))) * S;
      const a = (1 - k) * (r.fill ? 0.35 : 0.9);
      ctx.save();
      ctx.translate(l.ox + r.x * S, l.oy + r.y * S);
      ctx.scale(1, r.squash);
      ctx.globalCompositeOperation = 'lighter';
      ctx.beginPath();
      ctx.arc(0, 0, rad, 0, TAU);
      if (r.fill) {
        const g = ctx.createRadialGradient(0, 0, 0, 0, 0, rad);
        g.addColorStop(0, rgbaStr(r.color, 0));
        g.addColorStop(0.7, rgbaStr(r.color, a * 0.5));
        g.addColorStop(1, rgbaStr(r.color, a));
        ctx.fillStyle = g;
        ctx.fill();
      } else {
        ctx.lineWidth = r.width * S * (1 - k * 0.5);
        ctx.strokeStyle = rgbaStr(r.color, a);
        ctx.stroke();
      }
      ctx.restore();
    }
  }

  /** Everything above the units. */
  drawTop(ctx: CanvasRenderingContext2D, l: BattleLayout): void {
    const S = l.size;
    const X = (x: number) => l.ox + x * S;
    const Y = (y: number) => l.oy + y * S;
    ctx.save();
    // light columns
    for (const c of this.columns) {
      const k = c.life / c.max;
      const a = Math.sin(Math.min(1, k) * Math.PI) * 0.85;
      const w = c.width * S * (0.7 + 0.3 * Math.sin(k * Math.PI));
      const h = c.height * S;
      const x = X(c.x), y = Y(c.y);
      const g = ctx.createLinearGradient(0, y - h, 0, y);
      g.addColorStop(0, rgbaStr(c.color, 0));
      g.addColorStop(0.55, rgbaStr(c.color, a * 0.45));
      g.addColorStop(1, rgbaStr(c.color, a * 0.8));
      ctx.globalCompositeOperation = 'lighter';
      ctx.fillStyle = g;
      ctx.beginPath();
      ctx.ellipse(x, y - h / 2, w / 2, h / 2, 0, 0, TAU);
      ctx.fill();
      const core = ctx.createLinearGradient(0, y - h, 0, y);
      core.addColorStop(0, 'rgba(255,255,255,0)');
      core.addColorStop(1, `rgba(255,255,255,${a * 0.5})`);
      ctx.fillStyle = core;
      ctx.fillRect(x - w * 0.12, y - h, w * 0.24, h);
    }
    // flashes
    for (const f of this.flashes) {
      if (f.delay > 0) continue;
      const k = f.life / f.max;
      const r = f.radius * S * (0.6 + 0.6 * k);
      ctx.globalCompositeOperation = 'lighter';
      ctx.globalAlpha = Math.max(0, 1 - k);
      ctx.drawImage(glowSprite(f.color), X(f.x) - r, Y(f.y) - r, r * 2, r * 2);
      ctx.globalAlpha = 1;
    }
    // particles
    for (const p of this.particles) {
      const k = p.life / p.max;
      const fade = k < 0.15 ? k / 0.15 : 1 - (k - 0.15) / 0.85;
      const a = Math.max(0, fade) * p.alpha;
      if (a <= 0.01) continue;
      const x = X(p.x), y = Y(p.y), s = p.size * S;
      ctx.globalCompositeOperation = p.additive ? 'lighter' : 'source-over';
      ctx.globalAlpha = a;
      switch (p.kind) {
        case 'glow':
          ctx.drawImage(glowSprite(p.color), x - s * 2, y - s * 2, s * 4, s * 4);
          break;
        case 'spark': {
          const len = Math.min(0.5 * S, Math.hypot(p.vx, p.vy) * S * 0.06 + s);
          const ang = Math.atan2(p.vy, p.vx);
          ctx.strokeStyle = rgbaStr(p.color, 1);
          ctx.lineWidth = Math.max(1, s * 0.6);
          ctx.lineCap = 'round';
          ctx.beginPath();
          ctx.moveTo(x - Math.cos(ang) * len, y - Math.sin(ang) * len);
          ctx.lineTo(x, y);
          ctx.stroke();
          break;
        }
        case 'smoke':
        case 'dust': {
          ctx.fillStyle = rgbaStr(p.color, 1);
          ctx.beginPath();
          ctx.arc(x, y, s, 0, TAU);
          ctx.fill();
          break;
        }
        case 'shard': {
          ctx.save();
          ctx.translate(x, y);
          ctx.rotate(p.rot);
          ctx.fillStyle = rgbaStr(p.color, 1);
          ctx.beginPath();
          ctx.moveTo(0, -s * 1.4);
          ctx.lineTo(s * 0.5, 0);
          ctx.lineTo(0, s * 1.4);
          ctx.lineTo(-s * 0.5, 0);
          ctx.closePath();
          ctx.fill();
          ctx.restore();
          break;
        }
        case 'star': {
          ctx.save();
          ctx.translate(x, y);
          ctx.rotate(p.rot);
          ctx.fillStyle = rgbaStr(p.color, 1);
          ctx.beginPath();
          for (let i = 0; i < 8; i++) {
            const rr = i % 2 === 0 ? s * 1.3 : s * 0.38;
            const aa = (i * Math.PI) / 4;
            if (i === 0) ctx.moveTo(Math.cos(aa) * rr, Math.sin(aa) * rr);
            else ctx.lineTo(Math.cos(aa) * rr, Math.sin(aa) * rr);
          }
          ctx.closePath();
          ctx.fill();
          ctx.restore();
          break;
        }
        case 'leaf': {
          ctx.save();
          ctx.translate(x, y);
          ctx.rotate(p.rot);
          ctx.fillStyle = rgbaStr(p.color, 1);
          ctx.beginPath();
          ctx.ellipse(0, 0, s * 1.2, s * 0.5, 0, 0, TAU);
          ctx.fill();
          ctx.restore();
          break;
        }
      }
    }
    ctx.globalAlpha = 1;
    ctx.globalCompositeOperation = 'source-over';
    // projectiles
    for (const p of this.projectiles) {
      if (p.delay > 0) continue;
      drawProjectile(ctx, p, X(p.x), Y(p.y), S);
    }
    // lightning
    for (const b of this.bolts) {
      if (b.delay > 0) continue;
      const k = b.life / b.max;
      const a = k < 0.1 ? 1 : Math.max(0, 1 - (k - 0.1) / 0.9) * (0.75 + 0.25 * Math.random());
      ctx.globalCompositeOperation = 'lighter';
      ctx.lineJoin = 'round';
      ctx.lineCap = 'round';
      const path = () => {
        ctx.beginPath();
        b.jag.forEach((pt, i) => (i ? ctx.lineTo(X(pt.x), Y(pt.y)) : ctx.moveTo(X(pt.x), Y(pt.y))));
      };
      path();
      ctx.strokeStyle = rgbaStr(b.color, a * 0.28);
      ctx.lineWidth = b.width * S * 5;
      ctx.stroke();
      ctx.strokeStyle = rgbaStr(b.color, a * 0.75);
      ctx.lineWidth = b.width * S * 1.8;
      ctx.stroke();
      ctx.strokeStyle = `rgba(255,255,255,${a})`;
      ctx.lineWidth = Math.max(1, b.width * S * 0.6);
      ctx.stroke();
    }
    ctx.globalCompositeOperation = 'source-over';
    // icons
    for (const ic of this.icons) {
      const k = ic.life / ic.max;
      const a = k < 0.15 ? k / 0.15 : k > 0.7 ? 1 - (k - 0.7) / 0.3 : 1;
      const s = ic.size * S * (k < 0.15 ? 0.6 + (k / 0.15) * 0.4 : 1);
      ctx.globalAlpha = Math.max(0, a);
      ctx.drawImage(ic.icon, X(ic.x) - s / 2, Y(ic.y) - s / 2, s, s);
    }
    ctx.globalAlpha = 1;
    // floating text
    for (const t of this.texts) {
      if (t.delay > 0) continue;
      drawText(ctx, t, X(t.x), Y(t.y), S);
    }
    ctx.restore();
  }
}

function ageList<T extends { life: number; max: number; delay?: number }>(list: T[], dt: number, fn?: (item: T) => void): void {
  for (let i = list.length - 1; i >= 0; i--) {
    const it = list[i];
    if (it.delay !== undefined && it.delay > 0) {
      it.delay -= dt;
      continue;
    }
    it.life += dt;
    fn?.(it);
    if (it.life >= it.max) list.splice(i, 1);
  }
}

/** Midpoint-displaced polyline through the given points (grid units). */
function jagged(points: { x: number; y: number }[]): { x: number; y: number }[] {
  const out: { x: number; y: number }[] = [];
  for (let i = 0; i < points.length - 1; i++) {
    const a = points[i], b = points[i + 1];
    const len = Math.hypot(b.x - a.x, b.y - a.y);
    const n = Math.max(3, Math.round(len * 3));
    const nx = -(b.y - a.y) / (len || 1), ny = (b.x - a.x) / (len || 1);
    if (i === 0) out.push({ x: a.x, y: a.y });
    for (let j = 1; j <= n; j++) {
      const t = j / n;
      const off = j === n ? 0 : rand(-0.22, 0.22) * Math.min(1, len * 0.4) * Math.sin(t * Math.PI);
      out.push({ x: lerp(a.x, b.x, t) + nx * off, y: lerp(a.y, b.y, t) + ny * off });
    }
  }
  return out;
}

function drawProjectile(ctx: CanvasRenderingContext2D, p: Projectile, x: number, y: number, S: number): void {
  ctx.save();
  ctx.translate(x, y);
  ctx.rotate(p.angle);
  switch (p.kind) {
    case 'arrow':
    case 'thorn': {
      const L = 0.95 * S;
      ctx.lineCap = 'round';
      // faint motion streak behind the shaft
      const tg = ctx.createLinearGradient(-L * 1.7, 0, -L * 0.5, 0);
      tg.addColorStop(0, 'rgba(255,248,225,0)');
      tg.addColorStop(1, 'rgba(255,248,225,0.45)');
      ctx.strokeStyle = tg;
      ctx.lineWidth = Math.max(1.5, S * 0.07);
      ctx.beginPath();
      ctx.moveTo(-L * 1.7, 0);
      ctx.lineTo(-L * 0.5, 0);
      ctx.stroke();
      ctx.strokeStyle = p.kind === 'thorn' ? '#4f6b2a' : '#6b4a26';
      ctx.lineWidth = Math.max(1.6, S * 0.06);
      ctx.beginPath();
      ctx.moveTo(-L * 0.55, 0);
      ctx.lineTo(L * 0.4, 0);
      ctx.stroke();
      ctx.fillStyle = p.kind === 'thorn' ? '#a6d05a' : '#d9dde2';
      ctx.strokeStyle = p.kind === 'thorn' ? '#2f4a16' : '#5a6068';
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(L * 0.6, 0);
      ctx.lineTo(L * 0.34, -S * 0.1);
      ctx.lineTo(L * 0.39, 0);
      ctx.lineTo(L * 0.34, S * 0.1);
      ctx.closePath();
      ctx.fill();
      ctx.stroke();
      ctx.fillStyle = rgbaStr(p.fletch, 1);
      for (const s of [-1, 1]) {
        ctx.beginPath();
        ctx.moveTo(-L * 0.55, 0);
        ctx.lineTo(-L * 0.44, s * S * 0.1);
        ctx.lineTo(-L * 0.3, s * S * 0.1);
        ctx.lineTo(-L * 0.38, 0);
        ctx.closePath();
        ctx.fill();
      }
      break;
    }
    case 'light':
    case 'hex': {
      ctx.globalCompositeOperation = 'lighter';
      const r = S * (p.kind === 'light' ? 0.3 : 0.34);
      ctx.drawImage(glowSprite(p.color), -r * 1.6, -r * 1.6, r * 3.2, r * 3.2);
      if (p.kind === 'light') {
        const g = ctx.createLinearGradient(-S * 0.7, 0, S * 0.25, 0);
        g.addColorStop(0, rgbaStr(p.color, 0));
        g.addColorStop(1, 'rgba(255,255,240,0.95)');
        ctx.fillStyle = g;
        ctx.beginPath();
        ctx.ellipse(-S * 0.2, 0, S * 0.48, S * 0.07, 0, 0, TAU);
        ctx.fill();
      } else {
        ctx.rotate(performance.now() / 160);
        ctx.strokeStyle = 'rgba(255,230,255,0.85)';
        ctx.lineWidth = Math.max(1, S * 0.035);
        ctx.beginPath();
        for (let i = 0; i < 5; i++) {
          const a = (i * 4 * Math.PI) / 5 - Math.PI / 2;
          const rr = r * 0.55;
          if (i === 0) ctx.moveTo(Math.cos(a) * rr, Math.sin(a) * rr);
          else ctx.lineTo(Math.cos(a) * rr, Math.sin(a) * rr);
        }
        ctx.closePath();
        ctx.stroke();
      }
      break;
    }
    case 'fireball': {
      ctx.globalCompositeOperation = 'lighter';
      const r = S * 0.42;
      ctx.drawImage(glowSprite([255, 120, 30]), -r * 2, -r * 2, r * 4, r * 4);
      const flick = 0.85 + Math.random() * 0.3;
      ctx.drawImage(glowSprite([255, 220, 120]), -r * flick, -r * flick, r * 2 * flick, r * 2 * flick);
      break;
    }
    case 'ice': {
      const L = S * 0.9;
      ctx.globalCompositeOperation = 'lighter';
      ctx.drawImage(glowSprite([140, 220, 255]), -L * 0.6, -L * 0.35, L * 1.2, L * 0.7);
      ctx.globalCompositeOperation = 'source-over';
      const g = ctx.createLinearGradient(-L * 0.5, 0, L * 0.5, 0);
      g.addColorStop(0, 'rgba(160,220,255,0.2)');
      g.addColorStop(0.6, '#d8f6ff');
      g.addColorStop(1, '#ffffff');
      ctx.fillStyle = g;
      ctx.strokeStyle = 'rgba(70,150,210,0.9)';
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(L * 0.5, 0);
      ctx.lineTo(0, -S * 0.11);
      ctx.lineTo(-L * 0.5, 0);
      ctx.lineTo(0, S * 0.11);
      ctx.closePath();
      ctx.fill();
      ctx.stroke();
      break;
    }
    case 'meteor': {
      ctx.globalCompositeOperation = 'lighter';
      const r = S * 0.4;
      ctx.drawImage(glowSprite([255, 130, 40]), -r * 2.2, -r * 2.2, r * 4.4, r * 4.4);
      ctx.globalCompositeOperation = 'source-over';
      ctx.fillStyle = '#5a3a2a';
      ctx.strokeStyle = '#ffb060';
      ctx.lineWidth = Math.max(1, S * 0.03);
      ctx.beginPath();
      ctx.arc(0, 0, r * 0.45, 0, TAU);
      ctx.fill();
      ctx.stroke();
      break;
    }
  }
  ctx.restore();
}

function drawText(ctx: CanvasRenderingContext2D, t: FloatText, x: number, y: number, S: number): void {
  const st = TEXT_STYLES[t.style];
  const k = t.life / t.max;
  const pop = k < 0.12 ? 0.6 + (k / 0.12) * 0.55 : k < 0.22 ? 1.15 - ((k - 0.12) / 0.1) * 0.15 : 1;
  const a = k > 0.7 ? 1 - (k - 0.7) / 0.3 : 1;
  const px = Math.max(13, Math.round(st.size * S * t.scale * pop));
  ctx.font = `${st.weight} ${px}px Georgia, 'Palatino Linotype', 'Book Antiqua', serif`;
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.globalAlpha = Math.max(0, a);
  ctx.lineJoin = 'round';
  ctx.strokeStyle = st.stroke;
  ctx.lineWidth = Math.max(2.5, px * 0.2);
  ctx.strokeText(t.text, x, y);
  ctx.fillStyle = t.color ?? st.fill;
  ctx.fillText(t.text, x, y);
  ctx.globalAlpha = 1;
}
