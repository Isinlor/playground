// Battle view canvas renderer (agent: client-battle).
// Per frame: cached board (painted background + hex grid), overlay highlights (reachable hexes, path,
// strike/target hexes, spell targets), ground effects, corpses, unit rings, a depth-sorted pass of
// obstacles and units, stack count plates, hero figures in the margins, then effects and floating text.
// All coordinates are CSS pixels under a devicePixelRatio transform; units and effects live in grid units.
import type { BattleState, Hex, HeroPublic } from '../../../shared/types';
import { BATTLE_COLS, BATTLE_ROWS } from '../../../shared/types';
import { playerColor, type PlayerColor } from '../../../shared/constants';
import { HEX_COUNT, hexCorners, hexFromIndex, hexToPixel } from '../../../shared/hex';
import { battleBackground, drawBattleObstacle } from '../../render/battlefield';
import { drawCreature, type CreaturePose } from '../../render/creatures';
import { drawHeroOnMap } from '../../render/heroes';
import type { Fx } from './fx';
import type { BattleLayout } from './layout';
import { FEET_OFFSET, UNIT_SIZE, feetPoint, type Sprite } from './sprites';

const TAU = Math.PI * 2;

export interface Overlay {
  /** Reachable hex indices of the viewer's active unit (null = do not show). */
  reach: number[] | null;
  path: Hex[] | null;
  pathFly: boolean;
  /** Hex the unit would move to (move intent). */
  moveTo: Hex | null;
  target: Hex | null;
  targetKind: 'melee' | 'shoot' | 'blocked' | null;
  strike: Hex | null;
  /** Valid spell targets while targeting (null = not targeting). */
  spellTargets: Hex[] | null;
  spellColor: string;
  /** Area of effect under the cursor (Starfall). */
  area: Hex[] | null;
  /** Storm Chain preview: uids in jump order. */
  chain: number[] | null;
  hover: Hex | null;
  hoverUid: number | null;
}

export function emptyOverlay(): Overlay {
  return {
    reach: null, path: null, pathFly: false, moveTo: null, target: null, targetKind: null, strike: null,
    spellTargets: null, spellColor: '#b48cff', area: null, chain: null, hover: null, hoverUid: null,
  };
}

export interface HeroFigure {
  hero: HeroPublic;
  color: PlayerColor;
  /** Battle-clock time of the last spell cast (glow), -1 = none. */
  castAt: number;
  /** Battle-clock time the hero fled the field (rides off and fades), -1 = still here. */
  fleeAt: number;
}

export interface SceneFrame {
  layout: BattleLayout;
  dpr: number;
  state: BattleState;
  sprites: readonly Sprite[];
  /** Battle clock (seconds, scaled by the animation speed). */
  clock: number;
  /** Real time (seconds) for idle loops and pulses. */
  time: number;
  activeUid: number | null;
  /** True when the active unit belongs to the viewer and input is open. */
  myTurn: boolean;
  overlay: Overlay;
  fx: Fx;
  heroes: [HeroFigure | null, HeroFigure | null];
  sideColors: [PlayerColor, PlayerColor];
}

const HIT_TIME = 0.38;
const DEATH_TIME = 0.7;
const FLASH_TIME = 0.32;

/** Hero figure placement in the side margins (null when there is no room). */
export function heroFigureRect(l: BattleLayout, side: 0 | 1): { x: number; y: number; tile: number } | null {
  const tile = Math.round(Math.min(110, l.size * 2.3));
  const margin = side === 0 ? l.ox : l.width - (l.ox + l.gridW);
  if (margin < tile * 0.95 + 6) return null;
  const y = l.oy + l.size * 0.9;
  const x = side === 0 ? l.ox - tile * 1.02 : l.ox + l.gridW + tile * 0.02;
  return { x, y, tile };
}

export class BattleScene {
  private ctx: CanvasRenderingContext2D;
  private board: HTMLCanvasElement | null = null;
  private boardKey = '';
  private boardPending = '';
  private boardTimer: ReturnType<typeof setTimeout> | null = null;
  private hexPaths: Path2D[] = [];
  private pathsKey = '';
  private reachSrc: readonly number[] | null = null;
  private reachKey = '';
  private reachPath: Path2D | null = null;

  constructor(readonly canvas: HTMLCanvasElement) {
    this.ctx = canvas.getContext('2d')!;
  }

  /** Drops cached layers (e.g. a new battle). */
  reset(): void {
    this.board = null;
    this.boardKey = '';
    this.boardPending = '';
    if (this.boardTimer) clearTimeout(this.boardTimer);
    this.boardTimer = null;
  }

  // ----- caches ------------------------------------------------------------------------------------

  private ensurePaths(l: BattleLayout): void {
    const key = `${l.ox}|${l.oy}|${l.size}`;
    if (key === this.pathsKey) return;
    this.pathsKey = key;
    this.hexPaths = [];
    for (let i = 0; i < HEX_COUNT; i++) {
      const h = hexFromIndex(i);
      const p = hexToPixel(h.c, h.r, l.size);
      const pts = hexCorners(l.ox + p.x, l.oy + p.y, l.size);
      const path = new Path2D();
      pts.forEach((q, j) => (j ? path.lineTo(q.x, q.y) : path.moveTo(q.x, q.y)));
      path.closePath();
      this.hexPaths.push(path);
    }
  }

  private hexPath(h: Hex): Path2D | null {
    if (h.c < 0 || h.r < 0 || h.c >= BATTLE_COLS || h.r >= BATTLE_ROWS) return null;
    return this.hexPaths[h.r * BATTLE_COLS + h.c] ?? null;
  }

  /** Background + grid at device resolution. Regenerated (debounced) when the size changes. */
  private ensureBoard(f: SceneFrame): void {
    const l = f.layout;
    const W = Math.max(1, Math.round(l.width * f.dpr));
    const H = Math.max(1, Math.round(l.height * f.dpr));
    const key = `${f.state.terrain}|${f.state.seed}|${W}|${H}|${l.ox}|${l.oy}|${l.size}`;
    if (key === this.boardKey) return;
    if (this.board && this.boardPending !== key) {
      // keep showing the stretched old board while the window is being resized
      this.boardPending = key;
      if (this.boardTimer) clearTimeout(this.boardTimer);
      this.boardTimer = setTimeout(() => {
        this.boardTimer = null;
        this.boardKey = '';
        this.board = null;
      }, 140);
      return;
    }
    if (this.board) return;
    this.board = this.paintBoard(f, W, H);
    this.boardKey = key;
    this.boardPending = '';
  }

  private paintBoard(f: SceneFrame, W: number, H: number): HTMLCanvasElement {
    const l = f.layout;
    const c = document.createElement('canvas');
    c.width = W;
    c.height = H;
    const ctx = c.getContext('2d')!;
    try {
      ctx.drawImage(battleBackground(f.state.terrain, W, H, f.state.seed), 0, 0);
    } catch (e) {
      console.error('[battle] background failed', e);
      ctx.fillStyle = '#3a4a2a';
      ctx.fillRect(0, 0, W, H);
    }
    ctx.setTransform(f.dpr, 0, 0, f.dpr, 0, 0);
    this.ensurePaths(l);
    // a soft shadow under the whole grid lifts it from the painted ground
    ctx.save();
    ctx.globalAlpha = 0.18;
    ctx.fillStyle = '#000';
    const all = new Path2D();
    for (const p of this.hexPaths) all.addPath(p);
    ctx.fill(all);
    ctx.restore();
    // hex outlines: a dark line under a light one reads on light and dark terrain alike
    ctx.lineJoin = 'round';
    ctx.strokeStyle = 'rgba(20,14,6,0.22)';
    ctx.lineWidth = 2;
    for (const p of this.hexPaths) ctx.stroke(p);
    ctx.strokeStyle = 'rgba(255,248,222,0.26)';
    ctx.lineWidth = 1;
    for (const p of this.hexPaths) ctx.stroke(p);
    return c;
  }

  // ----- frame -------------------------------------------------------------------------------------

  draw(f: SceneFrame): void {
    const ctx = this.ctx;
    const l = f.layout;
    this.ensurePaths(l);
    this.ensureBoard(f);
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.clearRect(0, 0, this.canvas.width, this.canvas.height);
    if (this.board) ctx.drawImage(this.board, 0, 0, this.canvas.width, this.canvas.height);
    const shake = f.fx.shake;
    const sx = shake > 0 ? (Math.random() - 0.5) * shake * l.size : 0;
    const sy = shake > 0 ? (Math.random() - 0.5) * shake * l.size : 0;
    ctx.setTransform(f.dpr, 0, 0, f.dpr, sx * f.dpr, sy * f.dpr);

    this.drawOverlay(f);
    f.fx.drawGround(ctx, l);

    const sprites = f.sprites;
    // a dead stack is a settled corpse once its collapse animation is over: drawn flat under everyone
    const settled = (s: Sprite) => !s.alive && (s.deathAt < 0 || f.clock - s.deathAt >= DEATH_TIME);
    const corpses = sprites.filter((s) => settled(s) && s.fade > 0).sort((a, b) => a.y - b.y || a.x - b.x);
    for (const s of corpses) this.drawUnit(f, s);
    this.drawRings(f, sprites);

    // depth-sorted pass: obstacles and units (dying units stay in this pass until they settle)
    type Item = { y: number; x: number; draw: () => void };
    const items: Item[] = [];
    f.state.obstacles.forEach((idx, i) => {
      const h = hexFromIndex(idx);
      const p = hexToPixel(h.c, h.r, 1);
      items.push({
        y: p.y + 0.1, x: p.x,
        draw: () => drawBattleObstacle(ctx, f.state.terrain, l.ox + p.x * l.size, l.oy + p.y * l.size, l.size, f.state.seed * 31 + idx * 7 + i),
      });
    });
    for (const s of sprites) {
      if (s.fade <= 0 || settled(s)) continue;
      // collapsing stacks sort just behind a living stack on the same hex
      const bias = s.alive ? (s.lift > 0 ? 0.3 : 0) : -0.02;
      items.push({ y: s.y + s.dy + bias, x: s.x, draw: () => this.drawUnit(f, s) });
    }
    items.sort((a, b) => a.y - b.y || a.x - b.x);
    for (const it of items) it.draw();

    for (const s of sprites) if (s.alive && s.fade > 0.3) this.drawPlate(f, s);
    this.drawChainMarks(f, sprites);
    this.drawHeroes(f);
    f.fx.drawTop(ctx, l);
    ctx.setTransform(1, 0, 0, 1, 0, 0);
  }

  // ----- overlay -----------------------------------------------------------------------------------

  private fillHex(h: Hex, fill: string | null, stroke: string | null, width = 1.5): void {
    const p = this.hexPath(h);
    if (!p) return;
    const ctx = this.ctx;
    if (fill) {
      ctx.fillStyle = fill;
      ctx.fill(p);
    }
    if (stroke) {
      ctx.strokeStyle = stroke;
      ctx.lineWidth = width;
      ctx.stroke(p);
    }
  }

  private drawOverlay(f: SceneFrame): void {
    const o = f.overlay;
    const ctx = this.ctx;
    const l = f.layout;
    const pulse = 0.5 + 0.5 * Math.sin(f.time * 4);
    if (o.reach && o.reach.length) {
      // the union path is rebuilt only when the reach list (or the layout) changes
      if (this.reachSrc !== o.reach || this.reachKey !== this.pathsKey) {
        this.reachSrc = o.reach;
        this.reachKey = this.pathsKey;
        this.reachPath = new Path2D();
        for (const i of o.reach) {
          const p = this.hexPaths[i];
          if (p) this.reachPath.addPath(p);
        }
      }
      const area = this.reachPath!;
      ctx.fillStyle = 'rgba(255,238,170,0.15)';
      ctx.fill(area);
      ctx.strokeStyle = 'rgba(255,236,170,0.42)';
      ctx.lineWidth = 1;
      ctx.stroke(area);
    }
    // the active unit's hex (only while it awaits the viewer's order; the ground ring follows it otherwise)
    if (f.activeUid !== null && f.myTurn) {
      for (const s of f.sprites) {
        if (s.uid === f.activeUid && s.alive) {
          this.fillHex({ c: s.c, r: s.r }, `rgba(255,215,100,${0.2 + 0.12 * pulse})`, 'rgba(255,224,130,0.9)', 2);
          break;
        }
      }
    }
    if (o.spellTargets) {
      for (const h of o.spellTargets) this.fillHex(h, hexA(o.spellColor, 0.16 + 0.1 * pulse), hexA(o.spellColor, 0.7), 1.5);
    }
    if (o.area) {
      for (const h of o.area) this.fillHex(h, `rgba(255,140,50,${0.22 + 0.12 * pulse})`, 'rgba(255,190,90,0.9)', 2);
    }
    if (o.path && o.path.length > 1) {
      if (o.pathFly) {
        const a = hexToPixel(o.path[0].c, o.path[0].r, l.size);
        const b = hexToPixel(o.path[o.path.length - 1].c, o.path[o.path.length - 1].r, l.size);
        const mx = (a.x + b.x) / 2, my = Math.min(a.y, b.y) - Math.hypot(b.x - a.x, b.y - a.y) * 0.25;
        ctx.save();
        ctx.setLineDash([6, 6]);
        ctx.lineDashOffset = -f.time * 24;
        ctx.strokeStyle = 'rgba(255,240,190,0.85)';
        ctx.lineWidth = 2;
        ctx.beginPath();
        ctx.moveTo(l.ox + a.x, l.oy + a.y);
        ctx.quadraticCurveTo(l.ox + mx, l.oy + my, l.ox + b.x, l.oy + b.y);
        ctx.stroke();
        ctx.restore();
      } else {
        for (let i = 1; i < o.path.length; i++) {
          const h = o.path[i];
          const p = hexToPixel(h.c, h.r, l.size);
          const last = i === o.path.length - 1;
          ctx.beginPath();
          ctx.arc(l.ox + p.x, l.oy + p.y, l.size * (last ? 0.16 : 0.1), 0, TAU);
          ctx.fillStyle = last ? 'rgba(255,236,160,0.95)' : 'rgba(255,236,160,0.7)';
          ctx.strokeStyle = 'rgba(60,40,10,0.8)';
          ctx.lineWidth = 1;
          ctx.fill();
          ctx.stroke();
        }
      }
    }
    if (o.moveTo) this.fillHex(o.moveTo, 'rgba(255,240,180,0.25)', 'rgba(255,240,190,0.95)', 2);
    if (o.strike) this.fillHex(o.strike, 'rgba(255,215,110,0.28)', 'rgba(255,224,140,0.95)', 2);
    if (o.target) {
      const red = o.targetKind === 'blocked' ? 'rgba(160,160,160,' : 'rgba(255,70,50,';
      this.fillHex(o.target, `${red}${0.18 + 0.14 * pulse})`, `${red}0.95)`, 2);
    }
    if (o.hover && !o.target && !o.moveTo && !o.strike) this.fillHex(o.hover, null, 'rgba(255,250,230,0.55)', 1.5);
  }

  /** Ground rings: active unit (pulsing gold), hovered unit, spell targets. */
  private drawRings(f: SceneFrame, sprites: readonly Sprite[]): void {
    const ctx = this.ctx;
    const l = f.layout;
    const pulse = 0.5 + 0.5 * Math.sin(f.time * 4.5);
    for (const s of sprites) {
      if (!s.alive || s.fade <= 0) continue;
      const active = s.uid === f.activeUid;
      const hovered = s.uid === f.overlay.hoverUid;
      if (!active && !hovered) continue;
      const fp = feetPoint(s);
      const x = l.ox + fp.x * l.size, y = l.oy + fp.y * l.size;
      const rx = l.size * (0.6 + 0.12 * Math.min(1.4, s.artScale)), ry = rx * 0.36;
      ctx.save();
      ctx.translate(x, y);
      ctx.scale(1, ry / rx);
      if (active) {
        const g = ctx.createRadialGradient(0, 0, rx * 0.4, 0, 0, rx * 1.25);
        g.addColorStop(0, 'rgba(255,220,120,0)');
        g.addColorStop(0.7, `rgba(255,215,100,${0.3 + 0.25 * pulse})`);
        g.addColorStop(1, 'rgba(255,215,100,0)');
        ctx.fillStyle = g;
        ctx.beginPath();
        ctx.arc(0, 0, rx * 1.25, 0, TAU);
        ctx.fill();
      }
      ctx.beginPath();
      ctx.arc(0, 0, rx, 0, TAU);
      ctx.lineWidth = (active ? 2.5 : 1.6) * (rx / ry) * 0.5;
      ctx.strokeStyle = active ? `rgba(255,226,140,${0.75 + 0.25 * pulse})` : 'rgba(255,255,255,0.75)';
      ctx.stroke();
      ctx.restore();
    }
  }

  // ----- units -------------------------------------------------------------------------------------

  private drawUnit(f: SceneFrame, s: Sprite): void {
    const l = f.layout;
    const fp = feetPoint(s);
    const x = l.ox + fp.x * l.size;
    const y = l.oy + fp.y * l.size;
    const size = UNIT_SIZE * l.size;
    let pose: CreaturePose = 'idle';
    let poseT = 0;
    if (!s.alive) {
      pose = 'dead';
      poseT = s.deathAt >= 0 ? Math.min(1, (f.clock - s.deathAt) / DEATH_TIME) : 1;
    } else if (s.pose) {
      pose = s.pose;
      poseT = s.poseT;
    } else if (s.hitAt >= 0 && f.clock - s.hitAt < HIT_TIME) {
      pose = 'hit';
      poseT = (f.clock - s.hitAt) / HIT_TIME;
    }
    let tint: string | null = null;
    if (s.flashAt >= 0) {
      const k = (f.clock - s.flashAt) / FLASH_TIME;
      if (k >= 0 && k < 1) tint = flashTint(s.flashColor, k);
    }
    const alpha = s.alive ? s.fade : s.fade * 0.92;
    if (s.lift > 0.01) {
      // airborne: shadow stays on the ground, the body rises
      const r = l.size * 0.5 * Math.max(0.5, 1 - s.lift * 0.2);
      drawGroundShadow(this.ctx, x, y, r, r * 0.32, 0.3 * alpha);
      drawCreature(this.ctx, s.creature, x, y - s.lift * l.size, size, { facing: s.facing, pose, poseT, t: f.time, tint, alpha, shadow: false });
    } else {
      drawCreature(this.ctx, s.creature, x, y, size, { facing: s.facing, pose, poseT, t: f.time, tint, alpha });
    }
  }

  private drawPlate(f: SceneFrame, s: Sprite): void {
    if (s.lift > 0.2 || s.count <= 0) return;
    const ctx = this.ctx;
    const l = f.layout;
    const S = l.size;
    const col = f.sideColors[s.side];
    const fp = feetPoint(s);
    const text = String(s.count);
    const fontPx = Math.max(10, Math.round(S * 0.34));
    ctx.font = `bold ${fontPx}px Georgia, 'Palatino Linotype', serif`;
    const tw = ctx.measureText(text).width;
    const w = Math.max(S * 0.62, tw + S * 0.3);
    const h = Math.max(13, S * 0.4);
    const cx = l.ox + (fp.x + s.facing * 0.5) * S;
    const cy = l.oy + (fp.y + 0.05) * S;
    const x0 = Math.round(cx - w / 2) + 0.5, y0 = Math.round(cy - h / 2) + 0.5;
    ctx.save();
    ctx.globalAlpha = s.fade;
    roundRect(ctx, x0, y0, w, h, h * 0.32);
    const g = ctx.createLinearGradient(0, y0, 0, y0 + h);
    g.addColorStop(0, col.light);
    g.addColorStop(0.18, col.main);
    g.addColorStop(1, col.dark);
    ctx.fillStyle = g;
    ctx.shadowColor = 'rgba(0,0,0,0.55)';
    ctx.shadowBlur = 3;
    ctx.shadowOffsetY = 1;
    ctx.fill();
    ctx.shadowColor = 'transparent';
    ctx.lineWidth = 1.4;
    ctx.strokeStyle = s.uid === f.activeUid ? '#fff0b0' : '#d9b45a';
    ctx.stroke();
    ctx.fillStyle = '#fffaf0';
    ctx.textAlign = 'center';
    ctx.textBaseline = 'middle';
    ctx.lineJoin = 'round';
    ctx.lineWidth = Math.max(2, fontPx * 0.18);
    ctx.strokeStyle = 'rgba(20,10,4,0.85)';
    ctx.strokeText(text, cx, cy + 1);
    ctx.fillText(text, cx, cy + 1);
    // status pips above the plate: defending shield, then effect gems
    let px = x0 + h * 0.45;
    const py = y0 - h * 0.42;
    if (s.defending) {
      drawShieldPip(ctx, px, py, h * 0.42);
      px += h * 0.78;
    }
    for (const e of s.effects) {
      drawEffectPip(ctx, px, py, h * 0.3, EFFECT_COLORS[e] ?? '#ffffff', BUFFS.has(e));
      px += h * 0.66;
    }
    ctx.restore();
  }

  private drawChainMarks(f: SceneFrame, sprites: readonly Sprite[]): void {
    const chain = f.overlay.chain;
    if (!chain || chain.length === 0) return;
    const ctx = this.ctx;
    const l = f.layout;
    const pts: { x: number; y: number }[] = [];
    for (const uid of chain) {
      const s = sprites.find((q) => q.uid === uid);
      if (!s) continue;
      const fp = feetPoint(s);
      pts.push({ x: l.ox + fp.x * l.size, y: l.oy + (fp.y - UNIT_SIZE * s.artScale * 0.55) * l.size });
    }
    ctx.save();
    ctx.setLineDash([5, 5]);
    ctx.lineDashOffset = -f.time * 30;
    ctx.strokeStyle = 'rgba(170,215,255,0.9)';
    ctx.lineWidth = 2;
    ctx.beginPath();
    pts.forEach((p, i) => (i ? ctx.lineTo(p.x, p.y) : ctx.moveTo(p.x, p.y)));
    ctx.stroke();
    ctx.setLineDash([]);
    pts.forEach((p, i) => {
      const r = Math.max(8, l.size * 0.24);
      ctx.beginPath();
      ctx.arc(p.x, p.y, r, 0, TAU);
      ctx.fillStyle = 'rgba(20,40,80,0.9)';
      ctx.fill();
      ctx.strokeStyle = '#bfe2ff';
      ctx.lineWidth = 1.5;
      ctx.stroke();
      ctx.fillStyle = '#eaf6ff';
      ctx.font = `bold ${Math.round(r * 1.2)}px Georgia, serif`;
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.fillText(String(i + 1), p.x, p.y + 1);
    });
    ctx.restore();
  }

  private drawHeroes(f: SceneFrame): void {
    const ctx = this.ctx;
    for (const side of [0, 1] as const) {
      const h = f.heroes[side];
      if (!h) continue;
      const r = heroFigureRect(f.layout, side);
      if (!r) continue;
      const glow = h.castAt >= 0 ? Math.max(0, 1 - (f.clock - h.castAt) / 0.9) : 0;
      if (glow > 0) {
        const cx = r.x + r.tile / 2, cy = r.y + r.tile * 0.45;
        const g = ctx.createRadialGradient(cx, cy, 0, cx, cy, r.tile * 0.9);
        g.addColorStop(0, `rgba(210,180,255,${0.75 * glow})`);
        g.addColorStop(1, 'rgba(160,120,255,0)');
        ctx.save();
        ctx.globalCompositeOperation = 'lighter';
        ctx.fillStyle = g;
        ctx.fillRect(cx - r.tile, cy - r.tile, r.tile * 2, r.tile * 2);
        ctx.restore();
      }
      try {
        if (h.fleeAt >= 0) {
          const k = Math.min(1, Math.max(0, (f.clock - h.fleeAt) / 1.1));
          if (k >= 1) continue;
          ctx.save();
          ctx.globalAlpha = 1 - k;
          const away = (side === 0 ? -1 : 1) * k * r.tile * 0.9;
          drawHeroOnMap(ctx, { ...h.hero, facing: side === 0 ? -1 : 1 }, r.x + away, r.y, r.tile, h.color, f.time, true);
          ctx.restore();
        } else {
          drawHeroOnMap(ctx, h.hero, r.x, r.y, r.tile, h.color, f.time, false);
        }
      } catch (e) {
        console.error('[battle] hero figure failed', e);
        f.heroes[side] = null;
      }
    }
  }
}

/** Where a hero's spells start from (grid units): its figure if shown, else the top corner. */
export function heroCastPoint(l: BattleLayout, side: 0 | 1): { x: number; y: number } {
  const r = heroFigureRect(l, side);
  if (r) return { x: (r.x + r.tile * 0.5 - l.ox) / l.size, y: (r.y + r.tile * 0.2 - l.oy) / l.size };
  return { x: side === 0 ? -0.5 : (l.gridW / l.size) + 0.5, y: -1.5 };
}

// ----- small painting helpers --------------------------------------------------------------------------

const EFFECT_COLORS: Record<string, string> = {
  valor: '#ffd84d', ironhide: '#b9c6d4', swiftness: '#7fd4ff', fury: '#ff5a3a',
  mire: '#8a9a3a', enfeeble: '#a070d0', curse: '#6a2a8a',
};
const BUFFS = new Set(['valor', 'ironhide', 'swiftness', 'fury']);

function hexA(hex: string, a: number): string {
  const h = hex.replace('#', '');
  const n = parseInt(h.length === 3 ? h.split('').map((c) => c + c).join('') : h, 16);
  return `rgba(${(n >> 16) & 255},${(n >> 8) & 255},${n & 255},${a})`;
}

/** Quantized flash tint (few distinct strings so the tinted-frame cache stays small). */
function flashTint(color: string, k: number): string {
  const level = k < 0.33 ? 0.62 : k < 0.66 ? 0.4 : 0.2;
  return hexA(color, level);
}

function roundRect(ctx: CanvasRenderingContext2D, x: number, y: number, w: number, h: number, r: number): void {
  ctx.beginPath();
  ctx.moveTo(x + r, y);
  ctx.arcTo(x + w, y, x + w, y + h, r);
  ctx.arcTo(x + w, y + h, x, y + h, r);
  ctx.arcTo(x, y + h, x, y, r);
  ctx.arcTo(x, y, x + w, y, r);
  ctx.closePath();
}

function drawGroundShadow(ctx: CanvasRenderingContext2D, x: number, y: number, rx: number, ry: number, alpha: number): void {
  ctx.save();
  ctx.translate(x, y);
  ctx.scale(1, ry / rx);
  const g = ctx.createRadialGradient(0, 0, 0, 0, 0, rx);
  g.addColorStop(0, `rgba(10,8,4,${alpha})`);
  g.addColorStop(1, 'rgba(10,8,4,0)');
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.arc(0, 0, rx, 0, TAU);
  ctx.fill();
  ctx.restore();
}

function drawShieldPip(ctx: CanvasRenderingContext2D, x: number, y: number, r: number): void {
  ctx.beginPath();
  ctx.moveTo(x - r, y - r * 0.8);
  ctx.quadraticCurveTo(x, y - r * 1.15, x + r, y - r * 0.8);
  ctx.quadraticCurveTo(x + r, y + r * 0.5, x, y + r * 1.1);
  ctx.quadraticCurveTo(x - r, y + r * 0.5, x - r, y - r * 0.8);
  ctx.closePath();
  const g = ctx.createLinearGradient(x, y - r, x, y + r);
  g.addColorStop(0, '#8fb6ff');
  g.addColorStop(1, '#2a4f9a');
  ctx.fillStyle = g;
  ctx.fill();
  ctx.lineWidth = 1.2;
  ctx.strokeStyle = '#f3d98b';
  ctx.stroke();
}

function drawEffectPip(ctx: CanvasRenderingContext2D, x: number, y: number, r: number, color: string, buff: boolean): void {
  ctx.beginPath();
  ctx.arc(x, y, r * 1.25, 0, TAU);
  ctx.fillStyle = 'rgba(15,10,5,0.75)';
  ctx.fill();
  ctx.beginPath();
  if (buff) {
    ctx.moveTo(x, y - r);
    ctx.lineTo(x + r * 0.95, y + r * 0.65);
    ctx.lineTo(x - r * 0.95, y + r * 0.65);
  } else {
    ctx.moveTo(x, y + r);
    ctx.lineTo(x + r * 0.95, y - r * 0.65);
    ctx.lineTo(x - r * 0.95, y - r * 0.65);
  }
  ctx.closePath();
  ctx.fillStyle = color;
  ctx.fill();
  ctx.lineWidth = 0.8;
  ctx.strokeStyle = 'rgba(255,255,255,0.8)';
  ctx.stroke();
}

