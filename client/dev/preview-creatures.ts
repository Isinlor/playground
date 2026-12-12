// Dev preview for creature / battlefield / town art (agent: battle-art).
// Open /preview-creatures.html?only=grid|zoom|poses|anim|battle|town|perf (default: everything).
import { CREATURE_LIST, getCreature } from '../../shared/data/creatures';
import { FACTIONS } from '../../shared/data/factions';
import { BUILDING_ORDER, buildingName } from '../../shared/data/buildings';
import { BATTLE_COLS, BATTLE_ROWS, TERRAIN_IDS, type BuildingId, type FactionId, type TerrainId, type TownObj } from '../../shared/types';
import { gridPixelSize, hexCorners, hexToPixel } from '../../shared/hex';
import { creatureSprite, drawCreature, type CreaturePose } from '../render/creatures';
import { battleBackground, drawBattleObstacle } from '../render/battlefield';
import { buildingIcon, townPanorama } from '../render/town';

const params = new URLSearchParams(location.search);
const only = params.get('only');
const root = document.getElementById('root')!;

function section(title: string): HTMLDivElement {
  const d = document.createElement('div');
  d.className = 'section';
  d.id = 'sec-' + title.toLowerCase().replace(/[^a-z0-9]+/g, '-');
  const h = document.createElement('h2');
  h.textContent = title;
  d.appendChild(h);
  root.appendChild(d);
  return d;
}

function canvas(parent: HTMLElement, w: number, h: number): CanvasRenderingContext2D {
  const c = document.createElement('canvas');
  c.width = w;
  c.height = h;
  parent.appendChild(c);
  return c.getContext('2d')!;
}

function backdrop(ctx: CanvasRenderingContext2D, w: number, h: number, light = false): void {
  const g = ctx.createLinearGradient(0, 0, 0, h);
  if (light) {
    g.addColorStop(0, '#c9c0a0');
    g.addColorStop(1, '#a89c78');
  } else {
    g.addColorStop(0, '#6f8a52');
    g.addColorStop(1, '#4d6638');
  }
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, w, h);
}

function label(ctx: CanvasRenderingContext2D, text: string, x: number, y: number, size = 12, color = '#fff6d8'): void {
  ctx.font = `${size}px Georgia, serif`;
  ctx.textAlign = 'center';
  ctx.fillStyle = 'rgba(0,0,0,0.55)';
  ctx.fillText(text, x + 1, y + 1);
  ctx.fillStyle = color;
  ctx.fillText(text, x, y);
}

function guard(name: string, fn: () => void): void {
  try {
    fn();
  } catch (e) {
    const d = document.createElement('div');
    d.className = 'err';
    d.textContent = `[${name}] ${(e as Error).stack ?? e}`;
    root.appendChild(d);
    console.error(e);
  }
}

// ----- 1) grid of all creatures -----------------------------------------------------------------
function gridSection(): void {
  const s = section('Creatures (idle, 64px and 32px, facing right and left)');
  const cols = 5, cw = 276, ch = 176;
  const rows = Math.ceil(CREATURE_LIST.length / cols);
  const ctx = canvas(s, cols * cw, rows * ch);
  backdrop(ctx, cols * cw, rows * ch);
  CREATURE_LIST.forEach((def, i) => {
    const cx = (i % cols) * cw, cy = Math.floor(i / cols) * ch;
    ctx.strokeStyle = 'rgba(0,0,0,0.25)';
    ctx.strokeRect(cx + 0.5, cy + 0.5, cw - 1, ch - 1);
    drawCreature(ctx, def.id, cx + 62, cy + 128, 64, { facing: 1, t: 0.3 });
    drawCreature(ctx, def.id, cx + 168, cy + 128, 64, { facing: -1, t: 0.3 });
    drawCreature(ctx, def.id, cx + 222, cy + 150, 32, { facing: 1, t: 0.3 });
    drawCreature(ctx, def.id, cx + 256, cy + 150, 32, { facing: -1, t: 0.3 });
    label(ctx, `${def.name} (T${def.tier})`, cx + cw / 2, cy + 168, 12);
  });
}

// ----- 2) zoom ----------------------------------------------------------------------------------
function zoomSection(): void {
  const ids = (params.get('ids') ?? CREATURE_LIST.map((c) => c.id).join(',')).split(',');
  const size = Number(params.get('size') ?? 120);
  const s = section(`Zoom (${size}px)`);
  const cols = Number(params.get('cols') ?? 5), cw = Number(params.get('cw') ?? size * 1.5), ch = Number(params.get('ch') ?? size * 1.6);
  const rows = Math.ceil(ids.length / cols);
  const ctx = canvas(s, cols * cw, rows * ch);
  backdrop(ctx, cols * cw, rows * ch, params.has('light'));
  ids.forEach((id, i) => {
    const cx = (i % cols) * cw, cy = Math.floor(i / cols) * ch;
    drawCreature(ctx, id, cx + cw * 0.45, cy + ch - 26, size, { facing: 1, t: Number(params.get('t') ?? 0.3), pose: (params.get('pose') as CreaturePose) ?? 'idle', poseT: Number(params.get('poseT') ?? 0.5) });
    label(ctx, getCreature(id).name, cx + cw / 2, cy + ch - 6, 13);
  });
}

// ----- 3) pose strips ---------------------------------------------------------------------------
const POSES: CreaturePose[] = ['idle', 'move', 'attack', 'shoot', 'cast', 'hit', 'dead'];
function posesSection(): void {
  const ids = (params.get('ids') ?? 'militia,longbowman,lancer,sunpriest,thrall,ember_wraith,grove_hound,verdant_wyrm,oakheart,colossus,frost_giant,skyguard').split(',');
  const s = section('Poses (poseT 0.5; dead at 1.0)');
  const size = Number(params.get('size') ?? 56);
  const cw = size * 2.2, ch = size * 1.9;
  const ctx = canvas(s, cw * POSES.length + 120, ch * ids.length);
  backdrop(ctx, cw * POSES.length + 120, ch * ids.length);
  ids.forEach((id, r) => {
    label(ctx, getCreature(id).name, 60, r * ch + ch / 2, 12);
    POSES.forEach((p, c) => {
      drawCreature(ctx, id, 120 + c * cw + cw * 0.42, r * ch + ch - 16, size, { pose: p, poseT: p === 'dead' ? 1 : 0.5, t: 0.4 });
      if (r === 0) label(ctx, p, 120 + c * cw + cw / 2, 12, 11);
    });
  });
}

// ----- 4) animation contact sheet ---------------------------------------------------------------
function animSection(): void {
  const id = params.get('id') ?? 'militia';
  const steps = Number(params.get('steps') ?? 8);
  const size = Number(params.get('size') ?? 64);
  const s = section(`Animation sheet: ${getCreature(id).name}`);
  const cw = size * 2.1, ch = size * 1.8;
  const ctx = canvas(s, cw * steps + 70, ch * POSES.length);
  backdrop(ctx, cw * steps + 70, ch * POSES.length);
  POSES.forEach((p, r) => {
    label(ctx, p, 34, r * ch + ch / 2, 12);
    for (let i = 0; i < steps; i++) {
      const u = i / (steps - 1);
      const t = p === 'idle' ? u * 2.8 : 0;
      drawCreature(ctx, id, 70 + i * cw + cw * 0.42, r * ch + ch - 14, size, { pose: p, poseT: p === 'move' ? u * 0.999 : u, t });
    }
  });
}

// ----- 5) battlefields ----------------------------------------------------------------------------
function battleSection(): void {
  const s = section('Battlefields (with obstacles and a faint hex grid)');
  const wrap = document.createElement('div');
  wrap.className = 'wrap';
  s.appendChild(wrap);
  const W = Number(params.get('bw') ?? 660), H = Number(params.get('bh') ?? 420);
  const terrains = (params.get('terrains') ?? TERRAIN_IDS.join(',')).split(',') as TerrainId[];
  terrains.forEach((terrain, ti) => {
    const ctx = canvas(wrap, W, H);
    const bg = battleBackground(terrain, W, H, 1234 + ti);
    ctx.drawImage(bg, 0, 0);
    // hex grid area: fit 15x11 grid into the lower ~80%
    const top = H * 0.2;
    const size = Math.min((W - 20) / (Math.sqrt(3) * (BATTLE_COLS + 0.5)), (H - top - 8) / (2 + (BATTLE_ROWS - 1) * 1.5));
    const gp = gridPixelSize(size);
    const gx = (W - gp.width) / 2, gy = top + (H - top - gp.height) / 2;
    ctx.strokeStyle = 'rgba(255,255,230,0.22)';
    ctx.lineWidth = 1;
    for (let r = 0; r < BATTLE_ROWS; r++) {
      for (let c = 0; c < BATTLE_COLS; c++) {
        const p = hexToPixel(c, r, size);
        const pts = hexCorners(gx + p.x, gy + p.y, size);
        ctx.beginPath();
        pts.forEach((q, i) => (i ? ctx.lineTo(q.x, q.y) : ctx.moveTo(q.x, q.y)));
        ctx.closePath();
        ctx.stroke();
      }
    }
    const obstacles: [number, number][] = [[4, 2], [7, 5], [10, 8], [5, 8], [9, 3], [11, 5]];
    obstacles.sort((a, b) => a[1] - b[1]);
    for (const [c, r] of obstacles) {
      const p = hexToPixel(c, r, size);
      drawBattleObstacle(ctx, terrain, gx + p.x, gy + p.y, size, c * 31 + r * 7 + ti);
    }
    // a couple of units for contrast checks
    const u1 = hexToPixel(1, 4, size), u2 = hexToPixel(13, 6, size);
    drawCreature(ctx, 'militia', gx + u1.x, gy + u1.y + size * 0.55, size * 1.7, { facing: 1, t: 0.2 });
    drawCreature(ctx, 'thrall', gx + u2.x, gy + u2.y + size * 0.55, size * 1.7, { facing: -1, t: 0.2 });
    label(ctx, terrain, W / 2, 16, 13);
  });
}

// ----- 6) towns -----------------------------------------------------------------------------------
function makeTown(faction: FactionId, buildings: BuildingId[]): TownObj {
  return {
    id: 'preview', kind: 'town', x: 0, y: 0, name: FACTIONS[faction].townNames[0], faction, owner: null, buildings,
    builtToday: false, garrison: [null, null, null, null, null, null, null], available: {}, guildSpells: [], tavernOffers: [], startSite: false,
  };
}

function townSection(): void {
  const s = section('Towns (early and fully built) + building icons');
  const W = Number(params.get('tw') ?? 900), H = Number(params.get('th') ?? 400);
  const factions = (params.get('factions') ?? 'dominion,sylvan,covenant').split(',') as FactionId[];
  const early: BuildingId[] = ['hall1', 'fort1', 'tavern', 'dwell1', 'dwell2'];
  const mid: BuildingId[] = ['hall2', 'hall1', 'fort1', 'fort2', 'tavern', 'market', 'guild1', 'guild2', 'dwell1', 'dwell2', 'dwell3', 'dwell4'];
  const states = (params.get('states') ?? 'early,full').split(',');
  for (const f of factions) {
    for (const st of states) {
      const b = st === 'early' ? early : st === 'mid' ? mid : [...BUILDING_ORDER];
      const ctx = canvas(s, W, H);
      ctx.drawImage(townPanorama(makeTown(f, b), W, H), 0, 0);
      label(ctx, `${FACTIONS[f].name} — ${st}`, W / 2, 18, 14);
    }
    if (!params.has('noicons')) {
      const ic = document.createElement('div');
      ic.className = 'icons';
      s.appendChild(ic);
      const isz = Number(params.get('isize') ?? 72);
      for (const id of BUILDING_ORDER) {
        const c = buildingIcon(f, id, isz);
        c.title = buildingName(f, id);
        ic.appendChild(c);
      }
    }
  }
}

// ----- 7) performance -----------------------------------------------------------------------------
function perfSection(): void {
  const s = section('Performance (14 animated units)');
  const W = 1100, H = 520;
  const ctx = canvas(s, W, H);
  const bg = battleBackground('grass', W, H, 7);
  const ids = ['militia', 'longbowman', 'lancer', 'skyguard', 'colossus', 'verdant_wyrm', 'oakheart', 'wisp', 'ashwing', 'pyre_knight', 'ember_wraith', 'frost_giant', 'grove_hound', 'hexcaster'];
  const poses: CreaturePose[] = ['idle', 'move', 'attack', 'idle', 'hit', 'idle', 'shoot'];
  const frame = (t: number) => {
    ctx.drawImage(bg, 0, 0);
    ids.forEach((id, i) => {
      const x = 80 + (i % 7) * 150, y = 200 + Math.floor(i / 7) * 230;
      const pose = poses[i % poses.length];
      drawCreature(ctx, id, x, y, 72, { facing: i < 7 ? 1 : -1, pose, t: t + i * 0.37, poseT: (t * 0.9 + i * 0.13) % 1, tint: pose === 'hit' && (t * 4) % 1 < 0.5 ? '#ff3020' : null });
    });
  };
  // warm-up: render every frame once (2 seconds of simulated time at 60fps)
  const t0 = performance.now();
  for (let f = 0; f < 120; f++) frame(f / 60);
  const warm = performance.now() - t0;
  const t1 = performance.now();
  const N = 240;
  for (let f = 0; f < N; f++) frame(2 + f / 60);
  const per = (performance.now() - t1) / N;
  const p = document.createElement('div');
  p.id = 'perf-result';
  p.textContent = `warm-up 120 frames: ${warm.toFixed(1)} ms; steady state: ${per.toFixed(3)} ms per frame (14 units + background)`;
  s.appendChild(p);
  (window as unknown as { __perf: number }).__perf = per;
}

// ----- 8) sprites ---------------------------------------------------------------------------------
function spritesSection(): void {
  const s = section('creatureSprite (48px and 32px)');
  const ctx = canvas(s, 1360, 200);
  backdrop(ctx, 1360, 200, true);
  CREATURE_LIST.forEach((def, i) => {
    const a = creatureSprite(def.id, 48);
    ctx.drawImage(a, 4 + (i % 17) * 80, 4 + Math.floor(i / 17) * 96);
    ctx.strokeStyle = 'rgba(0,0,0,0.2)';
    ctx.strokeRect(4.5 + (i % 17) * 80, 4.5 + Math.floor(i / 17) * 96, a.width, a.height);
  });
}

const sections: Record<string, () => void> = {
  grid: gridSection, zoom: zoomSection, poses: posesSection, anim: animSection, battle: battleSection,
  town: townSection, sprites: spritesSection, perf: perfSection,
};
const order = only ? only.split(',') : ['grid', 'poses', 'sprites', 'battle', 'town'];
for (const name of order) if (sections[name]) guard(name, sections[name]);
(window as unknown as { __ready: boolean }).__ready = true;
