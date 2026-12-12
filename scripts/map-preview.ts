// Map preview tool (agent: world-rules).
//
//   npx tsx scripts/map-preview.ts [seed] [size] [--png out.png] [--scale 4] [--zones] [--no-map] [--color]
//
// Prints an ASCII rendering of a generated world plus statistics. Legend:
//   terrain  .grass ,dirt :sand 'snow "swamp ;rough `lava ~water
//   obstacle T forest  ^ mountain  o rocks      # road
//   objects  S/s start site (gate/footprint)  N/n neutral town  M/m mine  D/d dwelling
//            $ resource  C chest  A artifact  Y shrine  U statue  W well  P portal
//            1-5 monster by strength (weak, low, medium, strong, center)
// --png writes a picture (--scale N px per tile, default 4), --zones prints the zone map instead of terrain.
import { writeFileSync } from 'node:fs';
import { deflateSync } from 'node:zlib';
import { generateWorldWithDebug, validateWorld } from '../shared/worldgen';
import { decodeMap, OBJECT_FOOTPRINTS } from '../shared/grid';
import { armyValue, creatureValue, getCreature } from '../shared/data/creatures';
import type { MonsterObj, TownObj, WorldObject } from '../shared/types';

const args = process.argv.slice(2);
const flags = new Set(args.filter((a) => a.startsWith('--')));
const positional = args.filter((a, i) => !a.startsWith('--') && !(i > 0 && (args[i - 1] === '--png' || args[i - 1] === '--scale')));
const seed = Number(positional[0] ?? 1) >>> 0;
const size = Number(positional[1] ?? 96);
const pngIdx = args.indexOf('--png');
const pngPath = pngIdx >= 0 ? args[pngIdx + 1] : null;
const scaleIdx = args.indexOf('--scale');
const pngScale = scaleIdx >= 0 ? Math.max(2, Math.min(16, Number(args[scaleIdx + 1]) || 4)) : 4;

const t0 = performance.now();
const { world, debug } = generateWorldWithDebug({ seed, size });
const elapsed = performance.now() - t0;
const map = decodeMap(world.map);
const W = map.width;
const H = map.height;

const TERRAIN_CH = ['.', ',', ':', "'", '"', ';', '`', '~'];
const OBST_CH = ['', 'T', '^', 'o'];

function monsterTier(m: MonsterObj): number {
  const v = creatureValue(getCreature(m.creature)) * m.count;
  return v < 3500 ? 1 : v < 7000 ? 2 : v < 14000 ? 3 : v < 37000 ? 4 : 5;
}

function objectChars(o: WorldObject): [string, string] {
  switch (o.kind) {
    case 'town': return (o as TownObj).startSite ? ['S', 's'] : ['N', 'n'];
    case 'mine': return ['M', 'm'];
    case 'dwelling': return ['D', 'd'];
    case 'resource': return ['$', '$'];
    case 'chest': return ['C', 'C'];
    case 'artifact': return ['A', 'A'];
    case 'shrine': return ['Y', 'Y'];
    case 'statue': return ['U', 'U'];
    case 'well': return ['W', 'W'];
    case 'portal': return ['P', 'P'];
    case 'monster': return [String(monsterTier(o)), ''];
  }
}

const grid: string[] = new Array(W * H);
for (let i = 0; i < W * H; i++) {
  if (flags.has('--zones')) {
    grid[i] = String.fromCharCode(48 + (debug.zoneOf[i] % 75));
  } else {
    grid[i] = TERRAIN_CH[map.terrain[i]] ?? '?';
  }
  if (map.obstacles[i]) grid[i] = OBST_CH[map.obstacles[i]];
  else if (map.roads[i]) grid[i] = '#';
}
for (const o of world.objects) {
  const [visit, foot] = objectChars(o);
  grid[o.y * W + o.x] = visit;
  for (const [dx, dy] of OBJECT_FOOTPRINTS[o.kind]) grid[(o.y + dy) * W + o.x + dx] = foot;
}

if (!flags.has('--no-map')) {
  const color = flags.has('--color');
  const BG: Record<string, number> = { '.': 70, ',': 137, ':': 179, "'": 255, '"': 58, ';': 144, '`': 52, '~': 25 };
  const lines: string[] = [];
  for (let y = 0; y < H; y++) {
    let line = '';
    for (let x = 0; x < W; x++) {
      const ch = grid[y * W + x];
      if (color) {
        const bg = BG[TERRAIN_CH[map.terrain[y * W + x]]] ?? 0;
        line += `\x1b[48;5;${bg}m${ch === TERRAIN_CH[map.terrain[y * W + x]] ? ' ' : ch}\x1b[0m`;
      } else line += ch;
    }
    lines.push(line);
  }
  console.log(lines.join('\n'));
}

// ----- Statistics -----
const byKind = new Map<string, number>();
for (const o of world.objects) byKind.set(o.kind, (byKind.get(o.kind) ?? 0) + 1);
const terrainCount = new Array(8).fill(0);
const obstCount = new Array(4).fill(0);
let roadTiles = 0;
for (let i = 0; i < W * H; i++) {
  terrainCount[map.terrain[i]]++;
  obstCount[map.obstacles[i]]++;
  roadTiles += map.roads[i];
}
const pct = (v: number): string => `${((100 * v) / (W * H)).toFixed(1)}%`;
console.log(`\n${world.map.name} — seed ${seed}, ${W}x${H}, generated in ${elapsed.toFixed(0)} ms (layout attempts: ${debug.attempts})`);
console.log('timings:', JSON.stringify(debug.timings));
console.log(`terrain: ${['grass', 'dirt', 'sand', 'snow', 'swamp', 'rough', 'lava', 'water'].map((t, i) => `${t} ${pct(terrainCount[i])}`).join(', ')}`);
console.log(`obstacles: forest ${pct(obstCount[1])}, mountain ${pct(obstCount[2])}, rocks ${pct(obstCount[3])}; roads ${pct(roadTiles)}`);
const roles = new Map<string, number>();
for (const z of debug.zones) roles.set(`${z.role}${z.role === 'neutral' ? `/L${z.level}` : ''}`, (roles.get(`${z.role}${z.role === 'neutral' ? `/L${z.level}` : ''}`) ?? 0) + 1);
console.log(`zones: ${debug.zones.length} (${[...roles].map(([k, v]) => `${k} ${v}`).join(', ')}); areas ${Math.min(...debug.zones.map((z) => z.area))}..${Math.max(...debug.zones.map((z) => z.area))}`);
console.log(`passes: ${debug.passes.length} (forced ${debug.passes.filter((p) => p.forced).length}); unguarded border crossings (leaks): ${debug.leaks}`);
console.log(`objects: ${world.objects.length} — ${[...byKind].sort().map(([k, v]) => `${k} ${v}`).join(', ')}`);
const starts = world.startTownIds.map((id) => world.objects.find((o) => o.id === id) as TownObj);
console.log(`start sites: ${starts.length}: ${starts.map((s) => `${s.name}@${s.x},${s.y}`).join(' ')}`);
const neutralTowns = world.objects.filter((o): o is TownObj => o.kind === 'town' && !o.startSite);
console.log(`neutral towns: ${neutralTowns.map((t) => `${t.name}(${t.faction}, garrison ${armyValue(t.garrison)})`).join(', ')}`);
const monsters = world.objects.filter((o): o is MonsterObj => o.kind === 'monster');
const tiers = [0, 0, 0, 0, 0, 0];
for (const m of monsters) tiers[monsterTier(m)]++;
const counts = monsters.map((m) => m.count);
console.log(`monsters: ${monsters.length} by strength class 1..5: ${tiers.slice(1).join('/')}, counts ${Math.min(...counts)}..${Math.max(...counts)}`);
const problems = validateWorld(world);
console.log(problems.length === 0 ? 'validation: OK' : `validation: ${problems.length} problems\n  ${problems.slice(0, 25).join('\n  ')}`);

// ----- PNG export -----
if (pngPath) {
  const S = pngScale;
  const TERRAIN_RGB: [number, number, number][] = [
    [86, 146, 62], [140, 108, 70], [222, 198, 128], [232, 238, 242], [76, 96, 66], [156, 140, 106], [92, 40, 34], [46, 92, 160],
  ];
  const img = new Uint8Array(W * S * H * S * 4);
  const put = (px: number, py: number, rgb: [number, number, number]): void => {
    const o = (py * W * S + px) * 4;
    img[o] = rgb[0];
    img[o + 1] = rgb[1];
    img[o + 2] = rgb[2];
    img[o + 3] = 255;
  };
  const fillTile = (x: number, y: number, rgb: [number, number, number], inset = 0): void => {
    for (let py = inset; py < S - inset; py++) for (let px = inset; px < S - inset; px++) put(x * S + px, y * S + py, rgb);
  };
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      const i = y * W + x;
      const base = TERRAIN_RGB[map.terrain[i]];
      fillTile(x, y, base);
      if (map.roads[i]) fillTile(x, y, [214, 190, 140], 1);
      const ob = map.obstacles[i];
      if (ob === 1) fillTile(x, y, [28, 72, 30], 0);
      else if (ob === 2) fillTile(x, y, [104, 92, 84], 0);
      else if (ob === 3) fillTile(x, y, [130, 130, 130], 1);
    }
  }
  const OBJ_RGB: Record<string, [number, number, number]> = {
    town: [255, 255, 255], mine: [255, 200, 0], dwelling: [170, 90, 220], resource: [0, 230, 230], chest: [255, 240, 80],
    artifact: [255, 60, 255], shrine: [80, 140, 255], statue: [200, 200, 200], well: [100, 220, 255], portal: [255, 0, 180],
  };
  const MON_RGB: [number, number, number][] = [[0, 0, 0], [255, 170, 170], [255, 120, 100], [235, 60, 40], [180, 0, 0], [90, 0, 0]];
  for (const o of world.objects) {
    if (o.kind === 'monster') {
      fillTile(o.x, o.y, MON_RGB[monsterTier(o)], 0);
      continue;
    }
    const rgb = o.kind === 'town' && !(o as TownObj).startSite ? [255, 150, 40] as [number, number, number] : OBJ_RGB[o.kind];
    for (const [dx, dy] of OBJECT_FOOTPRINTS[o.kind]) fillTile(o.x + dx, o.y + dy, [Math.round(rgb[0] * 0.7), Math.round(rgb[1] * 0.7), Math.round(rgb[2] * 0.7)]);
    fillTile(o.x, o.y, rgb);
  }
  writeFileSync(pngPath, encodePng(W * S, H * S, img));
  console.log(`wrote ${pngPath}`);
}

function encodePng(width: number, height: number, rgba: Uint8Array): Buffer {
  const raw = Buffer.alloc((width * 4 + 1) * height);
  for (let y = 0; y < height; y++) {
    raw[y * (width * 4 + 1)] = 0;
    Buffer.from(rgba.buffer, rgba.byteOffset + y * width * 4, width * 4).copy(raw, y * (width * 4 + 1) + 1);
  }
  const chunk = (type: string, data: Buffer): Buffer => {
    const len = Buffer.alloc(4);
    len.writeUInt32BE(data.length);
    const td = Buffer.concat([Buffer.from(type, 'ascii'), data]);
    const crc = Buffer.alloc(4);
    crc.writeUInt32BE(crc32(td));
    return Buffer.concat([len, td, crc]);
  };
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(width, 0);
  ihdr.writeUInt32BE(height, 4);
  ihdr[8] = 8;
  ihdr[9] = 6;
  return Buffer.concat([
    Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]),
    chunk('IHDR', ihdr),
    chunk('IDAT', deflateSync(raw)),
    chunk('IEND', Buffer.alloc(0)),
  ]);
}

function crc32(buf: Buffer): number {
  let c = ~0;
  for (let i = 0; i < buf.length; i++) {
    c ^= buf[i];
    for (let k = 0; k < 8; k++) c = c & 1 ? (c >>> 1) ^ 0xedb88320 : c >>> 1;
  }
  return ~c >>> 0;
}
