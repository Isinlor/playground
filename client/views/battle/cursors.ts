// Procedural CSS cursors for the battle view (agent: client-battle): boots (move), wing (fly), sword in
// six strike directions (melee), bow (shoot) and a cracked bow (long-range half damage), a spark (spell),
// a no-entry sign (blocked) and a gold seal (inspect). Each is painted once on a 32x32 canvas and cached
// as a data-URL cursor string.
import { directionAngle } from './layout';

export type CursorKind = 'move' | 'fly' | 'melee' | 'shoot' | 'shootFar' | 'spell' | 'blocked' | 'info' | 'wait' | 'default';

const SIZE = 32;
const cache = new Map<string, string>();

type C = CanvasRenderingContext2D;

function canvas(draw: (ctx: C) => void): HTMLCanvasElement {
  const c = document.createElement('canvas');
  c.width = c.height = SIZE;
  const ctx = c.getContext('2d')!;
  ctx.lineJoin = 'round';
  ctx.lineCap = 'round';
  draw(ctx);
  return c;
}

/** Strokes the current path dark and wide, then fills it: readable on any terrain. */
function solid(ctx: C, fill: string | CanvasGradient, outline = '#1a0f06', w = 2.4): void {
  ctx.strokeStyle = outline;
  ctx.lineWidth = w;
  ctx.stroke();
  ctx.fillStyle = fill;
  ctx.fill();
}

function drawBoot(ctx: C): void {
  ctx.save();
  ctx.translate(16, 16);
  ctx.rotate(-0.12);
  ctx.translate(-16, -16);
  ctx.beginPath();
  ctx.moveTo(11, 4);
  ctx.lineTo(20, 4);
  ctx.lineTo(20.5, 18);
  ctx.quadraticCurveTo(21, 20.5, 24, 21.5);
  ctx.lineTo(28, 23);
  ctx.quadraticCurveTo(30, 24, 29.5, 27);
  ctx.lineTo(29, 28);
  ctx.lineTo(9, 28);
  ctx.quadraticCurveTo(8, 22, 10, 17);
  ctx.closePath();
  const g = ctx.createLinearGradient(8, 4, 26, 28);
  g.addColorStop(0, '#b07a44');
  g.addColorStop(0.55, '#7a4b24');
  g.addColorStop(1, '#4a2a12');
  solid(ctx, g);
  // cuff
  ctx.beginPath();
  ctx.rect(10, 3.5, 11, 4);
  solid(ctx, '#d8b06a', '#3a2410', 1.6);
  // sole
  ctx.beginPath();
  ctx.moveTo(9, 26.5);
  ctx.lineTo(29.5, 26.5);
  ctx.lineTo(29, 29);
  ctx.lineTo(9, 29);
  ctx.closePath();
  solid(ctx, '#2e1a0c', '#140a04', 1.2);
  // buckle strap
  ctx.fillStyle = '#e8c547';
  ctx.strokeStyle = '#5a3f10';
  ctx.lineWidth = 1;
  ctx.beginPath();
  ctx.rect(13, 15, 5, 3.4);
  ctx.fill();
  ctx.stroke();
  // highlight
  ctx.strokeStyle = 'rgba(255,230,180,0.55)';
  ctx.lineWidth = 1.2;
  ctx.beginPath();
  ctx.moveTo(12.5, 9);
  ctx.lineTo(12, 22);
  ctx.stroke();
  ctx.restore();
}

function drawWing(ctx: C): void {
  ctx.save();
  ctx.beginPath();
  ctx.moveTo(6, 25);
  ctx.bezierCurveTo(6, 13, 14, 5, 28, 4);
  ctx.bezierCurveTo(26, 8, 27, 10, 24, 12);
  ctx.bezierCurveTo(25, 14, 24, 16, 21, 17);
  ctx.bezierCurveTo(22, 19, 20, 21, 17, 21.5);
  ctx.bezierCurveTo(17, 24, 13, 26, 6, 25);
  ctx.closePath();
  const g = ctx.createLinearGradient(6, 4, 26, 26);
  g.addColorStop(0, '#ffffff');
  g.addColorStop(0.6, '#e4ecf6');
  g.addColorStop(1, '#a9b8cc');
  solid(ctx, g, '#22303f');
  ctx.strokeStyle = 'rgba(80,100,130,0.8)';
  ctx.lineWidth = 1;
  ctx.beginPath();
  ctx.moveTo(8, 23);
  ctx.quadraticCurveTo(15, 14, 26, 6);
  ctx.moveTo(12, 21);
  ctx.lineTo(22, 13);
  ctx.moveTo(10, 23.5);
  ctx.lineTo(18, 19);
  ctx.stroke();
  ctx.restore();
}

/** Sword pointing along `angle` (screen radians), centered. */
function drawSword(ctx: C, angle: number): void {
  ctx.save();
  ctx.translate(16, 16);
  ctx.rotate(angle);
  // blade along +x
  ctx.beginPath();
  ctx.moveTo(14, 0);
  ctx.lineTo(9, -2.6);
  ctx.lineTo(-5, -2.6);
  ctx.lineTo(-5, 2.6);
  ctx.lineTo(9, 2.6);
  ctx.closePath();
  const g = ctx.createLinearGradient(0, -3, 0, 3);
  g.addColorStop(0, '#ffffff');
  g.addColorStop(0.45, '#cfd8e2');
  g.addColorStop(1, '#7c8896');
  solid(ctx, g, '#141c26', 2.2);
  ctx.strokeStyle = 'rgba(90,100,115,0.9)';
  ctx.lineWidth = 0.8;
  ctx.beginPath();
  ctx.moveTo(-4, 0);
  ctx.lineTo(10, 0);
  ctx.stroke();
  // crossguard
  ctx.beginPath();
  ctx.rect(-7.5, -7, 3, 14);
  solid(ctx, '#e8c547', '#3a2a08', 1.8);
  // grip
  ctx.beginPath();
  ctx.rect(-13, -1.8, 5.5, 3.6);
  solid(ctx, '#6b3a1e', '#24120a', 1.6);
  // pommel
  ctx.beginPath();
  ctx.arc(-14.2, 0, 2.3, 0, Math.PI * 2);
  solid(ctx, '#f3d98b', '#3a2a08', 1.4);
  ctx.restore();
}

function drawBow(ctx: C, broken: boolean): void {
  ctx.save();
  ctx.translate(16, 16);
  ctx.rotate(-Math.PI / 4);
  // limbs
  ctx.beginPath();
  ctx.moveTo(-3, -13);
  ctx.quadraticCurveTo(9, 0, -3, 13);
  ctx.strokeStyle = '#1a0f06';
  ctx.lineWidth = 5;
  ctx.stroke();
  ctx.strokeStyle = '#a5743c';
  ctx.lineWidth = 2.8;
  ctx.stroke();
  ctx.strokeStyle = 'rgba(255,225,170,0.7)';
  ctx.lineWidth = 0.9;
  ctx.stroke();
  // string
  ctx.beginPath();
  ctx.moveTo(-3, -13);
  ctx.lineTo(-7, 0);
  ctx.lineTo(-3, 13);
  ctx.strokeStyle = '#f2ead8';
  ctx.lineWidth = 1;
  ctx.stroke();
  // arrow
  ctx.beginPath();
  ctx.moveTo(-8, 0);
  ctx.lineTo(10, 0);
  ctx.strokeStyle = '#1a0f06';
  ctx.lineWidth = 3.4;
  ctx.stroke();
  ctx.strokeStyle = '#7a5530';
  ctx.lineWidth = 1.6;
  ctx.stroke();
  ctx.beginPath();
  ctx.moveTo(14.5, 0);
  ctx.lineTo(9, -3.4);
  ctx.lineTo(9, 3.4);
  ctx.closePath();
  solid(ctx, '#dfe6ee', '#1a0f06', 1.6);
  ctx.fillStyle = '#c0392b';
  ctx.beginPath();
  ctx.moveTo(-9, 0);
  ctx.lineTo(-6, -3);
  ctx.lineTo(-4, -3);
  ctx.lineTo(-6, 0);
  ctx.lineTo(-4, 3);
  ctx.lineTo(-6, 3);
  ctx.closePath();
  ctx.fill();
  ctx.restore();
  if (broken) {
    // a red crack across: long-range shots deal half damage
    ctx.beginPath();
    ctx.moveTo(19, 5);
    ctx.lineTo(16, 12);
    ctx.lineTo(20, 14);
    ctx.lineTo(15, 23);
    ctx.strokeStyle = '#1a0603';
    ctx.lineWidth = 4;
    ctx.stroke();
    ctx.strokeStyle = '#ff5a3c';
    ctx.lineWidth = 2;
    ctx.stroke();
  }
}

function drawSpark(ctx: C): void {
  ctx.save();
  ctx.translate(16, 16);
  const glow = ctx.createRadialGradient(0, 0, 0, 0, 0, 15);
  glow.addColorStop(0, 'rgba(255,240,190,0.9)');
  glow.addColorStop(0.4, 'rgba(190,140,255,0.45)');
  glow.addColorStop(1, 'rgba(140,90,255,0)');
  ctx.fillStyle = glow;
  ctx.fillRect(-16, -16, 32, 32);
  ctx.beginPath();
  for (let i = 0; i < 8; i++) {
    const r = i % 2 === 0 ? 12 : 3.6;
    const a = (i * Math.PI) / 4 - Math.PI / 2;
    if (i === 0) ctx.moveTo(Math.cos(a) * r, Math.sin(a) * r);
    else ctx.lineTo(Math.cos(a) * r, Math.sin(a) * r);
  }
  ctx.closePath();
  const g = ctx.createRadialGradient(0, 0, 0, 0, 0, 12);
  g.addColorStop(0, '#ffffff');
  g.addColorStop(0.5, '#ffe9a6');
  g.addColorStop(1, '#c9a24a');
  solid(ctx, g, '#2a1650', 2);
  ctx.restore();
}

function drawBlocked(ctx: C): void {
  ctx.save();
  ctx.translate(16, 16);
  ctx.beginPath();
  ctx.arc(0, 0, 11, 0, Math.PI * 2);
  ctx.strokeStyle = '#1a0603';
  ctx.lineWidth = 6.5;
  ctx.stroke();
  ctx.strokeStyle = '#e0412c';
  ctx.lineWidth = 3.6;
  ctx.stroke();
  ctx.beginPath();
  ctx.moveTo(-7.6, 7.6);
  ctx.lineTo(7.6, -7.6);
  ctx.strokeStyle = '#1a0603';
  ctx.lineWidth = 6.5;
  ctx.stroke();
  ctx.strokeStyle = '#e0412c';
  ctx.lineWidth = 3.6;
  ctx.stroke();
  ctx.restore();
}

function drawInfo(ctx: C): void {
  ctx.save();
  ctx.translate(16, 16);
  ctx.beginPath();
  ctx.arc(0, 0, 11.5, 0, Math.PI * 2);
  const g = ctx.createRadialGradient(-4, -4, 1, 0, 0, 12);
  g.addColorStop(0, '#fff2c0');
  g.addColorStop(0.6, '#d9b04e');
  g.addColorStop(1, '#8a6420');
  solid(ctx, g, '#2a1a06', 2.2);
  ctx.fillStyle = '#3a2410';
  ctx.font = 'bold 17px Georgia, serif';
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.fillText('?', 0, 1);
  ctx.restore();
}

function drawHourglass(ctx: C): void {
  ctx.save();
  ctx.translate(16, 16);
  ctx.beginPath();
  ctx.moveTo(-8, -12);
  ctx.lineTo(8, -12);
  ctx.lineTo(1.5, 0);
  ctx.lineTo(8, 12);
  ctx.lineTo(-8, 12);
  ctx.lineTo(-1.5, 0);
  ctx.closePath();
  solid(ctx, 'rgba(230,240,255,0.85)', '#2a1a06', 2.2);
  ctx.fillStyle = '#e0b24a';
  ctx.beginPath();
  ctx.moveTo(-5, 10);
  ctx.lineTo(5, 10);
  ctx.lineTo(0, 4);
  ctx.closePath();
  ctx.fill();
  ctx.beginPath();
  ctx.rect(-10, -14, 20, 3);
  ctx.rect(-10, 11, 20, 3);
  solid(ctx, '#7a4b24', '#2a1a06', 1.4);
  ctx.restore();
}

function url(key: string, draw: (ctx: C) => void, hx = 16, hy = 16, fallback = 'pointer'): string {
  let s = cache.get(key);
  if (!s) {
    try {
      s = `url("${canvas(draw).toDataURL('image/png')}") ${hx} ${hy}, ${fallback}`;
    } catch {
      s = fallback;
    }
    cache.set(key, s);
  }
  return s;
}

/** CSS cursor value for an intent. `dir` = strike direction (0..5) for melee. */
export function cursorFor(kind: CursorKind, dir = 0): string {
  switch (kind) {
    case 'move': return url('move', drawBoot);
    case 'fly': return url('fly', drawWing);
    case 'melee': return url(`melee${dir}`, (ctx) => drawSword(ctx, directionAngle(dir)), 16, 16, 'crosshair');
    case 'shoot': return url('shoot', (ctx) => drawBow(ctx, false), 16, 16, 'crosshair');
    case 'shootFar': return url('shootFar', (ctx) => drawBow(ctx, true), 16, 16, 'crosshair');
    case 'spell': return url('spell', drawSpark, 16, 16, 'crosshair');
    case 'blocked': return url('blocked', drawBlocked, 16, 16, 'not-allowed');
    case 'info': return url('info', drawInfo, 16, 16, 'help');
    case 'wait': return url('wait', drawHourglass, 16, 16, 'wait');
    default: return 'default';
  }
}
