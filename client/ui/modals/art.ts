// Procedural decorations for the dialogs (owner: agent "ui-modals"). Painted once, cached.
import { makeCanvas, shade } from '../../render/paint';

const cache = new Map<string, HTMLCanvasElement>();

/** Outline of the standing figure (authored in a 260x320 space). */
function figurePath(ctx: CanvasRenderingContext2D): void {
  ctx.beginPath();
  // head
  ctx.moveTo(130, 14);
  ctx.bezierCurveTo(150, 14, 156, 30, 155, 44);
  ctx.bezierCurveTo(154, 58, 145, 66, 138, 69);
  ctx.lineTo(140, 78);
  // right shoulder & arm (viewer's right)
  ctx.bezierCurveTo(162, 80, 182, 84, 188, 100);
  ctx.bezierCurveTo(196, 124, 204, 150, 210, 176);
  ctx.bezierCurveTo(212, 186, 204, 192, 198, 186);
  ctx.bezierCurveTo(190, 166, 182, 142, 174, 124);
  ctx.lineTo(170, 186);
  // right leg
  ctx.bezierCurveTo(172, 220, 168, 258, 166, 282);
  ctx.bezierCurveTo(176, 286, 178, 296, 166, 296);
  ctx.lineTo(140, 296);
  ctx.bezierCurveTo(138, 260, 136, 228, 131, 200);
  // left leg
  ctx.bezierCurveTo(126, 228, 122, 260, 120, 296);
  ctx.lineTo(94, 296);
  ctx.bezierCurveTo(82, 296, 84, 286, 94, 282);
  ctx.bezierCurveTo(92, 258, 88, 220, 90, 186);
  ctx.lineTo(86, 124);
  // left arm
  ctx.bezierCurveTo(78, 142, 70, 166, 62, 186);
  ctx.bezierCurveTo(56, 192, 48, 186, 50, 176);
  ctx.bezierCurveTo(56, 150, 64, 124, 72, 100);
  ctx.bezierCurveTo(78, 84, 98, 80, 120, 78);
  ctx.lineTo(122, 69);
  ctx.bezierCurveTo(115, 66, 106, 58, 105, 44);
  ctx.bezierCurveTo(104, 30, 110, 14, 130, 14);
  ctx.closePath();
}


/**
 * Paper-doll silhouette for the hero equipment panel: a cloaked, armored figure on a carved pedestal,
 * lit from the top-left, in muted bronze tones. `w`×`h` device pixels (authored in a 260×320 space).
 */
export function dollSilhouette(w: number, h: number, tint = '#8a6a3a'): HTMLCanvasElement {
  const key = `doll|${w}|${h}|${tint}`;
  const hit = cache.get(key);
  if (hit) return hit;
  const [c, ctx] = makeCanvas(w, h);
  ctx.scale(w / 260, h / 320);
  // halo behind the figure
  const halo = ctx.createRadialGradient(118, 120, 10, 130, 150, 170);
  halo.addColorStop(0, 'rgba(255,226,150,0.22)');
  halo.addColorStop(0.55, 'rgba(201,162,74,0.08)');
  halo.addColorStop(1, 'rgba(0,0,0,0)');
  ctx.fillStyle = halo;
  ctx.fillRect(0, 0, 260, 320);
  // pedestal
  ctx.beginPath();
  ctx.ellipse(130, 300, 92, 14, 0, 0, Math.PI * 2);
  const ped = ctx.createLinearGradient(0, 286, 0, 314);
  ped.addColorStop(0, shade(tint, -0.35));
  ped.addColorStop(1, shade(tint, -0.75));
  ctx.fillStyle = ped;
  ctx.fill();
  ctx.strokeStyle = 'rgba(243,217,139,0.35)';
  ctx.lineWidth = 1.2;
  ctx.stroke();
  // cloak (behind)
  ctx.beginPath();
  ctx.moveTo(86, 84);
  ctx.bezierCurveTo(60, 150, 58, 230, 70, 292);
  ctx.lineTo(190, 292);
  ctx.bezierCurveTo(202, 230, 200, 150, 174, 84);
  ctx.closePath();
  const cloak = ctx.createLinearGradient(60, 80, 200, 300);
  cloak.addColorStop(0, shade(tint, -0.45));
  cloak.addColorStop(1, shade(tint, -0.82));
  ctx.fillStyle = cloak;
  ctx.fill();
  // body
  figurePath(ctx);
  const body = ctx.createLinearGradient(70, 20, 200, 300);
  body.addColorStop(0, shade(tint, -0.2));
  body.addColorStop(0.45, shade(tint, -0.5));
  body.addColorStop(1, shade(tint, -0.78));
  ctx.fillStyle = body;
  ctx.fill();
  // rim light from the top-left
  ctx.save();
  ctx.clip();
  const rim = ctx.createLinearGradient(40, 0, 150, 120);
  rim.addColorStop(0, 'rgba(255,236,180,0.32)');
  rim.addColorStop(1, 'rgba(255,236,180,0)');
  ctx.fillStyle = rim;
  ctx.fillRect(0, 0, 260, 320);
  // belt and plate seams
  ctx.strokeStyle = 'rgba(243,217,139,0.28)';
  ctx.lineWidth = 2;
  ctx.beginPath();
  ctx.moveTo(90, 182);
  ctx.quadraticCurveTo(130, 192, 170, 182);
  ctx.moveTo(100, 110);
  ctx.quadraticCurveTo(130, 120, 160, 110);
  ctx.stroke();
  ctx.restore();
  figurePath(ctx);
  ctx.strokeStyle = shade(tint, -0.85);
  ctx.lineWidth = 2;
  ctx.stroke();
  ctx.strokeStyle = 'rgba(243,217,139,0.4)';
  ctx.lineWidth = 0.8;
  ctx.stroke();
  cache.set(key, c);
  return c;
}
