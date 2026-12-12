// STUB (art agent replaces the implementation; keep the exported API).
import type { PlayerColor } from '../../shared/constants';
import type { WorldObject } from '../../shared/types';

/** Draw a map object. (px,py) = top-left pixel of the object's VISIT tile; tile = tile size in px; t = time in seconds.
 *  The sprite may extend over its footprint tiles (left/up, see OBJECT_FOOTPRINTS) and above. */
export function drawMapObject(ctx: CanvasRenderingContext2D, obj: WorldObject, px: number, py: number, tile: number, t: number, ownerColor: PlayerColor | null): void {
  void t;
  ctx.fillStyle = ownerColor ? ownerColor.main : '#999';
  ctx.fillRect(px + tile * 0.2, py + tile * 0.2, tile * 0.6, tile * 0.6);
  ctx.fillStyle = '#fff';
  ctx.font = `${Math.floor(tile * 0.3)}px serif`;
  ctx.fillText(obj.kind[0].toUpperCase(), px + tile * 0.4, py + tile * 0.6);
}
