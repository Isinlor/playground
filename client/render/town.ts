// STUB (art agent replaces the implementation; keep the exported API).
import type { BuildingId, FactionId, TownObj } from '../../shared/types';

/** Town screen panorama showing every built building in the faction's style. */
export function townPanorama(town: TownObj, width: number, height: number): HTMLCanvasElement {
  const c = document.createElement('canvas');
  c.width = width;
  c.height = height;
  const ctx = c.getContext('2d')!;
  ctx.fillStyle = '#7fb0e0';
  ctx.fillRect(0, 0, width, height);
  ctx.fillStyle = '#4f8a3a';
  ctx.fillRect(0, height * 0.7, width, height * 0.3);
  ctx.fillStyle = '#ccc';
  town.buildings.forEach((_, i) => ctx.fillRect(20 + i * 40, height * 0.45, 30, height * 0.25));
  return c;
}

/** Square icon for a building (used in the build menu). */
export function buildingIcon(faction: FactionId, building: BuildingId, size: number): HTMLCanvasElement {
  void faction; void building;
  const c = document.createElement('canvas');
  c.width = c.height = size;
  const ctx = c.getContext('2d')!;
  ctx.fillStyle = '#8a7a6a';
  ctx.fillRect(size * 0.2, size * 0.3, size * 0.6, size * 0.6);
  return c;
}
