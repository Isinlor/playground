// Body-plan dispatcher: picks the painter for a creature and describes its bounds and shadow.
// Agent: battle-art.
import type { CreatureDef } from '../../../shared/types';
import { ell, type P, type Pose } from './kit';
import { paintHumanoid } from './humanoid';
import { paintMounted } from './mounts';
import { paintBeast } from './beast';
import { paintDragon } from './dragon';
import { paintSpirit } from './spirit';
import { paintPlant, paintTree } from './tree';
import { paintBrute, paintGolem } from './giants';

export function paintBody(P: P): void {
  const a = P.art;
  switch (a.body) {
    case 'humanoid':
      if (a.mount === 'none') paintHumanoid(P);
      else paintMounted(P);
      return;
    case 'beast': return paintBeast(P);
    case 'dragon': return paintDragon(P);
    case 'spirit': return paintSpirit(P);
    case 'tree': return paintTree(P);
    case 'plant': return paintPlant(P);
    case 'golem': return paintGolem(P);
    case 'brute': return paintBrute(P);
    default:
      placeholder(P);
  }
}

function placeholder(P: P): void {
  ell(P, 0, -45, 25, 40, P.art.primary);
}

/** Local-unit bounding box generous enough for every pose of the body plan. */
export function bodyBox(def: CreatureDef): { x0: number; x1: number; y0: number; y1: number } {
  const a = def.art;
  if (a.body === 'dragon') return { x0: -215, x1: 215, y0: -205, y1: 45 };
  if (a.mount !== 'none') return { x0: -150, x1: 205, y0: -200, y1: 40 };
  switch (a.body) {
    case 'humanoid': return { x0: -120, x1: 140, y0: -175, y1: 40 };
    case 'beast': return { x0: -130, x1: 150, y0: -150, y1: 40 };
    case 'spirit': return { x0: -130, x1: 150, y0: -185, y1: 40 };
    default: return { x0: -150, x1: 170, y0: -190, y1: 40 };
  }
}

export interface ShadowSpec { rx: number; ry: number; dx: number; alpha: number; }

/** Ground shadow in local units (rx/ry radii, dx offset in facing direction). */
export function shadowSpec(def: CreatureDef, pose: Pose, poseT: number, t: number): ShadowSpec {
  const a = def.art;
  const dead = pose === 'dead' ? Math.min(1, poseT * 1.4) : 0;
  let s: ShadowSpec;
  if (a.mount === 'horse' || a.mount === 'elk') s = { rx: 46, ry: 11, dx: 2, alpha: 0.9 };
  else if (a.mount === 'hawk') s = { rx: 34, ry: 8, dx: 0, alpha: 0.55 };
  else switch (a.body) {
    case 'dragon': s = { rx: 70, ry: 14, dx: 0, alpha: 0.6 }; break;
    case 'beast': s = { rx: 42, ry: 10, dx: 2, alpha: 0.85 }; break;
    case 'spirit': s = { rx: 20 + Math.sin(t * 2.6) * 2, ry: 6, dx: 0, alpha: 0.4 }; break;
    case 'tree': s = { rx: 40, ry: 11, dx: 0, alpha: 0.9 }; break;
    case 'golem': s = { rx: 36, ry: 10, dx: 0, alpha: 0.9 }; break;
    case 'brute': s = { rx: 34, ry: 9, dx: 2, alpha: 0.9 }; break;
    case 'plant': s = { rx: 30, ry: 8, dx: 0, alpha: 0.85 }; break;
    default: s = { rx: 22, ry: 6.5, dx: 1, alpha: 0.85 };
  }
  if (dead > 0) {
    s = { ...s, rx: s.rx * (1 + dead * 0.6), ry: s.ry * (1 + dead * 0.1), alpha: s.alpha * (1 - dead * 0.25) };
  }
  return s;
}
