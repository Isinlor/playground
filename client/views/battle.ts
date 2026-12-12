// STUB (agent "client-battle" replaces the implementation; keep the exported API).
import type { UIBridge } from '../bridge';
import type { Net } from '../net';
import type { Store } from '../store';

export class BattleView {
  constructor(readonly root: HTMLElement, readonly store: Store, readonly net: Net, readonly bridge: UIBridge) {}
  destroy(): void {}
}
