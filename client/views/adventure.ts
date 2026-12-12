// STUB (agent "client-adventure" replaces the implementation; keep the exported API).
import type { UIBridge } from '../bridge';
import type { Net } from '../net';
import type { Store } from '../store';

export class AdventureView {
  constructor(readonly canvas: HTMLCanvasElement, readonly store: Store, readonly net: Net, readonly bridge: UIBridge) {
    bridge.centerMap = (x, y) => this.centerOn(x, y);
  }
  centerOn(_x: number, _y: number): void {}
  destroy(): void {}
}
