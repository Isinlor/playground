// STUB (agent "ui-modals" replaces the implementation; keep the exported API).
import type { UIBridge } from '../bridge';
import type { Net } from '../net';
import type { Store } from '../store';

export function installModals(store: Store, net: Net, bridge: UIBridge): void {
  void store; void net;
  bridge.toast = (text: string) => console.log('[toast]', text);
}
