// STUB (agent "ui-core" replaces the implementation; keep the exported API).
import type { UIBridge } from '../bridge';
import type { Net } from '../net';
import type { Store } from '../store';

export function mountHud(store: Store, net: Net, bridge: UIBridge): void {
  void net; void bridge;
  const top = document.getElementById('top-bar')!;
  const render = () => { top.textContent = store.me ? `Gold ${store.me.resources.gold}  Day ${store.time?.day ?? '?'}` : ''; };
  store.on('you', render);
  store.on('time', render);
  render();
}
