// WebSocket client (CONTRACT FILE). Auto-reconnects and resumes the session with the stored token.
import { WS_PATH, type C2S, type S2C } from '../shared/protocol';
import type { Store } from './store';

export class Net {
  private ws: WebSocket | null = null;
  private queue: C2S[] = [];
  private retry = 0;
  private pingTimer: ReturnType<typeof setInterval> | null = null;
  private closedByUser = false;
  /** Optional raw message hook (debugging / tests). */
  onMessage: ((msg: S2C) => void) | null = null;

  constructor(private store: Store) {}

  url(): string {
    const proto = location.protocol === 'https:' ? 'wss:' : 'ws:';
    return `${proto}//${location.host}${WS_PATH}`;
  }

  connect(): void {
    this.closedByUser = false;
    const ws = new WebSocket(this.url());
    this.ws = ws;
    ws.onopen = () => {
      this.retry = 0;
      this.store.setConnected(true);
      if (this.store.token) this.rawSend({ t: 'resume', token: this.store.token });
      const pending = this.queue;
      this.queue = [];
      for (const m of pending) this.rawSend(m);
      if (this.pingTimer) clearInterval(this.pingTimer);
      this.pingTimer = setInterval(() => this.send({ t: 'ping', ts: Date.now() }), 20_000);
    };
    ws.onmessage = (ev) => {
      let msg: S2C;
      try {
        msg = JSON.parse(String(ev.data));
      } catch {
        return;
      }
      this.onMessage?.(msg);
      this.store.apply(msg);
    };
    ws.onclose = () => {
      this.store.setConnected(false);
      if (this.pingTimer) clearInterval(this.pingTimer);
      this.pingTimer = null;
      this.ws = null;
      if (this.closedByUser) return;
      const delay = Math.min(10_000, 500 * 2 ** this.retry++);
      setTimeout(() => this.connect(), delay);
    };
    ws.onerror = () => {
      /* onclose follows */
    };
  }

  close(): void {
    this.closedByUser = true;
    this.ws?.close();
  }

  /** Send a message; queued until the socket is open. Auth messages are never queued twice. */
  send(msg: C2S): void {
    if (this.ws && this.ws.readyState === WebSocket.OPEN) this.rawSend(msg);
    else if (msg.t !== 'ping' && msg.t !== 'resume') this.queue.push(msg);
  }

  private rawSend(msg: C2S): void {
    this.ws?.send(JSON.stringify(msg));
  }
}
