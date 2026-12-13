// =============================================================================
// client/ui/modals/manager.ts — stacked modal dialogs in #modal-root (owner: agent "ui-modals").
//
// Every dialog is a `.modal-layer` (dim `.modal-backdrop` + `section.modal[role=dialog]`) appended to
// #modal-root, so later dialogs stack above earlier ones. Esc closes the top dialog (or the info popup),
// Tab is trapped inside the top dialog, and focus returns to where it was when a dialog closes.
//
// Dialogs re-render while open: a spec lists the store events it cares about and an optional cheap
// `signature()` of the data it shows; the manager coalesces events per animation frame and re-renders a
// dialog only when its signature changed. Re-rendering keeps scroll positions (`.modal-body` and any
// element with `data-scroll="<name>"`) and keyboard focus (by element id, `data-key`, or position), and
// is postponed while a pointer is held down inside a dialog (e.g. dragging a slider).
// =============================================================================
import type { Store, StoreEvent } from '../../store';
import { button, clear, h, hideTip, type Child } from '../dom';

export type ModalSize = 'sm' | 'md' | 'lg' | 'xl';

export interface ModalSpec {
  /** Unique key. Opening a key that is already open replaces that dialog's spec and brings it to the front. */
  key: string;
  title: string | (() => string);
  size?: ModalSize;
  /** Extra class names on the dialog element (e.g. 'modal-town'). */
  className?: string;
  /** Element id of the dialog (stable e2e hook, e.g. 'town-screen'). */
  id?: string;
  /** No title bar (the dialog draws its own chrome); the close button floats at the top-right. */
  bare?: boolean;
  /** Store events after which the dialog may re-render. */
  events?: StoreEvent[];
  /** Cheap snapshot of the shown data; re-rendering is skipped while it is unchanged. */
  signature?: () => string;
  /** Checked before every render; returning false closes the dialog (e.g. its hero disappeared). */
  alive?: () => boolean;
  /** Builds the dialog body. Called on open, on relevant store changes and on window resize. */
  render(body: HTMLElement, modal: Modal): void;
  /** Runs once when the dialog closes, or when opening the same key again replaces this spec. */
  onClose?(): void;
  /** Esc, the close button and backdrop clicks close it (default true). */
  dismissible?: boolean;
  /** Clicking the dim backdrop closes the dialog (default: same as dismissible). */
  backdropClose?: boolean;
  /** Stay open when a battle starts (default false). */
  keepInBattle?: boolean;
  role?: 'dialog' | 'alertdialog';
  /** Selector of the element focused after opening (default: the dialog itself). */
  focus?: string;
}

let modalSeq = 0;

const FOCUSABLE =
  'button:not([disabled]), [href], input:not([disabled]):not([type="hidden"]), select:not([disabled]), ' +
  'textarea:not([disabled]), [tabindex]:not([tabindex="-1"])';

function focusables(root: HTMLElement): HTMLElement[] {
  return [...root.querySelectorAll<HTMLElement>(FOCUSABLE)].filter((el) => !el.closest('[hidden]') && el.offsetParent !== null);
}

/** Identity of an element that survives a re-render (id, data-key, or position among focusables). */
function focusKey(el: HTMLElement): string | null {
  if (el.id) return `#${CSS.escape(el.id)}`;
  if (el.dataset.key) return `[data-key="${CSS.escape(el.dataset.key)}"]`;
  return null;
}

interface Snapshot {
  scroll: Map<string, [number, number]>;
  focus: string | null;
  focusIndex: number;
  selection: [number | null, number | null] | null;
}

function snapshot(dialog: HTMLElement, body: HTMLElement): Snapshot {
  const scroll = new Map<string, [number, number]>();
  scroll.set('__body', [body.scrollTop, body.scrollLeft]);
  for (const el of body.querySelectorAll<HTMLElement>('[data-scroll]')) {
    scroll.set(el.dataset.scroll!, [el.scrollTop, el.scrollLeft]);
  }
  const active = document.activeElement as HTMLElement | null;
  let focus: string | null = null;
  let focusIndex = -1;
  let selection: Snapshot['selection'] = null;
  if (active && dialog.contains(active) && active !== dialog) {
    focus = focusKey(active);
    if (!focus) focusIndex = focusables(dialog).indexOf(active);
    if (active instanceof HTMLInputElement && (active.type === 'text' || active.type === 'search')) {
      selection = [active.selectionStart, active.selectionEnd];
    }
  }
  return { scroll, focus, focusIndex, selection };
}

function restore(dialog: HTMLElement, body: HTMLElement, snap: Snapshot): void {
  const b = snap.scroll.get('__body');
  if (b) {
    body.scrollTop = b[0];
    body.scrollLeft = b[1];
  }
  for (const el of body.querySelectorAll<HTMLElement>('[data-scroll]')) {
    const s = snap.scroll.get(el.dataset.scroll!);
    if (s) {
      el.scrollTop = s[0];
      el.scrollLeft = s[1];
    }
  }
  let target: HTMLElement | null = null;
  if (snap.focus) target = dialog.querySelector<HTMLElement>(snap.focus);
  else if (snap.focusIndex >= 0) target = focusables(dialog)[snap.focusIndex] ?? null;
  if (target) {
    target.focus({ preventScroll: true });
    if (snap.selection && target instanceof HTMLInputElement) {
      try {
        target.setSelectionRange(snap.selection[0], snap.selection[1]);
      } catch {
        /* input type without selection support */
      }
    }
  }
}

/** One open dialog. */
export class Modal {
  readonly layer: HTMLElement;
  readonly dialog: HTMLElement;
  readonly body: HTMLElement;
  private readonly titleEl: HTMLElement;
  closed = false;
  dirty = false;
  /** Element focused before this dialog opened (focus returns there on close). */
  returnFocus: HTMLElement | null = null;
  /** Last element focused inside this dialog. */
  lastFocus: HTMLElement | null = null;
  private sig: string | null = null;

  constructor(readonly mgr: ModalManager, public spec: ModalSpec) {
    const n = ++modalSeq;
    const titleId = `modal-title-${n}`;
    const dismissible = spec.dismissible !== false;
    this.titleEl = h('h2', { class: ['modal-title', spec.bare && 'sr-only'], id: titleId });
    this.body = h('div', { class: 'modal-body' });
    const close = dismissible
      ? h('button', {
        type: 'button', class: 'modal-close', title: 'Close (Esc)', attrs: { 'aria-label': 'Close' },
        onClick: () => this.close(),
      })
      : null;
    this.dialog = h('section', {
      class: ['modal', `modal-${spec.size ?? 'md'}`, spec.bare && 'modal-bare', spec.className],
      id: spec.id,
      attrs: { role: spec.role ?? 'dialog', 'aria-modal': 'true', 'aria-labelledby': titleId, tabindex: '-1' },
    },
    spec.bare
      ? this.titleEl
      : h('header', { class: 'modal-head' }, h('span', { class: 'modal-orn modal-orn-l', attrs: { 'aria-hidden': 'true' } }), this.titleEl,
        h('span', { class: 'modal-orn modal-orn-r', attrs: { 'aria-hidden': 'true' } })),
    this.body, close);
    const backdropClose = spec.backdropClose ?? dismissible;
    const backdrop = h('div', { class: 'modal-backdrop', attrs: { 'aria-hidden': 'true' } });
    if (backdropClose) backdrop.addEventListener('click', () => this.close());
    this.layer = h('div', { class: 'modal-layer', dataset: { modal: spec.key } }, backdrop, this.dialog);
  }

  get key(): string {
    return this.spec.key;
  }

  /** Re-render now. Without `force`, rendering is skipped while the signature is unchanged. */
  render(force = false): boolean {
    if (this.closed) return false;
    if (this.spec.alive && !this.spec.alive()) {
      this.close();
      return false;
    }
    const sig = this.spec.signature ? this.spec.signature() : null;
    if (!force && sig !== null && sig === this.sig) return false;
    this.sig = sig;
    this.titleEl.textContent = typeof this.spec.title === 'function' ? this.spec.title() : this.spec.title;
    const snap = snapshot(this.dialog, this.body);
    hideTip();
    clear(this.body);
    try {
      this.spec.render(this.body, this);
    } catch (e) {
      console.error(`[modals] render of ${this.spec.key} failed`, e);
      this.body.appendChild(h('p', { class: 'modal-error' }, 'This window could not be displayed.'));
    }
    restore(this.dialog, this.body, snap);
    return true;
  }

  /** Mark for re-render at the next flush (the signature still decides). */
  invalidate(force = false): void {
    if (force) this.sig = null;
    this.dirty = true;
    this.mgr.queueFlush();
  }

  setTitle(text: string): void {
    this.titleEl.textContent = text;
  }

  close(): void {
    this.mgr.close(this);
  }
}

export interface ConfirmOptions {
  title: string;
  message: Child;
  /** Extra content below the message (e.g. a cost row). */
  details?: Child;
  okText?: string;
  cancelText?: string;
  danger?: boolean;
  /** Disable the OK button; a string is shown as the reason. */
  okDisabled?: boolean | string;
  className?: string;
}

export interface CountPromptOptions {
  title: string;
  message?: Child;
  min?: number;
  max: number;
  value?: number;
  okText?: string;
}

/** Owns the dialog stack and the info popup. */
export class ModalManager {
  readonly root: HTMLElement;
  private stack: Modal[] = [];
  private flushQueued = false;
  private pointerHeld = false;
  private info: { el: HTMLElement; onClose?: () => void } | null = null;
  private battleId: string | null = null;
  private resizeTimer: ReturnType<typeof setTimeout> | null = null;
  private confirmSeq = 0;
  /** Listeners for "a dialog opened/closed" (e.g. to blur the map). */
  onChange: (() => void) | null = null;

  constructor(private readonly store: Store, root?: HTMLElement | null) {
    let r = root ?? document.getElementById('modal-root');
    if (!r) {
      r = h('div', { id: 'modal-root' });
      document.body.appendChild(r);
    }
    this.root = r;
    window.addEventListener('keydown', this.onKeyDown, true);
    document.addEventListener('pointerdown', this.onDocPointerDown, true);
    this.root.addEventListener('pointerdown', (ev) => {
      if ((ev.target as HTMLElement).closest('.modal')) this.pointerHeld = true;
    });
    const release = () => {
      if (!this.pointerHeld) return;
      this.pointerHeld = false;
      this.queueFlush();
    };
    window.addEventListener('pointerup', release, true);
    window.addEventListener('pointercancel', release, true);
    window.addEventListener('blur', release);
    // Keys typed inside dialogs must not reach global shortcuts (HUD hotkeys, map panning).
    this.root.addEventListener('keydown', (ev) => {
      if (ev.key !== 'Escape') ev.stopPropagation();
    });
    this.root.addEventListener('focusin', (ev) => {
      const m = this.modalOf(ev.target as Node);
      if (m) m.lastFocus = ev.target as HTMLElement;
    });
    window.addEventListener('resize', () => {
      if (this.resizeTimer) clearTimeout(this.resizeTimer);
      this.resizeTimer = setTimeout(() => {
        this.closeInfo();
        for (const m of [...this.stack]) m.render(true);
      }, 150);
    });
    const watched: StoreEvent[] = ['sync', 'you', 'time', 'orders', 'alliances', 'leaderboard', 'select', 'battleOver'];
    for (const ev of watched) {
      store.on(ev, () => {
        let any = false;
        for (const m of this.stack) {
          if (m.spec.events?.includes(ev)) {
            m.dirty = true;
            any = true;
          }
        }
        if (any) this.queueFlush();
      });
    }
    // the session ended (the account was opened in another window, or the session expired): the login form
    // takes over the screen, and no dialog of the old session may stay on top of it
    store.on('auth', (p: { ok: boolean }) => {
      if (p?.ok) return;
      this.closeInfo();
      this.closeAll();
    });
    store.on('battle', (p: { state: { id: string; status: string } }) => {
      const id = p?.state?.id ?? null;
      if (id && id !== this.battleId && p.state.status === 'active') {
        this.closeInfo();
        this.closeAll((m) => !m.spec.keepInBattle);
      }
      this.battleId = id;
      for (const m of this.stack) if (m.spec.events?.includes('battle')) m.dirty = true;
      this.queueFlush();
    });
  }

  // ----- stack ---------------------------------------------------------------------------------------

  open(spec: ModalSpec): Modal {
    this.closeInfo();
    const existing = this.find(spec.key);
    if (existing) {
      // the replaced spec is done with: let it release what it holds (listeners, timers, promises)
      const old = existing.spec;
      existing.spec = spec;
      if (old !== spec && old.onClose && old.onClose !== spec.onClose) {
        try {
          old.onClose();
        } catch (e) {
          console.error('[modals] onClose failed', e);
        }
      }
      this.root.appendChild(existing.layer); // bring to front
      this.stack.splice(this.stack.indexOf(existing), 1);
      this.stack.push(existing);
      existing.render(true);
      this.focusInitial(existing);
      this.changed();
      return existing;
    }
    const m = new Modal(this, spec);
    const active = document.activeElement;
    m.returnFocus = active instanceof HTMLElement && active !== document.body ? active : null;
    this.stack.push(m);
    this.root.appendChild(m.layer);
    m.render(true);
    if (!m.closed) this.focusInitial(m);
    this.changed();
    return m;
  }

  private focusInitial(m: Modal): void {
    const sel = m.spec.focus;
    const target = sel ? m.dialog.querySelector<HTMLElement>(sel) : null;
    (target ?? m.dialog).focus({ preventScroll: true });
  }

  close(m: Modal): void {
    if (m.closed) return;
    m.closed = true;
    const i = this.stack.indexOf(m);
    if (i >= 0) this.stack.splice(i, 1);
    m.layer.remove();
    hideTip();
    try {
      m.spec.onClose?.();
    } catch (e) {
      console.error('[modals] onClose failed', e);
    }
    const top = this.top();
    if (top) {
      const back = m.returnFocus && top.dialog.contains(m.returnFocus) ? m.returnFocus : top.lastFocus;
      (back && back.isConnected ? back : top.dialog).focus({ preventScroll: true });
    } else if (m.returnFocus && m.returnFocus.isConnected) {
      m.returnFocus.focus({ preventScroll: true });
    }
    this.changed();
  }

  /** Close every dialog (top first) for which `filter` returns true (default: all). */
  closeAll(filter?: (m: Modal) => boolean): void {
    for (const m of [...this.stack].reverse()) if (!filter || filter(m)) this.close(m);
  }

  top(): Modal | null {
    return this.stack[this.stack.length - 1] ?? null;
  }

  find(key: string): Modal | undefined {
    return this.stack.find((m) => m.key === key);
  }

  isOpen(): boolean {
    return this.stack.length > 0;
  }

  count(): number {
    return this.stack.length;
  }

  private modalOf(node: Node): Modal | undefined {
    return this.stack.find((m) => m.layer.contains(node));
  }

  private changed(): void {
    this.root.classList.toggle('has-modal', this.stack.length > 0);
    this.onChange?.();
  }

  // ----- re-rendering --------------------------------------------------------------------------------

  queueFlush(): void {
    if (this.flushQueued) return;
    this.flushQueued = true;
    const run = () => {
      if (!this.flushQueued) return;
      this.flushQueued = false;
      this.flush();
    };
    requestAnimationFrame(run);
    setTimeout(run, 120); // rAF does not run in background tabs
  }

  private flush(): void {
    if (this.pointerHeld) return; // resumed on pointerup
    for (const m of [...this.stack]) {
      if (!m.dirty || m.closed) continue;
      m.dirty = false;
      m.render();
    }
  }

  // ----- keyboard ------------------------------------------------------------------------------------

  private onKeyDown = (ev: KeyboardEvent): void => {
    if (ev.key === 'Escape') {
      if (this.info) {
        this.closeInfo();
        ev.preventDefault();
        ev.stopImmediatePropagation();
        return;
      }
      const top = this.top();
      if (!top) return;
      if (top.spec.dismissible !== false) top.close();
      ev.preventDefault();
      ev.stopImmediatePropagation();
      return;
    }
    if (ev.key === 'Tab') {
      const top = this.top();
      if (!top) return;
      const list = focusables(top.dialog);
      const active = document.activeElement as HTMLElement | null;
      if (!list.length) {
        ev.preventDefault();
        top.dialog.focus();
        return;
      }
      const first = list[0];
      const last = list[list.length - 1];
      if (!active || !top.dialog.contains(active)) {
        ev.preventDefault();
        (ev.shiftKey ? last : first).focus();
      } else if (ev.shiftKey && (active === first || active === top.dialog)) {
        ev.preventDefault();
        last.focus();
      } else if (!ev.shiftKey && active === last) {
        ev.preventDefault();
        first.focus();
      }
    }
  };

  // ----- info popup ----------------------------------------------------------------------------------

  /** Show a non-modal popup near (x, y); it closes on Esc, on a click elsewhere or when a dialog opens. */
  showInfo(content: HTMLElement, x: number, y: number, onClose?: () => void): HTMLElement {
    this.closeInfo();
    const el = h('div', { class: 'info-popup', id: 'info-popup', attrs: { role: 'dialog', 'aria-label': 'Information' } }, content);
    el.style.left = '0px';
    el.style.top = '0px';
    el.style.visibility = 'hidden';
    this.root.appendChild(el);
    this.info = { el, onClose };
    this.placeInfo(el, x, y);
    el.style.visibility = '';
    // canvases may change size after layout (fonts); place again on the next frame
    requestAnimationFrame(() => {
      if (this.info?.el === el) this.placeInfo(el, x, y);
    });
    return el;
  }

  private placeInfo(el: HTMLElement, x: number, y: number): void {
    const pad = 12;
    const w = el.offsetWidth;
    const hh = el.offsetHeight;
    const vw = window.innerWidth;
    const vh = window.innerHeight;
    let left = x + 18;
    let top = y + 12;
    if (left + w > vw - pad) left = x - w - 18;
    if (left < pad) left = Math.max(pad, Math.min(vw - w - pad, x - w / 2));
    if (top + hh > vh - pad) top = Math.max(pad, vh - hh - pad);
    el.style.left = `${Math.round(left)}px`;
    el.style.top = `${Math.round(top)}px`;
  }

  closeInfo(): void {
    if (!this.info) return;
    const { el, onClose } = this.info;
    this.info = null;
    el.remove();
    onClose?.();
  }

  infoOpen(): boolean {
    return !!this.info;
  }

  private onDocPointerDown = (ev: PointerEvent): void => {
    if (this.info && !this.info.el.contains(ev.target as Node)) this.closeInfo();
  };

  // ----- stock dialogs -------------------------------------------------------------------------------

  /** Yes/no question. Resolves true when confirmed (`#confirm-ok`), false on cancel/Esc. */
  confirm(opts: ConfirmOptions): Promise<boolean> {
    return new Promise((resolve) => {
      let result = false;
      const key = `confirm:${++this.confirmSeq}`;
      this.open({
        key,
        title: opts.title,
        size: 'sm',
        id: 'confirm-dialog',
        className: ['modal-confirm', opts.className].filter(Boolean).join(' '),
        role: 'alertdialog',
        keepInBattle: true,
        focus: opts.okDisabled ? '#confirm-cancel' : '#confirm-ok',
        render: (body, modal) => {
          body.appendChild(h('div', { class: 'confirm-msg' }, opts.message));
          if (opts.details != null) body.appendChild(h('div', { class: 'confirm-details' }, opts.details));
          if (typeof opts.okDisabled === 'string') body.appendChild(h('p', { class: 'confirm-reason' }, opts.okDisabled));
          body.appendChild(h('div', { class: 'modal-actions' },
            button(opts.cancelText ?? 'Cancel', () => modal.close(), { id: 'confirm-cancel' }),
            button(opts.okText ?? 'OK', () => {
              result = true;
              modal.close();
            }, { id: 'confirm-ok', variant: opts.danger ? 'danger' : 'primary', disabled: !!opts.okDisabled })));
        },
        onClose: () => resolve(result),
      });
    });
  }

  /** Ask for a number with a slider (`#count-range`, `#count-input`, `#count-ok`). Resolves null on cancel. */
  promptCount(opts: CountPromptOptions): Promise<number | null> {
    return new Promise((resolve) => {
      const min = Math.max(0, Math.floor(opts.min ?? 1));
      const max = Math.max(min, Math.floor(opts.max));
      let value = Math.min(max, Math.max(min, Math.floor(opts.value ?? max)));
      let result: number | null = null;
      this.open({
        key: `count:${++this.confirmSeq}`,
        title: opts.title,
        size: 'sm',
        id: 'count-dialog',
        className: 'modal-count',
        keepInBattle: true,
        focus: '#count-input',
        render: (body, modal) => {
          const range = h('input', {
            type: 'range', id: 'count-range', min: String(min), max: String(max), step: '1', value: String(value),
            attrs: { 'aria-label': 'Amount' },
          });
          const num = h('input', {
            type: 'number', id: 'count-input', class: 'num-input', min: String(min), max: String(max), step: '1', value: String(value),
            attrs: { 'aria-label': 'Amount' },
          });
          const sync = (v: number, from: 'range' | 'num' | 'other') => {
            value = Math.min(max, Math.max(min, Math.floor(Number.isFinite(v) ? v : min)));
            if (from !== 'range') range.value = String(value);
            if (from !== 'num') num.value = String(value);
            range.style.setProperty('--fill', `${max > min ? ((value - min) / (max - min)) * 100 : 100}%`);
          };
          sync(value, 'other');
          range.addEventListener('input', () => sync(Number(range.value), 'range'));
          num.addEventListener('input', () => {
            if (num.value !== '') sync(Number(num.value), 'num');
          });
          num.addEventListener('change', () => sync(Number(num.value), 'other'));
          const submit = () => {
            result = value;
            modal.close();
          };
          num.addEventListener('keydown', (ev) => {
            if (ev.key === 'Enter') submit();
          });
          if (opts.message != null) body.appendChild(h('div', { class: 'confirm-msg' }, opts.message));
          body.appendChild(h('div', { class: 'count-row' },
            button(String(min), () => sync(min, 'other'), { size: 'small', title: 'Minimum' }),
            range,
            button(String(max), () => sync(max, 'other'), { size: 'small', title: 'Maximum' }),
            num));
          body.appendChild(h('div', { class: 'modal-actions' },
            button('Cancel', () => modal.close(), { id: 'count-cancel' }),
            button(opts.okText ?? 'OK', submit, { id: 'count-ok', variant: 'primary' })));
        },
        onClose: () => resolve(result),
      });
    });
  }
}
