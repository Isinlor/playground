// =============================================================================
// client/ui/chat.ts — chat panel in #chat-root (owner: agent "ui-core").
//
// Stable element hooks (e2e):
//   .chat (.collapsed when folded)        #chat-toggle (fold / unfold)
//   #chat-tab-global #chat-tab-alliance #chat-tab-whisper   channel tabs (.tab-badge = unread count)
//   #chat-log > .chat-msg.<channel>       messages (.chat-time, .chat-from[data-player], .chat-text)
//   #chat-input                           Enter sends; Esc leaves the field
//   #chat-target                          current whisper recipient chip (click to clear)
// Commands: "/w name message" (also /whisper, /msg), "/r message" (reply to the last whisper),
//           "/g message" (global), "/a message" (alliance).
// SECURITY: every user-provided string is inserted with textContent / text nodes only.
// =============================================================================
import type { Net } from '../net';
import type { Store } from '../store';
import type { ChatMessage } from '../../shared/types';
import { MAX_CHAT_LEN } from '../../shared/protocol';
import { playerColor } from '../../shared/constants';
import { button, clear, fmtClock, h, tabs, tip } from './dom';

export type ChatTab = 'global' | 'alliance' | 'whisper';

export interface ChatApi {
  /** Focus the input (unfolds the panel). */
  focus(): void;
  /** Switch to the whisper tab with `name` as recipient and focus the input. */
  whisper(name: string): void;
  setCollapsed(collapsed: boolean): void;
  destroy(): void;
}

const COLLAPSE_KEY = 'aethra.chat.collapsed';
const MAX_RENDERED = 200;

function tabOf(msg: ChatMessage): ChatTab {
  if (msg.channel === 'alliance') return 'alliance';
  if (msg.channel === 'whisper') return 'whisper';
  return 'global'; // global + system
}

export function mountChat(root: HTMLElement, store: Store, net: Net): ChatApi {
  clear(root);
  let active: ChatTab = 'global';
  // Folded by default in a narrow window, where the open chat would cover much of the map.
  let collapsed = typeof window !== 'undefined' && window.innerWidth < 900;
  try {
    const saved = localStorage.getItem(COLLAPSE_KEY);
    if (saved === '1' || saved === '0') collapsed = saved === '1';
  } catch {
    /* ignore */
  }
  let target: string | null = null;
  let lastWhisperFrom: string | null = null;
  const unread: Record<ChatTab, number> = { global: 0, alliance: 0, whisper: 0 };
  const seen = new Set<number>();
  const offs: (() => void)[] = [];

  const log = h('div', { id: 'chat-log', class: 'chat-log', attrs: { role: 'log', 'aria-live': 'polite', 'aria-label': 'Chat messages' } });
  const input = h('input', {
    id: 'chat-input', type: 'text', maxLength: MAX_CHAT_LEN, autocomplete: 'off', spellcheck: true,
    attrs: { 'aria-label': 'Chat message' },
  });
  const targetChip = h('button', { id: 'chat-target', type: 'button', class: 'chat-target', hidden: true });
  tip(targetChip, 'Whisper recipient (click to clear)');
  const sendBtn = button('Send', () => send(), { size: 'small', title: 'Send (Enter)' });
  const unreadBadge = h('span', { class: 'chat-unread', attrs: { 'aria-label': 'Unread messages' } });
  const toggle = button('', () => setCollapsed(!collapsed), { size: 'small', class: 'btn-icon chat-toggle', id: 'chat-toggle', title: 'Fold / unfold the chat' });
  const tabStrip = tabs([
    { id: 'global', label: 'Global', elId: 'chat-tab-global' },
    { id: 'alliance', label: 'Alliance', elId: 'chat-tab-alliance' },
    { id: 'whisper', label: 'Whisper', elId: 'chat-tab-whisper' },
  ], 'global', (id) => {
    setTab(id as ChatTab);
    if (collapsed) setCollapsed(false);
  });
  const panel = h('section', { class: 'chat', attrs: { 'aria-label': 'Chat' } },
    h('div', { class: 'chat-head' }, tabStrip.el, unreadBadge, toggle),
    log,
    h('div', { class: 'chat-input-row' }, targetChip, input, sendBtn));
  root.appendChild(panel);

  // ----- rendering -----
  function nameColor(playerId: string | null): string {
    if (!playerId) return '#f3d98b';
    return playerColor(store.colorOf(playerId)).light;
  }

  function allianceTag(playerId: string | null): string | null {
    if (!playerId) return null;
    const p = store.player(playerId);
    if (!p?.allianceId) return null;
    return store.alliances.find((a) => a.id === p.allianceId)?.tag ?? null;
  }

  function messageEl(m: ChatMessage): HTMLElement {
    const mine = !!m.from && m.from === store.playerId;
    const el = h('div', { class: ['chat-msg', m.channel, mine && 'mine'], dataset: { id: m.id } },
      h('span', { class: 'chat-time' }, fmtClock(m.ts)));
    if (m.channel === 'system' || !m.from) {
      el.append(h('span', { class: 'chat-from' }, `${m.fromName || 'Herald'}: `), h('span', { class: 'chat-text' }, m.text));
      return el;
    }
    if (m.channel === 'whisper') {
      const otherName = mine ? m.toName ?? '?' : m.fromName;
      const otherId = mine ? m.to ?? null : m.from;
      el.append(
        h('span', { class: 'chat-dir' }, mine ? 'to' : 'from'),
        h('span', { class: 'chat-from', dataset: { player: otherId ?? '' }, style: { color: nameColor(otherId) } }, otherName),
        ': ',
        h('span', { class: 'chat-text' }, m.text));
      return el;
    }
    const tag = allianceTag(m.from);
    if (tag) el.append(h('span', { class: 'chat-tag' }, `[${tag}]`));
    el.append(
      h('span', { class: 'chat-from', dataset: { player: m.from }, style: { color: nameColor(m.from) } }, m.fromName),
      ': ',
      h('span', { class: 'chat-text' }, m.text));
    return el;
  }

  function atBottom(): boolean {
    return log.scrollHeight - log.scrollTop - log.clientHeight < 24;
  }

  function hint(text: string): HTMLElement {
    return h('div', { class: 'chat-empty' }, text);
  }

  /** Re-render the active tab. keepScroll keeps the reader's position unless they were at the bottom. */
  function renderAll(keepScroll = false): void {
    const stick = !keepScroll || atBottom();
    const prevTop = log.scrollTop;
    clear(log);
    const msgs = dedupe(store.chat).filter((m) => tabOf(m) === active).slice(-MAX_RENDERED);
    if (active === 'alliance' && !store.myAllianceId()) log.appendChild(hint('Found or join an alliance to speak with your allies here.'));
    else if (!msgs.length) log.appendChild(hint(active === 'whisper' ? 'No whispers yet. Click a player\'s name or type /w name message.' : 'No messages yet. Say hello to the realm!'));
    for (const m of msgs) log.appendChild(messageEl(m));
    log.scrollTop = stick ? log.scrollHeight : prevTop;
    updateInputState();
  }

  /** Player colors can arrive after the messages (e.g. right after a reconnect): refresh sender colors. */
  function recolor(): void {
    for (const el of Array.from(log.querySelectorAll<HTMLElement>('.chat-from[data-player]'))) {
      const id = el.dataset.player;
      if (id) el.style.color = nameColor(id);
    }
  }

  function dedupe(list: ChatMessage[]): ChatMessage[] {
    const ids = new Set<number>();
    const out: ChatMessage[] = [];
    for (const m of list) {
      if (ids.has(m.id)) continue;
      ids.add(m.id);
      out.push(m);
    }
    return out;
  }

  function onMessages(msgs: ChatMessage[]): void {
    const stick = atBottom();
    let appended = false;
    for (const m of msgs) {
      if (seen.has(m.id)) continue;
      seen.add(m.id);
      if (m.channel === 'whisper' && m.from && m.from !== store.playerId) lastWhisperFrom = m.fromName;
      const tab = tabOf(m);
      if (tab === active && !collapsed) {
        if (!appended) log.querySelector('.chat-empty')?.remove();
        log.appendChild(messageEl(m));
        appended = true;
      } else if (m.from !== store.playerId) {
        unread[tab]++;
        if (tab === active) {
          // folded panel: still render it so it is there when unfolded
          log.querySelector('.chat-empty')?.remove();
          log.appendChild(messageEl(m));
        }
      } else if (tab === active) {
        log.appendChild(messageEl(m));
      }
    }
    while (log.childElementCount > MAX_RENDERED) log.firstElementChild?.remove();
    if (stick || appended) log.scrollTop = log.scrollHeight;
    updateBadges();
  }

  function updateBadges(): void {
    for (const t of ['global', 'alliance', 'whisper'] as ChatTab[]) tabStrip.setBadge(t, unread[t] > 99 ? '99+' : unread[t]);
    const total = unread.global + unread.alliance + unread.whisper;
    unreadBadge.textContent = total > 99 ? '99+' : String(total);
    unreadBadge.classList.toggle('has', total > 0);
  }

  function updateInputState(): void {
    const noAlliance = active === 'alliance' && !store.myAllianceId();
    input.disabled = noAlliance;
    input.placeholder = noAlliance
      ? 'You are not in an alliance'
      : active === 'whisper'
        ? target ? `Whisper to ${target}…` : '/w name message'
        : active === 'alliance' ? 'Message your alliance…' : 'Message the realm… (/w name to whisper)';
    targetChip.hidden = active !== 'whisper' || !target;
    targetChip.textContent = target ? `→ ${target}` : '';
  }

  function setTab(t: ChatTab): void {
    active = t;
    unread[t] = 0;
    if (tabStrip.active() !== t) tabStrip.select(t, false);
    renderAll();
    updateBadges();
  }

  function setCollapsed(c: boolean): void {
    collapsed = c;
    panel.classList.toggle('collapsed', c);
    toggle.textContent = c ? '▴' : '▾';
    toggle.setAttribute('aria-expanded', String(!c));
    try {
      localStorage.setItem(COLLAPSE_KEY, c ? '1' : '0');
    } catch {
      /* ignore */
    }
    if (!c) {
      unread[active] = 0;
      updateBadges();
      log.scrollTop = log.scrollHeight;
    }
  }

  // ----- sending -----
  function send(): void {
    const raw = input.value.trim();
    if (!raw) {
      input.blur();
      return;
    }
    let channel: ChatTab = active;
    let to: string | undefined;
    let text = raw;
    const cmd = /^\/(\w+)\s*(.*)$/s.exec(raw);
    if (cmd) {
      const verb = cmd[1].toLowerCase();
      const rest = cmd[2];
      if (verb === 'w' || verb === 'whisper' || verb === 'msg' || verb === 'tell') {
        const m = /^(\S+)\s+(.+)$/s.exec(rest);
        if (!m) {
          flashInput('Usage: /w name message');
          return;
        }
        channel = 'whisper';
        to = m[1];
        text = m[2];
      } else if (verb === 'r' || verb === 'reply') {
        if (!lastWhisperFrom) {
          flashInput('Nobody has whispered to you yet');
          return;
        }
        channel = 'whisper';
        to = lastWhisperFrom;
        text = rest;
      } else if (verb === 'g' || verb === 'global') {
        channel = 'global';
        text = rest;
      } else if (verb === 'a' || verb === 'alliance') {
        channel = 'alliance';
        text = rest;
      }
    } else if (channel === 'whisper') {
      if (!target) {
        flashInput('Choose a recipient: /w name message');
        return;
      }
      to = target;
    }
    text = text.trim().slice(0, MAX_CHAT_LEN);
    if (!text) return;
    if (channel === 'alliance' && !store.myAllianceId()) {
      flashInput('You are not in an alliance');
      return;
    }
    net.send(channel === 'whisper' ? { t: 'chat', channel, to, text } : { t: 'chat', channel, text });
    if (channel === 'whisper' && to) {
      target = to;
      if (active !== 'whisper') setTab('whisper');
    } else if (channel !== active) {
      setTab(channel);
    }
    input.value = '';
    updateInputState();
  }

  let flashTimer: ReturnType<typeof setTimeout> | null = null;
  function flashInput(msg: string): void {
    const prev = input.placeholder;
    const value = input.value;
    input.value = '';
    input.placeholder = msg;
    input.classList.add('chat-input-warn');
    if (flashTimer) clearTimeout(flashTimer);
    flashTimer = setTimeout(() => {
      input.classList.remove('chat-input-warn');
      if (!input.value) input.value = value;
      input.placeholder = prev;
      updateInputState();
    }, 1600);
  }

  input.addEventListener('keydown', (ev) => {
    if (ev.key === 'Enter') {
      ev.preventDefault();
      send();
    } else if (ev.key === 'Escape') {
      ev.preventDefault();
      input.blur();
    }
    ev.stopPropagation(); // typing never triggers global shortcuts
  });
  targetChip.addEventListener('click', () => {
    target = null;
    updateInputState();
    input.focus();
  });
  log.addEventListener('click', (ev) => {
    const from = (ev.target as HTMLElement).closest('.chat-from') as HTMLElement | null;
    const id = from?.dataset.player;
    if (!id) return;
    const p = store.player(id);
    if (p && id !== store.playerId) api.whisper(p.name);
  });

  // ----- store wiring -----
  for (const m of store.chat) seen.add(m.id);
  offs.push(store.on('chat', (msgs: ChatMessage[]) => onMessages(msgs)));
  // alliance tags and the alliance tab depend on the alliance list
  offs.push(store.on('alliances', () => renderAll(true)));
  offs.push(store.on('sync', (p: { upserts?: string[]; removes?: string[] } | undefined) => {
    const isPlayer = (k: string) => k.startsWith('p:');
    if (p && ((p.upserts ?? []).some(isPlayer) || (p.removes ?? []).some(isPlayer))) recolor();
  }));
  offs.push(store.on('you', () => updateInputState()));
  offs.push(store.on('init', () => renderAll()));

  setCollapsed(collapsed);
  renderAll();

  const api: ChatApi = {
    focus() {
      if (collapsed) setCollapsed(false);
      // the alliance tab has a disabled input without an alliance: fall back to the realm channel
      if (input.disabled) {
        setTab('global');
        updateInputState();
      }
      input.focus();
    },
    whisper(name: string) {
      target = name;
      if (collapsed) setCollapsed(false);
      setTab('whisper');
      input.focus();
    },
    setCollapsed,
    destroy() {
      for (const off of offs) off();
      clear(root);
    },
  };
  return api;
}
