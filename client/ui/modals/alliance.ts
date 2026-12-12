// Alliance dialog (owner: agent "ui-modals"): create an alliance, your alliance's roster (leader crown,
// online status), invite by name (leader), invitations to you (Join), leave (confirm), and a directory.
import type { Alliance } from '../../../shared/types';
import { ALLIANCE_TAG_RE, NAME_RE } from '../../../shared/protocol';
import { playerColor } from '../../../shared/constants';
import { FACTIONS } from '../../../shared/data/factions';
import { button, fmtNum, h, sectionTitle } from '../dom';
import { factionCrest, iconEl, miscIcon } from '../icons';
import { playerName, type ModalContext } from './context';
import type { Modal } from './manager';
import { colorSwatch, emptyNote } from './widgets';

/** SPEC 2.9: at most 8 members per alliance. */
const MAX_MEMBERS = 8;

interface AllianceState {
  name: string;
  tag: string;
  invite: string;
  error: string | null;
  sent: string | null;
}

export function openAllianceDialog(ctx: ModalContext): void {
  const st: AllianceState = { name: '', tag: '', invite: '', error: null, sent: null };
  const mine = (): Alliance | null => {
    const id = ctx.store.myAllianceId();
    return (id && ctx.store.alliances.find((a) => a.id === id)) || null;
  };
  ctx.modals.open({
    key: 'alliance',
    id: 'alliance-dialog',
    size: 'md',
    className: 'modal-alliance',
    title: () => {
      const a = mine();
      return a ? `[${a.tag}] ${a.name}` : 'Alliances';
    },
    events: ['alliances', 'sync', 'you'],
    signature: () => JSON.stringify([ctx.store.alliances, ctx.store.myAllianceId(), [...ctx.store.players.values()].map((p) => [p.id, p.name, p.online, p.allianceId])]),
    render: (body, modal) => {
      const a = mine();
      if (a) renderMember(ctx, st, a, body, modal);
      else renderNone(ctx, st, body, modal);
      body.appendChild(directory(ctx, a));
    },
  });
}

function memberRow(ctx: ModalContext, a: Alliance, id: string): HTMLElement {
  const p = ctx.store.player(id);
  const color = playerColor(p?.color ?? -1);
  const leader = a.leader === id;
  const online = id === ctx.store.playerId ? true : !!p?.online;
  return h('li', { class: ['member-row', leader && 'is-leader', id === ctx.store.playerId && 'is-self'], dataset: { player: id } },
    colorSwatch(color.main, color.dark),
    h('span', { class: 'member-crown' }, leader ? iconEl(miscIcon('crown', 18)) : null),
    h('span', { class: 'member-name' }, p?.name ?? 'Unknown', id === ctx.store.playerId ? h('span', { class: 'you-tag' }, ' (you)') : null),
    p ? h('span', { class: 'member-faction', title: FACTIONS[p.faction]?.name }, iconEl(factionCrest(p.faction, 18))) : null,
    h('span', { class: 'member-score', title: 'Score' }, p ? fmtNum(p.score) : ''),
    h('span', { class: ['member-status', online ? 'is-online' : 'is-offline'] }, h('span', { class: 'status-dot' }), online ? 'Online' : 'Offline'));
}

function renderMember(ctx: ModalContext, st: AllianceState, a: Alliance, body: HTMLElement, modal: Modal): void {
  const isLeader = a.leader === ctx.store.playerId;
  const members = [...a.members].sort((x, y) => {
    if (x === a.leader) return -1;
    if (y === a.leader) return 1;
    const ox = ctx.store.player(x)?.online ? 0 : 1;
    const oy = ctx.store.player(y)?.online ? 0 : 1;
    return ox - oy || playerName(ctx, x).localeCompare(playerName(ctx, y));
  });
  body.appendChild(h('div', { class: 'alliance-banner' },
    h('span', { class: 'alliance-tag-big' }, a.tag),
    h('div', { class: 'alliance-banner-text' },
      h('div', { class: 'alliance-name' }, a.name),
      h('div', { class: 'alliance-sub' }, `Led by ${playerName(ctx, a.leader)} · ${a.members.length} / ${MAX_MEMBERS} members`))));
  body.appendChild(sectionTitle('Members'));
  body.appendChild(h('ul', { class: 'member-list', id: 'alliance-members' }, members.map((id) => memberRow(ctx, a, id))));
  if (isLeader) {
    const input = h('input', {
      id: 'alliance-invite-name', type: 'text', class: 'text-input', placeholder: 'Player name', maxLength: 16, value: st.invite,
      autocomplete: 'off', attrs: { 'aria-label': 'Player name to invite', spellcheck: 'false' },
      onInput: (ev: Event) => {
        st.invite = (ev.target as HTMLInputElement).value;
      },
    });
    const send = () => {
      const name = st.invite.trim();
      if (!NAME_RE.test(name)) {
        st.error = 'Enter a valid player name (3–16 letters, digits or _).';
        st.sent = null;
      } else if (a.members.length >= MAX_MEMBERS) {
        st.error = `The alliance is full (${MAX_MEMBERS} members).`;
        st.sent = null;
      } else {
        ctx.net.send({ t: 'allianceInvite', player: name });
        st.error = null;
        st.sent = name;
        st.invite = '';
      }
      modal.render(true);
    };
    body.appendChild(sectionTitle('Invite'));
    body.appendChild(h('form', {
      class: 'inline-form', onSubmit: (ev: Event) => {
        ev.preventDefault();
        send();
      },
    }, input, button('Invite', null, { id: 'alliance-invite-btn', type: 'submit', variant: 'primary' })));
    if (st.error) body.appendChild(h('div', { class: 'form-error', attrs: { role: 'alert' } }, st.error));
    else if (st.sent) body.appendChild(h('div', { class: 'form-ok' }, `Invitation sent to ${st.sent}.`));
    if (a.invites.length) {
      body.appendChild(h('div', { class: 'pending-invites' }, h('span', { class: 'pending-label' }, 'Awaiting answer: '),
        a.invites.map((id, i) => h('span', { class: 'pending-name' }, playerName(ctx, id), i < a.invites.length - 1 ? ', ' : ''))));
    }
  }
  const lastOne = a.members.length <= 1;
  body.appendChild(h('div', { class: 'modal-actions' },
    h('span', { class: 'spacer' }),
    button('Leave alliance', async () => {
      const ok = await ctx.modals.confirm({
        title: 'Leave alliance',
        message: lastOne
          ? `You are the last member: leaving disbands [${a.tag}] ${a.name}.`
          : isLeader
            ? `Leave [${a.tag}] ${a.name}? Leadership passes to the longest-serving member.`
            : `Leave [${a.tag}] ${a.name}? You will no longer share vision or chat with its members.`,
        okText: 'Leave',
        danger: true,
      });
      if (ok) ctx.net.send({ t: 'allianceLeave' });
    }, { id: 'alliance-leave-btn', variant: 'danger' })));
}

function renderNone(ctx: ModalContext, st: AllianceState, body: HTMLElement, modal: Modal): void {
  const me = ctx.store.playerId;
  const invites = ctx.store.alliances.filter((a) => me && a.invites.includes(me));
  body.appendChild(h('p', { class: 'alliance-intro' }, 'Allies share their vision, cannot attack each other and speak in a private channel. An alliance holds up to eight lords.'));
  if (invites.length) {
    body.appendChild(sectionTitle('Invitations'));
    body.appendChild(h('ul', { class: 'invite-list' }, invites.map((a) => h('li', { class: 'invite-row', dataset: { alliance: a.id } },
      h('span', { class: 'alliance-tag-chip' }, a.tag),
      h('span', { class: 'invite-name' }, a.name),
      h('span', { class: 'invite-sub' }, `${a.members.length} / ${MAX_MEMBERS} · led by ${playerName(ctx, a.leader)}`),
      button('Join', () => ctx.net.send({ t: 'allianceJoin', allianceId: a.id }), {
        size: 'small', variant: 'primary', class: 'alliance-join-btn', dataset: { alliance: a.id, key: `join-${a.id}` },
        disabled: a.members.length >= MAX_MEMBERS, title: a.members.length >= MAX_MEMBERS ? 'This alliance is full' : `Join [${a.tag}] ${a.name}`,
      })))));
  }
  body.appendChild(sectionTitle('Found an alliance'));
  const name = h('input', {
    id: 'alliance-name', type: 'text', class: 'text-input', placeholder: 'Alliance name (3–24 characters)', maxLength: 24, value: st.name,
    autocomplete: 'off', attrs: { 'aria-label': 'Alliance name' },
    onInput: (ev: Event) => {
      st.name = (ev.target as HTMLInputElement).value;
    },
  });
  const tag = h('input', {
    id: 'alliance-tag', type: 'text', class: 'text-input tag-input', placeholder: 'TAG', maxLength: 4, value: st.tag,
    autocomplete: 'off', attrs: { 'aria-label': 'Alliance tag (2–4 capital letters or digits)', spellcheck: 'false' },
    onInput: (ev: Event) => {
      const el = ev.target as HTMLInputElement;
      const up = el.value.toUpperCase().replace(/[^A-Z0-9]/g, '');
      if (up !== el.value) el.value = up;
      st.tag = up;
    },
  });
  const create = () => {
    const n = st.name.trim();
    if (n.length < 3 || n.length > 24) st.error = 'The name must be 3 to 24 characters long.';
    else if (!ALLIANCE_TAG_RE.test(st.tag)) st.error = 'The tag must be 2 to 4 capital letters or digits.';
    else {
      st.error = null;
      ctx.net.send({ t: 'allianceCreate', name: n, tag: st.tag });
    }
    modal.render(true);
  };
  body.appendChild(h('form', {
    class: 'inline-form create-form', onSubmit: (ev: Event) => {
      ev.preventDefault();
      create();
    },
  }, name, tag, button('Found', null, { id: 'alliance-create-btn', type: 'submit', variant: 'primary' })));
  if (st.error) body.appendChild(h('div', { class: 'form-error', attrs: { role: 'alert' } }, st.error));
}

function directory(ctx: ModalContext, current: Alliance | null): HTMLElement {
  const list = [...ctx.store.alliances].sort((a, b) => b.members.length - a.members.length || a.name.localeCompare(b.name));
  const wrap = h('div', { class: 'alliance-directory' }, sectionTitle('Alliances of Aethra'));
  if (!list.length) {
    wrap.appendChild(emptyNote('No alliances have been founded yet.'));
    return wrap;
  }
  wrap.appendChild(h('div', { class: 'dir-scroll', dataset: { scroll: 'alliances' } }, h('table', { class: 'dir-table' },
    h('thead', h('tr', h('th', 'Tag'), h('th', 'Name'), h('th', 'Leader'), h('th', 'Members'), h('th', 'Online'))),
    h('tbody', list.map((a) => {
      const online = a.members.filter((id) => id === ctx.store.playerId || ctx.store.player(id)?.online).length;
      return h('tr', { class: [current?.id === a.id && 'is-self'], dataset: { alliance: a.id } },
        h('td', h('span', { class: 'alliance-tag-chip' }, a.tag)),
        h('td', a.name),
        h('td', playerName(ctx, a.leader)),
        h('td', `${a.members.length} / ${MAX_MEMBERS}`),
        h('td', String(online)));
    })))));
  return wrap;
}
