// Leaderboard (owner: agent "ui-modals"): requests a fresh board on open; rank, banner color, name,
// alliance tag, faction, towns, heroes, top hero level, score. Your row is highlighted.
import { LEADERBOARD_SIZE, playerColor } from '../../../shared/constants';
import { FACTIONS } from '../../../shared/data/factions';
import { button, fmtNum, h } from '../dom';
import { factionCrest, iconEl, miscIcon } from '../icons';
import type { ModalContext } from './context';
import { colorSwatch, emptyNote } from './widgets';

export function openLeaderboardDialog(ctx: ModalContext): void {
  ctx.net.send({ t: 'requestLeaderboard' });
  ctx.modals.open({
    key: 'leaderboard',
    id: 'leaderboard-dialog',
    size: 'lg',
    className: 'modal-leaderboard',
    title: 'Hall of Renown',
    events: ['leaderboard', 'sync', 'you'],
    signature: () => JSON.stringify([ctx.store.leaderboard, ctx.store.me?.score, [...ctx.store.players.values()].map((p) => [p.id, p.online])]),
    render: (body) => {
      const entries = ctx.store.leaderboard;
      const meId = ctx.store.playerId;
      const mine = entries.find((e) => e.playerId === meId);
      body.appendChild(h('p', { class: 'lb-intro' }, `The ${LEADERBOARD_SIZE} mightiest lords of Aethra, judged by towns, mines, the experience of their heroes and the strength of their armies.`));
      if (!entries.length) {
        body.appendChild(emptyNote('The heralds are still counting. The board will appear in a moment.'));
      } else {
        body.appendChild(h('div', { class: 'lb-scroll', dataset: { scroll: 'leaderboard' } }, h('table', { class: 'lb-table', id: 'leaderboard-table' },
          h('thead', h('tr',
            h('th', { class: 'lb-rank' }, '#'), h('th', { class: 'lb-banner', attrs: { 'aria-label': 'Banner' } }, ''), h('th', 'Lord'), h('th', 'Alliance'),
            h('th', 'Faction'), h('th', { class: 'num' }, 'Towns'), h('th', { class: 'num' }, 'Heroes'), h('th', { class: 'num' }, 'Top level'),
            h('th', { class: 'num' }, 'Score'))),
          h('tbody', entries.map((e) => {
            const color = playerColor(e.color);
            const online = e.playerId === meId || !!ctx.store.player(e.playerId)?.online;
            return h('tr', { class: ['lb-row', e.playerId === meId && 'is-self', e.rank <= 3 && `is-top${e.rank}`], dataset: { player: e.playerId } },
              h('td', { class: 'lb-rank' }, h('span', { class: 'rank-medal' }, String(e.rank))),
              h('td', { class: 'lb-banner' }, colorSwatch(color.main, color.dark, color.name)),
              h('td', { class: 'lb-name' }, h('span', { class: ['status-dot', online ? 'is-online' : 'is-offline'], title: online ? 'Online' : 'Offline' }), e.name,
                e.playerId === meId ? h('span', { class: 'you-tag' }, ' (you)') : null),
              h('td', { class: 'lb-tag' }, e.allianceTag ? h('span', { class: 'alliance-tag-chip' }, e.allianceTag) : h('span', { class: 'muted' }, '—')),
              h('td', { class: 'lb-faction' }, iconEl(factionCrest(e.faction, 18)), h('span', FACTIONS[e.faction]?.short ?? e.faction)),
              h('td', { class: 'num' }, fmtNum(e.towns)),
              h('td', { class: 'num' }, fmtNum(e.heroes)),
              h('td', { class: 'num' }, fmtNum(e.topHeroLevel)),
              h('td', { class: 'num lb-score' }, fmtNum(e.score)));
          })))));
      }
      body.appendChild(h('div', { class: 'modal-actions lb-foot' },
        h('span', { class: 'lb-me' }, iconEl(miscIcon('crown', 16)),
          mine ? `You stand at rank ${mine.rank} with ${fmtNum(mine.score)} points.` : `Your score: ${fmtNum(ctx.store.me?.score ?? 0)} — not yet among the top ${LEADERBOARD_SIZE}.`),
        h('span', { class: 'spacer' }),
        button('Refresh', () => ctx.net.send({ t: 'requestLeaderboard' }), { id: 'leaderboard-refresh', size: 'small' })));
      body.appendChild(h('p', { class: 'lb-formula' }, 'Score: 1,000 per town · 250 per mine · 150 per hero level · army strength ÷ 200.'));
    },
  });
}
