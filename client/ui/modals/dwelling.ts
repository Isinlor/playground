// Map dwelling recruitment (owner: agent "ui-modals"): the hero standing on a dwelling hires its creatures
// straight into the army ({t:'recruitDwelling'}).
import type { DwellingObj } from '../../../shared/types';
import { addToArmy, cloneArmy, maxAffordable, recruitCost } from '../../../shared/rules';
import { button, costView, fmtNum, h, parchment } from '../dom';
import { ownHero, playerName, type ModalContext } from './context';
import { openCreatureInfo } from './creature';
import { abilityList, amountPicker, armySlot, creatureImg, creatureStats, creatureTierLine, getCreatureSafe } from './widgets';

export function openDwellingDialog(ctx: ModalContext, dwellingId: string, heroId: string): void {
  let count: number | null = null;
  const dwelling = (): DwellingObj | null => {
    const o = ctx.store.object(dwellingId);
    return o && o.kind === 'dwelling' ? o : null;
  };
  const d0 = dwelling();
  if (!d0) return;
  const def0 = getCreatureSafe(d0.creature);
  ctx.modals.open({
    key: 'dwelling',
    id: 'dwelling-dialog',
    size: 'md',
    className: 'modal-dwelling',
    title: () => `${def0?.plural ?? 'Creature'} Dwelling`,
    events: ['sync', 'you'],
    alive: () => !!dwelling() && !!ownHero(ctx, heroId),
    signature: () => JSON.stringify([dwelling(), ownHero(ctx, heroId)?.army, ctx.store.me?.resources]),
    render: (body, modal) => {
      const d = dwelling();
      const hero = ownHero(ctx, heroId);
      const def = d ? getCreatureSafe(d.creature) : null;
      if (!d || !hero || !def) return;
      const res = ctx.store.me?.resources ?? { gold: 0, wood: 0, ore: 0, aether: 0, moonstone: 0 };
      const onSite = hero.x === d.x && hero.y === d.y;
      const room = addToArmy(cloneArmy(hero.army), d.creature, 1);
      const afford = maxAffordable(res, def.cost);
      const max = onSite && room ? Math.max(0, Math.min(d.available, Number.isFinite(afford) ? afford : d.available)) : 0;
      const value = Math.min(max, count ?? max);
      const total = h('span', { class: 'rc-total' });
      const btn = button('Recruit', () => {
        const n = picker.get();
        if (n < 1) return;
        ctx.net.send({ t: 'recruitDwelling', heroId, dwellingId, count: n });
        count = null;
      }, { id: 'dwelling-recruit-btn', variant: 'primary', class: 'recruit-btn', dataset: { creature: d.creature } });
      const update = (n: number) => {
        count = n;
        total.replaceChildren(n > 0 ? costView(recruitCost(d.creature, n), res, { iconSize: 16 }) : h('span', { class: 'cost-free' }, '—'));
        btn.disabled = n < 1;
        const lbl = btn.querySelector('.btn-label');
        if (lbl) lbl.textContent = n > 0 ? `Recruit ${fmtNum(n)}` : 'Recruit';
      };
      const picker = amountPicker({ max, value, key: 'dw', label: `Number of ${def.plural}`, onChange: update });
      update(value);
      let note: string | null = null;
      if (!onSite) note = `${hero.name} must stand at the dwelling's entrance to recruit.`;
      else if (!room) note = `${hero.name}'s army has no free slot.`;
      else if (d.available < 1) note = 'No creatures are waiting here. More arrive each week.';
      else if (afford < 1) note = 'Not enough resources.';
      const owner = d.owner ? playerName(ctx, d.owner) : 'Unclaimed';
      body.appendChild(h('div', { class: 'dwelling-top' },
        h('div', { class: 'rc-art dw-art', onClick: () => openCreatureInfo(ctx, d.creature, { hero }), title: `About ${def.plural}` }, creatureImg(d.creature, 150, 'rc-sprite')),
        h('div', { class: 'dw-main' },
          h('div', { class: 'ci-tier' }, creatureTierLine(def), h('span', { class: 'dot-sep' }, '•'), `Held by ${owner}`),
          creatureStats(def, { growth: def.growth }),
          abilityList(def),
          h('div', { class: 'rc-cost' }, h('span', { class: 'rc-label' }, 'Each'), costView(def.cost, null, { iconSize: 14 })))));
      body.appendChild(h('div', { class: 'dw-available' }, h('b', fmtNum(d.available)), ` ${d.available === 1 ? def.name : def.plural} willing to join`));
      body.appendChild(h('div', { class: 'rc-buy dw-buy' },
        picker.el,
        h('div', { class: 'rc-total-row' }, h('span', { class: 'rc-label' }, 'Total'), total),
        note ? h('div', { class: 'rc-note' }, note) : null));
      const slots = h('div', { class: 'army-slots is-readonly' }, hero.army.map((s, i) => armySlot({ stack: s, label: `${hero.name} slot ${i + 1}`, box: 44 })));
      body.appendChild(h('div', { class: 'dw-army' }, h('span', { class: 'dw-army-label' }, `${hero.name}'s army`), slots));
      body.appendChild(parchment(h('p', { class: 'ci-lore' }, def.description)));
      body.appendChild(h('div', { class: 'modal-actions' }, button('Close', () => modal.close(), { id: 'dwelling-close' }), btn));
    },
  });
}
