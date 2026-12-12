// Army exchange (owner: agent "ui-modals"): hero <-> hero (adjacent own heroes) and hero <-> garrison.
// Same click/shift-click/drag transfer controls as the town screen.
import type { ArmyRef } from '../../../shared/protocol';
import { PRIMARY_STATS } from '../../../shared/types';
import { HERO_CLASSES } from '../../../shared/data/factions';
import { buildingName } from '../../../shared/data/buildings';
import { heroTotalStats, townLevel } from '../../../shared/rules';
import { button, h } from '../dom';
import { factionCrest, iconEl, statIcon } from '../icons';
import { armyOf, ownHero, townById, type ModalContext } from './context';
import type { Modal } from './manager';
import { ArmyTransfer, type ArmyRowSpec } from './transfer';
import { portraitImg } from './widgets';

export function openExchangeDialog(ctx: ModalContext, a: ArmyRef, b: ArmyRef): void {
  let modal: Modal | null = null;
  const transfer = new ArmyTransfer(ctx, () => modal?.render(true));
  const refs = [a, b];
  const valid = (r: ArmyRef) => (r.kind === 'hero' ? !!ownHero(ctx, r.id) : townById(ctx, r.id)?.owner === ctx.store.playerId);
  modal = ctx.modals.open({
    key: 'exchange',
    id: 'exchange-dialog',
    size: 'lg',
    className: 'modal-exchange',
    title: () => refs.map((r) => label(ctx, r)).join('  ⇄  '),
    events: ['sync'],
    alive: () => refs.every(valid),
    signature: () => JSON.stringify(refs.map((r) => [armyOf(ctx, r), r.kind === 'hero' ? ownHero(ctx, r.id) : null])),
    render: (body, m) => {
      const rows: ArmyRowSpec[] = refs.map((r) => {
        const hero = r.kind === 'hero' ? ownHero(ctx, r.id) : null;
        return { ref: r, army: armyOf(ctx, r) ?? [], label: label(ctx, r), isHero: r.kind === 'hero', hero };
      });
      transfer.setRows(rows);
      for (const row of rows) body.appendChild(h('div', { class: 'exchange-side' }, sideHeader(ctx, row.ref), h('div', { class: 'army-row' }, transfer.slots(row))));
      body.appendChild(transfer.hint());
      body.appendChild(h('div', { class: 'modal-actions' }, button('Done', () => m.close(), { id: 'exchange-done', variant: 'primary' })));
    },
  });
}

const STAT_NAME = { attack: 'Attack', defense: 'Defense', power: 'Power', knowledge: 'Knowledge' } as const;

function label(ctx: ModalContext, r: ArmyRef): string {
  if (r.kind === 'hero') return ctx.store.hero(r.id)?.name ?? 'Hero';
  const t = townById(ctx, r.id);
  return t ? `${t.name} garrison` : 'Garrison';
}

function sideHeader(ctx: ModalContext, r: ArmyRef): HTMLElement {
  if (r.kind === 'hero') {
    const hero = ownHero(ctx, r.id);
    if (!hero) return h('div', { class: 'exchange-head' });
    const t = heroTotalStats(hero);
    return h('div', { class: 'exchange-head is-hero' },
      h('button', { type: 'button', class: 'exchange-portrait', onClick: () => ctx.bridge.openHero(hero.id), title: `Open ${hero.name}` }, portraitImg(hero, 64)),
      h('div', { class: 'exchange-ident' },
        h('div', { class: 'exchange-name' }, hero.name),
        h('div', { class: 'exchange-sub' }, `Level ${hero.level} ${HERO_CLASSES[hero.heroClass]?.name ?? ''}`)),
      h('div', { class: 'exchange-stats' }, PRIMARY_STATS.map((s) => h('span', { class: 'mini-stat', title: STAT_NAME[s] }, iconEl(statIcon(s, 20)), h('b', String(t[s]))))));
  }
  const town = townById(ctx, r.id);
  if (!town) return h('div', { class: 'exchange-head' });
  const fort = townLevel(town, 'fort');
  return h('div', { class: 'exchange-head is-garrison' },
    h('span', { class: 'exchange-portrait is-town' }, iconEl(factionCrest(town.faction, 52))),
    h('div', { class: 'exchange-ident' },
      h('div', { class: 'exchange-name' }, town.name),
      h('div', { class: 'exchange-sub' }, fort ? `Garrison · ${buildingName(town.faction, `fort${fort}` as 'fort1')}` : 'Garrison')));
}
