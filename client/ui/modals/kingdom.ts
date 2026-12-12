// Kingdom overview (owner: agent "ui-modals"): treasury and total daily income, every hero (portrait,
// location, level, movement, mana, army value) and every town (buildings, income, available creatures).
import type { BuildingId, Hero, MineObj, ResourceId, TownObj } from '../../../shared/types';
import { RESOURCE_IDS } from '../../../shared/types';
import { HALL_INCOME, MAX_HEROES, MINE_INCOME, MINE_NAMES, RESOURCE_NAMES } from '../../../shared/constants';
import { buildingName } from '../../../shared/data/buildings';
import { FACTIONS, HERO_CLASSES } from '../../../shared/data/factions';
import { armyValue } from '../../../shared/data/creatures';
import { dailyIncome, heroMaxMana, heroMaxMovement, townLevel } from '../../../shared/rules';
import { buildingIcon } from '../../render/town';
import { button, fmtNum, fmtShort, h, meter, sectionTitle, tip } from '../dom';
import { iconEl, resourceIcon } from '../icons';
import type { ModalContext } from './context';
import { canvasImg, creatureImg, dpr, emptyNote, getCreatureSafe, portraitImg } from './widgets';

export function openKingdomDialog(ctx: ModalContext): void {
  const mines = (): MineObj[] => {
    const out: MineObj[] = [];
    for (const o of ctx.store.objects.values()) if (o.kind === 'mine' && o.owner === ctx.store.playerId) out.push(o);
    return out;
  };
  ctx.modals.open({
    key: 'kingdom',
    id: 'kingdom-dialog',
    size: 'xl',
    className: 'modal-kingdom',
    title: 'Kingdom Overview',
    events: ['sync', 'you', 'time'],
    signature: () => JSON.stringify([ctx.store.myHeroes(), ctx.store.myTowns(), mines().map((m) => m.id), ctx.store.me?.resources]),
    render: (body) => {
      const pid = ctx.store.playerId ?? '';
      const heroes = ctx.store.myHeroes();
      const towns = ctx.store.myTowns();
      const owned = mines();
      const income = dailyIncome(pid, ctx.store.objects.values(), heroes);
      const res = ctx.store.me?.resources;
      const maxHeroes = ctx.store.config?.maxHeroes ?? MAX_HEROES;
      body.appendChild(h('div', { class: 'kd-summary' },
        h('div', { class: 'kd-box kd-income' }, h('div', { class: 'kd-box-title' }, 'Daily income'),
          h('div', { class: 'kd-res-row', id: 'kingdom-income' }, RESOURCE_IDS.map((r) => resCell(r, income[r], true)))),
        h('div', { class: 'kd-box kd-treasury' }, h('div', { class: 'kd-box-title' }, 'Treasury'),
          h('div', { class: 'kd-res-row' }, RESOURCE_IDS.map((r) => resCell(r, res?.[r] ?? 0, false)))),
        h('div', { class: 'kd-box kd-counts' }, h('div', { class: 'kd-box-title' }, 'Realm'),
          h('div', { class: 'kd-count-row' },
            h('span', h('b', String(towns.length)), towns.length === 1 ? ' town' : ' towns'),
            h('span', h('b', `${heroes.length}/${maxHeroes}`), ' heroes'),
            h('span', h('b', String(owned.length)), owned.length === 1 ? ' mine' : ' mines')))));
      body.appendChild(sectionTitle('Heroes'));
      body.appendChild(heroes.length ? heroTable(ctx, heroes) : emptyNote('You lead no heroes. Hire one in a town with a tavern.'));
      body.appendChild(sectionTitle('Towns'));
      body.appendChild(towns.length ? townTable(ctx, towns) : emptyNote('You hold no towns. Capture one to rebuild your realm.'));
      if (owned.length) {
        body.appendChild(sectionTitle('Mines'));
        body.appendChild(mineList(ctx, owned));
      }
    },
  });
}

function resCell(r: ResourceId, n: number, plus: boolean): HTMLElement {
  return tip(h('span', { class: ['kd-res', !n && 'is-zero'], dataset: { res: r } }, iconEl(resourceIcon(r, 22)),
    h('b', plus && n > 0 ? `+${fmtShort(n)}` : fmtShort(n))), `${RESOURCE_NAMES[r]}: ${plus && n > 0 ? '+' : ''}${fmtNum(n)}${plus ? ' per day' : ''}`);
}

function locate(ctx: ModalContext, x: number, y: number, heroId?: string): void {
  if (heroId) ctx.bridge.selectHero(heroId);
  ctx.bridge.centerMap(x, y);
  ctx.modals.closeAll();
}

function heroTable(ctx: ModalContext, heroes: Hero[]): HTMLElement {
  return h('div', { class: 'kd-table-wrap' }, h('table', { class: 'kd-table kd-heroes' },
    h('thead', h('tr', h('th', ''), h('th', 'Hero'), h('th', 'Location'), h('th', 'Movement'), h('th', 'Mana'), h('th', 'Army'), h('th', { class: 'num' }, 'Strength'), h('th', ''))),
    h('tbody', heroes.map((hero) => {
      const town = ctx.store.townOfHero(hero.id);
      const army = hero.army.filter((s): s is NonNullable<typeof s> => !!s && s.count > 0);
      return h('tr', { dataset: { hero: hero.id } },
        h('td', { class: 'kd-portrait' }, h('button', { type: 'button', class: 'kd-portrait-btn', onClick: () => ctx.bridge.openHero(hero.id), title: `Open ${hero.name}` }, portraitImg(hero, 44))),
        h('td', { class: 'kd-name' }, h('div', { class: 'kd-strong' }, hero.name, hero.levelUps?.length ? h('span', { class: 'kd-flag', title: 'Level-up pending' }, '!') : null),
          h('div', { class: 'kd-sub' }, `Level ${hero.level} ${HERO_CLASSES[hero.heroClass]?.name ?? ''}`)),
        h('td', { class: 'kd-loc' }, town ? h('span', h('b', town.name)) : `(${hero.x}, ${hero.y})`, hero.inBattle ? h('div', { class: 'kd-sub is-bad' }, 'In battle') : null),
        h('td', { class: 'kd-meter' }, meter(hero.movement, heroMaxMovement(hero), { kind: 'movement' })),
        h('td', { class: 'kd-meter' }, meter(hero.mana, heroMaxMana(hero), { kind: 'mana' })),
        h('td', { class: 'kd-army' }, army.length ? army.map((s) => {
          const def = getCreatureSafe(s.creature);
          return tip(h('span', { class: 'kd-stack' }, creatureImg(s.creature, 30), h('span', { class: 'kd-stack-n' }, fmtShort(s.count))), `${fmtNum(s.count)} ${def?.plural ?? s.creature}`);
        }) : h('span', { class: 'muted' }, 'No army')),
        h('td', { class: 'num kd-value' }, fmtShort(armyValue(hero.army))),
        h('td', { class: 'kd-actions' },
          button('View', () => ctx.bridge.openHero(hero.id), { size: 'small', dataset: { key: `kd-view-${hero.id}` } }),
          button('Locate', () => locate(ctx, hero.x, hero.y, hero.id), { size: 'small', variant: 'ghost', dataset: { key: `kd-loc-${hero.id}` } })));
    }))));
}

function townTable(ctx: ModalContext, towns: TownObj[]): HTMLElement {
  return h('div', { class: 'kd-table-wrap' }, h('table', { class: 'kd-table kd-towns' },
    h('thead', h('tr', h('th', ''), h('th', 'Town'), h('th', 'Buildings'), h('th', 'Income'), h('th', 'Available to recruit'), h('th', { class: 'num' }, 'Garrison'), h('th', ''))),
    h('tbody', towns.map((t) => {
      const hall = townLevel(t, 'hall');
      const fort = townLevel(t, 'fort');
      const guild = townLevel(t, 'guild');
      const fac = FACTIONS[t.faction];
      const treasury = t.buildings.includes('treasury') ? fac.treasuryResource : null;
      const avail = fac.creatures.map((c) => [c, t.available[c] ?? 0] as const).filter(([, n]) => n > 0);
      const names = [
        hall ? buildingName(t.faction, `hall${hall}` as BuildingId) : null,
        fort ? buildingName(t.faction, `fort${fort}` as BuildingId) : null,
        guild ? buildingName(t.faction, `guild${guild}` as BuildingId) : null,
      ].filter(Boolean).join(' · ');
      return h('tr', { dataset: { town: t.id } },
        h('td', { class: 'kd-portrait' }, h('button', { type: 'button', class: 'kd-portrait-btn', onClick: () => ctx.bridge.openTown(t.id), title: `Open ${t.name}` },
          canvasImg(buildingIcon(t.faction, hall ? (`hall${hall}` as BuildingId) : 'hall1', dpr(44)), 'kd-town-img', '', 44))),
        h('td', { class: 'kd-name' }, h('div', { class: 'kd-strong' }, t.name), h('div', { class: 'kd-sub' }, `${fac.short} · ${t.builtToday ? 'built today' : 'can build today'}`)),
        h('td', { class: 'kd-buildings' }, h('div', names || 'None'), h('div', { class: 'kd-sub' }, `${t.buildings.length} of 20 buildings`)),
        h('td', { class: 'kd-income-cell' }, h('span', { class: 'kd-res' }, iconEl(resourceIcon('gold', 18)), h('b', `+${fmtNum(HALL_INCOME[hall] ?? 0)}`)),
          treasury ? h('span', { class: 'kd-res' }, iconEl(resourceIcon(treasury, 18)), h('b', '+1')) : null),
        h('td', { class: 'kd-army' }, avail.length ? avail.map(([c, n]) => {
          const def = getCreatureSafe(c);
          return tip(h('span', { class: 'kd-stack' }, creatureImg(c, 30), h('span', { class: 'kd-stack-n' }, fmtShort(n))), `${fmtNum(n)} ${def?.plural ?? c} available`);
        }) : h('span', { class: 'muted' }, 'None')),
        h('td', { class: 'num kd-value' }, fmtShort(armyValue(t.garrison))),
        h('td', { class: 'kd-actions' },
          button('Visit', () => ctx.bridge.openTown(t.id), { size: 'small', dataset: { key: `kd-visit-${t.id}` } }),
          button('Locate', () => locate(ctx, t.x, t.y), { size: 'small', variant: 'ghost', dataset: { key: `kd-tloc-${t.id}` } })));
    }))));
}

function mineList(ctx: ModalContext, mines: MineObj[]): HTMLElement {
  const by = new Map<ResourceId, MineObj[]>();
  for (const m of mines) by.set(m.resource, [...(by.get(m.resource) ?? []), m]);
  return h('div', { class: 'kd-mines' }, RESOURCE_IDS.filter((r) => by.has(r)).map((r) => {
    const list = by.get(r)!;
    return h('button', {
      type: 'button', class: 'kd-mine', dataset: { res: r, key: `kd-mine-${r}` }, title: `Show the first ${MINE_NAMES[r]} on the map`,
      onClick: () => locate(ctx, list[0].x, list[0].y),
    }, iconEl(resourceIcon(r, 26)), h('span', { class: 'kd-mine-text' }, h('b', `${list.length} × ${MINE_NAMES[r]}`), h('span', { class: 'kd-sub' }, `+${fmtNum(MINE_INCOME[r] * list.length)} ${RESOURCE_NAMES[r]} per day`)));
  }));
}
