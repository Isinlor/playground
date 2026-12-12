// Town screen (owner: agent "ui-modals"): painted panorama, build grid, recruitment, tavern, mage guild,
// marketplace shortcut, and the garrison / visiting-hero army rows with transfers.
// Non-owners see public information only (owner, faction, fortifications, garrison estimate).
import type { BuildingId, CreatureId, Hero, Resources, TownObj } from '../../../shared/types';
import { RESOURCE_IDS } from '../../../shared/types';
import { BUILDINGS, BUILDING_ORDER, buildingName } from '../../../shared/data/buildings';
import { FACTIONS, HERO_CLASSES } from '../../../shared/data/factions';
import { getSpell } from '../../../shared/data/spells';
import { SKILLS, SKILL_LEVEL_NAMES } from '../../../shared/data/skills';
import { FORT_DEFENSE_BONUS, FORT_GROWTH_MULT, HALL_INCOME, HERO_COST, MAX_HEROES, RESOURCE_NAMES, playerColor } from '../../../shared/constants';
import {
  addToArmy, availableGuildSpells, canBuild, canLearnSpell, cloneArmy, dailyIncome, dayOfWeek, dwellingTier, emptyArmy,
  maxAffordable, recruitCost, townLevel, weekOfDay, weeklyGrowth,
} from '../../../shared/rules';
import { buildingIcon, townPanorama } from '../../render/town';
import { button, costView, fmtNum, fmtShort, h, tabs, tip, type Child } from '../dom';
import { factionCrest, iconEl, resourceIcon, skillIcon, spellIcon, statIcon } from '../icons';
import { playerName, townById, visitingHero, type ModalContext } from './context';
import type { Modal } from './manager';
import { ArmyTransfer, type ArmyRowSpec } from './transfer';
import {
  abilityList, amountPicker, armySlot, canvasImg, colorSwatch, creatureImg, creatureStats, dpr, emptyNote,
  getCreatureSafe, kv, portraitImg, roman,
} from './widgets';
import { openCreatureInfo } from './creature';

type TownTab = 'build' | 'recruit' | 'tavern' | 'guild';

interface TownState {
  townId: string;
  tab: TownTab;
  /** Recruit picker values per creature (absent = default to the maximum). */
  counts: Map<CreatureId, number>;
  /** Recruit into the garrison even when a hero is visiting. */
  toGarrison: boolean;
  transfer: ArmyTransfer;
}

const ZERO: Resources = { gold: 0, wood: 0, ore: 0, aether: 0, moonstone: 0 };

export function openTownScreen(ctx: ModalContext, townId: string, tab?: TownTab): void {
  const town = townById(ctx, townId);
  if (!town) return;
  let modal: Modal | null = null;
  const st: TownState = {
    townId,
    tab: tab ?? 'build',
    counts: new Map(),
    toGarrison: false,
    transfer: new ArmyTransfer(ctx, () => modal?.render(true)),
  };
  modal = ctx.modals.open({
    key: 'town',
    id: 'town-screen',
    title: () => townById(ctx, townId)?.name ?? 'Town',
    size: 'xl',
    bare: true,
    className: 'modal-town',
    events: ['sync', 'you', 'time'],
    alive: () => !!townById(ctx, townId),
    signature: () => {
      const t = townById(ctx, townId);
      if (!t) return '';
      const hero = visitingHero(ctx, t);
      const owner = ctx.store.player(t.owner);
      return JSON.stringify([t, hero, ctx.store.me?.resources, ctx.store.myHeroes().length, ctx.store.config, owner?.name, owner?.color]);
    },
    render: (body, m) => renderTown(ctx, st, body, m),
  });
}

// ----- layout ---------------------------------------------------------------------------------------------

function panoSize(): { w: number; h: number } {
  const w = Math.min(1240, Math.round(window.innerWidth * 0.96)) - 6;
  const hh = Math.round(Math.max(130, Math.min(270, window.innerHeight * 0.27)));
  return { w, h: hh };
}

function renderTown(ctx: ModalContext, st: TownState, body: HTMLElement, modal: Modal): void {
  const town = townById(ctx, st.townId);
  if (!town) return;
  const own = town.owner === ctx.store.playerId;
  // the public view is short: let the dialog shrink to its content instead of the full town height
  modal.dialog.classList.toggle('is-public', !own);
  body.appendChild(townHeader(ctx, town, own));
  if (!own) {
    body.appendChild(publicView(ctx, town));
    return;
  }
  const res = ctx.store.me?.resources ?? ZERO;
  const hero = visitingHero(ctx, town);
  const hasMarket = town.buildings.includes('market');
  const tabStrip = tabs([
    { id: 'build', label: 'Buildings', elId: 'town-tab-build' },
    { id: 'recruit', label: 'Recruit', elId: 'town-tab-recruit' },
    { id: 'tavern', label: 'Tavern', elId: 'town-tab-tavern' },
    { id: 'guild', label: 'Mage Guild', elId: 'town-tab-guild' },
  ], st.tab, (id) => {
    st.tab = id as TownTab;
    modal.render(true);
  }, 'town-tabs');
  const readyCount = BUILDING_ORDER.filter((b) => !town.buildings.includes(b) && canBuild(town, b, res) === null).length;
  tabStrip.setBadge('build', readyCount || null);
  const recruitable = recruitableTiers(town).reduce((n, t) => n + (town.available[FACTIONS[town.faction].creatures[t - 1]] ?? 0), 0);
  tabStrip.setBadge('recruit', recruitable ? fmtNum(recruitable) : null);
  const toolbar = h('div', { class: 'town-toolbar' }, tabStrip.el, h('div', { class: 'town-toolbar-actions' },
    hero ? button('Hero', () => ctx.bridge.openHero(hero.id), { id: 'town-hero-btn', size: 'small', title: `Open ${hero.name}'s hero screen` }) : null,
    button('Marketplace', () => ctx.bridge.openMarket(town.id), {
      id: 'town-market-btn', size: 'small', disabled: !hasMarket, icon: iconEl(resourceIcon('gold', 16)),
      title: hasMarket ? 'Trade resources with merchants and players' : `Build a ${buildingName(town.faction, 'market')} to trade`,
    })));
  let content: HTMLElement;
  switch (st.tab) {
    case 'recruit': content = recruitTab(ctx, st, town, res, hero); break;
    case 'tavern': content = tavernTab(ctx, town, res); break;
    case 'guild': content = guildTab(town, hero); break;
    default: content = buildTab(ctx, town, res);
  }
  body.appendChild(toolbar);
  body.appendChild(h('div', { class: ['town-content', `town-content-${st.tab}`], dataset: { scroll: `town-${st.tab}` }, attrs: { role: 'tabpanel' } }, content));
  body.appendChild(armySection(ctx, st, town, hero));
}

function townHeader(ctx: ModalContext, town: TownObj, own: boolean): HTMLElement {
  const { w, h: hh } = panoSize();
  let pano: HTMLCanvasElement | null = null;
  try {
    pano = townPanorama(town, dpr(w), dpr(hh));
    pano.classList.add('town-pano-canvas');
  } catch (e) {
    console.error('[modals] town panorama failed', e);
  }
  const fac = FACTIONS[town.faction];
  const color = playerColor(ctx.store.colorOf(town.owner));
  const hall = townLevel(town, 'hall');
  const fort = townLevel(town, 'fort');
  const plaque = h('div', { class: 'town-plaque' },
    iconEl(factionCrest(town.faction, 44), 'town-crest'),
    h('div', { class: 'town-plaque-text' },
      h('div', { class: 'town-name' }, town.name),
      h('div', { class: 'town-sub' },
        h('span', fac?.name ?? town.faction), h('span', { class: 'dot-sep' }, '•'),
        colorSwatch(color.main, color.dark), h('span', { class: 'town-owner' }, town.owner ? playerName(ctx, town.owner) : 'Unclaimed'))));
  const chips: Child[] = [];
  if (own) {
    const treasury = town.buildings.includes('treasury') ? fac.treasuryResource : null;
    chips.push(h('span', { class: 'pano-chip' }, iconEl(resourceIcon('gold', 16)), `${fmtNum(HALL_INCOME[hall] ?? 0)} / day`,
      treasury ? h('span', { class: 'pano-chip-extra' }, iconEl(resourceIcon(treasury, 16)), `+1 ${RESOURCE_NAMES[treasury]}`) : null));
    chips.push(h('span', { class: ['pano-chip', town.builtToday ? 'is-done' : 'is-open'] },
      town.builtToday ? 'Built today — come back tomorrow' : 'Ready to build'));
  }
  chips.push(h('span', { class: 'pano-chip' }, iconEl(statIcon('defense', 16)),
    fort ? `${buildingName(town.faction, `fort${fort}` as BuildingId)} (+${FORT_DEFENSE_BONUS[fort]} defense)` : 'No fortifications'));
  return h('div', { class: 'town-header', style: { '--pano-h': `${hh}px` } },
    pano ?? h('div', { class: 'town-pano-fallback' }),
    plaque,
    h('div', { class: 'pano-chips' }, chips));
}

// ----- buildings --------------------------------------------------------------------------------------------

type BuildState = 'built' | 'ready' | 'today' | 'locked' | 'short';

function buildState(town: TownObj, id: BuildingId, res: Resources): { state: BuildState; reason: string | null } {
  if (town.buildings.includes(id)) return { state: 'built', reason: 'Already built' };
  const reason = canBuild(town, id, res);
  if (reason === null) return { state: 'ready', reason };
  if (reason.startsWith('Requires')) return { state: 'locked', reason };
  if (reason.startsWith('Only one')) return { state: 'today', reason };
  return { state: 'short', reason };
}

const STATE_TEXT: Record<BuildState, string> = {
  built: 'Built', ready: 'Can be built', today: 'Already built today', locked: 'Requirements missing', short: 'Not enough resources',
};

function buildTab(ctx: ModalContext, town: TownObj, res: Resources): HTMLElement {
  const grid = h('div', { class: 'build-grid' });
  for (const id of BUILDING_ORDER) {
    const def = BUILDINGS[id];
    const { state } = buildState(town, id, res);
    const missing = def.requires.filter((r) => !town.buildings.includes(r));
    const name = buildingName(town.faction, id);
    const card = h('button', {
      type: 'button',
      class: ['town-build-btn', `is-${state}`],
      dataset: { building: id, state, key: `build-${id}` },
      attrs: { 'aria-label': `${name}: ${STATE_TEXT[state]}` },
      onClick: () => void confirmBuild(ctx, town.id, id),
    },
    h('span', { class: 'bcard-icon' }, canvasImg(buildingIcon(town.faction, id, dpr(60)), 'bcard-img', '', 60),
      state === 'built' ? h('span', { class: 'bcard-check', attrs: { 'aria-hidden': 'true' } }) : null),
    h('span', { class: 'bcard-body' },
      h('span', { class: 'bcard-name' }, name),
      h('span', { class: 'bcard-state' },
        state === 'locked' ? `Requires ${missing.map((r) => buildingName(town.faction, r)).join(', ')}` : STATE_TEXT[state]),
      state === 'built' ? null : costView(def.cost, res, { iconSize: 14, compact: true, freeLabel: 'Free' })));
    tip(card, () => h('div', { class: 'tip-build' }, h('b', name), h('div', def.description), dwellingLine(town, id)));
    grid.appendChild(card);
  }
  return grid;
}

function dwellingLine(town: TownObj, id: BuildingId): HTMLElement | null {
  const tier = dwellingTier(id);
  if (!tier) return null;
  const def = getCreatureSafe(FACTIONS[town.faction].creatures[tier - 1]);
  if (!def) return null;
  const growth = Math.floor(def.growth * (FORT_GROWTH_MULT[townLevel(town, 'fort')] ?? 1));
  return h('div', { class: 'tip-hint' }, `Recruits ${def.plural} — ${growth} per week`);
}

async function confirmBuild(ctx: ModalContext, townId: string, id: BuildingId): Promise<void> {
  const town = townById(ctx, townId);
  if (!town) return;
  const res = ctx.store.me?.resources ?? ZERO;
  const def = BUILDINGS[id];
  const { state, reason } = buildState(town, id, res);
  const reqs = def.requires.map((r) => h('li', { class: town.buildings.includes(r) ? 'req-ok' : 'req-missing' }, buildingName(town.faction, r)));
  const tier = dwellingTier(id);
  const creature = tier ? getCreatureSafe(FACTIONS[town.faction].creatures[tier - 1]) : null;
  const ok = await ctx.modals.confirm({
    title: buildingName(town.faction, id),
    className: 'modal-build',
    message: h('div', { class: 'build-confirm' },
      canvasImg(buildingIcon(town.faction, id, dpr(112)), 'build-confirm-img', '', 112),
      h('div', { class: 'build-confirm-text' },
        h('p', { class: 'build-desc' }, def.description),
        creature ? h('div', { class: 'build-creature' }, creatureImg(creature.id, 48), h('span', `Recruits ${creature.plural}`)) : null,
        reqs.length ? h('div', { class: 'build-reqs' }, h('span', { class: 'build-reqs-label' }, 'Requires'), h('ul', reqs)) : null,
        state === 'built' ? null : h('div', { class: 'build-cost' }, h('span', { class: 'build-cost-label' }, 'Cost'), costView(def.cost, res, { iconSize: 18 })))),
    okText: state === 'built' ? 'Built' : 'Build',
    okDisabled: state === 'ready' ? false : (reason ?? true),
  });
  if (ok) ctx.net.send({ t: 'build', townId, building: id });
}

// ----- recruitment ------------------------------------------------------------------------------------------

function recruitableTiers(town: TownObj): number[] {
  const out: number[] = [];
  for (let t = 1; t <= 7; t++) if (town.buildings.includes(`dwell${t}` as BuildingId)) out.push(t);
  return out;
}

function hasRoom(army: TownObj['garrison'], creature: CreatureId): boolean {
  return addToArmy(cloneArmy(army), creature, 1);
}

function recruitTab(ctx: ModalContext, st: TownState, town: TownObj, res: Resources, hero: Hero | null): HTMLElement {
  const tiers = recruitableTiers(town);
  if (!tiers.length) {
    return emptyNote(`No creature dwellings stand here yet. Raise a ${buildingName(town.faction, 'fort1')}, then build dwellings to recruit creatures.`);
  }
  const toHero = !!hero && !st.toGarrison;
  const wrap = h('div', { class: 'recruit-wrap' });
  if (hero) {
    const opt = (label: string, value: boolean, id: string) => h('label', { class: ['seg-opt', toHero === value && 'is-on'] },
      h('input', {
        type: 'radio', name: 'recruit-dest', id, checked: toHero === value,
        onChange: () => {
          st.toGarrison = !value;
          st.counts.clear();
          ctx.modals.find('town')?.render(true);
        },
      }), h('span', label));
    wrap.appendChild(h('div', { class: 'recruit-dest', attrs: { role: 'radiogroup', 'aria-label': 'Recruit into' } },
      h('span', { class: 'recruit-dest-label' }, 'Recruit into:'),
      opt(`${hero.name}'s army`, true, 'recruit-to-hero'), opt('Garrison', false, 'recruit-to-garrison')));
  }
  const grid = h('div', { class: 'recruit-grid' });
  for (const tier of tiers) grid.appendChild(recruitCard(ctx, st, town, tier, res, toHero ? hero : null));
  wrap.appendChild(grid);
  return wrap;
}

function recruitCard(ctx: ModalContext, st: TownState, town: TownObj, tier: number, res: Resources, hero: Hero | null): HTMLElement {
  const cid = FACTIONS[town.faction].creatures[tier - 1];
  const def = getCreatureSafe(cid);
  if (!def) return h('div');
  const avail = Math.max(0, town.available[cid] ?? 0);
  const afford = maxAffordable(res, def.cost);
  const army = hero ? hero.army : town.garrison;
  const room = hasRoom(army, cid);
  const max = room ? Math.max(0, Math.min(avail, Number.isFinite(afford) ? afford : avail)) : 0;
  const value = Math.min(max, st.counts.get(cid) ?? max);
  const total = h('span', { class: 'rc-total' });
  const recruitBtn = button('Recruit', () => {
    const n = picker.get();
    if (n < 1) return;
    ctx.net.send(hero ? { t: 'recruit', townId: town.id, creature: cid, count: n, toHero: true } : { t: 'recruit', townId: town.id, creature: cid, count: n });
    st.counts.delete(cid);
  }, { variant: 'primary', class: 'recruit-btn', dataset: { creature: cid, key: `recruit-${cid}` } });
  const update = (n: number) => {
    st.counts.set(cid, n);
    total.replaceChildren(n > 0 ? costView(recruitCost(cid, n), res, { iconSize: 16 }) : h('span', { class: 'rc-total-none' }, '—'));
    recruitBtn.disabled = n < 1;
    const label = recruitBtn.querySelector('.btn-label');
    if (label) label.textContent = n > 0 ? `Recruit ${fmtNum(n)}` : 'Recruit';
  };
  const picker = amountPicker({ max, value, key: `rc-${cid}`, label: `Number of ${def.plural}`, onChange: update });
  update(value);
  let note: string | null = null;
  if (!room) note = hero ? `${hero.name}'s army has no free slot` : 'The garrison has no free slot';
  else if (avail === 0) note = 'None available — new recruits arrive each week';
  else if (afford < 1) note = 'Not enough resources';
  const growth = weeklyGrowth(town, tier);
  return h('article', { class: ['recruit-card', max === 0 && 'is-unavailable'], dataset: { creature: cid } },
    h('div', { class: 'rc-art', onClick: () => openCreatureInfo(ctx, cid, { hero }), title: `About ${def.plural}` },
      creatureImg(cid, 104, 'rc-sprite'),
      h('span', { class: 'rc-tier' }, roman(tier))),
    h('div', { class: 'rc-main' },
      h('div', { class: 'rc-head' }, h('span', { class: 'rc-name' }, def.plural),
        h('span', { class: 'rc-avail' }, h('b', fmtNum(avail)), ' available', h('span', { class: 'rc-growth' }, ` (+${growth}/week)`))),
      creatureStats(def),
      abilityList(def),
      h('div', { class: 'rc-cost' }, h('span', { class: 'rc-label' }, 'Each'), costView(def.cost, null, { iconSize: 14 }))),
    h('div', { class: 'rc-buy' },
      picker.el,
      h('div', { class: 'rc-total-row' }, h('span', { class: 'rc-label' }, 'Total'), total),
      note ? h('div', { class: 'rc-note' }, note) : null,
      recruitBtn));
}

// ----- tavern ------------------------------------------------------------------------------------------------

function tavernTab(ctx: ModalContext, town: TownObj, res: Resources): HTMLElement {
  if (!town.buildings.includes('tavern')) {
    return emptyNote(`Build a ${buildingName(town.faction, 'tavern')} to hire heroes.`);
  }
  const cost = ctx.store.config?.heroCost ?? HERO_COST;
  const maxHeroes = ctx.store.config?.maxHeroes ?? MAX_HEROES;
  const count = ctx.store.myHeroes().length;
  const full = count >= maxHeroes;
  const wrap = h('div', { class: 'tavern-wrap' },
    h('div', { class: 'tavern-head' },
      h('span', 'Travellers seeking a banner to serve. New faces arrive every week.'),
      h('span', { class: ['tavern-count', full && 'is-full'] }, `Heroes: ${count} / ${maxHeroes}`)));
  if (!town.tavernOffers.length) {
    wrap.appendChild(emptyNote('The tavern is empty tonight. Come back next week.'));
    return wrap;
  }
  const grid = h('div', { class: 'tavern-grid' });
  town.tavernOffers.forEach((o, i) => {
    const cls = HERO_CLASSES[o.heroClass];
    const short = res.gold < cost;
    const reason = full ? `You already lead ${count} heroes (maximum ${maxHeroes})` : short ? 'Not enough gold' : null;
    grid.appendChild(h('article', { class: 'offer-card', dataset: { offer: i } },
      h('div', { class: 'offer-portrait' }, portraitImg(o, 116)),
      h('div', { class: 'offer-main' },
        h('div', { class: 'offer-name' }, o.name),
        h('div', { class: 'offer-class' }, iconEl(factionCrest(o.faction, 18), 'offer-crest'),
          `${cls?.name ?? o.heroClass} · ${FACTIONS[o.faction]?.short ?? o.faction} · ${cls?.kind === 'magic' ? 'Magic' : 'Might'}`),
        cls ? h('div', { class: 'offer-stats' }, (['attack', 'defense', 'power', 'knowledge'] as const).map((s) =>
          h('span', { class: 'offer-stat', title: s[0].toUpperCase() + s.slice(1) }, iconEl(statIcon(s, 22)), h('b', String(cls.start[s]))))) : null,
        cls ? h('div', { class: 'offer-skills' }, cls.startSkills.map((sk) => {
          const el = h('span', { class: 'offer-skill' }, iconEl(skillIcon(sk.id, 22)), `${SKILL_LEVEL_NAMES[sk.level]} ${SKILLS[sk.id].name}`);
          return el;
        }), cls.startSpells.map((sp) => h('span', { class: 'offer-skill' }, iconEl(spellIcon(sp, 22)), getSpell(sp).name))) : null,
        h('div', { class: 'offer-buy' },
          costView({ gold: cost }, res, { iconSize: 16 }),
          button('Hire', () => ctx.net.send({ t: 'hireHero', townId: town.id, offer: i }), {
            variant: 'primary', class: 'hire-btn', dataset: { offer: i, key: `hire-${i}` }, disabled: !!reason, title: reason ?? `Hire ${o.name}`,
          })),
        reason ? h('div', { class: 'offer-note' }, reason) : null)));
  });
  wrap.appendChild(grid);
  wrap.appendChild(tavernTalk(ctx, town));
  return wrap;
}

/** Hints dressed up as tavern gossip; picked by the day number so they do not flicker on re-render. */
const GOSSIP: string[] = [
  'An old sergeant swears that a town behind stout walls breeds recruits faster and fights harder.',
  'A grizzled prospector claims an unguarded mine pays its new owner every single day.',
  'A hooded scholar insists the upper floors of a mage guild hold spells of the second and third circle.',
  'Pilgrims speak of wayside shrines where a wise hero may learn a spell for free.',
  'A carter grumbles that heroes march farther over roads than through swamp or snow.',
  'A minstrel sings that in battle the swiftest creatures always strike first.',
  'A tired courier warns that unspent movement is lost when a new day dawns.',
  'Merchants mutter that every marketplace you own sweetens the rates of the next trade.',
];

function tavernTalk(ctx: ModalContext, town: TownObj): HTMLElement {
  const lines: Child[] = [];
  const day = ctx.store.time?.day ?? 1;
  const left = 7 - dayOfWeek(day);
  lines.push(left === 0
    ? 'The innkeeper airs the guest rooms: new travellers arrive tomorrow, with the new week.'
    : `New travellers are expected at the start of week ${weekOfDay(day) + 1}, in ${left} ${left === 1 ? 'day' : 'days'}.`);
  const top = ctx.store.leaderboard[0];
  if (top) {
    lines.push(top.playerId === ctx.store.playerId
      ? `Mugs are raised to your name: you lead the Hall of Renown with ${fmtNum(top.score)} renown.`
      : `Folk say ${top.name} is the mightiest lord in Aethra, with ${fmtNum(top.score)} renown.`);
  }
  const offers = ctx.store.orders.filter((o) => o.seller !== ctx.store.playerId).length;
  if (offers && town.buildings.includes('market')) {
    lines.push(`Traders whisper of ${offers} open ${offers === 1 ? 'offer' : 'offers'} at the Trading Post.`);
  }
  lines.push(GOSSIP[day % GOSSIP.length], GOSSIP[(day + 3) % GOSSIP.length]);
  return h('section', { class: 'tavern-talk', attrs: { 'aria-label': 'Tavern talk' } },
    h('div', { class: 'tavern-talk-title' }, 'Overheard at the bar'),
    h('ul', lines.map((l) => h('li', l))));
}

// ----- mage guild --------------------------------------------------------------------------------------------

function guildTab(town: TownObj, hero: Hero | null): HTMLElement {
  const level = townLevel(town, 'guild');
  if (level === 0) {
    return emptyNote(`Build a ${buildingName(town.faction, 'guild1')} to study the arcane arts. Visiting heroes learn its spells and regain all mana.`);
  }
  const available = new Set(availableGuildSpells(town));
  const wrap = h('div', { class: 'guild-wrap' },
    h('p', { class: 'guild-head' }, `${buildingName(town.faction, `guild${level}` as BuildingId)}: heroes entering the town learn these spells and regain all their mana.`));
  for (let circle = 1; circle <= 3; circle++) {
    const row = h('div', { class: 'guild-circle' }, h('div', { class: 'guild-circle-label' }, h('span', 'Circle'), h('b', roman(circle))));
    if (circle <= level) {
      const spells = town.guildSpells.filter((s) => available.has(s) && getSpell(s).level === circle);
      if (!spells.length) row.appendChild(emptyNote('No spells of this circle.'));
      for (const s of spells) {
        const def = getSpell(s);
        let badge: HTMLElement | null = null;
        if (hero) {
          if (hero.spells.includes(s)) badge = h('span', { class: 'spell-badge is-known' }, `Known by ${hero.name}`);
          else if (!canLearnSpell(hero, s)) badge = h('span', { class: 'spell-badge is-blocked' }, 'Requires Wisdom');
          else badge = h('span', { class: 'spell-badge' }, 'Re-enter the town to learn');
        }
        row.appendChild(h('div', { class: 'guild-spell', dataset: { spell: s } },
          iconEl(spellIcon(s, 48), 'guild-spell-icon'),
          h('div', { class: 'guild-spell-text' },
            h('div', { class: 'guild-spell-name' }, def.name, h('span', { class: 'guild-spell-mana' }, `${def.mana} mana`)),
            h('div', { class: 'guild-spell-desc' }, def.description),
            badge)));
      }
    } else {
      row.appendChild(h('div', { class: 'guild-sealed' },
        h('span', { class: 'guild-seal', attrs: { 'aria-hidden': 'true' } }),
        h('span', `Build the ${buildingName(town.faction, `guild${circle}` as BuildingId)} to reveal two spells of the ${['', 'first', 'second', 'third'][circle]} circle.`)));
    }
    wrap.appendChild(row);
  }
  return wrap;
}

// ----- armies ---------------------------------------------------------------------------------------------------

function armySection(ctx: ModalContext, st: TownState, town: TownObj, hero: Hero | null): HTMLElement {
  const gRow: ArmyRowSpec = { ref: { kind: 'garrison', id: town.id }, army: town.garrison, label: 'Garrison', isHero: false };
  const hRow: ArmyRowSpec = hero
    ? { ref: { kind: 'hero', id: hero.id }, army: hero.army, label: hero.name, isHero: true, hero }
    : { ref: { kind: 'hero', id: '' }, army: emptyArmy(), label: 'Visiting hero', isHero: true, disabled: true };
  st.transfer.setRows(hero ? [gRow, hRow] : [gRow]);
  const fort = townLevel(town, 'fort');
  const gLead = h('div', { class: 'army-lead' },
    h('span', { class: 'army-lead-art' }, canvasImg(buildingIcon(town.faction, fort ? (`fort${fort}` as BuildingId) : 'hall1', dpr(56)), 'army-lead-img', '', 56)),
    h('span', { class: 'army-lead-name' }, 'Garrison'));
  const hLead = hero
    ? h('button', { type: 'button', class: 'army-lead is-hero', id: 'town-visitor-portrait', onClick: () => ctx.bridge.openHero(hero.id), title: `Open ${hero.name}` },
      h('span', { class: 'army-lead-art' }, portraitImg(hero, 56)),
      h('span', { class: 'army-lead-name' }, hero.name))
    : h('div', { class: 'army-lead is-empty' }, h('span', { class: 'army-lead-art' }), h('span', { class: 'army-lead-name' }, 'No visiting hero'));
  return h('div', { class: 'town-armies' },
    h('div', { class: 'town-army-rows' },
      h('div', { class: 'army-row', id: 'town-garrison-row' }, gLead, st.transfer.slots(gRow)),
      h('div', { class: 'army-row', id: 'town-visitor-row' }, hLead, st.transfer.slots(hRow)),
      st.transfer.hint()),
    treasuryBox(ctx));
}

/** The lord's treasury and kingdom-wide daily income, beside the army rows. */
function treasuryBox(ctx: ModalContext): HTMLElement {
  const res = ctx.store.me?.resources ?? ZERO;
  let income: Resources = ZERO;
  try {
    income = dailyIncome(ctx.store.playerId ?? '', ctx.store.objects.values(), ctx.store.myHeroes());
  } catch {
    income = ZERO;
  }
  return h('div', { class: 'town-treasury', id: 'town-treasury', attrs: { role: 'group', 'aria-label': 'Treasury' } },
    h('div', { class: 'town-treasury-title' }, 'Treasury'),
    h('div', { class: 'town-treasury-grid' }, RESOURCE_IDS.map((r) => {
      const cell = h('div', { class: ['tt-cell', `tt-${r}`] },
        iconEl(resourceIcon(r, r === 'gold' ? 22 : 18), 'tt-icon'),
        h('span', { class: 'tt-amount' }, r === 'gold' ? fmtNum(res[r]) : fmtShort(res[r])),
        income[r] ? h('span', { class: 'tt-income' }, `+${fmtShort(income[r])}`) : null);
      return tip(cell, `${RESOURCE_NAMES[r]}: ${fmtNum(res[r])}${income[r] ? ` (+${fmtNum(income[r])} per day)` : ''}`);
    })));
}

// ----- public view (not your town) ---------------------------------------------------------------------------

function publicView(ctx: ModalContext, town: TownObj): HTMLElement {
  const ally = !!town.owner && ctx.store.isAlly(town.owner);
  const hall = townLevel(town, 'hall');
  const fort = townLevel(town, 'fort');
  const guild = townLevel(town, 'guild');
  const fac = FACTIONS[town.faction];
  const info = h('div', { class: 'town-public-info' },
    kv('Lord', town.owner ? playerName(ctx, town.owner) : town.startSite ? 'Unclaimed — reserved for new lords' : 'Neutral'),
    kv('Faction', fac?.name ?? town.faction),
    kv('Seat', hall ? buildingName(town.faction, `hall${hall}` as BuildingId) : 'None'),
    kv('Fortifications', fort ? `${buildingName(town.faction, `fort${fort}` as BuildingId)} (+${FORT_DEFENSE_BONUS[fort]} defense)` : 'None'),
    kv('Mage guild', guild ? `Level ${guild}` : 'None'),
    kv('Buildings', String(town.buildings.length)));
  const slots = h('div', { class: 'army-slots is-readonly' });
  for (let i = 0; i < 7; i++) {
    const s = town.garrison[i] ?? null;
    slots.appendChild(armySlot({
      stack: s, exact: ally, label: `Garrison slot ${i + 1}`,
      onInfo: s ? () => openCreatureInfo(ctx, s.creature, { count: s.count, exact: ally }) : undefined,
      onClick: s ? () => openCreatureInfo(ctx, s.creature, { count: s.count, exact: ally }) : undefined,
    }));
  }
  return h('div', { class: 'town-public' },
    info,
    h('div', { class: 'town-armies' }, h('div', { class: 'army-row' },
      h('div', { class: 'army-lead' }, h('span', { class: 'army-lead-art' }, iconEl(factionCrest(town.faction, 48))), h('span', { class: 'army-lead-name' }, 'Garrison')),
      slots)),
    h('p', { class: 'town-public-note' }, ally
      ? 'An allied town: its lord commands its buildings, dwellings and tavern.'
      : 'Only the lord of this town may see its dwellings, tavern and mage guild.'));
}
