// Private dev preview for the ui-core building blocks (agent: ui-core): every procedural icon at UI sizes on
// wood and parchment, plus the shared widgets from client/ui/dom.ts (buttons, meters, costs, tabs, panels).
// Open /client/dev/preview-ui.html with the Vite dev server. ?only=icons|widgets narrows the page.
import '../ui/styles.css';
import { RESOURCE_IDS, PRIMARY_STATS, FACTION_IDS, type SkillId, type SpellId } from '../../shared/types';
import { SPELLS } from '../../shared/data/spells';
import { SKILLS } from '../../shared/data/skills';
import { ARTIFACTS } from '../../shared/data/artifacts';
import {
  button, costView, divider, gainView, h, iconText, kbd, meter, panel, parchment, sectionTitle, tabs,
} from '../ui/dom';
import {
  artifactIcon, factionCrest, iconEl, installThemeTextures, miscIcon, resourceIcon, skillIcon, spellIcon,
  statIcon, type MiscIconName,
} from '../ui/icons';

const MISC: MiscIconName[] = [
  'movement', 'mana', 'xp', 'morale', 'luck', 'hp', 'speed', 'damage', 'attack', 'defense', 'shots', 'crown', 'clock',
  'power', 'knowledge', 'hammer', 'castle', 'scroll',
];

installThemeTextures();
const only = new URLSearchParams(location.search).get('only');
const root = document.getElementById('preview-root')!;
for (const el of [document.documentElement, document.body]) {
  el.style.overflow = 'auto';
  el.style.height = 'auto';
}
document.body.style.padding = '12px';

function row(label: string, items: Node[]): HTMLElement {
  return h('div', { style: { display: 'flex', alignItems: 'center', gap: 8, flexWrap: 'wrap', margin: '4px 0' } },
    h('span', { class: 'muted', style: { width: 120, flex: 'none', fontSize: 12 } }, label), ...items);
}

function iconSection(title: string, onParchment: boolean): HTMLElement {
  const sizes = [14, 16, 22, 32, 48];
  const rows: HTMLElement[] = [];
  for (const s of [16, 22, 32]) rows.push(row(`resource ${s}`, RESOURCE_IDS.map((r) => iconEl(resourceIcon(r, s)))));
  for (const s of [14, 16, 22, 32]) rows.push(row(`misc ${s}`, MISC.map((m) => iconEl(miscIcon(m, s)))));
  for (const s of sizes) rows.push(row(`stat ${s}`, PRIMARY_STATS.map((st) => iconEl(statIcon(st, s)))));
  for (const s of [24, 32, 48]) rows.push(row(`skill ${s}`, (Object.keys(SKILLS) as SkillId[]).map((k) => iconEl(skillIcon(k, s)))));
  for (const s of [24, 32, 48]) rows.push(row(`spell ${s}`, (Object.keys(SPELLS) as SpellId[]).map((k) => iconEl(spellIcon(k, s)))));
  for (const s of [24, 32, 48]) rows.push(row(`artifact ${s}`, Object.keys(ARTIFACTS).map((k) => iconEl(artifactIcon(k, s)))));
  for (const s of [16, 24, 32, 48]) rows.push(row(`crest ${s}`, FACTION_IDS.map((f) => iconEl(factionCrest(f, s)))));
  return onParchment
    ? panel({ title, parchment: true, class: 'preview-block' }, h('div', { style: { padding: 10 } }, rows))
    : panel({ title, class: 'preview-block' }, h('div', { style: { padding: 10 } }, rows));
}

function widgetSection(): HTMLElement {
  const have = { gold: 1200, wood: 4, ore: 10, aether: 0, moonstone: 2 };
  const t = tabs([
    { id: 'a', label: 'Global' }, { id: 'b', label: 'Alliance' }, { id: 'c', label: 'Whisper' },
  ], 'a', () => undefined);
  t.setBadge('c', 3);
  return panel({ title: 'Widgets', class: 'preview-block' }, h('div', { style: { padding: 12, display: 'flex', flexDirection: 'column', gap: 10 } },
    row('buttons', [
      button('Default', () => undefined),
      button('Primary', () => undefined, { variant: 'primary' }),
      button('Danger', () => undefined, { variant: 'danger' }),
      button('Ghost', () => undefined, { variant: 'ghost' }),
      button('Disabled', () => undefined, { disabled: true }),
      button('Hero', () => undefined, { icon: iconEl(miscIcon('attack', 16)), hotkey: 'H' }),
    ]),
    row('sizes', [
      button('Small', () => undefined, { size: 'small' }),
      button('Normal', () => undefined),
      button('Large', () => undefined, { size: 'large', variant: 'primary' }),
      button('', () => undefined, { class: 'btn-icon', icon: iconEl(miscIcon('crown', 18)), title: 'Icon only' }),
    ]),
    row('meters', [
      h('div', { style: { width: 180 } }, meter(900, 1440, { kind: 'movement' })),
      h('div', { style: { width: 180 } }, meter(7, 20, { kind: 'mana', label: 'Mana' })),
      h('div', { style: { width: 180 } }, meter(60, 100, { kind: 'xp', textOverride: '1,200 / 2,000 xp' })),
      h('div', { style: { width: 180 } }, meter(30, 40, { kind: 'hp' })),
    ]),
    row('costs', [
      costView({ gold: 1000, wood: 5 }, have),
      costView({ gold: 2500, ore: 5, aether: 2 }, have),
      costView({}, have),
      gainView({ gold: 1500, wood: 2, moonstone: 1 }),
    ]),
    row('tabs', [h('div', { style: { width: 320 } }, t.el)]),
    row('text', [
      sectionTitle('Section title'), h('span', { class: 'chip' }, '2/4'), kbd('Esc'),
      iconText(miscIcon('movement', 16), '1,440'), h('span', { class: 'gold-text' }, 'gold text'),
    ]),
    divider(),
    parchment(h('b', 'Parchment block. '), 'Text-heavy content sits on parchment with ink-colored text.',
      h('div', { style: { marginTop: 6 } }, costView({ gold: 5000, wood: 20 }, have))),
  ));
}

if (!only || only === 'icons') {
  root.append(iconSection('Icons on wood', false), iconSection('Icons on parchment', true));
}
if (!only || only === 'widgets') root.append(widgetSection());
for (const el of Array.from(root.querySelectorAll<HTMLElement>('.preview-block'))) el.style.margin = '0 0 14px';
