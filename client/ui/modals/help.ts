// "How to play" (opened from the game menu or with "?"): the rules a new lord needs, in short sections,
// plus every keyboard shortcut. Static text; the day length and protection period come from the server.
import { NEWCOMER_PROTECTION_DAYS } from '../../../shared/constants';
import { h, sectionTitle } from '../dom';
import type { ModalContext } from './context';
import './help.css';

interface HelpSection {
  title: string;
  lines: string[];
}

/** "3 minutes", "90 seconds", "1 hour". */
function fmtDuration(ms: number): string {
  const s = Math.round(ms / 1000);
  if (s < 120 && s % 60 !== 0) return `${s} seconds`;
  const m = Math.round(s / 60);
  if (m === 1) return '1 minute';
  if (m < 120) return `${m} minutes`;
  const hrs = Math.round(m / 60);
  return hrs === 1 ? '1 hour' : `${hrs} hours`;
}

export function helpSections(dayLengthMs: number | null): HelpSection[] {
  const day = dayLengthMs && dayLengthMs > 0 ? `Each game day lasts ${fmtDuration(dayLengthMs)} of real time` : 'Game days pass in real time';
  return [
    {
      title: 'Your realm',
      lines: [
        'You begin with one town, one hero and a small army.',
        `${day} and the clock at the top shows how much of today is left. At every dawn your heroes regain their movement and every lord, online or not, collects income from towns and mines. Each week the creatures in your dwellings multiply.`,
      ],
    },
    {
      title: 'The adventure map',
      lines: [
        'Click a hero to select it, then click a tile to see the path: green steps can be walked today, red ones lie beyond today\'s movement. Click the same tile again to march.',
        'Walk onto resources, chests and artifacts to take them. Capture mines for daily income, and visit shrines, statues and wells. Monsters guard the tiles around them. Lands no hero, town or ally of yours has seen stay dark.',
        'Drag the map, or use the arrow keys or WASD, to look around. Right-click anything for details.',
      ],
    },
    {
      title: 'Towns',
      lines: [
        'Open a town from the panel on the right or with T. A town raises one building a day: the hall raises income, the fort strengthens walls and creature growth, dwellings let you recruit creatures, the mage guild teaches spells, the tavern hires more heroes and the marketplace trades resources.',
        'A hero standing at the town gate can swap creatures with the garrison.',
      ],
    },
    {
      title: 'Heroes',
      lines: [
        'Heroes gain experience in battle. At each new level a hero raises a primary skill and learns or improves a secondary skill. A hero leads up to seven creature stacks, wears artifacts and casts spells from the spellbook.',
      ],
    },
    {
      title: 'Battles',
      lines: [
        'Walking into monsters, an enemy hero or an enemy town starts a battle on a hex field. Creatures act in order of speed: each can move, attack, shoot, wait or defend, and a creature that is attacked strikes back once per round. Your hero can cast one spell per round.',
        'Press Auto to let the computer fight for you. Retreat brings your hero back to your nearest town with the surviving creatures and every artifact. Against other lords every turn has a time limit, and a lord who is away is played by the computer.',
      ],
    },
    {
      title: 'Other lords',
      lines: [
        'Talk on the global and alliance channels, or whisper with /w name message. Found or join an alliance: allies share their sight and cannot attack each other.',
        'Post and accept offers on the trading post; the goods are held safe until an offer is taken. The Hall of Renown ranks every lord by towns, mines, hero levels and army strength.',
        `New lords are protected from attacks for their first ${NEWCOMER_PROTECTION_DAYS} game days.`,
      ],
    },
  ];
}

export const HELP_KEYS: { group: string; keys: [string, string][] }[] = [
  {
    group: 'Adventure map',
    keys: [
      ['H', 'Hero screen'], ['T', 'Town screen'], ['M', 'Market'], ['K', 'Kingdom overview'], ['L', 'Hall of Renown'],
      ['C', 'Chat'], ['N / Space', 'Next hero'], ['Arrows / WASD', 'Scroll the map'], ['?', 'This help'], ['Esc', 'Close a dialog'],
    ],
  },
  {
    group: 'Battle',
    keys: [['W', 'Wait'], ['D', 'Defend'], ['S', 'Spellbook'], ['A', 'Auto'], ['R', 'Retreat'], ['Space', 'Skip the animation']],
  },
];

export function openHelpDialog(ctx: ModalContext): void {
  ctx.modals.open({
    key: 'help',
    id: 'help-dialog',
    size: 'lg',
    className: 'modal-help',
    title: 'How to play',
    events: [],
    signature: () => String(ctx.store.config?.dayLengthMs ?? 0),
    render: (body) => {
      const wrap = h('div', { class: 'help-body', dataset: { scroll: 'help' } });
      const text = h('div', { class: 'help-cols' });
      for (const s of helpSections(ctx.store.config?.dayLengthMs ?? null)) {
        text.appendChild(h('section', { class: 'help-sec' }, sectionTitle(s.title), ...s.lines.map((line) => h('p', { class: 'help-text' }, line))));
      }
      wrap.append(text, sectionTitle('Keyboard'));
      const cols = h('div', { class: 'help-keys' });
      for (const g of HELP_KEYS) {
        const grid = h('div', { class: 'help-key-grid' }, h('div', { class: 'help-key-group' }, g.group));
        for (const [k, label] of g.keys) grid.append(h('span', { class: 'kbd' }, k), h('span', label));
        cols.appendChild(grid);
      }
      wrap.appendChild(cols);
      body.appendChild(wrap);
    },
  });
}
