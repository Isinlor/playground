// Creature info card (owner: agent "ui-modals"): large sprite, stats (with the leading hero's bonuses),
// abilities, growth, cost and lore. Opened from any army slot (right-click / Details) and the hero screen.
import type { CreatureId, Hero } from '../../../shared/types';
import { FACTIONS } from '../../../shared/data/factions';
import { costView, fmtNum, h, parchment } from '../dom';
import type { ModalContext } from './context';
import { abilityList, countDescriptor, creatureImg, creatureStats, creatureTierLine, getCreatureSafe } from './widgets';

export interface CreatureInfoOptions {
  count?: number;
  /** Show the exact count (default true) or only a descriptor. */
  exact?: boolean;
  /** Hero leading the stack: attack/defense bonuses are added to the shown stats. */
  hero?: Hero | null;
}

export function openCreatureInfo(ctx: ModalContext, creature: CreatureId, opts: CreatureInfoOptions = {}): void {
  const def = getCreatureSafe(creature);
  if (!def) return;
  const tint = def.faction === 'neutral' ? '#6d6a5e' : FACTIONS[def.faction].colors.primary;
  ctx.modals.open({
    key: 'creature-info',
    id: 'creature-info',
    title: def.name,
    size: 'md',
    className: 'modal-creature',
    keepInBattle: true,
    render: (body) => {
      const count = opts.count && opts.count > 0 ? opts.count : null;
      const plate = count == null ? null
        : h('div', { class: 'ci-count' }, opts.exact === false ? countDescriptor(count).word : fmtNum(count));
      const art = h('div', { class: 'ci-art', style: { '--ci-tint': tint } },
        creatureImg(def.id, 176, 'ci-sprite'), plate);
      const details = h('div', { class: 'ci-details' },
        h('div', { class: 'ci-tier' }, creatureTierLine(def)),
        creatureStats(def, { hero: opts.hero ?? null, growth: def.growth }),
        abilityList(def),
        h('div', { class: 'ci-cost' }, h('span', { class: 'ci-cost-label' }, 'Cost per creature'), costView(def.cost, null, { iconSize: 16 })),
        opts.hero ? h('p', { class: 'ci-note' }, `Includes ${opts.hero.name}'s attack and defense.`) : null);
      body.appendChild(h('div', { class: 'ci-wrap' }, art, details));
      body.appendChild(parchment(h('p', { class: 'ci-lore' }, def.description)));
    },
  });
}
