// Level-up dialog (owner: agent "ui-modals"): the level reached, the primary stat gained, and up to two
// secondary-skill options (#levelup-choice-0 / #levelup-choice-1) -> {t:'levelUp', heroId, skill}.
// Several pending level-ups are answered one after another; the dialog closes when none remain.
import type { SkillId } from '../../../shared/types';
import { SKILLS, SKILL_LEVEL_NAMES, skillDescription } from '../../../shared/data/skills';
import { HERO_CLASSES } from '../../../shared/data/factions';
import { skillLevel } from '../../../shared/rules';
import { button, h } from '../dom';
import { iconEl, skillIcon, statIcon } from '../icons';
import { ownHero, type ModalContext } from './context';
import { portraitImg } from './widgets';

const STAT_LABEL = { attack: 'Attack', defense: 'Defense', power: 'Power', knowledge: 'Knowledge' } as const;

export function openLevelUpDialog(ctx: ModalContext, heroId: string): void {
  const h0 = ownHero(ctx, heroId);
  if (!h0 || !h0.levelUps?.length) return;
  /** Level of the choice already answered (buttons stay disabled until the server moves on). */
  let answered: number | null = null;
  ctx.modals.open({
    key: 'levelup',
    id: 'levelup-dialog',
    size: 'md',
    className: 'modal-levelup',
    title: 'Level Up!',
    events: ['sync'],
    alive: () => (ownHero(ctx, heroId)?.levelUps?.length ?? 0) > 0,
    signature: () => {
      const hero = ownHero(ctx, heroId);
      return JSON.stringify([hero?.levelUps, hero?.skills, answered]);
    },
    focus: '#levelup-choice-0, #levelup-continue',
    render: (body) => {
      const hero = ownHero(ctx, heroId);
      const choice = hero?.levelUps?.[0];
      if (!hero || !choice) return;
      if (answered !== null && answered !== choice.level) answered = null;
      const busy = answered === choice.level;
      const pick = (skill: SkillId | null) => {
        if (answered === choice.level) return;
        answered = choice.level;
        ctx.net.send({ t: 'levelUp', heroId, skill });
        ctx.modals.find('levelup')?.render(true);
      };
      const cls = HERO_CLASSES[hero.heroClass];
      body.appendChild(h('div', { class: 'lu-hero' },
        h('div', { class: 'lu-portrait' }, h('span', { class: 'lu-rays', attrs: { 'aria-hidden': 'true' } }), portraitImg(hero, 104)),
        h('div', { class: 'lu-text' },
          h('div', { class: 'lu-level' }, `Level ${choice.level}`),
          h('div', { class: 'lu-name' }, `${hero.name} grows in experience`),
          h('div', { class: 'lu-class' }, cls?.name ?? ''),
          h('div', { class: 'lu-stat' }, iconEl(statIcon(choice.stat, 28)), h('span', `+1 ${STAT_LABEL[choice.stat]}`)))));
      if (choice.skillOptions.length) {
        body.appendChild(h('p', { class: 'lu-prompt' }, 'Choose a secondary skill:'));
        body.appendChild(h('div', { class: 'lu-choices' }, choice.skillOptions.map((id, i) => {
          const cur = skillLevel(hero, id);
          const next = Math.min(3, cur + 1);
          const def = SKILLS[id];
          return h('button', {
            type: 'button', class: ['levelup-choice', busy && 'is-busy'], id: `levelup-choice-${i}`, disabled: busy,
            dataset: { skill: id },
            attrs: { 'aria-label': `${SKILL_LEVEL_NAMES[next]} ${def?.name ?? id}: ${skillDescription(id, next)}` },
            onClick: () => pick(id),
          },
          iconEl(skillIcon(id, 64), 'lu-choice-icon'),
          h('span', { class: 'lu-choice-text' },
            h('span', { class: 'lu-choice-tag' }, cur ? `Upgrade to ${SKILL_LEVEL_NAMES[next]}` : 'New skill'),
            h('span', { class: 'lu-choice-name' }, `${SKILL_LEVEL_NAMES[next]} ${def?.name ?? id}`),
            h('span', { class: 'lu-choice-desc' }, skillDescription(id, next))));
        })));
      } else {
        body.appendChild(h('p', { class: 'lu-prompt' }, 'There is no new skill to learn this time — the stat increase is the reward.'));
        body.appendChild(h('div', { class: 'modal-actions' }, button('Continue', () => pick(null), { id: 'levelup-continue', variant: 'primary', disabled: busy })));
      }
      const more = hero.levelUps.length - 1;
      if (more > 0) body.appendChild(h('p', { class: 'lu-more' }, `${more} more level-up${more > 1 ? 's' : ''} to choose after this one.`));
    },
  });
}
