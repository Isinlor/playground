// Level-up dialog (owner: agent "ui-modals"): the level reached, the primary stat gained, and up to two
// secondary-skill options (#levelup-choice-0 / #levelup-choice-1) -> {t:'levelUp', heroId, skill}.
// Several pending level-ups are answered one after another; the dialog closes when none remain.
import type { Hero, SkillId } from '../../../shared/types';
import { MAX_SKILLS } from '../../../shared/constants';
import { SKILLS, SKILL_LEVEL_NAMES, skillDescription } from '../../../shared/data/skills';
import { HERO_CLASSES } from '../../../shared/data/factions';
import { skillLevel } from '../../../shared/rules';
import { button, h } from '../dom';
import { iconEl, skillIcon, statIcon } from '../icons';
import { ownHero, type ModalContext } from './context';
import { portraitImg } from './widgets';

const STAT_LABEL = { attack: 'Attack', defense: 'Defense', power: 'Power', knowledge: 'Knowledge' } as const;
/** Re-enable the choices if the server neither moved on nor refused within this time (ms). */
const ANSWER_TIMEOUT = 5000;

/**
 * Why an offered option can no longer be taken (earlier choices of the same batch maxed it or filled the
 * skill slots), or null. Mirrors skillOptionApplicable in shared/rules.ts, which rejects such picks.
 */
function obsoleteReason(hero: Pick<Hero, 'skills'>, id: SkillId): string | null {
  const owned = hero.skills.find((s) => s.id === id);
  if (owned) return owned.level >= 3 ? 'Already at Expert level' : null;
  return hero.skills.length >= MAX_SKILLS ? `No free skill slot (${MAX_SKILLS} skills)` : null;
}

export function openLevelUpDialog(ctx: ModalContext, heroId: string): void {
  const h0 = ownHero(ctx, heroId);
  if (!h0 || !h0.levelUps?.length) return;
  /** Level of the choice already answered (buttons stay disabled until the server moves on or refuses). */
  let answered: number | null = null;
  let timer: ReturnType<typeof setTimeout> | null = null;
  const unanswer = () => {
    if (timer) clearTimeout(timer);
    timer = null;
    if (answered === null) return;
    answered = null;
    ctx.modals.find('levelup')?.render(true);
  };
  // a refused choice (store 'error' -> toast) must not leave the dialog waiting forever
  const offError = ctx.store.on('error', unanswer);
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
    focus: '#levelup-choice-0:not([disabled]), #levelup-choice-1:not([disabled]), #levelup-continue',
    onClose: () => {
      offError();
      if (timer) clearTimeout(timer);
    },
    render: (body) => {
      const hero = ownHero(ctx, heroId);
      const choice = hero?.levelUps?.[0];
      if (!hero || !choice) return;
      if (answered !== null && answered !== choice.level) {
        answered = null;
        if (timer) clearTimeout(timer);
        timer = null;
      }
      const busy = answered === choice.level;
      const pick = (skill: SkillId | null) => {
        if (answered === choice.level) return;
        answered = choice.level;
        ctx.net.send({ t: 'levelUp', heroId, skill });
        if (timer) clearTimeout(timer);
        timer = setTimeout(unanswer, ANSWER_TIMEOUT);
        ctx.modals.find('levelup')?.render(true);
      };
      // options made obsolete by earlier choices of the same batch cannot be taken any more
      const usable = choice.skillOptions.filter((id) => !obsoleteReason(hero, id));
      const cls = HERO_CLASSES[hero.heroClass];
      body.appendChild(h('div', { class: 'lu-hero' },
        h('div', { class: 'lu-portrait' }, h('span', { class: 'lu-rays', attrs: { 'aria-hidden': 'true' } }), portraitImg(hero, 104)),
        h('div', { class: 'lu-text' },
          h('div', { class: 'lu-level' }, `Level ${choice.level}`),
          h('div', { class: 'lu-name' }, `${hero.name} grows in experience`),
          h('div', { class: 'lu-class' }, cls?.name ?? ''),
          h('div', { class: 'lu-stat' }, iconEl(statIcon(choice.stat, 28)), h('span', `+1 ${STAT_LABEL[choice.stat]}`)))));
      if (usable.length) {
        body.appendChild(h('p', { class: 'lu-prompt' }, usable.length > 1 ? 'Choose a secondary skill:' : 'Your secondary skill:'));
        body.appendChild(h('div', { class: 'lu-choices' }, choice.skillOptions.map((id, i) => {
          const cur = skillLevel(hero, id);
          const gone = obsoleteReason(hero, id);
          const next = gone ? cur : Math.min(3, cur + 1);
          const def = SKILLS[id];
          return h('button', {
            type: 'button', class: ['levelup-choice', busy && 'is-busy', gone && 'is-obsolete'], id: `levelup-choice-${i}`, disabled: busy || !!gone,
            dataset: { skill: id },
            title: gone ?? undefined,
            attrs: { 'aria-label': gone ? `${def?.name ?? id}: ${gone}` : `${SKILL_LEVEL_NAMES[next]} ${def?.name ?? id}: ${skillDescription(id, next)}` },
            onClick: () => pick(id),
          },
          iconEl(skillIcon(id, 64), 'lu-choice-icon'),
          h('span', { class: 'lu-choice-text' },
            h('span', { class: 'lu-choice-tag' }, gone ?? (cur ? `Upgrade to ${SKILL_LEVEL_NAMES[next]}` : 'New skill')),
            h('span', { class: 'lu-choice-name' }, `${SKILL_LEVEL_NAMES[next]} ${def?.name ?? id}`),
            h('span', { class: 'lu-choice-desc' }, skillDescription(id, next))));
        })));
      } else {
        body.appendChild(h('p', { class: 'lu-prompt' }, choice.skillOptions.length
          ? 'The skills offered this time are already mastered — the stat increase is the reward.'
          : 'There is no new skill to learn this time — the stat increase is the reward.'));
        body.appendChild(h('div', { class: 'modal-actions' }, button('Continue', () => pick(null), { id: 'levelup-continue', variant: 'primary', disabled: busy })));
      }
      const more = hero.levelUps.length - 1;
      if (more > 0) body.appendChild(h('p', { class: 'lu-more' }, `${more} more level-up${more > 1 ? 's' : ''} to choose after this one.`));
    },
  });
}
