// Hero screen (owner: agent "ui-modals"): portrait, level & experience, primary stats with artifact
// bonuses, mana / movement / morale / luck, secondary skills, army, equipment paper doll and backpack,
// spellbook, pending level-ups, locate and dismiss. Other players' heroes show public information.
import type { ArtifactSlot, Hero, HeroPublic, PrimaryStat } from '../../../shared/types';
import { ARTIFACT_SLOTS, PRIMARY_STATS } from '../../../shared/types';
import { getArtifact } from '../../../shared/data/artifacts';
import { FACTIONS, HERO_CLASSES } from '../../../shared/data/factions';
import { SKILLS, SKILL_LEVEL_NAMES, skillDescription } from '../../../shared/data/skills';
import { BACKPACK_MAX, MAX_LEVEL, MAX_SKILLS, playerColor } from '../../../shared/constants';
import {
  heroArtifactBonus, heroLuck, heroManaRegen, heroMaxMana, heroMaxMovement, heroMorale, heroTotalStats, xpForLevel,
} from '../../../shared/rules';
import { armyValue } from '../../../shared/data/creatures';
import { isFullHero } from '../../store';
import { button, fmtNum, fmtShort, h, meter, sectionTitle, tip } from '../dom';
import { artifactIcon, factionCrest, iconEl, miscIcon, skillIcon, statIcon } from '../icons';
import { dollSilhouette } from './art';
import { isFriendlyHero, playerName, type ModalContext } from './context';
import type { Modal } from './manager';
import { ArmyTransfer, type ArmyRowSpec } from './transfer';
import { armySlot, canvasImg, colorSwatch, dpr, portraitImg, signed } from './widgets';
import { openCreatureInfo } from './creature';

const STAT_LABEL: Record<PrimaryStat, string> = { attack: 'Attack', defense: 'Defense', power: 'Power', knowledge: 'Knowledge' };
const STAT_HELP: Record<PrimaryStat, string> = {
  attack: 'Added to the attack of every creature in the army.',
  defense: 'Added to the defense of every creature in the army.',
  power: 'Strength and duration of the spells the hero casts.',
  knowledge: 'Each point gives 10 maximum mana.',
};
const SLOT_LABEL: Record<ArtifactSlot, string> = { weapon: 'Weapon', armor: 'Armor', helm: 'Helm', amulet: 'Amulet', ring: 'Ring', boots: 'Boots' };
const RARITY_LABEL: Record<string, string> = { minor: 'Minor artifact', major: 'Major artifact', relic: 'Relic' };

interface HeroState {
  heroId: string;
  transfer: ArmyTransfer;
}

export function openHeroScreen(ctx: ModalContext, heroId: string): void {
  if (!ctx.store.hero(heroId)) return;
  let modal: Modal | null = null;
  const st: HeroState = { heroId, transfer: new ArmyTransfer(ctx, () => modal?.render(true)) };
  modal = ctx.modals.open({
    key: 'hero',
    id: 'hero-screen',
    size: 'lg',
    className: 'modal-hero',
    title: () => ctx.store.hero(st.heroId)?.name ?? 'Hero',
    events: ['sync', 'you'],
    alive: () => !!ctx.store.hero(st.heroId),
    signature: () => JSON.stringify([ctx.store.hero(st.heroId), ctx.store.myHeroes().map((x) => x.id), ctx.store.myTowns().length]),
    render: (body, m) => {
      const hero = ctx.store.hero(st.heroId);
      if (!hero) return;
      if (isFullHero(hero) && hero.owner === ctx.store.playerId) renderOwnHero(ctx, st, hero, body, m);
      else renderPublicHero(ctx, hero, body);
    },
  });
}

// ----- own hero ----------------------------------------------------------------------------------------------

function renderOwnHero(ctx: ModalContext, st: HeroState, hero: Hero, body: HTMLElement, modal: Modal): void {
  const cls = HERO_CLASSES[hero.heroClass];
  const totals = heroTotalStats(hero);
  const bonus = heroArtifactBonus(hero);
  const mine = ctx.store.myHeroes();
  const idx = mine.findIndex((x) => x.id === hero.id);
  const go = (d: number) => {
    if (mine.length < 2) return;
    st.heroId = mine[(idx + d + mine.length) % mine.length].id;
    st.transfer.selected = null;
    modal.render(true);
  };
  const lvl = hero.level;
  const cur = xpForLevel(lvl);
  const next = xpForLevel(Math.min(MAX_LEVEL, lvl + 1));
  const xpMeter = lvl >= MAX_LEVEL
    ? meter(1, 1, { kind: 'xp', label: 'Experience', textOverride: `${fmtNum(hero.xp)} — maximum level` })
    : meter(hero.xp - cur, next - cur, { kind: 'xp', label: 'Experience', textOverride: `${fmtNum(hero.xp)} / ${fmtNum(next)}`, title: `${fmtNum(next - hero.xp)} experience to level ${lvl + 1}` });
  const pending = hero.levelUps?.length ?? 0;
  const town = ctx.store.townOfHero(hero.id);

  const top = h('div', { class: 'hero-top' },
    h('div', { class: 'hero-portrait-frame' }, portraitImg(hero, 132, 'hero-portrait'),
      pending ? h('span', { class: 'hero-lvl-flag', title: 'Level-up pending' }, '!') : null),
    h('div', { class: 'hero-ident' },
      h('div', { class: 'hero-name-row' },
        mine.length > 1 ? button('‹', () => go(-1), { id: 'hero-prev', size: 'small', variant: 'ghost', title: 'Previous hero' }) : null,
        h('h3', { class: 'hero-name' }, hero.name),
        mine.length > 1 ? button('›', () => go(1), { id: 'hero-next', size: 'small', variant: 'ghost', title: 'Next hero' }) : null),
      h('div', { class: 'hero-class' }, iconEl(factionCrest(hero.faction, 20), 'hero-crest'),
        `Level ${lvl} ${cls?.name ?? hero.heroClass}`, h('span', { class: 'dot-sep' }, '•'), FACTIONS[hero.faction]?.short ?? hero.faction),
      xpMeter,
      h('div', { class: 'hero-loc' }, town ? `Resting in ${town.name}` : `On the march at (${hero.x}, ${hero.y})`)));

  const stats = h('div', { class: 'hero-stats' }, PRIMARY_STATS.map((s) => {
    const b = totals[s] - hero[s];
    const tile = h('div', { class: ['stat-tile', `stat-${s}`], dataset: { stat: s } },
      iconEl(statIcon(s, 40), 'stat-tile-icon'),
      h('div', { class: 'stat-tile-text' },
        h('span', { class: 'stat-tile-label' }, STAT_LABEL[s]),
        h('span', { class: 'stat-tile-value' }, String(totals[s]), b ? h('span', { class: 'stat-tile-bonus' }, signed(b)) : null)));
    tip(tile, `${STAT_LABEL[s]} ${totals[s]}${b ? ` (${hero[s]} base, ${signed(b)} from artifacts)` : ''}. ${STAT_HELP[s]}`);
    return tile;
  }));

  const maxMana = heroMaxMana(hero);
  const maxMove = heroMaxMovement(hero);
  const morale = heroMorale(hero);
  const luck = heroLuck(hero);
  const chip = (icon: HTMLCanvasElement, label: string, value: string, help: string, cls2: string) =>
    tip(h('div', { class: ['hero-chip', cls2] }, iconEl(icon), h('span', { class: 'hero-chip-label' }, label), h('b', value)), help);
  const vitals = h('div', { class: 'hero-vitals' },
    meter(hero.mana, maxMana, { kind: 'mana', label: 'Mana', title: `Regains ${heroManaRegen(hero)} mana per day` }),
    meter(hero.movement, maxMove, { kind: 'movement', label: 'Movement', title: 'Movement points left today' }),
    h('div', { class: 'hero-chips' },
      chip(miscIcon('morale', 18), 'Morale', signed(morale), 'Morale: positive morale may grant extra actions in battle; negative morale may make creatures freeze.', morale < 0 ? 'is-bad' : morale > 0 ? 'is-good' : ''),
      chip(miscIcon('luck', 18), 'Luck', signed(luck), 'Luck: chance for creatures to deal double damage.', luck > 0 ? 'is-good' : ''),
      bonus.spellDamagePct ? chip(miscIcon('damage', 18), 'Spell dmg', `+${bonus.spellDamagePct}%`, 'Bonus spell damage from artifacts', 'is-good') : null,
      chip(miscIcon('attack', 18), 'Army', fmtShort(armyValue(hero.army)), 'Approximate fighting strength of the army', '')));

  const skills = h('div', { class: 'hero-skills' });
  for (let i = 0; i < MAX_SKILLS; i++) {
    const s = hero.skills[i];
    if (!s) {
      skills.appendChild(tip(h('div', { class: 'skill-tile is-empty' }, h('span', { class: 'skill-empty-mark' })), 'An empty skill slot: new skills are offered on level-up.'));
      continue;
    }
    const def = SKILLS[s.id];
    skills.appendChild(tip(h('div', { class: 'skill-tile', dataset: { skill: s.id } },
      iconEl(skillIcon(s.id, 44), 'skill-tile-icon'),
      h('div', { class: 'skill-tile-text' },
        h('span', { class: 'skill-tile-level' }, SKILL_LEVEL_NAMES[s.level]),
        h('span', { class: 'skill-tile-name' }, def?.name ?? s.id))),
    () => h('div', h('b', `${SKILL_LEVEL_NAMES[s.level]} ${def?.name ?? s.id}`), h('div', skillDescription(s.id, s.level)))));
  }

  const row: ArmyRowSpec = { ref: { kind: 'hero', id: hero.id }, army: hero.army, label: hero.name, isHero: true, hero, infoOnClick: true };
  st.transfer.setRows([row]);
  const army = h('div', { class: 'hero-army' }, st.transfer.slots(row));

  const left = h('div', { class: 'hero-col-main' },
    top, stats, vitals,
    sectionTitle('Skills'), skills,
    sectionTitle('Army'), army,
    h('p', { class: 'hero-army-hint' }, 'Click a stack for details · drag a stack onto another slot to rearrange'));
  const right = h('div', { class: 'hero-col-gear' }, sectionTitle('Equipment'), paperDoll(ctx, hero), sectionTitle(`Backpack (${hero.backpack.length}/${BACKPACK_MAX})`), backpack(ctx, hero));

  const keepsHero = mine.length > 1 || ctx.store.myTowns().length > 0;
  const actions = h('div', { class: 'modal-actions hero-actions' },
    button('Spellbook', () => ctx.bridge.openSpellbook(hero.id, 'adventure'), { id: 'hero-spellbook-btn', icon: iconEl(miscIcon('mana', 16)), title: `${hero.spells.length} spells known` }),
    pending ? button(`Level up${pending > 1 ? ` (${pending})` : ''}`, () => ctx.bridge.openLevelUp(hero.id), { id: 'hero-levelup-btn', variant: 'primary', class: 'is-glowing', icon: iconEl(miscIcon('xp', 16)) }) : null,
    town ? button('Town', () => ctx.bridge.openTown(town.id), { id: 'hero-town-btn', title: `Open ${town.name}` }) : null,
    button('Locate', () => {
      ctx.bridge.selectHero(hero.id);
      ctx.bridge.centerMap(hero.x, hero.y);
      ctx.modals.closeAll();
    }, { id: 'hero-locate-btn', icon: iconEl(miscIcon('movement', 16)), title: 'Select this hero and show it on the map' }),
    h('span', { class: 'spacer' }),
    button('Dismiss', () => void dismiss(ctx, hero), {
      id: 'hero-dismiss-btn', variant: 'danger', disabled: !keepsHero,
      title: keepsHero ? 'Dismiss this hero (the army is lost)' : 'You must keep at least one hero while you own no town',
    }));
  body.appendChild(h('div', { class: 'hero-layout' }, left, right));
  body.appendChild(actions);
}

async function dismiss(ctx: ModalContext, hero: Hero): Promise<void> {
  const ok = await ctx.modals.confirm({
    title: 'Dismiss hero',
    message: h('div', { class: 'dismiss-msg' }, portraitImg(hero, 64), h('p', `Dismiss ${hero.name}? The hero leaves your service and the army is lost. This cannot be undone.`)),
    okText: 'Dismiss',
    danger: true,
  });
  if (!ok) return;
  ctx.net.send({ t: 'dismissHero', heroId: hero.id });
}

// ----- equipment ----------------------------------------------------------------------------------------------

/** Slot centers in the 260x320 doll space. */
const DOLL_POS: Record<ArtifactSlot, [number, number]> = {
  helm: [130, 40], amulet: [204, 70], armor: [130, 134], weapon: [42, 172], ring: [218, 172], boots: [130, 270],
};

function artifactTip(id: string, action: string): () => HTMLElement {
  return () => {
    let def;
    try {
      def = getArtifact(id);
    } catch {
      return h('div', id);
    }
    return h('div', { class: 'tip-artifact' },
      h('b', { class: `rarity-${def.rarity}` }, def.name),
      h('div', { class: 'tip-sub' }, `${RARITY_LABEL[def.rarity] ?? def.rarity} · ${SLOT_LABEL[def.slot]}`),
      h('div', def.description),
      h('div', { class: 'tip-hint' }, action));
  };
}

function paperDoll(ctx: ModalContext, hero: Hero): HTMLElement {
  const doll = h('div', { class: 'paper-doll' }, canvasImg(dollSilhouette(dpr(260), dpr(320)), 'doll-figure', '', undefined));
  const packFull = hero.backpack.length >= BACKPACK_MAX;
  for (const slot of ARTIFACT_SLOTS) {
    const id = hero.artifacts[slot];
    const [x, y] = DOLL_POS[slot];
    const b = h('button', {
      type: 'button',
      class: ['doll-slot', `doll-${slot}`, !id && 'is-empty'],
      dataset: { slot, key: `doll-${slot}` },
      style: { left: `${(x / 260) * 100}%`, top: `${(y / 320) * 100}%` },
      attrs: { 'aria-label': id ? `${SLOT_LABEL[slot]}: ${safeArtifactName(id)}. Unequip` : `${SLOT_LABEL[slot]}: empty` },
      onClick: () => {
        if (!id) return;
        if (packFull) {
          ctx.bridge.toast('The backpack is full.', 'bad');
          return;
        }
        ctx.net.send({ t: 'unequip', heroId: hero.id, slot });
      },
    }, id ? iconEl(artifactIcon(id, 46), 'doll-art') : h('span', { class: 'doll-slot-label' }, SLOT_LABEL[slot]));
    if (id) tip(b, artifactTip(id, packFull ? 'The backpack is full' : 'Click to move it to the backpack'));
    else tip(b, `${SLOT_LABEL[slot]} — empty. Click an item in the backpack to equip it.`);
    doll.appendChild(b);
  }
  return doll;
}

function safeArtifactName(id: string): string {
  try {
    return getArtifact(id).name;
  } catch {
    return id;
  }
}

function backpack(ctx: ModalContext, hero: Hero): HTMLElement {
  const grid = h('div', { class: 'backpack-grid', attrs: { role: 'group', 'aria-label': 'Backpack' } });
  for (let i = 0; i < BACKPACK_MAX; i++) {
    const id = hero.backpack[i];
    if (!id) {
      grid.appendChild(h('div', { class: 'pack-cell is-empty', attrs: { 'aria-hidden': 'true' } }));
      continue;
    }
    let slot: ArtifactSlot | null = null;
    try {
      slot = getArtifact(id).slot;
    } catch {
      slot = null;
    }
    const swap = slot && hero.artifacts[slot] ? ` (swaps with ${safeArtifactName(hero.artifacts[slot]!)})` : '';
    const b = h('button', {
      type: 'button', class: 'pack-cell', dataset: { index: i, key: `pack-${i}` },
      attrs: { 'aria-label': `${safeArtifactName(id)}: equip` },
      onClick: () => ctx.net.send({ t: 'equip', heroId: hero.id, backpackIndex: i }),
    }, iconEl(artifactIcon(id, 40), 'pack-art'));
    tip(b, artifactTip(id, `Click to equip${swap}`));
    grid.appendChild(b);
  }
  return grid;
}

// ----- other players' heroes ---------------------------------------------------------------------------------

function renderPublicHero(ctx: ModalContext, hero: Hero | HeroPublic, body: HTMLElement): void {
  const friendly = isFriendlyHero(ctx, hero);
  const cls = HERO_CLASSES[hero.heroClass];
  const color = playerColor(ctx.store.colorOf(hero.owner));
  const slots = h('div', { class: 'army-slots is-readonly' });
  hero.army.forEach((s, i) => {
    slots.appendChild(armySlot({
      stack: s, exact: friendly, label: `Slot ${i + 1}`,
      onClick: s ? () => openCreatureInfo(ctx, s.creature, { count: s.count, exact: friendly }) : undefined,
      onInfo: s ? () => openCreatureInfo(ctx, s.creature, { count: s.count, exact: friendly }) : undefined,
    }));
  });
  body.appendChild(h('div', { class: 'hero-public' },
    h('div', { class: 'hero-top' },
      h('div', { class: 'hero-portrait-frame' }, portraitImg(hero, 132, 'hero-portrait')),
      h('div', { class: 'hero-ident' },
        h('h3', { class: 'hero-name' }, hero.name),
        h('div', { class: 'hero-class' }, iconEl(factionCrest(hero.faction, 20), 'hero-crest'), `Level ${hero.level} ${cls?.name ?? hero.heroClass}`),
        h('div', { class: 'hero-owner' }, colorSwatch(color.main, color.dark), playerName(ctx, hero.owner), friendly && hero.owner !== ctx.store.playerId ? h('span', { class: 'ally-tag' }, 'Ally') : null))),
    sectionTitle('Army'), slots,
    h('p', { class: 'hero-army-hint' }, friendly ? 'An allied hero.' : 'Scouts can only estimate the size of a foreign army.')));
}
