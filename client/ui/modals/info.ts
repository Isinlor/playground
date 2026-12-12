// Right-click info popup (owner: agent "ui-modals"): a small parchment card near the cursor describing a
// map object or hero. Monsters show a vague count and a threat estimate against the selected hero's army
// (armyValue); foreign heroes and garrisons show descriptors only, own and allied ones exact counts.
import type { Hero, HeroPublic, MonsterObj, PrimaryStat, WorldObject } from '../../../shared/types';
import { MINE_INCOME, MINE_NAMES, RESOURCE_NAMES, FORT_DEFENSE_BONUS, playerColor, type PlayerColor } from '../../../shared/constants';
import { getArtifact } from '../../../shared/data/artifacts';
import { buildingName } from '../../../shared/data/buildings';
import { armyValue } from '../../../shared/data/creatures';
import { FACTIONS, HERO_CLASSES } from '../../../shared/data/factions';
import { getSpell } from '../../../shared/data/spells';
import { canLearnSpell, heroMaxMana, heroMaxMovement, townLevel } from '../../../shared/rules';
import { drawMapObject } from '../../render/objects';
import { makeCanvas } from '../../render/paint';
import { isFullHero } from '../../store';
import { costView, fmtNum, h, meter, type Child } from '../dom';
import { artifactIcon, iconEl, resourceIcon, spellIcon } from '../icons';
import { playerName, type ModalContext } from './context';
import { canvasImg, colorSwatch, countDescriptor, creatureImg, getCreatureSafe, portraitImg, readPixels, strengthEstimate } from './widgets';

const STATUE_NAMES: Record<PrimaryStat, string> = {
  attack: 'Statue of Valor', defense: 'Statue of the Warden', power: 'Statue of the Magus', knowledge: 'Statue of the Sage',
};

export function showInfoPopup(ctx: ModalContext, kind: 'obj' | 'hero', id: string, x: number, y: number): void {
  let card: HTMLElement | null = null;
  try {
    if (kind === 'obj') {
      const obj = ctx.store.object(id);
      if (obj) card = objectCard(ctx, obj);
    } else {
      const hero = ctx.store.hero(id);
      if (hero) card = heroCard(ctx, hero);
    }
  } catch (e) {
    console.error('[modals] info popup failed', e);
  }
  if (card) ctx.modals.showInfo(card, x, y);
}

// ----- pieces ------------------------------------------------------------------------------------------------

function card(art: Child, title: string, sub: Child, ...rows: Child[]): HTMLElement {
  return h('div', { class: 'info-card' },
    h('div', { class: 'info-head' }, art ? h('div', { class: 'info-art' }, art) : null,
      h('div', { class: 'info-titles' }, h('div', { class: 'info-title' }, title), sub ? h('div', { class: 'info-sub' }, sub) : null)),
    rows.length ? h('div', { class: 'info-rows' }, rows) : null);
}

function row(label: string, value: Child, cls?: string): HTMLElement {
  return h('div', { class: ['info-row', cls] }, h('span', { class: 'info-k' }, label), h('span', { class: 'info-v' }, value));
}

function ownerLine(ctx: ModalContext, owner: string | null, neutralText = 'Neutral'): HTMLElement {
  if (!owner) return h('span', { class: 'info-owner is-neutral' }, neutralText);
  const c = playerColor(ctx.store.colorOf(owner));
  const name = playerName(ctx, owner);
  const mine = owner === ctx.store.playerId;
  const tag = mine ? (name.trim().toLowerCase() === 'you' ? '' : ' (you)') : ctx.store.isAlly(owner) ? ' (ally)' : '';
  return h('span', { class: 'info-owner' }, colorSwatch(c.main, c.dark), name, tag);
}

const thumbCache = new Map<string, HTMLCanvasElement>();

/** The object's own map sprite, cropped to its painted bounds and fitted into a 76x64 box. */
function objectThumb(ctx: ModalContext, obj: WorldObject): HTMLElement | null {
  const owner = 'owner' in obj ? obj.owner : null;
  const color: PlayerColor | null = owner ? playerColor(ctx.store.colorOf(owner)) : null;
  const key = `${obj.kind}|${obj.id}|${color?.main ?? '-'}|${obj.kind === 'town' ? obj.buildings.join(',') : ''}`;
  let c = thumbCache.get(key);
  if (!c) {
    const T = 48;
    const [tmp, tctx] = makeCanvas(T * 5, T * 5);
    try {
      drawMapObject(tctx, obj, T * 2, T * 3, T, 0, color);
    } catch {
      return null;
    }
    const d = readPixels(tmp);
    if (!d) return null;
    let x0 = tmp.width, y0 = tmp.height, x1 = -1, y1 = -1;
    for (let yy = 0; yy < tmp.height; yy += 2) {
      for (let xx = 0; xx < tmp.width; xx += 2) {
        if (d[(yy * tmp.width + xx) * 4 + 3] > 20) {
          if (xx < x0) x0 = xx;
          if (xx > x1) x1 = xx;
          if (yy < y0) y0 = yy;
          if (yy > y1) y1 = yy;
        }
      }
    }
    if (x1 < 0) return null;
    const bw = x1 - x0 + 2;
    const bh = y1 - y0 + 2;
    const W = 76 * 2, H = 64 * 2;
    const fit = Math.min(W / bw, H / bh, 2.2);
    const [out, octx] = makeCanvas(W, H);
    octx.imageSmoothingQuality = 'high';
    octx.drawImage(tmp, x0, y0, bw, bh, (W - bw * fit) / 2, H - bh * fit, bw * fit, bh * fit);
    c = out;
    thumbCache.set(key, c);
    if (thumbCache.size > 80) thumbCache.delete(thumbCache.keys().next().value as string);
  }
  const img = canvasImg(c, 'info-thumb');
  img.width = 76;
  img.height = 64;
  return img;
}

// ----- objects -----------------------------------------------------------------------------------------------

function objectCard(ctx: ModalContext, obj: WorldObject): HTMLElement {
  const hero = ctx.store.selectedHero();
  switch (obj.kind) {
    case 'town': {
      const fort = townLevel(obj, 'fort');
      const hall = townLevel(obj, 'hall');
      const own = obj.owner === ctx.store.playerId;
      const friendly = !!obj.owner && ctx.store.isAlly(obj.owner);
      const garrison = obj.garrison.filter((s): s is NonNullable<typeof s> => !!s && s.count > 0);
      return card(objectThumb(ctx, obj), obj.name, ownerLine(ctx, obj.owner, obj.startSite ? 'Unclaimed (reserved for new lords)' : 'Neutral'),
        row('Faction', FACTIONS[obj.faction]?.name ?? obj.faction),
        row('Fortifications', fort ? `${buildingName(obj.faction, `fort${fort}` as 'fort1')} (+${FORT_DEFENSE_BONUS[fort]} def)` : 'None'),
        row('Seat', hall ? buildingName(obj.faction, `hall${hall}` as 'hall1') : 'None'),
        row('Garrison', garrison.length ? armyList(garrison, friendly) : 'Undefended'),
        own ? h('div', { class: 'info-hint' }, 'Your town. Click it twice to open the town screen.')
          : !obj.owner && obj.startSite ? h('div', { class: 'info-hint' }, 'Reserved for a new lord: it cannot be entered or attacked.') : null);
    }
    case 'mine':
      return card(objectThumb(ctx, obj), MINE_NAMES[obj.resource], ownerLine(ctx, obj.owner, 'Unclaimed'),
        row('Produces', h('span', { class: 'info-res' }, iconEl(resourceIcon(obj.resource, 16)), `+${fmtNum(MINE_INCOME[obj.resource])} ${RESOURCE_NAMES[obj.resource]} per day`)),
        h('div', { class: 'info-hint' }, obj.owner === ctx.store.playerId ? 'Your mine.' : 'Visit it with a hero to claim its output.'));
    case 'resource':
      return card(objectThumb(ctx, obj), `${RESOURCE_NAMES[obj.resource]}`, 'Resource pile',
        row('Amount', h('span', { class: 'info-res' }, iconEl(resourceIcon(obj.resource, 16)), fmtNum(obj.amount))),
        h('div', { class: 'info-hint' }, 'Walk over it to pick it up.'));
    case 'chest':
      return card(objectThumb(ctx, obj), 'Treasure Chest', 'Unclaimed riches',
        h('div', { class: 'info-hint' }, 'Holds gold and experience for the first hero to open it.'));
    case 'artifact': {
      let name = obj.artifact;
      let desc = '';
      let rarity = '';
      try {
        const def = getArtifact(obj.artifact);
        name = def.name;
        desc = def.description;
        rarity = def.rarity === 'relic' ? 'Relic' : def.rarity === 'major' ? 'Major artifact' : 'Minor artifact';
      } catch {
        /* unknown artifact id */
      }
      return card(iconEl(artifactIcon(obj.artifact, 48)), name, rarity, desc ? h('div', { class: 'info-desc' }, desc) : null,
        h('div', { class: 'info-hint' }, 'Pick it up with a hero to equip it.'));
    }
    case 'monster':
      return monsterCard(ctx, obj, hero);
    case 'dwelling': {
      const def = getCreatureSafe(obj.creature);
      return card(objectThumb(ctx, obj), `${def?.plural ?? obj.creature} Dwelling`, ownerLine(ctx, obj.owner, 'Unclaimed'),
        row('Available', `${fmtNum(obj.available)} ${def ? (obj.available === 1 ? def.name : def.plural) : ''}`),
        def ? row('Cost each', costView(def.cost, null, { iconSize: 14 })) : null,
        h('div', { class: 'info-hint' }, 'Visit it with a hero to recruit.'));
    }
    case 'shrine': {
      const sp = getSpell(obj.spell);
      const known = hero?.spells.includes(obj.spell);
      const blocked = hero && !known && !canLearnSpell(hero, obj.spell);
      return card(iconEl(spellIcon(obj.spell, 48)), `Shrine of ${sp.name}`, `Teaches a ${['', 'first', 'second', 'third'][sp.level]}-circle spell`,
        h('div', { class: 'info-desc' }, sp.description),
        row('Circle', String(sp.level)),
        row('Mana', String(sp.mana)),
        hero ? h('div', { class: ['info-hint', known ? 'is-good' : blocked ? 'is-bad' : ''] },
          known ? `${hero.name} already knows this spell.` : blocked ? `${hero.name} needs the Wisdom skill to learn it.` : `${hero.name} can learn it here.`) : null);
    }
    case 'statue': {
      const visited = hero ? obj.visitedBy.includes(hero.id) : false;
      return card(objectThumb(ctx, obj), STATUE_NAMES[obj.stat] ?? 'Statue', `+1 ${obj.stat[0].toUpperCase()}${obj.stat.slice(1)}`,
        h('div', { class: 'info-desc' }, `Each hero who visits gains +1 ${obj.stat} once.`),
        hero ? h('div', { class: ['info-hint', visited ? 'is-bad' : 'is-good'] }, visited ? `${hero.name} has already been blessed here.` : `${hero.name} has not visited yet.`) : null);
    }
    case 'well': {
      const drank = hero ? obj.visitedToday.includes(hero.id) : false;
      return card(objectThumb(ctx, obj), 'Mystic Well', 'Restores all mana once per day',
        hero ? h('div', { class: ['info-hint', drank ? 'is-bad' : 'is-good'] }, drank ? `${hero.name} drank here today.` : `${hero.name} may drink here today.`) : null);
    }
    case 'portal': {
      const target = ctx.store.object(obj.target);
      return card(objectThumb(ctx, obj), 'Portal', 'An ancient gateway',
        h('div', { class: 'info-desc' }, target ? `Leads to a portal at (${target.x}, ${target.y}).` : 'Leads to a distant, unexplored portal.'));
    }
    default:
      return card(null, 'Unknown', null);
  }
}

function monsterCard(ctx: ModalContext, m: MonsterObj, hero: Hero | null): HTMLElement {
  const def = getCreatureSafe(m.creature);
  const d = countDescriptor(m.count);
  const plural = def?.plural ?? m.creature;
  const enemy = armyValue([{ creature: m.creature, count: m.count }]);
  const est = hero ? strengthEstimate(enemy, armyValue(hero.army)) : null;
  return card(creatureImg(m.creature, 72, 'info-creature'), `${d.word} of ${plural}`, `${d.range} creatures`,
    def ? row('Attack / Defense', `${def.attack} / ${def.defense}`) : null,
    def ? row('Health / Speed', `${def.hp} / ${def.speed}`) : null,
    est
      ? row('Threat', h('span', { class: ['threat', `threat-${est.level}`] }, est.label), 'info-threat')
      : h('div', { class: 'info-hint' }, 'Select a hero to judge the threat.'),
    est && hero ? h('div', { class: 'info-hint' }, `Compared with ${hero.name}'s army.`) : null);
}

function armyList(stacks: { creature: string; count: number }[], exact: boolean): HTMLElement {
  return h('span', { class: 'info-army' }, stacks.map((s) => {
    const def = getCreatureSafe(s.creature);
    const n = exact ? fmtNum(s.count) : countDescriptor(s.count).word;
    return h('span', { class: 'info-stack', title: `${n} ${def?.plural ?? s.creature}` }, creatureImg(s.creature, 30), h('span', { class: 'info-stack-n' }, n));
  }));
}

// ----- heroes ------------------------------------------------------------------------------------------------

function heroCard(ctx: ModalContext, hero: Hero | HeroPublic): HTMLElement {
  const own = hero.owner === ctx.store.playerId;
  const friendly = ctx.store.isAlly(hero.owner);
  const stacks = hero.army.filter((s): s is NonNullable<typeof s> => !!s && s.count > 0);
  const cls = HERO_CLASSES[hero.heroClass];
  const sel = ctx.store.selectedHero();
  const est = !friendly && sel ? strengthEstimate(armyValue(hero.army), armyValue(sel.army)) : null;
  return card(portraitImg(hero, 64, 'info-portrait'), hero.name, ownerLine(ctx, hero.owner),
    row('Level', `${hero.level} ${cls?.name ?? ''}`),
    row('Faction', FACTIONS[hero.faction]?.short ?? hero.faction),
    row('Army', stacks.length ? armyList(stacks, friendly) : 'None'),
    own && isFullHero(hero) ? h('div', { class: 'info-meters' },
      meter(hero.movement, heroMaxMovement(hero), { kind: 'movement', label: 'Move' }),
      meter(hero.mana, heroMaxMana(hero), { kind: 'mana', label: 'Mana' })) : null,
    est ? row('Threat', h('span', { class: ['threat', `threat-${est.level}`] }, est.label), 'info-threat') : null,
    hero.inBattle ? h('div', { class: 'info-hint is-bad' }, 'Currently in battle.') : null);
}
