// Spellbook (owner: agent "ui-modals"): a two-page tome with ribbon tabs by circle. Each entry shows the
// spell icon, name, mana cost, description with the hero's actual numbers, and whether it can be cast now.
//   mode 'adventure': clicking a castable adventure spell sends {t:'castAdventure'} and closes.
//   mode 'battle':    clicking a castable battle spell closes the book and calls onPick(spell).
import type { BattleHero, BattleState, SpellDef, SpellId } from '../../../shared/types';
import { SPELLS, WAYGATE_MOVE_COST, getSpell, spellBaseDamage, spellDuration, spellHealAmount } from '../../../shared/data/spells';
import { heroMaxMana, heroSpellDamagePct, heroTotalStats } from '../../../shared/rules';
import { activeUnit, castableSpells, validTargets } from '../../../shared/battle/engine';
import { button, fmtNum, h } from '../dom';
import { iconEl, miscIcon, spellIcon } from '../icons';
import { ownHero, type ModalContext } from './context';
import { roman } from './widgets';

type Tab = 'all' | '1' | '2' | '3';

interface Caster {
  name: string;
  spells: SpellId[];
  mana: number;
  maxMana: number | null;
  power: number;
  spellDamagePct: number;
}

interface Status {
  ok: boolean;
  text: string;
}

const PER_PAGE = 3;

export function openSpellbookDialog(ctx: ModalContext, heroId: string, mode: 'adventure' | 'battle', onPick?: (spell: SpellId) => void): void {
  const st = { tab: 'all' as Tab, spread: 0 };
  const battleInfo = (): { state: BattleState; side: 0 | 1; hero: BattleHero } | null => {
    const b = ctx.store.battle;
    if (!b || b.side === null) return null;
    const hero = b.state.sides[b.side]?.hero;
    if (!hero) return null;
    return { state: b.state, side: b.side, hero };
  };
  const caster = (): Caster | null => {
    if (mode === 'battle') {
      const bi = battleInfo();
      if (bi) {
        return {
          name: bi.hero.name, spells: bi.hero.spells, mana: bi.hero.mana, maxMana: null,
          power: bi.hero.power, spellDamagePct: bi.hero.spellDamagePct,
        };
      }
    }
    const hero = ownHero(ctx, heroId);
    if (!hero) return null;
    return {
      name: hero.name, spells: hero.spells, mana: hero.mana, maxMana: heroMaxMana(hero),
      power: heroTotalStats(hero).power, spellDamagePct: heroSpellDamagePct(hero),
    };
  };
  const status = (def: SpellDef, c: Caster): Status => {
    if (mode === 'battle') {
      if (def.target === 'adventure') return { ok: false, text: 'Adventure map only' };
      const bi = battleInfo();
      if (!bi) return { ok: false, text: 'No battle in progress' };
      if (castableSpells(bi.state, bi.side).includes(def.id)) return { ok: true, text: 'Click to choose a target' };
      if (bi.state.sides[bi.side].castThisRound) return { ok: false, text: 'A spell was already cast this round' };
      const act = activeUnit(bi.state);
      if (!act || act.side !== bi.side) return { ok: false, text: 'Wait for one of your units to act' };
      if (c.mana < def.mana) return { ok: false, text: 'Not enough mana' };
      if (!validTargets(bi.state, bi.side, def.id).length) return { ok: false, text: 'No valid target' };
      return { ok: false, text: 'Cannot be cast now' };
    }
    if (def.target !== 'adventure') return { ok: false, text: 'Cast in battle' };
    if (c.mana < def.mana) return { ok: false, text: 'Not enough mana' };
    const hero = ownHero(ctx, heroId);
    if (def.id === 'waygate') {
      if (!ctx.store.myTowns().length) return { ok: false, text: 'You have no town to travel to' };
      if (hero && hero.movement < WAYGATE_MOVE_COST) return { ok: false, text: `Needs ${WAYGATE_MOVE_COST} movement points` };
    }
    if (hero?.inBattle) return { ok: false, text: 'The hero is in battle' };
    return { ok: true, text: 'Click to cast' };
  };
  const cast = (def: SpellDef, modal: { close(): void }) => {
    if (mode === 'battle') {
      modal.close();
      onPick?.(def.id);
      return;
    }
    ctx.net.send({ t: 'castAdventure', heroId, spell: def.id });
    modal.close();
  };

  ctx.modals.open({
    key: 'spellbook',
    id: 'spellbook',
    size: 'lg',
    bare: true,
    className: ['modal-spellbook', `sb-mode-${mode}`].join(' '),
    keepInBattle: mode === 'battle',
    title: () => `Spellbook of ${caster()?.name ?? 'the hero'}`,
    events: mode === 'battle' ? ['battle', 'sync'] : ['sync'],
    alive: () => !!caster(),
    signature: () => {
      const c = caster();
      const bi = battleInfo();
      return JSON.stringify([c, mode === 'battle' && bi ? [bi.state.active, bi.state.sides[bi.side].castThisRound, bi.state.round] : null, ownHero(ctx, heroId)?.movement]);
    },
    render: (body, modal) => {
      const c = caster();
      if (!c) return;
      const known = [...new Set(c.spells)].filter((s) => SPELLS[s]).map(getSpell)
        .sort((a, b) => a.level - b.level || a.name.localeCompare(b.name));
      const shown = st.tab === 'all' ? known : known.filter((s) => String(s.level) === st.tab);
      const spreads = Math.max(1, Math.ceil(shown.length / (PER_PAGE * 2)));
      st.spread = Math.min(st.spread, spreads - 1);
      const slice = shown.slice(st.spread * PER_PAGE * 2, (st.spread + 1) * PER_PAGE * 2);
      const entry = (def: SpellDef) => {
        const s = status(def, c);
        const b = h('button', {
          type: 'button',
          class: ['spell-entry', s.ok ? 'is-castable' : 'is-blocked'],
          dataset: { spell: def.id, key: `spell-${def.id}` },
          attrs: { 'aria-disabled': s.ok ? null : 'true', 'aria-label': `${def.name}, ${def.mana} mana. ${s.text}` },
          onClick: () => {
            if (s.ok) cast(def, modal);
            else {
              b.classList.remove('is-denied');
              void b.offsetWidth;
              b.classList.add('is-denied');
            }
          },
        },
        iconEl(spellIcon(def.id, 52), 'spell-entry-icon'),
        h('span', { class: 'spell-entry-text' },
          h('span', { class: 'spell-entry-head' },
            h('span', { class: 'spell-entry-name' }, def.name),
            h('span', { class: ['spell-entry-mana', c.mana < def.mana && 'is-short'] }, iconEl(miscIcon('mana', 14)), String(def.mana))),
          h('span', { class: 'spell-entry-meta' }, `Circle ${roman(def.level)} · ${targetLabel(def)}`),
          h('span', { class: 'spell-entry-desc' }, def.description),
          effectLine(def, c),
          h('span', { class: ['spell-entry-state', s.ok ? 'is-ok' : 'is-no'] }, s.text)));
        return b;
      };
      const page = (items: SpellDef[], side: 'left' | 'right', heading: HTMLElement | null) => h('div', { class: ['sb-page', `sb-page-${side}`] },
        heading,
        items.map(entry),
        h('div', { class: 'sb-folio' }, String(st.spread * 2 + (side === 'left' ? 1 : 2))));
      const circleTitle = st.tab === 'all' ? 'All Spells' : `Circle ${roman(Number(st.tab))}`;
      const leftHead = h('div', { class: 'sb-page-head' },
        h('div', { class: 'sb-title' }, circleTitle),
        h('div', { class: 'sb-mana' }, iconEl(miscIcon('mana', 16)), `Mana ${fmtNum(c.mana)}${c.maxMana != null ? ` / ${fmtNum(c.maxMana)}` : ''}`));
      const rightHead = h('div', { class: 'sb-page-head is-right' },
        h('div', { class: 'sb-hint' }, mode === 'battle' ? 'Choose a spell, then its target on the field.' : 'Adventure spells are cast from here; battle spells in combat.'));
      const left = page(slice.slice(0, PER_PAGE), 'left', leftHead);
      const right = page(slice.slice(PER_PAGE), 'right', rightHead);
      if (!known.length) {
        left.appendChild(h('p', { class: 'sb-empty' }, `${c.name} knows no spells yet. Visit a mage guild or a shrine to learn some.`));
      } else if (!shown.length) {
        left.appendChild(h('p', { class: 'sb-empty' }, 'No spells of this circle are inscribed in the book.'));
      }
      const ribbons = h('div', { class: 'sb-ribbons', attrs: { role: 'tablist', 'aria-label': 'Spell circles' } },
        (['all', '1', '2', '3'] as Tab[]).map((t) => {
          const count = t === 'all' ? known.length : known.filter((s) => String(s.level) === t).length;
          return h('button', {
            type: 'button', class: ['sb-ribbon', `sb-ribbon-${t}`, st.tab === t && 'active'], id: `spellbook-tab-${t}`,
            attrs: { role: 'tab', 'aria-selected': String(st.tab === t) },
            onClick: () => {
              st.tab = t;
              st.spread = 0;
              modal.render(true);
            },
          }, h('span', { class: 'sb-ribbon-label' }, t === 'all' ? 'All' : roman(Number(t))), h('span', { class: 'sb-ribbon-count' }, String(count)));
        }));
      // always present (arrows hidden for a single spread) so the book keeps its height between tabs
      const nav = h('div', { class: ['sb-nav', spreads <= 1 && 'is-single'] },
        button('‹', () => {
          st.spread = Math.max(0, st.spread - 1);
          modal.render(true);
        }, { id: 'spellbook-prev', size: 'small', variant: 'ghost', disabled: st.spread === 0, title: 'Previous page' }),
        h('span', { class: 'sb-nav-text' }, `${st.spread + 1} / ${spreads}`),
        button('›', () => {
          st.spread = Math.min(spreads - 1, st.spread + 1);
          modal.render(true);
        }, { id: 'spellbook-next', size: 'small', variant: 'ghost', disabled: st.spread >= spreads - 1, title: 'Next page' }));
      body.appendChild(h('div', { class: 'sb-book' },
        h('div', { class: 'sb-cover' }, h('div', { class: 'sb-pages' }, left, h('div', { class: 'sb-gutter', attrs: { 'aria-hidden': 'true' } }), right), nav),
        ribbons));
    },
  });
}

function targetLabel(def: SpellDef): string {
  switch (def.target) {
    case 'enemy': return 'Battle · enemy stack';
    case 'ally': return 'Battle · allied stack';
    case 'hex': return 'Battle · area';
    default: return 'Adventure map';
  }
}

/** The spell's numbers for this caster ("Deals 85 damage", "Lasts 3 rounds", "Heals 50 hp"). */
function effectLine(def: SpellDef, c: Caster): HTMLElement | null {
  const base = spellBaseDamage(def.id, c.power);
  let text: string | null = null;
  if (base > 0) {
    const dmg = Math.floor(base * (1 + (c.spellDamagePct || 0) / 100));
    text = def.id === 'storm_chain' ? `Deals ${fmtNum(dmg)} damage to the first target` : `Deals ${fmtNum(dmg)} damage`;
  } else if (def.id === 'mending') {
    text = `Heals ${fmtNum(spellHealAmount(c.power))} hp`;
  } else if (def.target === 'ally' || def.target === 'enemy') {
    text = `Lasts ${spellDuration(c.power)} rounds`;
  }
  return text ? h('span', { class: 'spell-entry-effect' }, text) : null;
}

