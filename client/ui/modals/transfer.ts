// Army rows with click-to-select / click-target transfers, Shift+click splits and drag & drop
// (owner: agent "ui-modals"). Used by the town screen and the exchange dialog.
//
//   click a stack            -> selects it (`.army-slot.is-selected`)
//   click another slot       -> {t:'transfer'} of the whole stack (move / merge / swap)
//   Shift+click another slot -> asks how many to move (default: half) -> {t:'transfer', count}
//   drag a stack onto a slot -> same as clicking (hold Shift when dropping to split)
//   right-click a stack      -> creature info card
import type { ArmyRef } from '../../../shared/protocol';
import type { Army, Hero } from '../../../shared/types';
import { armyTotal } from '../../../shared/rules';
import { button, h } from '../dom';
import { sameRef, type ModalContext } from './context';
import { openCreatureInfo } from './creature';
import { armySlot, getCreatureSafe, stackName } from './widgets';

export interface ArmyRowSpec {
  ref: ArmyRef;
  army: Army;
  /** Label used in accessible names ("Garrison", hero name). */
  label: string;
  /** Hero armies must keep at least one creature. */
  isHero: boolean;
  /** Read-only row (no transfers, e.g. no visiting hero). */
  disabled?: boolean;
  /** Hero whose stats apply to the creatures (creature info card). */
  hero?: Hero | null;
  /** Sprite box size (default 56). */
  box?: number;
  /** Clicking a stack opens its info card instead of selecting it (drag & drop still moves stacks). */
  infoOnClick?: boolean;
}

type Sel = { ref: ArmyRef; slot: number };

export class ArmyTransfer {
  selected: Sel | null = null;
  private drag: Sel | null = null;
  private rows: ArmyRowSpec[] = [];

  constructor(private readonly ctx: ModalContext, private readonly rerender: () => void) {}

  /** Register the rows shown in the current render (call before building slots). */
  setRows(rows: ArmyRowSpec[]): void {
    this.rows = rows;
    if (this.selected) {
      const row = this.rowOf(this.selected.ref);
      if (!row || row.disabled || !row.army[this.selected.slot]) this.selected = null;
    }
  }

  private rowOf(ref: ArmyRef): ArmyRowSpec | undefined {
    return this.rows.find((r) => sameRef(r.ref, ref));
  }

  /** The 7 slot buttons of one row (`div.army-slots`). */
  slots(row: ArmyRowSpec): HTMLElement {
    const wrap = h('div', { class: ['army-slots', row.disabled && 'is-disabled'], attrs: { role: 'group', 'aria-label': `${row.label} army` } });
    for (let i = 0; i < 7; i++) {
      const stack = row.army[i] ?? null;
      const isSel = !!this.selected && sameRef(this.selected.ref, row.ref) && this.selected.slot === i;
      const canTarget = !!this.selected && !isSel && !row.disabled;
      const key = `${row.ref.kind}-${row.ref.id}-${i}`;
      const b = armySlot({
        stack,
        box: row.box,
        selected: isSel,
        target: canTarget,
        disabled: row.disabled,
        label: `${row.label} slot ${i + 1}`,
        key,
        dataset: { army: row.ref.kind, armyId: row.ref.id, slot: i },
        extraTip: stack
          ? (row.infoOnClick ? 'Click for details · Drag onto another slot to move' : 'Click to select · Right-click for details')
          : this.selected ? 'Click to move the selected stack here' : undefined,
        onClick: (ev) => this.click(row, i, ev),
        onInfo: stack ? () => openCreatureInfo(this.ctx, stack.creature, { count: stack.count, hero: row.hero ?? null }) : undefined,
      });
      if (!row.disabled) this.wireDrag(b, row, i);
      wrap.appendChild(b);
    }
    return wrap;
  }

  /** Status line under the rows: what is selected and how to move it. */
  hint(): HTMLElement {
    const sel = this.selected;
    const row = sel ? this.rowOf(sel.ref) : undefined;
    const stack = sel && row ? row.army[sel.slot] : null;
    if (!sel || !row || !stack) {
      return h('div', { class: 'transfer-hint' },
        h('span', 'Click a stack, then a slot to move it · '), h('kbd', { class: 'kbd' }, 'Shift'),
        h('span', '+click to split · Right-click for details'));
    }
    return h('div', { class: 'transfer-hint is-active' },
      h('span', { class: 'transfer-sel' }, `Selected: ${stackName(stack)} (${row.label})`),
      h('span', ' — click a slot to move it, '), h('kbd', { class: 'kbd' }, 'Shift'), h('span', '+click to split. '),
      button('Details', () => openCreatureInfo(this.ctx, stack.creature, { count: stack.count, hero: row.hero ?? null }), { size: 'small', variant: 'ghost' }),
      button('Deselect', () => {
        this.selected = null;
        this.rerender();
      }, { size: 'small', variant: 'ghost', dataset: { key: 'transfer-deselect' } }));
  }

  private click(row: ArmyRowSpec, slot: number, ev: MouseEvent): void {
    if (row.disabled) return;
    const stack = row.army[slot];
    if (row.infoOnClick && !this.selected) {
      if (stack) openCreatureInfo(this.ctx, stack.creature, { count: stack.count, hero: row.hero ?? null });
      return;
    }
    const sel = this.selected;
    if (!sel) {
      if (stack) {
        this.selected = { ref: row.ref, slot };
        this.rerender();
      }
      return;
    }
    if (sameRef(sel.ref, row.ref) && sel.slot === slot) {
      this.selected = null;
      this.rerender();
      return;
    }
    this.selected = null;
    void this.move(sel, row, slot, ev.shiftKey);
    this.rerender();
  }

  private wireDrag(b: HTMLButtonElement, row: ArmyRowSpec, slot: number): void {
    if (row.army[slot]) {
      b.draggable = true;
      b.addEventListener('dragstart', (ev) => {
        this.drag = { ref: row.ref, slot };
        ev.dataTransfer?.setData('text/plain', 'army-slot');
        if (ev.dataTransfer) ev.dataTransfer.effectAllowed = 'move';
        b.classList.add('is-dragging');
      });
      b.addEventListener('dragend', () => {
        this.drag = null;
        b.classList.remove('is-dragging');
      });
    }
    b.addEventListener('dragover', (ev) => {
      if (!this.drag) return;
      ev.preventDefault();
      if (ev.dataTransfer) ev.dataTransfer.dropEffect = 'move';
      b.classList.add('is-drop');
    });
    b.addEventListener('dragleave', () => b.classList.remove('is-drop'));
    b.addEventListener('drop', (ev) => {
      ev.preventDefault();
      b.classList.remove('is-drop');
      const from = this.drag;
      this.drag = null;
      if (!from || (sameRef(from.ref, row.ref) && from.slot === slot)) return;
      this.selected = null;
      void this.move(from, row, slot, ev.shiftKey);
      this.rerender();
    });
  }

  /** Validate locally (friendly messages) and send the transfer. */
  private async move(from: Sel, toRow: ArmyRowSpec, toSlot: number, split: boolean): Promise<void> {
    const fromRow = this.rowOf(from.ref);
    const src = fromRow?.army[from.slot];
    if (!fromRow || !src) return;
    const dst = toRow.army[toSlot] ?? null;
    const sameArmy = sameRef(from.ref, toRow.ref);
    const keepsOne = fromRow.isHero && !sameArmy && armyTotal(fromRow.army) <= src.count;
    if (split) {
      if (dst && dst.creature !== src.creature) {
        this.ctx.bridge.toast('A stack can only be split into an empty slot or onto the same creature.', 'bad');
        return;
      }
      const max = fromRow.isHero && armyTotal(fromRow.army) <= src.count ? src.count - 1 : src.count;
      if (max < 1) {
        this.ctx.bridge.toast('There are not enough creatures to split this stack.', 'bad');
        return;
      }
      const def = getCreatureSafe(src.creature);
      const n = await this.ctx.modals.promptCount({
        title: 'Split stack',
        message: `Move how many ${def?.plural ?? src.creature} to ${toRow.label}?`,
        min: 1,
        max,
        value: Math.max(1, Math.min(max, Math.floor(src.count / 2))),
        okText: 'Move',
      });
      if (n == null || n < 1) return;
      this.ctx.net.send({ t: 'transfer', from: from.ref, fromSlot: from.slot, to: toRow.ref, toSlot, count: n });
      return;
    }
    if (keepsOne && (!dst || dst.creature === src.creature)) {
      this.ctx.bridge.toast('A hero must keep at least one creature in the army.', 'bad');
      return;
    }
    this.ctx.net.send({ t: 'transfer', from: from.ref, fromSlot: from.slot, to: toRow.ref, toSlot });
  }
}
