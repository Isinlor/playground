// Cross-module UI command bridge (CONTRACT FILE).
// Modules register implementations by assigning properties, e.g. `bridge.openTown = (id) => {...}`.
// Callers never need to know which module implements a command.
import type { ArmyRef } from '../shared/protocol';
import type { SpellId } from '../shared/types';

export interface UIBridge {
  // ---- implemented by client/ui (installModals) ----
  openTown(townId: string): void;
  openHero(heroId: string): void;
  openExchange(a: ArmyRef, b: ArmyRef): void;
  openDwelling(dwellingId: string, heroId: string): void;
  /** Spellbook. mode 'battle' calls onPick with the chosen spell (the battle view then asks for a target). */
  openSpellbook(heroId: string, mode: 'adventure' | 'battle', onPick?: (spell: SpellId) => void): void;
  openMarket(townId?: string): void;
  openAlliance(): void;
  openLeaderboard(): void;
  openKingdom(): void;
  /** "How to play": rules in short and every keyboard shortcut. */
  openHelp(): void;
  openLevelUp(heroId: string): void;
  /** Right-click info popup for a map object or hero at screen coordinates. */
  showInfo(kind: 'obj' | 'hero', id: string, screenX: number, screenY: number): void;
  toast(text: string, kind?: 'info' | 'good' | 'bad'): void;
  closeModals(): void;
  /** True while any modal dialog is open (adventure input should be ignored). */
  isModalOpen(): boolean;
  // ---- implemented by client/views/adventure ----
  centerMap(x: number, y: number): void;
  // ---- implemented by client/main (store-backed) ----
  selectHero(heroId: string | null): void;
}

function missing(name: string) {
  return (..._args: unknown[]) => {
    console.warn(`[bridge] ${name} not implemented yet`);
  };
}

export const bridge: UIBridge = {
  openTown: missing('openTown'),
  openHero: missing('openHero'),
  openExchange: missing('openExchange'),
  openDwelling: missing('openDwelling'),
  openSpellbook: missing('openSpellbook'),
  openMarket: missing('openMarket'),
  openAlliance: missing('openAlliance'),
  openLeaderboard: missing('openLeaderboard'),
  openKingdom: missing('openKingdom'),
  openHelp: missing('openHelp'),
  openLevelUp: missing('openLevelUp'),
  showInfo: missing('showInfo'),
  toast: (text: string) => console.log('[toast]', text),
  closeModals: missing('closeModals'),
  isModalOpen: () => false,
  centerMap: missing('centerMap'),
  selectHero: missing('selectHero'),
};
