// =============================================================================
// client/ui/modals.ts — every modal dialog of the game (owner: agent "ui-modals").
//
// installModals(store, net, bridge) implements on the bridge: openTown, openHero, openExchange, openDwelling,
// openSpellbook, openMarket, openAlliance, openLeaderboard, openKingdom, openLevelUp, showInfo, closeModals
// and isModalOpen (bridge.toast belongs to ui-core). Dialogs live in client/ui/modals/*.ts, styles in
// client/ui/modals.css. They send intents with net.send and re-render when the server's updates arrive
// (store events sync / you / time / orders / alliances / leaderboard); server errors arrive as store 'error'
// events, which ui-core shows as toasts.
//
// Auto-open on store 'event': townEntered (own hero, no battle) -> town screen, meet -> exchange,
// dwelling -> dwelling dialog (each waits for the hero's walk animation to finish).
//
// ---- STABLE IDS / CLASSES (e2e hooks) ----------------------------------------------------------------------
// Manager       #modal-root (.has-modal while open) > .modal-layer[data-modal=<key>] > .modal-backdrop + section.modal
//               .modal-close (close button) · Esc closes the top dialog · bridge.isModalOpen()
// Confirm       #confirm-dialog  #confirm-ok  #confirm-cancel            (build, dismiss, leave, accept order...)
// Count prompt  #count-dialog  #count-range  #count-input  #count-ok  #count-cancel        (stack splitting)
// Town          #town-screen  tabs #town-tab-build #town-tab-recruit #town-tab-tavern #town-tab-guild
//               .town-build-btn[data-building=<id>][data-state=built|ready|today|locked|short] -> confirm -> {t:'build'}
//               .recruit-card[data-creature]  .recruit-btn[data-creature=<id>]  #recruit-to-hero  #recruit-to-garrison
//               .amount-picker (.amt-range .amt-num .amt-max)  .hire-btn[data-offer=0|1]  #town-market-btn  #town-hero-btn
//               #town-garrison-row  #town-visitor-row  #town-visitor-portrait  #town-treasury  .guild-spell[data-spell]
//               .tavern-talk (gossip panel)  .modal-town.is-public (non-owner view)
// Army slots    .army-slot[data-army=hero|garrison][data-army-id][data-slot=0..6] (.is-selected .is-empty .is-target)
//               click = select, click another slot = move/merge/swap, Shift+click = split (count prompt),
//               drag & drop = move, right-click = creature card · .transfer-hint
// Creature card #creature-info
// Hero          #hero-screen  #hero-prev #hero-next  .stat-tile[data-stat]  .skill-tile[data-skill]
//               .doll-slot[data-slot=<artifact slot>] (click = unequip)  .pack-cell[data-index] (click = equip)
//               #hero-spells .hero-spell[data-spell] (click = spellbook)
//               #hero-spellbook-btn  #hero-levelup-btn  #hero-town-btn  #hero-locate-btn  #hero-dismiss-btn
// Exchange      #exchange-dialog  #exchange-done
// Dwelling      #dwelling-dialog  #dwelling-recruit-btn  #dwelling-close
// Spellbook     #spellbook  #spellbook-tab-all #spellbook-tab-1 #spellbook-tab-2 #spellbook-tab-3
//               .spell-entry[data-spell=<id>] (.is-castable / .is-blocked)  #spellbook-prev #spellbook-next
// Market        #market-dialog  #market-tab-npc  #market-tab-post
//               .res-tile[data-side=give|get][data-res=<res>]  #trade-btn
//               .orders-table tr[data-order]  .order-accept[data-order]  .order-cancel[data-order]
//               #order-give-amount #order-give-res #order-want-amount #order-want-res #order-post-btn
// Alliance      #alliance-dialog  #alliance-name #alliance-tag #alliance-create-btn  .alliance-join-btn[data-alliance]
//               #alliance-members  #alliance-invite-name #alliance-invite-btn  #alliance-leave-btn
// Leaderboard   #leaderboard-dialog  #leaderboard-table  tr.lb-row[data-player] (.is-self)  #leaderboard-refresh
// Kingdom       #kingdom-dialog  #kingdom-income  tr[data-hero]  tr[data-town]
// Level-up      #levelup-dialog  #levelup-choice-0  #levelup-choice-1  #levelup-continue (no options)
// Info popup    #info-popup .info-card (closes on Esc or a click elsewhere; not modal)
// =============================================================================
import './modals.css';
import type { GameEvent } from '../../shared/types';
import type { UIBridge } from '../bridge';
import type { Net } from '../net';
import type { Store } from '../store';
import type { ModalContext } from './modals/context';
import { ModalManager } from './modals/manager';
import { openTownScreen } from './modals/town';
import { openHeroScreen } from './modals/hero';
import { openExchangeDialog } from './modals/exchange';
import { openDwellingDialog } from './modals/dwelling';
import { openSpellbookDialog } from './modals/spellbook';
import { openMarketDialog } from './modals/market';
import { openAllianceDialog } from './modals/alliance';
import { openLeaderboardDialog } from './modals/leaderboard';
import { openKingdomDialog } from './modals/kingdom';
import { openHelpDialog } from './modals/help';
import { openLevelUpDialog } from './modals/levelup';
import { showInfoPopup } from './modals/info';

/** Adventure-view walking speed (tiles per second) used to wait for a hero's walk before auto-opening. */
const WALK_TILES_PER_SEC = 6;
const MAX_WALK_WAIT_MS = 2500;

export function installModals(store: Store, net: Net, bridge: UIBridge): void {
  const modals = new ModalManager(store, document.getElementById('modal-root'));
  const ctx: ModalContext = { store, net, bridge, modals };
  const guard = (name: string, fn: () => void) => {
    try {
      fn();
    } catch (e) {
      console.error(`[modals] ${name} failed`, e);
    }
  };

  bridge.openTown = (townId) => guard('openTown', () => openTownScreen(ctx, townId));
  bridge.openHero = (heroId) => guard('openHero', () => openHeroScreen(ctx, heroId));
  bridge.openExchange = (a, b) => guard('openExchange', () => openExchangeDialog(ctx, a, b));
  bridge.openDwelling = (dwellingId, heroId) => guard('openDwelling', () => openDwellingDialog(ctx, dwellingId, heroId));
  bridge.openSpellbook = (heroId, mode, onPick) => guard('openSpellbook', () => openSpellbookDialog(ctx, heroId, mode, onPick));
  bridge.openMarket = (townId) => guard('openMarket', () => openMarketDialog(ctx, townId));
  bridge.openAlliance = () => guard('openAlliance', () => openAllianceDialog(ctx));
  bridge.openLeaderboard = () => guard('openLeaderboard', () => openLeaderboardDialog(ctx));
  bridge.openKingdom = () => guard('openKingdom', () => openKingdomDialog(ctx));
  bridge.openHelp = () => guard('openHelp', () => openHelpDialog(ctx));
  bridge.openLevelUp = (heroId) => guard('openLevelUp', () => openLevelUpDialog(ctx, heroId));
  bridge.showInfo = (kind, id, x, y) => guard('showInfo', () => showInfoPopup(ctx, kind, id, x, y));
  bridge.closeModals = () => {
    modals.closeInfo();
    modals.closeAll();
  };
  bridge.isModalOpen = () => modals.isOpen();

  // ----- auto-open dialogs on game events --------------------------------------------------------------------
  /** heroId -> time (ms) when its current walk animation ends. */
  const walkEnds = new Map<string, number>();
  store.on('heroPath', (p: { heroId: string; path: [number, number][] }) => {
    if (!p?.heroId || !Array.isArray(p.path)) return;
    walkEnds.set(p.heroId, performance.now() + Math.min(MAX_WALK_WAIT_MS, (p.path.length / WALK_TILES_PER_SEC) * 1000));
  });
  const afterWalk = (heroId: string, fn: () => void) => {
    const wait = Math.max(0, (walkEnds.get(heroId) ?? 0) - performance.now());
    setTimeout(() => {
      if (store.battle) return; // a battle started meanwhile
      guard('auto-open', fn);
    }, wait + 120);
  };
  const ownHeroId = (id: string) => store.hero(id)?.owner === store.playerId;
  store.on('event', (ev: GameEvent) => {
    if (!ev || store.battle) return;
    switch (ev.type) {
      case 'townEntered':
        if (ownHeroId(ev.heroId)) afterWalk(ev.heroId, () => bridge.openTown(ev.townId));
        break;
      case 'meet':
        if (ownHeroId(ev.heroId)) afterWalk(ev.heroId, () => bridge.openExchange({ kind: 'hero', id: ev.heroId }, { kind: 'hero', id: ev.otherHeroId }));
        break;
      case 'dwelling':
        if (ownHeroId(ev.heroId)) afterWalk(ev.heroId, () => bridge.openDwelling(ev.objId, ev.heroId));
        break;
      default:
        break;
    }
  });
}
