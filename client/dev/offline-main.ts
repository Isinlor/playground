// Offline client entry point (agent: client-harness). Same wiring as client/main.ts, but the network is
// replaced by the in-browser simulation from ./offline (no server needed) and the login is skipped.
// Open /offline.html with the Vite dev server. Query parameters: see docs/dev-harness.md.
//
// The UI modules are loaded with one dynamic import each: while they are being written in parallel, a
// module that fails to compile (or throws while mounting) is logged and the rest of the client still runs.
import { Store } from '../store';
import { bridge } from '../bridge';
import { OFFLINE_PLAYER_ID, createOfflineGame, offlineOptionsFromUrl } from './offline';

type LoginModule = typeof import('../ui/login');
type HudModule = typeof import('../ui/hud');
type ModalsModule = typeof import('../ui/modals');
type AdventureModule = typeof import('../views/adventure');
type MinimapModule = typeof import('../views/minimap');
type BattleModule = typeof import('../views/battle');

interface ClientModules {
  login: LoginModule | null;
  hud: HudModule | null;
  modals: ModalsModule | null;
  adventure: AdventureModule | null;
  minimap: MinimapModule | null;
  battle: BattleModule | null;
}

const params = new URLSearchParams(location.search);
const opts = offlineOptionsFromUrl(location.search);
const store = new Store();
const net = createOfflineGame(store, opts);

bridge.selectHero = (heroId) => store.select(heroId);

// Test / debugging hook (same shape as the real client, plus the simulation for scripted tests).
(window as unknown as { __game: unknown }).__game = { store, net, bridge, server: net.server };

const $ = (id: string) => document.getElementById(id) as HTMLElement;

/** Loads one module; a failure is logged (and the module skipped) instead of breaking the page. */
async function load<T>(name: string, loader: () => Promise<T>): Promise<T | null> {
  try {
    return await loader();
  } catch (e) {
    console.error(`[offline] could not load ${name}`, e);
    return null;
  }
}

/** Runs one mount step; a failure is logged but does not take the rest of the client down. */
function safely(name: string, fn: () => void): void {
  try {
    fn();
  } catch (e) {
    console.error(`[offline] ${name} failed to mount`, e);
  }
}

async function loadModules(): Promise<ClientModules> {
  const [, login, hud, modals, adventure, minimap, battle] = await Promise.all([
    load('ui/styles.css', () => import('../ui/styles.css')),
    load('ui/login', () => import('../ui/login')),
    load('ui/hud', () => import('../ui/hud')),
    load('ui/modals', () => import('../ui/modals')),
    load('views/adventure', () => import('../views/adventure')),
    load('views/minimap', () => import('../views/minimap')),
    load('views/battle', () => import('../views/battle')),
  ]);
  return { login, hud, modals, adventure, minimap, battle };
}

/** Opens a UI screen after start-up (?open=..., ?town=1), for work on a specific dialog. */
function openFromParams(): void {
  const server = net.server;
  const [hero, second] = server.heroesOf(OFFLINE_PLAYER_ID);
  const home = server.me().homeTownId;
  const open = params.get('open') ?? (params.get('town') === '1' ? 'town' : null);
  if (!open || !hero) return;
  switch (open) {
    case 'town':
      if (home) bridge.openTown(home);
      break;
    case 'hero':
      bridge.openHero(hero.id);
      break;
    case 'exchange':
      if (second) bridge.openExchange({ kind: 'hero', id: hero.id }, { kind: 'hero', id: second.id });
      break;
    case 'garrison':
      if (home) bridge.openExchange({ kind: 'hero', id: hero.id }, { kind: 'garrison', id: home });
      break;
    case 'spellbook':
      bridge.openSpellbook(hero.id, 'adventure');
      break;
    case 'market':
      bridge.openMarket(home ?? undefined);
      break;
    case 'alliance':
      bridge.openAlliance();
      break;
    case 'leaderboard':
      bridge.openLeaderboard();
      break;
    case 'kingdom':
      bridge.openKingdom();
      break;
    case 'levelup':
      if (hero.levelUps.length === 0) server.giveXp(hero.id, 1000);
      setTimeout(() => bridge.openLevelUp(hero.id), 100);
      break;
    case 'dwelling': {
      const d = server.parkOnDwelling(hero.id);
      if (d) setTimeout(() => bridge.openDwelling(d, hero.id), 100);
      break;
    }
    default:
      console.warn(`[offline] unknown ?open=${open}`);
  }
}

async function main(): Promise<void> {
  const mods = await loadModules();
  let login: { destroy(): void } | null = null;
  let gameMounted = false;

  const showLogin = (): void => {
    $('game-root').hidden = true;
    if (!login && mods.login) safely('login', () => (login = mods.login!.mountLogin($('login-root'), store, net)));
  };

  const mountGame = (): void => {
    if (login) {
      login.destroy();
      login = null;
    }
    $('game-root').hidden = false;
    if (gameMounted) return;
    gameMounted = true;
    const m = mods;
    if (m.modals) safely('modals', () => m.modals!.installModals(store, net, bridge));
    if (m.hud) safely('hud', () => m.hud!.mountHud(store, net, bridge));
    if (m.adventure) safely('adventure view', () => new m.adventure!.AdventureView($('map-canvas') as HTMLCanvasElement, store, net, bridge));
    if (m.minimap) safely('minimap', () => m.minimap!.mountMinimap($('minimap-wrap'), store, bridge));
    if (m.battle) safely('battle view', () => new m.battle!.BattleView($('battle-root'), store, net, bridge));
  };

  store.on('init', () => mountGame());
  store.on('auth', (p: { ok: boolean }) => {
    if (!p.ok) showLogin();
  });

  net.whenReady(() => {
    const battle = params.get('battle');
    if (battle && battle !== '0') net.server.startSampleBattle(battle === '1' ? 'monster' : battle);
    // Let the views settle (centering, first frame) before opening dialogs.
    setTimeout(openFromParams, 50);
  });

  if (opts.login) showLogin();
  net.connect();
}

void main();
