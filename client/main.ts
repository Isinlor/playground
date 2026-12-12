// Client entry point (CONTRACT FILE). Wires the store, network, views and UI modules together.
import './ui/styles.css';
import { Store } from './store';
import { Net } from './net';
import { bridge } from './bridge';
import { mountLogin } from './ui/login';
import { mountHud } from './ui/hud';
import { installModals } from './ui/modals';
import { AdventureView } from './views/adventure';
import { mountMinimap } from './views/minimap';
import { BattleView } from './views/battle';

const store = new Store();
const net = new Net(store);

bridge.selectHero = (heroId) => store.select(heroId);

// Test / debugging hook (used by the Playwright end-to-end tests).
(window as unknown as { __game: unknown }).__game = { store, net, bridge };

const $ = (id: string) => document.getElementById(id) as HTMLElement;

let login: { destroy(): void } | null = null;
let gameMounted = false;

function showLogin(): void {
  $('game-root').hidden = true;
  if (!login) login = mountLogin($('login-root'), store, net);
}

function mountGame(): void {
  if (login) {
    login.destroy();
    login = null;
  }
  $('game-root').hidden = false;
  if (gameMounted) return;
  gameMounted = true;
  installModals(store, net, bridge);
  mountHud(store, net, bridge);
  new AdventureView($('map-canvas') as HTMLCanvasElement, store, net, bridge);
  mountMinimap($('minimap-wrap'), store, bridge);
  new BattleView($('battle-root'), store, net, bridge);
}

store.on('init', () => mountGame());
store.on('auth', (p: { ok: boolean }) => {
  if (!p.ok) showLogin();
});

if (!store.token) showLogin();
net.connect();
