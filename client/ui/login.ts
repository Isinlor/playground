// =============================================================================
// client/ui/login.ts — title screen with login / register (owner: agent "ui-core").
//
// Stable element hooks (e2e):
//   #tab-login, #tab-register            tab buttons
//   #login-name, #login-pass             inputs (Enter submits the active tab)
//   .faction-card[data-faction=<id>]     faction picker cards (register tab; `.selected` = chosen)
//   #btn-login, #btn-register            submit buttons
//   #login-error                         last auth / validation error (store 'auth' errors)
//   #login-status                        connection status line (store 'connection')
// Sends {t:'login', name, password} or {t:'register', name, password, faction}.
// =============================================================================
import type { Net } from '../net';
import type { Store } from '../store';
import { FACTION_IDS, type FactionId } from '../../shared/types';
import { GAME_NAME, RESOURCE_NAMES } from '../../shared/constants';
import { MIN_PASSWORD_LEN, NAME_RE } from '../../shared/protocol';
import { FACTIONS, HERO_CLASSES } from '../../shared/data/factions';
import { getCreature } from '../../shared/data/creatures';
import { Rng } from '../../shared/rng';
import { creatureSprite } from '../render/creatures';
import { mix, rgba, shade, ValueNoise } from '../render/paint';
import { button, clear, h, sectionTitle, tabs, tip } from './dom';
import { factionCrest, iconEl, installThemeTextures, miscIcon, resourceIcon } from './icons';

type Mode = 'login' | 'register';

export function mountLogin(root: HTMLElement, store: Store, net: Net): { destroy(): void } {
  installThemeTextures();
  clear(root);
  let mode: Mode = 'login';
  let faction: FactionId = FACTION_IDS[0];
  let busy = false;
  let busyTimer: ReturnType<typeof setTimeout> | null = null;
  const offs: (() => void)[] = [];

  // ----- structure -----
  const screen = h('div', { class: 'login-screen' });
  const backdropCanvas = h('canvas', { class: 'login-backdrop', attrs: { 'aria-hidden': 'true' } });
  const backdrop = new LoginBackdrop(backdropCanvas);
  const titleCanvas = h('canvas', { attrs: { role: 'img', 'aria-label': GAME_NAME } });
  const title = h('header', { class: 'login-title' },
    titleCanvas,
    h('div', { class: 'login-tagline' }, 'Raise your banner. Rally your heroes. Claim the realm.'));

  const nameInput = h('input', {
    id: 'login-name', type: 'text', maxLength: 16, autocomplete: 'username', spellcheck: false,
    placeholder: 'Your lordly name', attrs: { 'aria-label': 'Name' },
  });
  const passInput = h('input', {
    id: 'login-pass', type: 'password', maxLength: 64, autocomplete: 'current-password',
    placeholder: 'Password', attrs: { 'aria-label': 'Password' },
  });
  const eye = h('button', { type: 'button', class: 'login-eye', attrs: { 'aria-label': 'Show password' }, text: '\u{1F441}' });
  eye.addEventListener('click', () => {
    const show = passInput.type === 'password';
    passInput.type = show ? 'text' : 'password';
    eye.setAttribute('aria-label', show ? 'Hide password' : 'Show password');
    eye.style.opacity = show ? '1' : '0.6';
    passInput.focus();
  });
  eye.style.opacity = '0.6';
  const nameHint = h('div', { class: 'login-hint' }, '3–16 letters, digits or underscores');
  const passHint = h('div', { class: 'login-hint' }, `At least ${MIN_PASSWORD_LEN} characters`);
  const fields = h('div', { class: 'login-fields' },
    h('div', { class: 'login-field' }, h('label', { htmlFor: 'login-name' }, 'Name'), nameInput, nameHint),
    h('div', { class: 'login-field' }, h('label', { htmlFor: 'login-pass' }, 'Password'),
      h('div', { class: 'login-pass-wrap' }, passInput, eye), passHint));

  // faction cards
  const cards = new Map<FactionId, HTMLElement>();
  const cardGrid = h('div', { class: 'faction-cards', attrs: { role: 'radiogroup', 'aria-label': 'Choose your faction' } });
  for (const fid of FACTION_IDS) {
    const card = factionCard(fid);
    card.addEventListener('click', () => selectFaction(fid, true));
    card.addEventListener('keydown', (ev) => {
      if (ev.key === ' ' || ev.key === 'Enter') {
        ev.preventDefault();
        if (ev.key === 'Enter' && faction === fid) submit();
        else selectFaction(fid, true);
      } else if (ev.key === 'ArrowRight' || ev.key === 'ArrowLeft' || ev.key === 'ArrowDown' || ev.key === 'ArrowUp') {
        ev.preventDefault();
        const i = FACTION_IDS.indexOf(fid);
        const d = ev.key === 'ArrowRight' || ev.key === 'ArrowDown' ? 1 : FACTION_IDS.length - 1;
        const next = FACTION_IDS[(i + d) % FACTION_IDS.length];
        selectFaction(next, true);
      }
    });
    cards.set(fid, card);
    cardGrid.appendChild(card);
  }
  const factionSection = h('div', { class: 'login-factions' }, sectionTitle('Choose your faction'), cardGrid);
  factionSection.classList.add('login-factions-title');

  const btnLogin = button('Enter the Realm', () => submit(), { id: 'btn-login', variant: 'primary', size: 'large' });
  const btnRegister = button('Found your Kingdom', () => submit(), { id: 'btn-register', variant: 'primary', size: 'large' });
  const errorEl = h('div', { id: 'login-error', attrs: { role: 'alert', 'aria-live': 'assertive' } });
  const statusDot = h('span', { class: 'conn-dot wait' });
  const statusText = h('span', 'Connecting to the realm…');
  const statusEl = h('div', { id: 'login-status', class: 'login-status', attrs: { 'aria-live': 'polite' } }, statusDot, statusText);

  const tabStrip = tabs([
    { id: 'login', label: 'Login', elId: 'tab-login' },
    { id: 'register', label: 'Register', elId: 'tab-register' },
  ], 'login', (id) => setMode(id as Mode));

  const body = h('div', { class: 'login-body' }, fields, factionSection,
    h('div', { class: 'login-actions' }, btnLogin, btnRegister), errorEl, statusEl);
  const panel = h('section', { class: 'panel login-panel', attrs: { 'aria-label': 'Login' } }, tabStrip.el, body);
  const footer = h('footer', { class: 'login-footer' }, `${GAME_NAME} · a persistent realm of heroes, towns and hex-bound battles`);
  const scroll = h('div', { class: 'login-scroll' }, title, panel, footer);
  screen.append(backdropCanvas, scroll);
  root.appendChild(screen);

  // ----- behavior -----
  function setMode(m: Mode): void {
    mode = m;
    const reg = m === 'register';
    panel.classList.toggle('is-register', reg);
    panel.setAttribute('aria-label', reg ? 'Register' : 'Login');
    factionSection.hidden = !reg;
    btnRegister.hidden = !reg;
    btnLogin.hidden = reg;
    nameHint.hidden = !reg;
    passHint.hidden = !reg;
    passInput.autocomplete = reg ? 'new-password' : 'current-password';
    if (tabStrip.active() !== m) tabStrip.select(m, false);
    setError('');
  }

  function selectFaction(f: FactionId, focus: boolean): void {
    faction = f;
    for (const [fid, card] of cards) {
      const on = fid === f;
      card.classList.toggle('selected', on);
      card.setAttribute('aria-checked', String(on));
      card.tabIndex = on ? 0 : -1;
      if (on && focus) card.focus();
    }
  }

  function setError(msg: string): void {
    errorEl.textContent = msg;
  }

  function setBusy(on: boolean): void {
    busy = on;
    for (const b of [btnLogin, btnRegister]) b.classList.toggle('is-busy', on);
    if (busyTimer) clearTimeout(busyTimer);
    busyTimer = on ? setTimeout(() => setBusy(false), 8000) : null;
  }

  function submit(): void {
    if (busy) return;
    const name = nameInput.value.trim();
    const password = passInput.value;
    if (!NAME_RE.test(name)) {
      setError('Names are 3–16 characters: letters, digits or underscore.');
      nameInput.focus();
      return;
    }
    if (password.length < MIN_PASSWORD_LEN) {
      setError(`The password needs at least ${MIN_PASSWORD_LEN} characters.`);
      passInput.focus();
      return;
    }
    setError('');
    setBusy(true);
    if (mode === 'login') net.send({ t: 'login', name, password });
    else net.send({ t: 'register', name, password, faction });
    if (!store.connected) setStatus('wait', 'Waiting for the connection — your request is queued…');
  }

  for (const input of [nameInput, passInput]) {
    input.addEventListener('keydown', (ev) => {
      if (ev.key === 'Enter') {
        ev.preventDefault();
        submit();
      }
    });
    input.addEventListener('input', () => {
      if (errorEl.textContent) setError('');
    });
  }

  // connection status
  function setStatus(kind: 'ok' | 'bad' | 'wait', text: string): void {
    statusDot.className = `conn-dot ${kind}`;
    statusText.textContent = text;
  }
  const refreshStatus = () => {
    if (store.connected) setStatus('ok', 'Connected to the realm');
    else if (Date.now() - mountedAt < 2500) setStatus('wait', 'Connecting to the realm…');
    else setStatus('bad', 'The realm cannot be reached — retrying…');
  };
  const mountedAt = Date.now();
  const statusTimer = setInterval(refreshStatus, 1000);
  refreshStatus();
  offs.push(store.on('connection', refreshStatus));
  offs.push(store.on('auth', (p: { ok: boolean; error?: string }) => {
    setBusy(false);
    if (p.ok) setStatus('ok', 'Welcome! Entering the realm…');
    else setError(p.error || 'The gatekeeper turned you away.');
  }));
  offs.push(store.on('error', (msg: string) => {
    if (busy) setBusy(false);
    if (typeof msg === 'string' && msg) setError(msg);
  }));

  // title art (re-rendered on resize)
  const renderTitle = () => paintTitle(titleCanvas, window.innerWidth, window.innerHeight);
  const ro = new ResizeObserver(() => {
    backdrop.resize(screen.clientWidth, screen.clientHeight);
    renderTitle();
  });
  ro.observe(screen);
  backdrop.resize(screen.clientWidth || window.innerWidth, screen.clientHeight || window.innerHeight);
  renderTitle();
  backdrop.start();

  selectFaction(faction, false);
  setMode('login');
  setTimeout(() => { if (!nameInput.value) nameInput.focus(); }, 50);

  return {
    destroy() {
      for (const off of offs) off();
      clearInterval(statusTimer);
      if (busyTimer) clearTimeout(busyTimer);
      ro.disconnect();
      backdrop.stop();
      clear(root);
    },
  };
}

// ----- faction card -------------------------------------------------------------------------------------

function factionCard(fid: FactionId): HTMLElement {
  const f = FACTIONS[fid];
  const lineup = h('div', { class: 'fc-lineup', attrs: { 'aria-hidden': 'true' } });
  for (const cid of f.creatures) {
    const sprite = iconEl(creatureSprite(cid, 36, 1));
    const def = getCreature(cid);
    tip(sprite, `Tier ${def.tier}: ${def.name}`);
    lineup.appendChild(sprite);
  }
  const [might, magic] = f.heroClasses.map((id) => HERO_CLASSES[id]);
  const heroClass = (icon: HTMLCanvasElement, name: string, kind: string) =>
    h('span', { class: 'fc-class' }, iconEl(icon), h('b', name), h('span', { class: 'fc-kind' }, kind));
  return h('div', {
    class: 'faction-card', dataset: { faction: fid }, tabIndex: -1,
    attrs: { role: 'radio', 'aria-checked': 'false', 'aria-label': f.name },
    style: { '--fc-primary': f.colors.primary },
  },
    h('div', { class: 'fc-check', attrs: { 'aria-hidden': 'true' } }, '\u2713'),
    h('div', { class: 'fc-head' },
      iconEl(factionCrest(fid, 40)),
      h('div', { class: 'fc-titles' },
        h('div', { class: 'fc-name' }, f.name),
        h('div', { class: 'fc-short' }, iconEl(resourceIcon(f.treasuryResource, 14)), `${RESOURCE_NAMES[f.treasuryResource]} treasury`))),
    h('div', { class: 'fc-desc' }, f.description),
    lineup,
    h('div', { class: 'fc-classes' },
      heroClass(miscIcon('attack', 14), might?.name ?? '', 'might'),
      heroClass(miscIcon('mana', 14), magic?.name ?? '', 'magic')),
    h('div', { class: 'fc-palette', attrs: { 'aria-hidden': 'true' } },
      h('span', { style: { background: f.colors.primary } }),
      h('span', { style: { background: f.colors.secondary } }),
      h('span', { style: { background: f.colors.accent } })),
  );
}

// ----- title art --------------------------------------------------------------------------------------------

const DISPLAY_FONT = "'Palatino Linotype', 'Book Antiqua', Palatino, Georgia, 'Bitstream Charter', Charter, Caladea, serif";

/** Paint the ornate game title ("BANNERS of AETHRA" in carved gold small caps with a flourish). */
function paintTitle(canvas: HTMLCanvasElement, vw: number, vh: number): void {
  const dpr = Math.min(2, window.devicePixelRatio || 1);
  const S = Math.round(Math.max(40, Math.min(86, vw * 0.056, vh * 0.085)));
  const ctx0 = canvas.getContext('2d');
  if (!ctx0) return;
  // layout pieces: [text, size factor, style]
  const pieces: { t: string; k: number; italic?: boolean; gap?: number }[] = [
    { t: 'B', k: 1 }, { t: 'ANNERS', k: 0.76, gap: 0.32 },
    { t: 'of', k: 0.5, italic: true, gap: 0.3 },
    { t: 'A', k: 1 }, { t: 'ETHRA', k: 0.76 },
  ];
  const fontFor = (p: { k: number; italic?: boolean }) => `${p.italic ? 'italic ' : ''}700 ${Math.round(S * p.k)}px ${DISPLAY_FONT}`;
  ctx0.font = fontFor(pieces[0]);
  let width = 0;
  const xs: number[] = [];
  const spacing = S * 0.035;
  for (const p of pieces) {
    ctx0.font = fontFor(p);
    xs.push(width);
    const letters = [...p.t];
    for (const ch of letters) width += ctx0.measureText(ch).width + (p.italic ? 0 : spacing);
    width += (p.gap ?? 0) * S;
  }
  const padX = S * 0.6;
  const W = Math.ceil(width + padX * 2);
  const H = Math.ceil(S * 1.55);
  canvas.width = Math.ceil(W * dpr);
  canvas.height = Math.ceil(H * dpr);
  canvas.style.width = `${W}px`;
  canvas.style.height = `${H}px`;
  const ctx = canvas.getContext('2d')!;
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  const base = S * 1.02;

  const drawText = (fill: string | CanvasGradient, dx = 0, dy = 0, stroke?: { color: string; w: number }) => {
    pieces.forEach((p, i) => {
      ctx.font = fontFor(p);
      let x = padX + xs[i] + dx;
      for (const ch of p.t) {
        if (stroke) {
          ctx.lineJoin = 'round';
          ctx.strokeStyle = stroke.color;
          ctx.lineWidth = stroke.w;
          ctx.strokeText(ch, x, base + dy);
        } else {
          ctx.fillStyle = fill;
          ctx.fillText(ch, x, base + dy);
        }
        x += ctx.measureText(ch).width + (p.italic ? 0 : spacing);
      }
    });
  };
  ctx.textBaseline = 'alphabetic';
  // deep shadow + dark outline (colored, not black)
  drawText('', 0, S * 0.06, { color: 'rgba(20,10,4,0.75)', w: S * 0.16 });
  drawText('', 0, 0, { color: '#3a240c', w: S * 0.11 });
  drawText('', 0, 0, { color: '#8a6420', w: S * 0.05 });
  // gold body
  const g = ctx.createLinearGradient(0, base - S * 0.78, 0, base + S * 0.06);
  g.addColorStop(0, '#fff6cf');
  g.addColorStop(0.32, '#f3d98b');
  g.addColorStop(0.5, '#c9a24a');
  g.addColorStop(0.53, '#a77b25');
  g.addColorStop(0.8, '#e8c063');
  g.addColorStop(1, '#8a6420');
  drawText(g);
  // inner bevel highlight
  ctx.save();
  ctx.globalCompositeOperation = 'source-atop';
  drawText('rgba(255,255,240,0.35)', -S * 0.012, -S * 0.016);
  ctx.restore();
  // flourish under the title
  const fy = base + S * 0.2;
  const cx = W / 2;
  const half = Math.min(W * 0.42, width * 0.5);
  ctx.save();
  const lg = ctx.createLinearGradient(cx - half, 0, cx + half, 0);
  lg.addColorStop(0, 'rgba(201,162,74,0)');
  lg.addColorStop(0.2, '#c9a24a');
  lg.addColorStop(0.5, '#f3d98b');
  lg.addColorStop(0.8, '#c9a24a');
  lg.addColorStop(1, 'rgba(201,162,74,0)');
  ctx.strokeStyle = 'rgba(30,16,6,0.7)';
  ctx.lineWidth = Math.max(2, S * 0.05);
  ctx.beginPath();
  ctx.moveTo(cx - half, fy + 1);
  ctx.lineTo(cx + half, fy + 1);
  ctx.stroke();
  ctx.strokeStyle = lg;
  ctx.lineWidth = Math.max(1.2, S * 0.025);
  ctx.beginPath();
  ctx.moveTo(cx - half, fy);
  ctx.lineTo(cx + half, fy);
  ctx.stroke();
  // curls
  for (const dir of [-1, 1]) {
    ctx.beginPath();
    const x0 = cx + dir * S * 0.28;
    ctx.moveTo(x0, fy);
    ctx.bezierCurveTo(x0 + dir * S * 0.5, fy - S * 0.2, x0 + dir * S * 0.9, fy + S * 0.18, x0 + dir * S * 1.25, fy);
    ctx.strokeStyle = '#d9b866';
    ctx.lineWidth = Math.max(1, S * 0.02);
    ctx.stroke();
  }
  // central jewel
  ctx.translate(cx, fy);
  ctx.rotate(Math.PI / 4);
  const jg = ctx.createLinearGradient(-S * 0.1, -S * 0.1, S * 0.1, S * 0.1);
  jg.addColorStop(0, '#fff2c0');
  jg.addColorStop(0.5, '#c9a24a');
  jg.addColorStop(1, '#6b4e1e');
  ctx.fillStyle = jg;
  ctx.fillRect(-S * 0.085, -S * 0.085, S * 0.17, S * 0.17);
  ctx.strokeStyle = '#3a240c';
  ctx.lineWidth = 1.2;
  ctx.strokeRect(-S * 0.085, -S * 0.085, S * 0.17, S * 0.17);
  ctx.fillStyle = '#b3261e';
  ctx.fillRect(-S * 0.04, -S * 0.04, S * 0.08, S * 0.08);
  ctx.restore();
}

// ----- painted dusk backdrop --------------------------------------------------------------------------------

interface Banner { x: number; top: number; bottom: number; len: number; thick: number; dir: 1 | -1; colors: [string, string, string]; ph: number }
interface Cloud { x: number; y: number; len: number; th: number; speed: number; alpha: number }
interface Mote { x: number; y: number; r: number; vy: number; ph: number; life: number }
interface Star { x: number; y: number; r: number; ph: number; sp: number }

/** Animated title backdrop: dusk sky, moon, drifting clouds, layered mountains with castles, waving banners. */
class LoginBackdrop {
  private w = 0;
  private h = 0;
  private dpr = 1;
  private sky: HTMLCanvasElement | null = null;
  private land: HTMLCanvasElement | null = null;
  private stars: Star[] = [];
  private clouds: Cloud[] = [];
  private motes: Mote[] = [];
  private banners: Banner[] = [];
  private flags: { x: number; y: number; s: number; color: string; ph: number }[] = [];
  private raf = 0;
  private last = 0;
  private running = false;
  private horizon = 0;

  constructor(private canvas: HTMLCanvasElement) {}

  resize(w: number, h: number): void {
    w = Math.max(320, Math.round(w));
    h = Math.max(240, Math.round(h));
    if (w === this.w && h === this.h) return;
    this.w = w;
    this.h = h;
    this.dpr = Math.min(1.5, window.devicePixelRatio || 1);
    this.canvas.width = Math.round(w * this.dpr);
    this.canvas.height = Math.round(h * this.dpr);
    this.build();
    this.draw(performance.now() / 1000);
  }

  start(): void {
    if (this.running) return;
    this.running = true;
    const loop = (now: number) => {
      if (!this.running) return;
      this.raf = requestAnimationFrame(loop);
      if (document.hidden || now - this.last < 33) return; // ~30 fps is plenty
      this.last = now;
      this.draw(now / 1000);
    };
    this.raf = requestAnimationFrame(loop);
  }

  stop(): void {
    this.running = false;
    cancelAnimationFrame(this.raf);
  }

  private layer(): [HTMLCanvasElement, CanvasRenderingContext2D] {
    const c = document.createElement('canvas');
    c.width = Math.round(this.w * this.dpr);
    c.height = Math.round(this.h * this.dpr);
    const ctx = c.getContext('2d')!;
    ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
    return [c, ctx];
  }

  /** Build the static sky and land layers and the animated element lists. */
  private build(): void {
    const { w, h } = this;
    const rng = new Rng(20261212);
    this.horizon = h * 0.62;
    const hz = this.horizon;

    // --- sky ---
    const [sky, s] = this.layer();
    const g = s.createLinearGradient(0, 0, 0, hz + h * 0.08);
    g.addColorStop(0, '#0a0920');
    g.addColorStop(0.32, '#22163f');
    g.addColorStop(0.55, '#5a2a52');
    g.addColorStop(0.72, '#a2445a');
    g.addColorStop(0.86, '#e2783e');
    g.addColorStop(1, '#f7c46c');
    s.fillStyle = g;
    s.fillRect(0, 0, w, h);
    // setting-sun glow behind the mountains
    const sunX = w * 0.64;
    const sg = s.createRadialGradient(sunX, hz, 0, sunX, hz, w * 0.55);
    sg.addColorStop(0, 'rgba(255,226,150,0.85)');
    sg.addColorStop(0.18, 'rgba(255,170,90,0.45)');
    sg.addColorStop(0.5, 'rgba(220,90,80,0.12)');
    sg.addColorStop(1, 'rgba(120,40,80,0)');
    s.fillStyle = sg;
    s.fillRect(0, 0, w, h);
    // moon with halo
    const mx = w * 0.2;
    const my = h * 0.17;
    const mr = Math.max(18, Math.min(w, h) * 0.04);
    const halo = s.createRadialGradient(mx, my, mr * 0.8, mx, my, mr * 5);
    halo.addColorStop(0, 'rgba(220,225,255,0.35)');
    halo.addColorStop(1, 'rgba(220,225,255,0)');
    s.fillStyle = halo;
    s.fillRect(mx - mr * 5, my - mr * 5, mr * 10, mr * 10);
    const mg = s.createRadialGradient(mx - mr * 0.3, my - mr * 0.3, mr * 0.1, mx, my, mr);
    mg.addColorStop(0, '#fffdf0');
    mg.addColorStop(1, '#d8d4e8');
    s.fillStyle = mg;
    s.beginPath();
    s.arc(mx, my, mr, 0, Math.PI * 2);
    s.fill();
    // crescent shadow tinted with the sky (clipped to the disc)
    s.save();
    s.beginPath();
    s.arc(mx, my, mr + 0.5, 0, Math.PI * 2);
    s.clip();
    const shadowG = s.createRadialGradient(mx + mr * 0.5, my - mr * 0.2, mr * 0.5, mx + mr * 0.42, my - mr * 0.18, mr * 0.95);
    shadowG.addColorStop(0, 'rgba(34,26,70,0.94)');
    shadowG.addColorStop(1, 'rgba(34,26,70,0.75)');
    s.fillStyle = shadowG;
    s.beginPath();
    s.arc(mx + mr * 0.42, my - mr * 0.18, mr * 0.92, 0, Math.PI * 2);
    s.fill();
    s.restore();
    // faint maria on the lit part
    s.fillStyle = 'rgba(160,150,190,0.25)';
    for (let i = 0; i < 4; i++) {
      s.beginPath();
      s.arc(mx - mr * (0.55 - i * 0.08), my + mr * (-0.3 + i * 0.22), mr * (0.12 + (i % 2) * 0.06), 0, Math.PI * 2);
      s.fill();
    }
    this.sky = sky;

    // stars (twinkle animated)
    this.stars = [];
    const nStars = Math.round((w * h) / 9000);
    for (let i = 0; i < nStars; i++) {
      const y = Math.pow(rng.next(), 1.6) * hz * 0.85;
      this.stars.push({ x: rng.next() * w, y, r: rng.range(0.5, 1.5), ph: rng.next() * 6.28, sp: rng.range(0.6, 2.2) });
    }
    // clouds
    this.clouds = [];
    for (let i = 0; i < 7; i++) {
      this.clouds.push({ x: rng.next() * w, y: hz * rng.range(0.38, 0.92), len: w * rng.range(0.18, 0.42), th: h * rng.range(0.012, 0.03), speed: rng.range(4, 12), alpha: rng.range(0.3, 0.7) });
    }

    // --- land ---
    const [land, l] = this.layer();
    /** Bounded mountain silhouette: ridged fractal noise, peaks between y0-amp and y0-amp*0.2. */
    const ridge = (y0: number, amp: number, freq: number, seed: number): number[] => {
      const nz = new ValueNoise(seed);
      const n = 180;
      const pts: number[] = [];
      for (let i = 0; i <= n; i++) {
        const x = i / n;
        const v = nz.fbm(x * freq + seed * 0.13, seed * 0.71, 5);
        const ridged = 1 - Math.abs(Math.max(0, Math.min(1, (v - 0.2) / 0.6)) * 2 - 1);
        const jag = (nz.noise(x * freq * 9, seed) - 0.5) * 0.08;
        pts.push(y0 - amp * (0.18 + 0.82 * Math.pow(ridged, 1.35) + jag));
      }
      return pts;
    };
    const fillRidge = (pts: number[], top: string, bottom: string, rim: string | null, yTop: number) => {
      l.beginPath();
      l.moveTo(0, h);
      for (let i = 0; i < pts.length; i++) l.lineTo((i / (pts.length - 1)) * w, pts[i]);
      l.lineTo(w, h);
      l.closePath();
      const gg = l.createLinearGradient(0, yTop, 0, h);
      gg.addColorStop(0, top);
      gg.addColorStop(1, bottom);
      l.fillStyle = gg;
      l.fill();
      if (rim) {
        l.beginPath();
        for (let i = 0; i < pts.length; i++) {
          const x = (i / (pts.length - 1)) * w;
          if (i) l.lineTo(x, pts[i]);
          else l.moveTo(x, pts[i]);
        }
        l.strokeStyle = rim;
        l.lineWidth = 1.5;
        l.stroke();
      }
    };
    const ridgeY = (pts: number[], x: number) => {
      const f = (x / w) * (pts.length - 1);
      const i = Math.max(0, Math.min(pts.length - 2, Math.floor(f)));
      return pts[i] + (pts[i + 1] - pts[i]) * (f - i);
    };
    const far = ridge(hz + h * 0.02, h * 0.24, 3.2, 7);
    fillRidge(far, '#8a5a78', '#3c2547', 'rgba(255,190,150,0.35)', hz - h * 0.2);
    this.mist(l, hz - h * 0.02, h * 0.1, 'rgba(240,160,150,0.20)');
    // a far castle on the distant range (hazy)
    this.castle(l, w * 0.8, ridgeY(far, w * 0.8) + 2, h * 0.09, '#5a3a5c', 'rgba(255,214,140,0.65)', rng, false);
    const mid = ridge(hz + h * 0.12, h * 0.17, 2.6, 23);
    fillRidge(mid, '#4a2c4c', '#21142a', 'rgba(255,160,120,0.22)', hz - h * 0.05);
    this.mist(l, hz + h * 0.08, h * 0.1, 'rgba(200,120,150,0.16)');
    // the great castle on a crag at the left
    const cx = w * 0.24;
    this.castle(l, cx, ridgeY(mid, cx) + 3, h * 0.16, '#2e1c34', 'rgba(255,205,110,0.95)', rng, true);
    this.mist(l, h * 0.8, h * 0.09, 'rgba(150,85,125,0.16)'); // low mist veils the foot of the castle crag
    const near = ridge(h * 0.97, h * 0.12, 2.2, 41);
    fillRidge(near, '#1c1022', '#0b0610', null, h * 0.75);
    // pine silhouettes framing the sides
    for (let i = 0; i < 26; i++) {
      const side = i % 2 ? 1 : 0;
      const x = side ? w - rng.next() * w * 0.2 : rng.next() * w * 0.2;
      const y = ridgeY(near, x) + 6;
      this.pine(l, x, y, h * rng.range(0.07, 0.16), '#0d0812');
    }
    this.land = land;

    // tiny flags on castle towers are animated (recorded by castle())
    // big foreground banners
    const colorsOf = (f: FactionId): [string, string, string] => [FACTIONS[f].colors.primary, FACTIONS[f].colors.secondary, FACTIONS[f].colors.accent];
    this.banners = [
      { x: w * 0.055, top: h * 0.2, bottom: h * 1.02, len: Math.min(w * 0.17, 240), thick: Math.min(h * 0.075, 64), dir: 1, colors: colorsOf('dominion'), ph: 0 },
      { x: w * 0.945, top: h * 0.24, bottom: h * 1.02, len: Math.min(w * 0.16, 230), thick: Math.min(h * 0.07, 60), dir: -1, colors: colorsOf('covenant'), ph: 1.7 },
      { x: w * 0.885, top: h * 0.42, bottom: h * 1.02, len: Math.min(w * 0.1, 150), thick: Math.min(h * 0.05, 44), dir: -1, colors: colorsOf('sylvan'), ph: 3.1 },
    ];
    // floating embers / fireflies
    this.motes = [];
    for (let i = 0; i < 34; i++) this.motes.push(this.newMote(rng.next() * h));
  }

  private newMote(y?: number): Mote {
    return { x: Math.random() * this.w, y: y ?? this.h + 10, r: 0.8 + Math.random() * 1.8, vy: 8 + Math.random() * 18, ph: Math.random() * 6.28, life: Math.random() };
  }

  private mist(ctx: CanvasRenderingContext2D, y: number, hh: number, color: string): void {
    const g = ctx.createLinearGradient(0, y - hh, 0, y + hh);
    g.addColorStop(0, 'rgba(0,0,0,0)');
    g.addColorStop(0.5, color);
    g.addColorStop(1, 'rgba(0,0,0,0)');
    ctx.fillStyle = g;
    ctx.fillRect(0, y - hh, this.w, hh * 2);
  }

  private pine(ctx: CanvasRenderingContext2D, x: number, y: number, hh: number, color: string): void {
    ctx.fillStyle = color;
    ctx.beginPath();
    const tiers = 5;
    for (let i = 0; i < tiers; i++) {
      const t0 = y - (hh * i) / tiers;
      const wdt = (hh * 0.32 * (tiers - i)) / tiers + hh * 0.05;
      ctx.moveTo(x - wdt, t0);
      ctx.lineTo(x, t0 - hh * 0.36);
      ctx.lineTo(x + wdt, t0);
    }
    ctx.fill();
    ctx.fillRect(x - hh * 0.025, y - hh * 0.05, hh * 0.05, hh * 0.1);
  }

  /** Castle silhouette with towers, roofs, battlements and lit windows. */
  private castle(ctx: CanvasRenderingContext2D, x: number, y: number, s: number, color: string, light: string, rng: Rng, big: boolean): void {
    ctx.save();
    // crag under the castle: a hill that runs down behind the nearer ranges (no floating base)
    const crag = () => {
      ctx.beginPath();
      ctx.moveTo(x - s * 2.5, this.h);
      ctx.bezierCurveTo(x - s * 1.9, y + s * 1.2, x - s * 1.5, y + s * 0.1, x - s * 1.1, y - s * 0.02);
      ctx.lineTo(x + s * 1.15, y - s * 0.04);
      ctx.bezierCurveTo(x + s * 1.6, y + s * 0.1, x + s * 2.0, y + s * 1.2, x + s * 2.7, this.h);
    };
    crag();
    ctx.closePath();
    const cg = ctx.createLinearGradient(0, y - s * 0.1, 0, y + s * 2.4);
    cg.addColorStop(0, color);
    cg.addColorStop(1, shade(color, -0.3));
    ctx.fillStyle = cg;
    ctx.fill();
    crag();
    const rim = ctx.createLinearGradient(0, y - s * 0.1, 0, y + s * 0.9);
    rim.addColorStop(0, 'rgba(255,175,125,0.32)');
    rim.addColorStop(1, 'rgba(255,175,125,0)');
    ctx.strokeStyle = rim;
    ctx.lineWidth = 1.5;
    ctx.stroke();
    ctx.fillStyle = color;
    const battlement = (x0: number, x1: number, top: number) => {
      const n = Math.max(2, Math.round((x1 - x0) / (s * 0.09)));
      const cw = (x1 - x0) / n;
      for (let i = 0; i < n; i += 2) ctx.fillRect(x0 + i * cw, top - s * 0.06, cw, s * 0.06);
    };
    // curtain wall
    const wallTop = y - s * 0.45;
    ctx.fillRect(x - s, wallTop, s * 2, s * 0.47);
    battlement(x - s, x + s, wallTop);
    // towers: [dx, width, height, roof]
    const towers: [number, number, number, boolean][] = big
      ? [[-1.05, 0.26, 0.9, true], [-0.45, 0.22, 0.78, false], [0, 0.42, 1.35, true], [0.5, 0.24, 0.95, true], [1.02, 0.26, 0.8, false]]
      : [[-0.9, 0.26, 0.85, true], [0, 0.36, 1.2, true], [0.85, 0.26, 0.9, false]];
    for (const [dx, tw, th, roof] of towers) {
      const tx = x + dx * s - (tw * s) / 2;
      const top = y - th * s;
      ctx.fillRect(tx, top, tw * s, th * s + 2);
      if (roof) {
        ctx.beginPath();
        ctx.moveTo(tx - s * 0.04, top);
        ctx.lineTo(tx + (tw * s) / 2, top - s * 0.42 * (tw / 0.3));
        ctx.lineTo(tx + tw * s + s * 0.04, top);
        ctx.closePath();
        ctx.fill();
        this.flags.push({ x: tx + (tw * s) / 2, y: top - s * 0.42 * (tw / 0.3), s: s * 0.16, color: rng.pick(['#c0392b', '#e0a526', '#2e6fd8', '#8e44ad']), ph: rng.next() * 6 });
      } else {
        battlement(tx - s * 0.02, tx + tw * s + s * 0.02, top);
      }
    }
    // gate arch (dark) and lit windows with glow
    ctx.fillStyle = 'rgba(10,5,12,0.55)';
    ctx.beginPath();
    ctx.moveTo(x - s * 0.1, y + 1);
    ctx.lineTo(x - s * 0.1, y - s * 0.16);
    ctx.arc(x, y - s * 0.16, s * 0.1, Math.PI, 0);
    ctx.lineTo(x + s * 0.1, y + 1);
    ctx.fill();
    for (let i = 0; i < (big ? 14 : 6); i++) {
      const [dx, , th] = rng.pick(towers);
      const wx = x + dx * s + rng.range(-0.06, 0.06) * s;
      const wy = y - rng.range(0.25, Math.max(0.3, th - 0.15)) * s;
      const g = ctx.createRadialGradient(wx, wy, 0, wx, wy, s * 0.08);
      g.addColorStop(0, light);
      g.addColorStop(1, 'rgba(255,190,90,0)');
      ctx.fillStyle = g;
      ctx.fillRect(wx - s * 0.08, wy - s * 0.08, s * 0.16, s * 0.16);
      ctx.fillStyle = light;
      ctx.fillRect(wx - s * 0.012, wy - s * 0.022, s * 0.024, s * 0.04);
    }
    ctx.restore();
  }

  private draw(t: number): void {
    const ctx = this.canvas.getContext('2d');
    if (!ctx || !this.sky || !this.land) return;
    const { w, h } = this;
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.drawImage(this.sky, 0, 0);
    ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
    // stars
    for (const st of this.stars) {
      const a = 0.35 + 0.65 * (0.5 + 0.5 * Math.sin(t * st.sp + st.ph));
      const fade = Math.max(0, 1 - st.y / (this.horizon * 0.9));
      ctx.fillStyle = `rgba(255,250,235,${(a * fade).toFixed(3)})`;
      ctx.fillRect(st.x, st.y, st.r, st.r);
    }
    // clouds lit from below by the sunset
    for (const c of this.clouds) {
      const x = ((c.x + t * c.speed) % (w + c.len * 2)) - c.len;
      const g = ctx.createLinearGradient(0, c.y - c.th, 0, c.y + c.th);
      g.addColorStop(0, `rgba(70,40,90,${c.alpha * 0.5})`);
      g.addColorStop(0.6, `rgba(190,90,110,${c.alpha * 0.55})`);
      g.addColorStop(1, `rgba(255,170,110,${c.alpha * 0.7})`);
      ctx.fillStyle = g;
      ctx.beginPath();
      ctx.ellipse(x, c.y, c.len / 2, c.th, 0, 0, Math.PI * 2);
      ctx.fill();
      ctx.beginPath();
      ctx.ellipse(x + c.len * 0.18, c.y - c.th * 0.5, c.len / 3.4, c.th * 0.8, 0, 0, Math.PI * 2);
      ctx.fill();
    }
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.drawImage(this.land, 0, 0);
    ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
    // tower pennants
    for (const f of this.flags) this.pennant(ctx, f.x, f.y, f.s, f.color, t + f.ph);
    // embers drifting up
    for (const m of this.motes) {
      m.y -= m.vy / 30;
      m.life += 0.004;
      if (m.y < this.horizon * 0.55 || m.life > 1.6) Object.assign(m, this.newMote());
      const x = m.x + Math.sin(t * 0.8 + m.ph) * 12;
      const a = Math.max(0, Math.min(1, (this.h - m.y) / 120)) * (0.5 + 0.5 * Math.sin(t * 2 + m.ph));
      const g = ctx.createRadialGradient(x, m.y, 0, x, m.y, m.r * 4);
      g.addColorStop(0, `rgba(255,214,130,${(0.9 * a).toFixed(3)})`);
      g.addColorStop(1, 'rgba(255,160,60,0)');
      ctx.fillStyle = g;
      ctx.fillRect(x - m.r * 4, m.y - m.r * 4, m.r * 8, m.r * 8);
    }
    for (const b of this.banners) this.banner(ctx, b, t);
    // gentle vignette
    const v = ctx.createRadialGradient(w / 2, h * 0.45, Math.min(w, h) * 0.35, w / 2, h * 0.5, Math.max(w, h) * 0.78);
    v.addColorStop(0, 'rgba(0,0,0,0)');
    v.addColorStop(1, 'rgba(5,2,10,0.55)');
    ctx.fillStyle = v;
    ctx.fillRect(0, 0, w, h);
  }

  private pennant(ctx: CanvasRenderingContext2D, x: number, y: number, s: number, color: string, t: number): void {
    ctx.strokeStyle = '#1a0f14';
    ctx.lineWidth = Math.max(1, s * 0.08);
    ctx.beginPath();
    ctx.moveTo(x, y);
    ctx.lineTo(x, y - s);
    ctx.stroke();
    ctx.fillStyle = color;
    ctx.beginPath();
    ctx.moveTo(x, y - s);
    const n = 6;
    for (let i = 1; i <= n; i++) {
      const f = i / n;
      ctx.lineTo(x + f * s * 1.3, y - s + Math.sin(t * 4 - f * 3) * s * 0.12 * f + f * s * 0.18);
    }
    for (let i = n; i >= 0; i--) {
      const f = i / n;
      ctx.lineTo(x + f * s * 1.3, y - s * 0.62 + Math.sin(t * 4 - f * 3) * s * 0.12 * f - f * s * 0.1);
    }
    ctx.closePath();
    ctx.fill();
  }

  /** A long waving swallowtail banner on a pole in the foreground. */
  private banner(ctx: CanvasRenderingContext2D, b: Banner, t: number): void {
    const { x, top, bottom, len, thick, dir, colors } = b;
    // pole
    const pw = Math.max(4, thick * 0.12);
    const pg = ctx.createLinearGradient(x - pw, 0, x + pw, 0);
    pg.addColorStop(0, '#5a3a20');
    pg.addColorStop(0.5, '#2e1c10');
    pg.addColorStop(1, '#140b05');
    ctx.fillStyle = pg;
    ctx.fillRect(x - pw / 2, top - thick * 0.1, pw, bottom - top);
    // gilded finial
    const fg = ctx.createRadialGradient(x - pw * 0.4, top - thick * 0.25, 1, x, top - thick * 0.2, pw * 1.4);
    fg.addColorStop(0, '#fff2c0');
    fg.addColorStop(0.5, '#c9a24a');
    fg.addColorStop(1, '#5a3e10');
    ctx.fillStyle = fg;
    ctx.beginPath();
    ctx.arc(x, top - thick * 0.2, pw * 1.1, 0, Math.PI * 2);
    ctx.fill();
    ctx.beginPath();
    ctx.moveTo(x - pw * 0.7, top - thick * 0.38);
    ctx.lineTo(x, top - thick * 0.95);
    ctx.lineTo(x + pw * 0.7, top - thick * 0.38);
    ctx.fill();
    // cloth: one smooth swallowtail polygon, shaded along its length by the wave slope
    const n = 36;
    const topPts: [number, number][] = [];
    const botPts: [number, number][] = [];
    const lights: number[] = [];
    for (let i = 0; i <= n; i++) {
      const f = i / n;
      const phase = t * 2.4 + b.ph - f * 5.2;
      const amp = Math.min(1, f * 1.6);
      const wave = Math.sin(phase) * thick * 0.28 * amp + Math.sin(t * 1.1 + f * 2 + b.ph) * thick * 0.08 * f;
      const sag = f * f * thick * 0.35;
      const px = x + dir * f * len;
      const py = top + wave + sag;
      const th = thick * (1 - f * 0.14);
      topPts.push([px, py]);
      botPts.push([px, py + th]);
      lights.push(Math.cos(phase) * amp * (dir > 0 ? 1 : -1));
    }
    const [c1, c2] = colors;
    const tip = topPts[n];
    const tipB = botPts[n];
    const notch = thick * 0.42;
    const cloth = () => {
      ctx.beginPath();
      ctx.moveTo(topPts[0][0], topPts[0][1]);
      for (let i = 1; i <= n; i++) ctx.lineTo(topPts[i][0], topPts[i][1]);
      ctx.lineTo(tip[0] - dir * notch, (tip[1] + tipB[1]) / 2);
      for (let i = n; i >= 0; i--) ctx.lineTo(botPts[i][0], botPts[i][1]);
      ctx.closePath();
    };
    const lg = ctx.createLinearGradient(x, 0, x + dir * len, 0);
    for (let i = 0; i <= n; i += 2) lg.addColorStop(i / n, shade(c1, lights[i] * 0.28));
    cloth();
    ctx.fillStyle = lg;
    ctx.fill();
    // soft vertical sheen (lit top hem, shaded bottom hem)
    ctx.save();
    cloth();
    ctx.clip();
    const vg = ctx.createLinearGradient(0, top - thick * 0.4, 0, top + thick * 1.6);
    vg.addColorStop(0, 'rgba(255,255,255,0.16)');
    vg.addColorStop(0.5, 'rgba(255,255,255,0)');
    vg.addColorStop(1, 'rgba(0,0,0,0.3)');
    ctx.fillStyle = vg;
    ctx.fillRect(Math.min(x, x + dir * len) - 2, top - thick, len + 4, thick * 3.2);
    // gold trim bands following the cloth
    ctx.lineJoin = 'round';
    for (const k of [0.1, 0.9]) {
      ctx.beginPath();
      for (let i = 0; i <= n; i++) {
        const yy = topPts[i][1] + (botPts[i][1] - topPts[i][1]) * k;
        if (i) ctx.lineTo(topPts[i][0], yy);
        else ctx.moveTo(topPts[i][0], yy);
      }
      ctx.strokeStyle = shade(c2, -0.1);
      ctx.lineWidth = Math.max(1.5, thick * 0.075);
      ctx.stroke();
    }
    ctx.restore();
    cloth();
    ctx.strokeStyle = rgba(shade(c1, -0.6), 0.85);
    ctx.lineWidth = 1;
    ctx.stroke();
    // emblem disc near the pole
    const ei = 8;
    const ex = topPts[ei][0];
    const ey = (topPts[ei][1] + botPts[ei][1]) / 2;
    const er = thick * 0.25;
    const eg = ctx.createRadialGradient(ex - er * 0.3, ey - er * 0.3, 1, ex, ey, er);
    eg.addColorStop(0, mix(c2, '#ffffff', 0.5));
    eg.addColorStop(1, shade(c2, -0.35));
    ctx.fillStyle = eg;
    ctx.beginPath();
    ctx.arc(ex, ey, er, 0, Math.PI * 2);
    ctx.fill();
    ctx.strokeStyle = rgba(shade(c1, -0.6), 0.9);
    ctx.lineWidth = Math.max(1, thick * 0.03);
    ctx.stroke();
  }
}
