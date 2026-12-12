// STUB (agent "ui-core" replaces the implementation; keep the exported API).
import type { Net } from '../net';
import type { Store } from '../store';
import { FACTION_IDS, type FactionId } from '../../shared/types';

export function mountLogin(root: HTMLElement, store: Store, net: Net): { destroy(): void } {
  root.innerHTML = '';
  const form = document.createElement('div');
  form.style.cssText = 'padding:40px;max-width:360px;margin:60px auto;background:#2b1d12;border:2px solid #c9a24a';
  form.innerHTML = `<h1>Banners of Aethra</h1>
    <input id="login-name" placeholder="name"><br><input id="login-pass" type="password" placeholder="password"><br>
    <select id="login-faction">${FACTION_IDS.map((f) => `<option>${f}</option>`).join('')}</select><br>
    <button id="btn-login">Login</button> <button id="btn-register">Register</button><div id="login-error"></div>`;
  root.appendChild(form);
  const val = (id: string) => (form.querySelector('#' + id) as HTMLInputElement).value;
  form.querySelector('#btn-login')!.addEventListener('click', () => net.send({ t: 'login', name: val('login-name'), password: val('login-pass') }));
  form.querySelector('#btn-register')!.addEventListener('click', () =>
    net.send({ t: 'register', name: val('login-name'), password: val('login-pass'), faction: val('login-faction') as FactionId }));
  const off = store.on('auth', (p: { ok: boolean; error?: string }) => {
    if (!p.ok) form.querySelector('#login-error')!.textContent = p.error ?? 'Error';
  });
  return { destroy: () => { off(); root.innerHTML = ''; } };
}
