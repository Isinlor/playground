// Dev runner: starts the game server (tsx watch) and the Vite dev server together.
// Open http://localhost:5173 — Vite proxies /ws to the game server.
import { spawn } from 'node:child_process';

const env = { ...process.env, PORT: process.env.PORT || '8080', DEV: '1' };
const procs = [
  spawn('npx', ['tsx', 'watch', 'server/main.ts'], { stdio: 'inherit', env, shell: process.platform === 'win32' }),
  spawn('npx', ['vite'], { stdio: 'inherit', env, shell: process.platform === 'win32' }),
];
const stop = () => { for (const p of procs) p.kill('SIGTERM'); process.exit(0); };
process.on('SIGINT', stop);
process.on('SIGTERM', stop);
for (const p of procs) p.on('exit', (code) => { if (code) { console.error('process exited with', code); stop(); } });
