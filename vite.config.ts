import { defineConfig } from 'vite';

const SERVER_PORT = Number(process.env.PORT || 8080);

export default defineConfig({
  root: '.',
  publicDir: 'public',
  build: {
    outDir: 'dist/client',
    emptyOutDir: true,
    target: 'es2022',
    chunkSizeWarningLimit: 2000,
    rollupOptions: {
      // The game and the offline single-player sandbox; the art preview pages stay dev-only.
      input: { main: 'index.html', offline: 'offline.html' },
    },
  },
  server: {
    port: 5173,
    // NO_HMR=1 turns off hot reload, so pages driven by test scripts are not reloaded when files change.
    hmr: process.env.NO_HMR === '1' ? false : undefined,
    proxy: {
      '/ws': { target: `ws://localhost:${SERVER_PORT}`, ws: true },
    },
  },
});
