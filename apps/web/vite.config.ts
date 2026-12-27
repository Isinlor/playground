import { fileURLToPath } from 'node:url'
import vue from '@vitejs/plugin-vue'
import { defineConfig } from 'vite'

const server = process.env.SERVER_URL ?? 'http://localhost:3000'

export default defineConfig({
  plugins: [vue()],
  resolve: { alias: { '@': fileURLToPath(new URL('./src', import.meta.url)) } },
  server: {
    port: 5173,
    proxy: Object.fromEntries(['/api', '/uploads', '/rss.xml', '/podpis'].map((path) => [path, server])),
  },
  build: { target: 'es2022', chunkSizeWarningLimit: 800 },
})
