import '@fontsource-variable/cinzel'
import '@fontsource/alegreya-sans/400.css'
import '@fontsource/alegreya-sans/400-italic.css'
import '@fontsource/alegreya-sans/700.css'
import './styles/main.css'
import { QueryClient, VueQueryPlugin } from '@tanstack/vue-query'
import { createPinia } from 'pinia'
import { createApp } from 'vue'
import App from './App.vue'
import { toApiError } from './lib/trpc'
import { createGameRouter } from './router'

const queryClient = new QueryClient({
  defaultOptions: {
    queries: {
      staleTime: 5_000,
      // Odmowy reguł gry są ostateczne; ponawiamy tylko przy braku sieci.
      retry: (failures, error) => toApiError(error).code === 'OFFLINE' && failures < 2,
    },
  },
})

createApp(App)
  .use(createPinia())
  .use(VueQueryPlugin, { queryClient })
  .use(createGameRouter(queryClient))
  .mount('#app')
