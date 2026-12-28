<script setup lang="ts">
import { plural } from '@orodlin/shared'
import { ref, watch } from 'vue'
import { RouterLink, useRoute } from 'vue-router'
import type { Outputs } from '@/lib/trpc'

/** Wyskakujące powiadomienie, gdy przybędzie wpisów w dzienniku albo listów. */
const props = defineProps<{ me: NonNullable<Outputs['shell']['me']> }>()
const route = useRoute()
const news = ref({ log: 0, mail: 0 })
const arrived = (now: number, before: number, wanted: boolean, page: string) =>
  wanted && now > before && route.path !== page

watch(
  () => [props.me.unreadLog, props.me.unreadMail] as const,
  ([log, mail], [oldLog, oldMail]) => {
    const { notifyLog, notifyMail } = props.me.preferences
    if (arrived(log, oldLog, notifyLog, '/dziennik')) news.value.log = log
    else if (log === 0) news.value.log = 0
    if (arrived(mail, oldMail, notifyMail, '/wiadomosci')) news.value.mail = mail
    else if (mail === 0) news.value.mail = 0
  },
)
const dismiss = () => (news.value = { log: 0, mail: 0 })
</script>

<template>
  <section v-if="news.log || news.mail" class="toast" aria-label="Powiadomienie" aria-live="polite">
    <p v-if="news.log">
      <RouterLink to="/dziennik" @click="dismiss">
        {{ news.log }} {{ plural(news.log, 'nowy wpis', 'nowe wpisy', 'nowych wpisów') }} w dzienniku
      </RouterLink>
    </p>
    <p v-if="news.mail">
      <RouterLink to="/wiadomosci" @click="dismiss">
        {{ news.mail }} {{ plural(news.mail, 'nowy list', 'nowe listy', 'nowych listów') }}
      </RouterLink>
    </p>
    <button type="button" class="btn quiet small" @click="dismiss">Zamknij</button>
  </section>
</template>

<style scoped>
.toast {
  position: fixed;
  right: 1rem;
  bottom: 1rem;
  z-index: 10;
  padding: 0.8rem 1rem;
  border: 1px solid var(--line-soft);
  border-radius: var(--radius);
  background: var(--surface);
  box-shadow: 0 0.4rem 1.2rem rgb(0 0 0 / 0.5);
}
.toast p {
  margin: 0 0 0.5rem;
}
</style>
