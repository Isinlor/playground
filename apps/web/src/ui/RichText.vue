<script setup lang="ts">
import { renderBBCode } from '@orodlin/shared'
import { computed } from 'vue'
import { useRouter } from 'vue-router'

/** Tekst BBCode. `renderBBCode` escapuje wszystko poza znanymi znacznikami, więc v-html jest bezpieczne. */
const props = defineProps<{ source: string; inline?: boolean }>()
const html = computed(() => renderBBCode(props.source))
const router = useRouter()

function follow(event: MouseEvent) {
  const href = (event.target as HTMLElement).closest('a')?.getAttribute('href')
  if (!href?.startsWith('/') || event.ctrlKey || event.metaKey || event.shiftKey) return
  // Pliki (np. `/images/…/obrazek.jpg`) otwiera przeglądarka, bo nie są stronami gry.
  if (/\.\w+$/.test(href)) return
  event.preventDefault()
  void router.push(href)
}
</script>

<template>
  <!-- eslint-disable-next-line vue/no-v-html -->
  <component :is="inline ? 'span' : 'div'" class="rich" @click="follow" v-html="html" />
</template>
