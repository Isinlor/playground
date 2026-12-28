<script setup lang="ts">
import { computed, watch } from 'vue'
import { useRoute } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, GamePanel, RichText } from '@/ui'

/** Zadania zaczynające się w odwiedzanym miejscu: jedne zapraszają, inne wciągają gracza same. */
const props = defineProps<{ complete: boolean }>()
const route = useRoute()
const quests = useGameQuery(
  (api) => api.shell.quests,
  () => ({ path: route.path }),
)
const start = useAction((api) => api.quests.start)
const visit = useAction((api) => api.quests.visit, { silent: true })

/** Ścieżka zmienia się raz na wejście na stronę, więc samo odświeżenie danych nie losuje ponownie. */
const suspicious = computed(() => (props.complete && quests.data.value?.mayStart ? route.path : null))
watch(
  suspicious,
  (path) => {
    if (path) void visit.run({ path })
  },
  { immediate: true },
)
</script>

<template>
  <GamePanel v-if="quests.data.value?.teasers.length" title="Przygoda">
    <div v-for="quest in quests.data.value.teasers" :key="quest.id" class="actions">
      <RichText :source="quest.teaser" inline />
      <ActionButton :action="start" :input="{ quest: quest.id }" variant="small">Rozpocznij przygodę</ActionButton>
    </div>
  </GamePanel>
</template>
