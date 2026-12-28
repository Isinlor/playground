<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, PageSection } from '@/ui'

/** Potwór na drodze. Wynik szybkiej walki pokazuje strona, na której do niej doszło. */
type Fight = Outputs['exploration']['meeting']['quickFight']
defineProps<{ meeting: NonNullable<Outputs['exploration']['shaft']['overview']['meeting']> }>()
const emit = defineEmits<{ fought: [fight: Fight] }>()
const fight = useAction((api) => api.exploration.meeting.fight)
const quickFight = useAction((api) => api.exploration.meeting.quickFight, {
  onSuccess: (result) => emit('fought', result),
})
const run = useAction((api) => api.exploration.meeting.run)
</script>

<template>
  <PageSection title="Spotkanie">
    <p>
      Na twojej drodze: <strong>{{ meeting.count > 1 ? `${meeting.count} × ` : '' }}{{ meeting.name }}</strong>
      (poziom {{ meeting.level }}). Czy chcesz spróbować walki?
    </p>
    <p class="muted">Walka będzie kosztowała {{ formatDecimal(meeting.energy) }} energii.</p>
    <div class="actions">
      <ActionButton :action="fight">Tak (turowa walka)</ActionButton>
      <ActionButton :action="quickFight">Tak (szybka walka)</ActionButton>
      <ActionButton :action="run" variant="quiet">Nie, uciekam</ActionButton>
    </div>
  </PageSection>
</template>
