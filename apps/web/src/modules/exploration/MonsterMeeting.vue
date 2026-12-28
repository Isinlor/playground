<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, PageSection } from '@/ui'

/** Potwór na drodze. Wynik szybkiej walki pokazuje strona, na której do niej doszło. */
type Fight = Outputs['exploration']['meeting']['quickFight']
type Meeting = NonNullable<Outputs['exploration']['shaft']['overview']['meeting']>
defineProps<{ meeting: Meeting }>()
const emit = defineEmits<{ fought: [fight: Fight] }>()
const fight = useAction((api) => api.exploration.meeting.fight)
const quickFight = useAction((api) => api.exploration.meeting.quickFight, {
  onSuccess: (result) => emit('fought', result),
})
const run = useAction((api) => api.exploration.meeting.run)

const costOf = ({ energy: { turns, quick } }: Meeting): string =>
  turns === quick
    ? `Walka będzie kosztowała ${formatDecimal(turns)} energii.`
    : `Walka turowa będzie kosztowała ${formatDecimal(turns)}, a szybka ${formatDecimal(quick)} energii.`
</script>

<template>
  <PageSection title="Spotkanie">
    <p>
      Na twojej drodze: <strong>{{ meeting.count > 1 ? `${meeting.count} × ` : '' }}{{ meeting.name }}</strong>
      (poziom {{ meeting.level }}). Czy chcesz spróbować walki?
    </p>
    <p class="muted">{{ costOf(meeting) }}</p>
    <div class="actions">
      <ActionButton :action="fight">Tak (turowa walka)</ActionButton>
      <ActionButton v-if="meeting.quickFight" :action="quickFight">Tak (szybka walka)</ActionButton>
      <ActionButton :action="run" variant="quiet">Nie, uciekam</ActionButton>
    </div>
  </PageSection>
</template>
