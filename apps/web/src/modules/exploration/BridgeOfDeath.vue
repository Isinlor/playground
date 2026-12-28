<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, ActionForm, PageSection, RichText, TextField } from '@/ui'

defineProps<{
  bridge: NonNullable<Outputs['exploration']['expedition']['overview']['bridge']>
  dead: boolean
}>()
const emit = defineEmits<{ ended: [story: string] }>()
const answer = ref('')
const accept = useAction((api) => api.exploration.bridge.accept)
const decline = useAction((api) => api.exploration.bridge.decline)
const reply = useAction((api) => api.exploration.bridge.answer, {
  onSuccess: ({ story }) => {
    answer.value = ''
    if (story) emit('ended', story)
  },
})
</script>

<template>
  <PageSection title="Most Śmierci">
    <template v-if="dead">
      <p>Twoje ciało leży przed mostem, a dusza nie potrafi od niego odejść.</p>
      <ActionButton :action="decline">Porzuć wyzwanie</ActionButton>
    </template>
    <template v-else-if="bridge.offer">
      <RichText :source="bridge.offer" />
      <div class="actions">
        <ActionButton :action="accept">Tak</ActionButton>
        <ActionButton :action="decline" variant="quiet">Nie</ActionButton>
      </div>
    </template>
    <template v-else>
      <p>{{ bridge.praise }}</p>
      <blockquote><RichText :source="bridge.question ?? ''" /></blockquote>
      <ActionForm :action="reply" :input="{ answer }" submit="Odpowiedz">
        <TextField v-model="answer" name="answer" label="Twoja odpowiedź" />
      </ActionForm>
    </template>
  </PageSection>
</template>
