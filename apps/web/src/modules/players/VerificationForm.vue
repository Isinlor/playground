<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, BBCodeField, CheckField } from '@/ui'

/** Decyzja Mistrza Gry, czy postać jest fabularna. */
const props = defineProps<{ playerId: number; adventurer: boolean }>()
const decide = useAction((api) => api.players.decideVerification, {
  onSuccess: () => (comment.value = ''),
})
const accept = ref(props.adventurer)
const comment = ref('')
</script>

<template>
  <ActionForm
    :action="decide"
    :input="{ id: playerId, accept, comment }"
    submit="Aktualizuj"
    confirm="Na pewno wykonać tę akcję? Pamiętaj, że postać fabularna powinna posiadać zgodne z zasadami imię, wizerunek (jeśli nie ma, to nic) oraz rozpisany profil postaci. Postać otrzyma powiadomienie o Twojej decyzji, dlatego przeprowadzaj weryfikację z głową. Nie martw się jednak: decyzję można cofnąć."
  >
    <CheckField v-model="accept" name="accept" label="Postać fabularna" />
    <BBCodeField v-model="comment" name="comment" label="Komentarz" :rows="4" :maxlength="1000" />
  </ActionForm>
</template>
