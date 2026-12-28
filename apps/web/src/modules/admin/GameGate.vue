<script setup lang="ts">
import { computed, ref } from 'vue'
import type { ActionOutcome, GameAction } from '@/lib/query'
import { ActionButton, ActionForm, TextField } from '@/ui'

/** Zamykanie i otwieranie gry; `closed` to powód zamknięcia albo null, gdy gra jest otwarta. */
const props = defineProps<{
  action: GameAction<{ open: boolean; reason: string }, ActionOutcome>
  closed: string | null
  insiders: string
}>()
const reason = ref('')
const isClosed = computed(() => props.closed !== null)
</script>

<template>
  <p>
    W tym miejscu możesz zamknąć grę dla wszystkich użytkowników oprócz {{ insiders }}. Pamiętaj, żeby po wykonanej
    robocie odblokować grę!
  </p>
  <p>Status gry: <strong>{{ isClosed ? 'zamknięta' : 'otwarta' }}</strong></p>
  <template v-if="isClosed">
    <p>Gra jest już zamknięta. Możesz ją otworzyć. Powód zamknięcia: {{ closed }}</p>
    <ActionButton :action="action" :input="{ open: true, reason: '' }" confirm="Na pewno chcesz wykonać tę akcję?">
      Otwórz grę
    </ActionButton>
  </template>
  <ActionForm
    v-else
    :action="action"
    :input="{ open: false, reason }"
    submit="Zamknij grę"
    variant="danger"
    confirm="Na pewno chcesz wykonać tę akcję?"
    @done="reason = ''"
  >
    <TextField v-model="reason" name="reason" label="Powód zamknięcia (opcjonalnie)" :maxlength="500" />
  </ActionForm>
</template>
