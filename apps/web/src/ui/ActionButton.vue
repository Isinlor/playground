<script setup lang="ts" generic="I">
import { useTemplateRef } from 'vue'
import type { GameAction } from '@/lib/query'

/** Przycisk wykonujący akcję gracza; `confirm` najpierw pyta o potwierdzenie. */
const props = defineProps<{
  action: GameAction<I>
  input?: I
  confirm?: string
  variant?: 'quiet' | 'danger' | 'link' | 'small' | 'quiet small' | 'danger small'
  disabled?: boolean
}>()
const emit = defineEmits<{ done: [] }>()
const dialog = useTemplateRef<HTMLDialogElement>('dialog')

async function perform() {
  dialog.value?.close()
  if ((await props.action.run(props.input as I)) !== undefined) emit('done')
}
</script>

<template>
  <button
    type="button"
    class="btn"
    :class="variant"
    :disabled="disabled || action.pending"
    @click="confirm ? dialog?.showModal() : perform()"
  >
    <slot />
  </button>
  <dialog v-if="confirm" ref="dialog" class="dialog" aria-label="Potwierdzenie">
    <p>{{ confirm }}</p>
    <div class="actions">
      <button type="button" class="btn quiet" @click="dialog?.close()">Anuluj</button>
      <button type="button" class="btn" @click="perform">Potwierdź</button>
    </div>
  </dialog>
</template>
