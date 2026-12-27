<script setup lang="ts" generic="I">
import { computed, provide, useTemplateRef } from 'vue'
import type { GameAction } from '@/lib/query'
import { fieldErrorsKey } from './form'

/**
 * Formularz akcji. Pola z atrybutem `name` same pokazują błędy walidacji z serwera.
 *
 *   <ActionForm :action="deposit" :input="{ amount }" submit="Zdeponuj">
 *     <AmountField v-model="amount" name="amount" label="Ile złota" />
 *   </ActionForm>
 */
const props = defineProps<{
  action: GameAction<I>
  /** Dane z pól; niepełne wartości odrzuci serwer. */
  input: { [K in keyof I]: I[K] | null }
  submit: string
  inline?: boolean
  confirm?: string
  disabled?: boolean
  variant?: 'quiet' | 'danger' | 'small'
}>()
const emit = defineEmits<{ done: [] }>()
provide(
  fieldErrorsKey,
  computed(() => props.action.error?.fields ?? {}),
)
const dialog = useTemplateRef<HTMLDialogElement>('dialog')

async function perform() {
  dialog.value?.close()
  if ((await props.action.run(props.input as I)) !== undefined) emit('done')
}
</script>

<template>
  <form class="form" :class="{ inline }" novalidate @submit.prevent="confirm ? dialog?.showModal() : perform()">
    <slot />
    <div class="actions">
      <button type="submit" class="btn" :class="variant" :disabled="disabled || action.pending">{{ submit }}</button>
      <slot name="extra" />
    </div>
    <dialog v-if="confirm" ref="dialog" class="dialog" aria-label="Potwierdzenie">
      <p>{{ confirm }}</p>
      <div class="actions">
        <button type="button" class="btn quiet" @click="dialog?.close()">Anuluj</button>
        <button type="button" class="btn" @click="perform">Potwierdź</button>
      </div>
    </dialog>
  </form>
</template>
