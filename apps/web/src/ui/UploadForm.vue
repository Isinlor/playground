<script setup lang="ts">
import { useQueryClient } from '@tanstack/vue-query'
import { ref, useTemplateRef } from 'vue'
import { useFlash } from '@/lib/flash'
import { refreshAll } from '@/lib/query'
import FieldShell from './FieldShell.vue'
import { useField } from './form'

/**
 * Wysyłka obrazka na zwykły adres HTTP (tRPC nie przyjmuje plików). Serwer
 * odpowiada `{ message }`, które trafia do komunikatu, tak jak przy akcjach.
 *
 *   <UploadForm url="/api/tribes/logo" label="Herb klanu" hint="png, jpg, gif lub webp" />
 */
const props = withDefaults(defineProps<{ url: string; label: string; hint?: string; submit?: string }>(), {
  submit: 'Wyślij',
})
const emit = defineEmits<{ done: [] }>()
const { id, attrs } = useField({ label: props.label, ...(props.hint ? { hint: props.hint } : {}) })
const input = useTemplateRef<HTMLInputElement>('input')
const client = useQueryClient()
const flash = useFlash()
const pending = ref(false)

async function send() {
  pending.value = true
  const body = new FormData()
  const file = input.value?.files?.[0]
  if (file) body.append('file', file)
  try {
    const response = await fetch(props.url, { method: 'POST', body })
    const { message } = (await response.json()) as { message: string }
    flash.show(message, response.ok ? 'success' : 'danger')
    if (response.ok) {
      if (input.value) input.value.value = ''
      emit('done')
    }
  } catch {
    flash.show('Nie udało się wysłać pliku.', 'danger')
  } finally {
    pending.value = false
    void refreshAll(client)
  }
}
</script>

<template>
  <form class="form" @submit.prevent="send">
    <FieldShell :id="id" :label="label" v-bind="hint ? { hint } : {}">
      <input v-bind="attrs" ref="input" class="input" type="file" accept="image/png,image/jpeg,image/gif,image/webp" />
    </FieldShell>
    <div class="actions">
      <button type="submit" class="btn" :disabled="pending">{{ submit }}</button>
      <slot />
    </div>
  </form>
</template>
