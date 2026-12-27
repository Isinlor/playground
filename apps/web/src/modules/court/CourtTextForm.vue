<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, BBCodeField, TextField } from '@/ui'

const props = defineProps<{ text: { id: number; title: string; body: string } }>()
const emit = defineEmits<{ done: [] }>()
const edit = useAction((api) => api.court.edit)
const title = ref(props.text.title)
const body = ref(props.text.body)
</script>

<template>
  <ActionForm :action="edit" :input="{ id: text.id, title, body }" submit="Zapisz" @done="emit('done')">
    <TextField v-model="title" name="title" label="Tytuł" :maxlength="200" />
    <BBCodeField v-model="body" name="body" label="Treść" :rows="14" :maxlength="100000" />
    <template #extra>
      <button type="button" class="btn quiet" @click="emit('done')">Anuluj</button>
    </template>
  </ActionForm>
</template>
