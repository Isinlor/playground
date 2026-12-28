<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, TextAreaField } from '@/ui'

const props = defineProps<{ keywords: string; description: string }>()
const save = useAction((api) => api.admin.world.setMetaTags)
const tags = ref({ keywords: props.keywords, description: props.description })
</script>

<template>
  <p>Znaczniki widzą wyszukiwarki internetowe.</p>
  <ActionForm :action="save" :input="tags" submit="Zapisz znaczniki">
    <TextAreaField v-model="tags.keywords" name="keywords" label="Słowa kluczowe" :rows="2" :maxlength="500" />
    <TextAreaField v-model="tags.description" name="description" label="Opis gry" :rows="3" :maxlength="300" />
  </ActionForm>
</template>
