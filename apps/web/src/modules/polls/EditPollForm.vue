<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionForm, AmountField, TextAreaField, TextField } from '@/ui'

const props = defineProps<{ poll: Outputs['polls']['recent'][number] }>()
const edit = useAction((api) => api.polls.edit)
const question = ref(props.poll.question)
const days = ref<number | null>(props.poll.daysLeft || 1)
const options = ref(props.poll.options.map(({ id, label }) => ({ id, label })))
</script>

<template>
  <ActionForm :action="edit" :input="{ id: poll.id, question, days, options }" submit="Zapisz">
    <TextAreaField v-model="question" name="question" label="Pytanie" :rows="2" :maxlength="1000" />
    <TextField
      v-for="(option, index) in options"
      :key="option.id"
      v-model="option.label"
      :name="index === 0 ? 'options' : undefined"
      :label="`Odpowiedź ${index + 1}`"
      :maxlength="300"
    />
    <AmountField v-model="days" name="days" label="Ile dni jeszcze potrwa" />
  </ActionForm>
</template>
