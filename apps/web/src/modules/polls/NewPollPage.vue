<script setup lang="ts">
import { computed, ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionForm, AmountField, GamePage, TextAreaField } from '@/ui'

const create = useAction((api) => api.polls.create)
const question = ref('')
const days = ref<number | null>(7)
const answers = ref('')
const options = computed(() =>
  answers.value
    .split('\n')
    .map((line) => line.trim())
    .filter(Boolean),
)
</script>

<template>
  <GamePage title="Nowa ankieta">
    <p>Nowa ankieta kończy poprzednią, a każdy mieszkaniec dostanie wezwanie do głosowania.</p>
    <ActionForm :action="create" :input="{ question, days, options }" submit="Ogłoś ankietę">
      <TextAreaField v-model="question" name="question" label="Pytanie" :rows="2" :maxlength="1000" />
      <TextAreaField v-model="answers" name="options" label="Odpowiedzi" hint="Każda w osobnym wierszu, od 2 do 20" />
      <AmountField v-model="days" name="days" label="Ile dni potrwa" />
    </ActionForm>
  </GamePage>
</template>
