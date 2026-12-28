<script setup lang="ts">
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, GamePage, PageSection, TextField } from '@/ui'

const words = useGameQuery((api) => api.admin.world.badWords)
const add = useAction((api) => api.admin.world.addBadWord)
const remove = useAction((api) => api.admin.world.removeBadWord)
const word = ref('')
</script>

<template>
  <GamePage v-slot="{ data }" title="Słowa zabronione" :query="words">
    <ActionForm :action="add" :input="{ word }" submit="Dodaj" inline @done="word = ''">
      <TextField v-model="word" name="word" label="Nowe słowo" :maxlength="50" autocomplete="off" />
    </ActionForm>
    <PageSection title="Lista słów zabronionych">
      <ul v-if="data.length" class="columns plain" aria-label="Słowa zabronione">
        <li v-for="banned in data" :key="banned" class="actions">
          {{ banned }}
          <ActionButton :action="remove" :input="{ word: banned }" variant="link">Usuń<span class="visually-hidden"> słowo {{ banned }}</span></ActionButton>
        </li>
      </ul>
      <p v-else class="empty">Lista jest pusta.</p>
    </PageSection>
  </GamePage>
</template>
