<script setup lang="ts">
import {
  TRIBE_PERMISSION_KEYS,
  TRIBE_PERMISSIONS,
  TRIBE_TAG_LENGTH,
  type TribeGrantLevel,
  type TribePermission,
} from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, PageSection, TextField } from '@/ui'
import TribePage from './TribePage.vue'

const ranks = useGameQuery((api) => api.tribes.ranks.list)
const name = ref('')
const tagSuffix = ref('')
const add = useAction((api) => api.tribes.ranks.add, {
  onSuccess: () => {
    name.value = ''
    tagSuffix.value = ''
  },
})
const remove = useAction((api) => api.tribes.ranks.remove)
const setGrant = useAction((api) => api.tribes.ranks.setGrant)
const LEVELS: { value: TribeGrantLevel | ''; label: string }[] = [
  { value: '', label: 'Brak uprawnień' },
  { value: 'use', label: 'Wykonywanie' },
  { value: 'notify', label: 'Wykonywanie + powiadomienia' },
]
const change = (rankId: number, permission: TribePermission, event: Event) => {
  const level = (event.target as HTMLSelectElement).value as TribeGrantLevel | ''
  void setGrant.run({ rankId, permission, level: level || null })
}
</script>

<template>
  <TribePage v-slot="{ data }" title="Rangi klanowe" :query="ranks">
    <p>
      Ranga decyduje, co wolno klanowiczowi i o czym dowie się ze swojego dziennika. Przywódca może zawsze wszystko, ale
      powiadomienia dostaje tylko dzięki swojej randze.
    </p>
    <PageSection v-for="rank in data" :key="rank.id" :title="`Ranga: ${rank.name}`">
      <p class="actions">
        <span>
          Członków: {{ rank.members }}<template v-if="rank.tagSuffix">, tag zamykający: {{ rank.tagSuffix }}</template>
        </span>
        <ActionButton :action="remove" :input="{ rankId: rank.id }" variant="danger small" :confirm="`Usunąć rangę ${rank.name}?`">
          Usuń rangę
        </ActionButton>
      </p>
      <details>
        <summary>Uprawnienia</summary>
        <div class="grants">
          <label v-for="permission in TRIBE_PERMISSION_KEYS" :key="permission">
            {{ TRIBE_PERMISSIONS[permission] }}
            <select
              class="input"
              :value="rank.permissions[permission] ?? ''"
              :disabled="setGrant.pending"
              @change="change(rank.id, permission, $event)"
            >
              <option v-for="level in LEVELS" :key="level.value" :value="level.value">{{ level.label }}</option>
            </select>
          </label>
        </div>
      </details>
    </PageSection>
    <PageSection title="Nowa ranga">
      <ActionForm :action="add" :input="{ name, tagSuffix }" submit="Dodaj rangę">
        <TextField v-model="name" name="name" label="Nazwa rangi" :maxlength="50" />
        <TextField
          v-model="tagSuffix"
          name="tagSuffix"
          label="Tag zamykający"
          hint="Pojawi się za imieniem klanowicza (niewymagany)."
          :maxlength="TRIBE_TAG_LENGTH"
        />
      </ActionForm>
    </PageSection>
  </TribePage>
</template>

<style scoped>
.grants {
  display: grid;
  grid-template-columns: repeat(auto-fill, minmax(min(100%, 16rem), 1fr));
  gap: 0.6rem 1rem;
  padding: 0.6rem 0;
}
</style>
