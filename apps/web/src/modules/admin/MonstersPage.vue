<script setup lang="ts">
import { computed, ref } from 'vue'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageSection, SelectField } from '@/ui'
import EditMonster from './EditMonster.vue'
import MonsterForm from './MonsterForm.vue'

const monsters = useGameQuery((api) => api.admin.catalogue.monsters)
const chosen = ref<number | null>(null)
const options = computed(() =>
  (monsters.data.value ?? []).map(({ id, name, level }) => ({
    value: id,
    label: `${name} (poziom ${level})`,
  })),
)
</script>

<template>
  <GamePage title="Potwory" :query="monsters">
    <PageSection title="Dodaj potwora"><MonsterForm /></PageSection>
    <PageSection title="Edytuj potwora">
      <div class="form">
        <SelectField v-model="chosen" label="Potwór" :options="options" placeholder="Wybierz potwora" />
      </div>
      <EditMonster v-if="chosen !== null" :key="chosen" :id="chosen" />
    </PageSection>
  </GamePage>
</template>
