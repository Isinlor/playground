<script setup lang="ts">
import { ref } from 'vue'
import { useRoute } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { toApiError } from '@/lib/trpc'
import { PlayerField } from '@/ui'
import PersonForms from './PersonForms.vue'
import StaffPage from './StaffPage.vue'

/** Z profilu i z dzienników można tu trafić od razu z wybranym graczem: `?gracz=12`. */
const asked = Number(useRoute().query.gracz)
const playerId = ref<number | null>(Number.isInteger(asked) && asked > 0 ? asked : null)
const person = useGameQuery(
  (api) => api.admin.profiles.person,
  () => ({ playerId: playerId.value ?? 0 }),
  { enabled: () => playerId.value !== null },
)
</script>

<template>
  <StaffPage title="Imię, profil i wizerunek gracza" :can="['adminStuff', 'princeStuff', 'gamemasterStuff']">
    <div class="form">
      <PlayerField v-model="playerId" label="Gracz" hint="Wybierz postać, którą chcesz poprawić" />
    </div>
    <template v-if="playerId !== null">
      <p v-if="person.error.value" role="alert">{{ toApiError(person.error.value).message }}</p>
      <PersonForms v-else-if="person.data.value" :key="playerId" :person="person.data.value" />
    </template>
  </StaffPage>
</template>
