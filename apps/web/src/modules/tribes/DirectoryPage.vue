<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, DataTable, GamePage } from '@/ui'

const directory = useGameQuery((api) => api.tribes.list)
const withdraw = useAction((api) => api.tribes.withdrawPetition)
</script>

<template>
  <GamePage v-slot="{ data }" title="Klany" :query="directory">
    <p>Tutaj znajdują się klany Orodlinu. Wybierz, co chcesz zrobić:</p>
    <div class="actions">
      <RouterLink v-if="data.affiliation?.active" class="btn" to="/moj-klan">Wejdź do swojego klanu</RouterLink>
      <template v-else-if="data.affiliation">
        <p>
          Czekasz na rozpatrzenie podania do klanu
          <RouterLink :to="`/klany/${data.affiliation.id}`">{{ data.affiliation.name }}</RouterLink>.
        </p>
        <ActionButton :action="withdraw" :input="undefined" variant="danger">Wycofaj podanie</ActionButton>
      </template>
      <RouterLink v-else class="btn" to="/klany/zaloz">Stwórz nowy klan</RouterLink>
    </div>
    <h2 class="list">Lista klanów</h2>
    <DataTable
      label="Lista klanów"
      :columns="[
        { key: 'name', label: 'Nazwa klanu', sortable: true },
        { key: 'tag', label: 'Tag', sortable: true },
        { key: 'members', label: 'Liczba osób', numeric: true, sortable: true },
      ]"
      :rows="data.tribes"
      :row-key="(tribe) => tribe.id"
      empty="W Orodlinie nie ma jeszcze żadnego klanu."
    >
      <template #name="{ row }"><RouterLink :to="`/klany/${row.id}`">{{ row.name }}</RouterLink></template>
    </DataTable>
  </GamePage>
</template>

<style scoped>
.list {
  margin-top: 1.25rem;
}
</style>
