<script setup lang="ts">
import { plural } from '@orodlin/shared'
import { refDebounced } from '@vueuse/core'
import { ref, watch } from 'vue'
import { RouterLink } from 'vue-router'
import { useGameQuery } from '@/lib/query'
import { DataTable, GamePage, PageNav, TextField } from '@/ui'
import { REALMS, type Realm } from './realms'

const props = defineProps<{ realm: Realm }>()
const name = ref('')
const wanted = refDebounced(name, 200)
const page = ref(1)
watch(wanted, () => {
  page.value = 1
})
const members = useGameQuery(
  (api) => api.chronicles.ancient.members,
  () => ({ realm: props.realm, name: wanted.value, page: page.value }),
)
</script>

<template>
  <GamePage :title="`Spis powszechny ${REALMS[realm].genitive}`">
    <TextField v-model="name" label="Szukaj imienia" type="search" />
    <template v-if="members.data.value">
      <p>
        Na zwoju {{ plural(members.data.value.total, 'widnieje', 'widnieją', 'widnieje') }}
        <strong>{{ members.data.value.total }}</strong>
        {{ plural(members.data.value.total, 'imię', 'imiona', 'imion') }}.
      </p>
      <DataTable
        label="Mieszkańcy"
        :columns="[
          { key: 'id', label: 'ID', numeric: true },
          { key: 'name', label: 'Imię' },
          { key: 'rank', label: 'Ranga' },
          { key: 'race', label: 'Rasa' },
          { key: 'level', label: 'Poziom', numeric: true },
          { key: 'age', label: 'Wiek', numeric: true },
        ]"
        :rows="members.data.value.members"
        :row-key="(row) => row.id"
        empty="Nikt taki nie widnieje na zwoju."
      />
      <PageNav v-model="page" :pages="members.data.value.pages" />
    </template>
    <p><RouterLink to="/pradawne-kroniki">Wróć do pulpitu</RouterLink></p>
  </GamePage>
</template>
