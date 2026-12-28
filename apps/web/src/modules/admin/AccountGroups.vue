<script setup lang="ts">
import { plural } from '@orodlin/shared'
import { computed, ref, watch } from 'vue'
import { useGameQuery } from '@/lib/query'
import { toApiError } from '@/lib/trpc'
import { AmountField, PageNav, PageSection, SelectField } from '@/ui'
import DossierTable from './DossierTable.vue'

const WAYS = [
  { value: 'ip', label: 'ten sam ostatni adres IP' },
  { value: 'network', label: 'podobny ostatni adres IP (ta sama sieć)' },
  { value: 'history', label: 'logowanie kiedykolwiek z tego samego IP' },
  { value: 'mailbox', label: 'ta sama nazwa skrzynki e-mail' },
  { value: 'emailStart', label: 'taki sam początek adresu e-mail' },
] as const
const by = ref<(typeof WAYS)[number]['value'] | null>('ip')
const letters = ref<number | null>(8)
const page = ref(1)
watch([by, letters], () => {
  page.value = 1
})
const groups = useGameQuery(
  (api) => api.admin.investigation.accountGroups,
  () => ({ by: by.value ?? 'ip', letters: letters.value ?? 0, page: page.value }),
  { keepPrevious: true },
)
const error = computed(() => (groups.error.value ? toApiError(groups.error.value) : null))
</script>

<template>
  <PageSection title="Podobne konta">
    <p>Sama zbieżność niczego nie dowodzi: z jednego adresu mogą grać na przykład domownicy.</p>
    <div class="form inline">
      <SelectField v-model="by" label="Łączy je" :options="WAYS" />
      <AmountField v-if="by === 'emailStart'" v-model="letters" label="Liczba pierwszych liter" />
    </div>
    <p v-if="error" role="alert">{{ error.fields?.letters?.[0] ?? error.message }}</p>
    <template v-else-if="groups.data.value">
      <p role="status">
        Znaleziono {{ groups.data.value.total }}
        {{ plural(groups.data.value.total, 'grupę', 'grupy', 'grup') }} podobnych kont.
      </p>
      <template v-for="group in groups.data.value.groups" :key="group.key">
        <h3>{{ group.key }}</h3>
        <DossierTable :label="group.key" :accounts="group.accounts" />
      </template>
      <PageNav v-model="page" :pages="groups.data.value.pages" />
    </template>
  </PageSection>
</template>
