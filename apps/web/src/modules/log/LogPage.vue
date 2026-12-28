<script setup lang="ts">
import { LOG_CATEGORY_LABELS, type LogCategory } from '@orodlin/shared'
import { computed, reactive, ref, watch } from 'vue'
import { formatDateTime } from '@/lib/dates'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  CheckField,
  DataTable,
  GamePage,
  PageNav,
  PageSection,
  RichText,
  SelectField,
} from '@/ui'

type Entry = Outputs['log']['entries']['entries'][number]
type Shown = LogCategory | 'all' | 'saved'

const show = ref<Shown>('all')
const order = ref('date-desc')
const page = ref(1)
const checked = ref<number[]>([])
const log = useGameQuery(
  (api) => api.log.entries,
  () => ({
    show: show.value,
    sort: order.value.startsWith('date') ? ('date' as const) : ('category' as const),
    descending: order.value.endsWith('desc'),
    page: page.value,
  }),
)
const officers = useGameQuery((api) => api.mail.officers)
const markRead = useAction((api) => api.log.markRead, { silent: true })
const setSaved = useAction((api) => api.log.setSaved)
const deleteMany = useAction((api) => api.log.deleteMany, { onSuccess: () => (checked.value = []) })
const deleteOlder = useAction((api) => api.log.deleteOlder)
const clear = useAction((api) => api.log.clear)
const sendToOfficer = useAction((api) => api.log.sendToOfficer, { onSuccess: () => (sent.value = null) })

watch([show, order], () => {
  page.value = 1
})
watch([show, order, page], () => {
  checked.value = []
})
// Wpisy nowe w chwili otwarcia dziennika zostają wyróżnione, choć serwer uznaje je już za przeczytane.
const fresh = reactive(new Set<number>())
watch(
  () => log.data.value,
  (data) => {
    const unread = data?.entries.filter((entry) => entry.readAt === null).map((entry) => entry.id) ?? []
    for (const id of unread) fresh.add(id)
    if (unread.length) void markRead.run({ ids: unread })
  },
  { immediate: true },
)

const filters = computed(() => {
  const data = log.data.value
  const categories = [...(data?.categories ?? [])].sort((a, b) => a.category.localeCompare(b.category))
  return [
    { value: 'all' as Shown, label: 'Wszystkie', count: categories.reduce((sum, c) => sum + c.unread, 0) },
    ...categories.map((c) => ({
      value: c.category as Shown,
      label: LOG_CATEGORY_LABELS[c.category],
      count: c.unread,
    })),
    { value: 'saved' as Shown, label: 'Zapisane', count: data?.savedCount ?? 0 },
  ]
})

const sent = ref<Entry | null>(null)
const officerId = ref<number | null>(null)
const days = ref<7 | 14 | 30 | null>(7)
const invert = (rows: readonly Entry[]) => {
  checked.value = rows.map((row) => row.id).filter((id) => !checked.value.includes(id))
}
</script>

<template>
  <GamePage v-slot="{ data }" title="Dziennik" :query="log">
    <p>Tu jest spis wydarzeń związanych z Twoją postacią.</p>
    <div class="actions filters" role="group" aria-label="Rodzaj wpisów">
      <button
        v-for="filter in filters"
        :key="filter.value"
        type="button"
        class="btn small"
        :class="{ quiet: show !== filter.value }"
        :aria-pressed="show === filter.value"
        @click="show = filter.value"
      >
        {{ filter.label }} <span v-if="filter.count" class="badge">{{ filter.count }}</span>
      </button>
    </div>
    <SelectField
      v-model="order"
      class="order"
      label="Kolejność"
      :options="[
        { value: 'date-desc', label: 'Od najnowszych' },
        { value: 'date-asc', label: 'Od najstarszych' },
        { value: 'category-asc', label: 'Według rodzaju, rosnąco' },
        { value: 'category-desc', label: 'Według rodzaju, malejąco' },
      ]"
    />
    <DataTable
      label="Wpisy"
      :columns="[
        { key: 'check', label: '' },
        { key: 'createdAt', label: 'Data' },
        { key: 'body', label: 'Wydarzenie' },
        { key: 'category', label: 'Typ' },
        { key: 'action', label: 'Działanie' },
      ]"
      :rows="data.entries"
      :row-key="(entry) => entry.id"
      empty="Dziennik jest pusty."
    >
      <template #check="{ row }">
        <CheckField v-model="checked" :value="row.id"><span class="visually-hidden">Zaznacz wpis</span></CheckField>
      </template>
      <template #createdAt="{ row }">
        {{ formatDateTime(row.createdAt) }} <span v-if="fresh.has(row.id)" class="badge">nowe</span>
      </template>
      <template #body="{ row }"><RichText :source="row.body" /></template>
      <template #category="{ row }">{{ LOG_CATEGORY_LABELS[row.category] }}</template>
      <template #action="{ row }">
        <ActionButton :action="setSaved" :input="{ id: row.id, saved: !row.saved }" variant="quiet small">
          {{ row.saved ? 'Nie zapisuj' : 'Zapisz' }}
        </ActionButton>
        <button v-if="officers.data.value?.length" type="button" class="btn quiet small" @click="sent = row">
          Wyślij władzom
        </button>
      </template>
    </DataTable>
    <PageNav v-model="page" :pages="data.pages" />
    <PageSection v-if="sent" title="Wyślij wpis do księcia lub władcy">
      <RichText class="card" :source="sent.body" />
      <ActionForm :action="sendToOfficer" :input="{ id: sent.id, officerId }" submit="Wyślij">
        <SelectField
          v-model="officerId"
          name="officerId"
          label="Wyślij ten wpis z dziennika do"
          placeholder="Wybierz przedstawiciela władz"
          :options="(officers.data.value ?? []).map((officer) => ({ value: officer.id, label: officer.name }))"
        />
        <template #extra>
          <button type="button" class="btn quiet" @click="sent = null">Anuluj</button>
        </template>
      </ActionForm>
    </PageSection>
    <template v-if="data.entries.length">
      <div class="actions">
        <button type="button" class="btn quiet small" @click="checked = data.entries.map((entry) => entry.id)">
          Zaznacz wszystko
        </button>
        <button type="button" class="btn quiet small" @click="checked = []">Odznacz wszystko</button>
        <button type="button" class="btn quiet small" @click="invert(data.entries)">Odwróć zaznaczenie</button>
        <ActionButton :action="deleteMany" :input="{ ids: checked }">Kasuj zaznaczone</ActionButton>
      </div>
      <PageSection title="Porządki">
        <p class="muted">Zapisane wpisy nie znikają z wiekiem; usuwa je dopiero skasowanie zaznaczonych albo wyczyszczenie całego dziennika.</p>
        <ActionForm :action="deleteOlder" :input="{ days }" submit="Kasuj" inline>
          <SelectField
            v-model="days"
            name="days"
            label="Kasuj starsze niż"
            :options="[
              { value: 7 as const, label: 'tydzień' },
              { value: 14 as const, label: '2 tygodnie' },
              { value: 30 as const, label: '30 dni' },
            ]"
          />
          <template #extra>
            <ActionButton :action="clear" variant="danger" confirm="Znikną także zapisane wpisy. Czy na pewno chcesz wyczyścić cały dziennik?">
              Wyczyść cały dziennik
            </ActionButton>
          </template>
        </ActionForm>
      </PageSection>
    </template>
  </GamePage>
</template>

<style scoped>
.filters {
  margin-bottom: 0.75rem;
}
.order {
  max-width: 18rem;
  margin-bottom: 0.75rem;
}
</style>
