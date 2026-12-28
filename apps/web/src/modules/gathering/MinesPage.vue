<script setup lang="ts">
import { formatNumber, PLACES, plural } from '@orodlin/shared'
import { computed, reactive } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  AmountField,
  DataTable,
  GamePage,
  PageSection,
  RichText,
  SelectField,
} from '@/ui'
import content from './content.json'

type MinesData = Outputs['gathering']['mines']
type Offer = MinesData['offers'][number]
type Deposit = Offer['deposit']

const STATES: Record<NonNullable<MinesData['mines'][number]['state']>, string> = {
  rich: 'zwiększone wydobycie',
  poor: 'zmniejszone wydobycie',
  blocked: 'kopalnia zablokowana',
}
const PHRASES = [
  { phrase: 'aha', text: 'Aha.' },
  { phrase: 'cancel', text: 'Chciałem odwołać geologów z poszukiwań.' },
  { phrase: 'elves', text: 'Co sądzisz o leśnych elfach?' },
  { phrase: 'oro', text: 'Panie szanowny, co z tym Oro?' },
  { phrase: 'insult', text: 'Cuchniesz jak opasła świnia, umyj się!' },
] as const

const mines = useGameQuery((api) => api.gathering.mines)
const dig = useAction((api) => api.gathering.dig)
const search = useAction((api) => api.gathering.searchDeposits)
const talk = useAction((api) => api.gathering.talkToGeologist)

const digging = reactive<{ deposit: Deposit | null; amount: number | null }>({ deposit: null, amount: null })
const order = reactive<{ deposit: Deposit; days: Offer['days']; reports: Offer['reports'] }>({
  deposit: 'copper',
  days: 1,
  reports: 1,
})
const open = computed(() =>
  (mines.data.value?.mines ?? []).filter((mine) => mine.amount > 0 && mine.state !== 'blocked'),
)
const price = computed(() => {
  const offer = mines.data.value?.offers.find(
    ({ deposit, days, reports }) =>
      deposit === order.deposit && days === order.days && reports === order.reports,
  )
  if (!offer) return ''
  const { gold, mithril, adamantium, crystal } = offer.price
  return `${formatNumber(gold)} sztuk złota, ${mithril} mithrilu, ${adamantium} adamantium i ${crystal} kryształu`
})
const days = (n: number) => `${n} ${plural(n, 'dzień', 'dni', 'dni')}`
</script>

<template>
  <GamePage v-slot="{ data }" :title="PLACES.mines.label" :query="mines">
    <RichText :source="content.mines" />
    <PageSection title="Złoża">
      <DataTable
        label="Złoża"
        :columns="[
          { key: 'genitive', label: 'Kopalnia' },
          { key: 'amount', label: 'Złoża', numeric: true },
          { key: 'state', label: '' },
        ]"
        :rows="data.mines"
        :row-key="(mine) => mine.deposit"
      >
        <template #genitive="{ row }">Kopalnia {{ row.genitive }}</template>
        <template #amount="{ row }">{{ formatNumber(row.amount) }}</template>
        <template #state="{ row }">
          <span v-if="row.state" class="badge">{{ STATES[row.state] }}</span>
        </template>
      </DataTable>
    </PageSection>

    <PageSection title="Wydobywanie złóż">
      <p v-if="!open.length" class="empty">Nie masz teraz złóż, w których można kopać.</p>
      <ActionForm v-else inline submit="Wydobywaj" :action="dig" :input="digging" @done="digging.amount = null">
        <SelectField
          v-model="digging.deposit"
          name="deposit"
          label="Kopalnia"
          placeholder="Wybierz…"
          :options="open.map((mine) => ({ value: mine.deposit, label: `Kopalnia ${mine.genitive}` }))"
        />
        <AmountField v-model="digging.amount" name="amount" label="Ile energii" :max="data.energy" />
      </ActionForm>
    </PageSection>

    <PageSection title="Poszukiwanie złóż">
      <template v-if="data.search">
        <p>Krasnolud, widząc Ciebie, beknął donośnie i wsadził nos w opasłą księgę.</p>
        <p>
          - <em>Czego tu? Ekipa jeszcze szuka złóż <strong>{{ data.search.genitive }}</strong>.</em> - zaczął,
          jeżdżąc palcem po kartkach. - <em>Według kapownika… Wyślą Tobie jeszcze
          <strong>{{ data.search.reportsLeft }}</strong>
          {{ plural(data.search.reportsLeft, 'raport', 'raporty', 'raportów') }}. Najbliższy za
          <strong>{{ days(data.search.daysLeft) }}</strong>, a cykl zapisany to
          <strong>{{ days(data.search.interval) }}</strong>.</em> - krasnolud spojrzał na Ciebie znad brudnych okularów.
        </p>
        <ul class="phrases" aria-label="Co odpowiadasz?">
          <li v-for="{ phrase, text } in PHRASES" :key="phrase">
            <ActionButton variant="quiet small" :action="talk" :input="{ phrase }">{{ text }}</ActionButton>
          </li>
        </ul>
      </template>
      <template v-else>
        <p>
          Za masywnym, cisowym stołem siedział wiekowy krasnolud z piórem w ręku.<br />
          - <em>Następny!</em> - zawołał, więc podszedłeś bliżej. - <em>Tak? Też na poszukiwanie złóż? Których?</em>
        </p>
        <ActionForm submit="Zapłać" :action="search" :input="order">
          <SelectField
            v-model="order.deposit"
            name="deposit"
            label="- Hm, poszukajcie…"
            :options="data.mines.map((mine) => ({ value: mine.deposit, label: mine.genitive }))"
          />
          <SelectField
            v-model="order.days"
            name="days"
            label="- Powiadamiajcie mnie o postępach co…"
            :options="([1, 2, 3] as const).map((n) => ({ value: n, label: days(n) }))"
          />
          <SelectField
            v-model="order.reports"
            name="reports"
            label="- Przyślijcie…"
            :options="
              ([1, 2, 3] as const).map((n) => ({ value: n, label: `${n} ${plural(n, 'raport', 'raporty', 'raportów')}` }))
            "
          />
          <p>- <em>Należy się {{ price }}.</em></p>
        </ActionForm>
      </template>
    </PageSection>
  </GamePage>
</template>

<style scoped>
.phrases {
  display: grid;
  gap: 0.4rem;
  justify-items: start;
  padding: 0;
  list-style: none;
}
</style>
