<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, AmountField, DataTable, GamePage, PageSection, SelectField } from '@/ui'

const deposits = useGameQuery((api) => api.bank.deposits)
const open = useAction((api) => api.bank.openDeposit)
const close = useAction((api) => api.bank.closeDeposit)
const term = ref<'day' | 'week' | null>('day')
const count = ref<number | null>(1)
const amount = ref<number | null>(null)
</script>

<template>
  <GamePage v-slot="{ data }" title="Krasnoludzki Bank" :query="deposits">
    <p>
      Witaj w skarbcu krasnoludów. Właśnie udało Ci się dotrzeć do miejsca, gdzie Twój majątek może zostać zainwestowany -
      po to, by dzięki znanym w świecie umiejętnościom krasnali do obrotu pieniędzmi, powiększył się jeszcze bardziej.
    </p>
    <p>
      Uważaj jednak: istnieje niewielka szansa nie tylko na to, że nie uda się nic zarobić - przy ogromnym pechu może
      dojść nawet do tego, że część Twej lokaty bezpowrotnie przepadnie!
    </p>
    <PageSection title="Nowa lokata">
      <ActionForm :action="open" :input="{ term, count, amount }" submit="Załóż lokatę">
        <SelectField
          v-model="term"
          name="term"
          label="Czas trwania"
          :options="[
            { value: 'day', label: '1 dzień (zysk 1%)' },
            { value: 'week', label: 'tydzień (zysk 10%)' },
          ]"
        />
        <AmountField v-model="count" name="count" label="Liczba lokat" hint="Od 1 do 10" />
        <AmountField v-model="amount" name="amount" label="Złota w każdej" :hint="`Co najmniej ${data.minimum}`" />
      </ActionForm>
    </PageSection>
    <PageSection title="Twoje lokaty">
      <DataTable
        label="Lokaty"
        :columns="[
          { key: 'amount', label: 'Ilość złota', numeric: true, sortable: true },
          { key: 'resetsLeft', label: 'Resety do wypłaty', numeric: true, sortable: true },
          { key: 'interest', label: 'Procent', numeric: true, sortable: true },
          { key: 'close', label: '' },
        ]"
        :rows="data.deposits"
        :row-key="(row) => row.id"
        empty="Obecnie nie masz żadnych lokat."
      >
        <template #amount="{ row }">{{ formatNumber(row.amount) }}</template>
        <template #close="{ row }">
          <ActionButton
            variant="quiet small"
            :action="close"
            :input="{ id: row.id }"
            :confirm="`Wcześniejsza wypłata kosztuje ${data.feePercent}% wkładu. Wycofać lokatę?`"
          >
            Wycofaj
          </ActionButton>
        </template>
      </DataTable>
    </PageSection>
  </GamePage>
</template>
