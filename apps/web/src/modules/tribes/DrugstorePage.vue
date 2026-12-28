<script setup lang="ts">
import { POTION_TYPE_LABELS } from '@orodlin/shared'
import { useAction, useGameQuery } from '@/lib/query'
import { DataTable, PageSection } from '@/ui'
import DonateForm from './DonateForm.vue'
import GiveForm from './GiveForm.vue'
import TribePage from './TribePage.vue'

const drugstore = useGameQuery((api) => api.tribes.drugstore.overview)
const donate = useAction((api) => api.tribes.drugstore.donate)
const give = useAction((api) => api.tribes.drugstore.give)
</script>

<template>
  <TribePage v-slot="{ data }" title="Apteka klanowa" :query="drugstore">
    <p>
      Witaj w aptece klanu. Tutaj są składowane mikstury należące do klanu. Każdy członek klanu może ofiarować klanowi
      jakąś miksturę, ale tylko przywódca lub osoba upoważniona przez niego może darować daną miksturę członkom swojego
      klanu.
    </p>
    <PageSection title="Mikstury klanu">
      <DataTable
        label="Mikstury klanu"
        :columns="[
          { key: 'name', label: 'Nazwa', sortable: true },
          { key: 'type', label: 'Rodzaj', value: (potion) => POTION_TYPE_LABELS[potion.type], sortable: true },
          { key: 'effect', label: 'Efekt' },
          { key: 'power', label: 'Moc', numeric: true, sortable: true },
          { key: 'amount', label: 'Ilość', numeric: true, sortable: true },
          ...(data.canGive ? [{ key: 'give', label: '' }] : []),
        ]"
        :rows="data.potions"
        :row-key="(potion) => potion.id"
        empty="Nie ma mikstur w aptece klanu!"
      >
        <template #give="{ row }">
          <GiveForm
            :title="`Przekaż: ${row.name}`"
            :action="give"
            :what="{ potionId: row.id }"
            :max="row.amount"
            :members="data.members"
          />
        </template>
      </DataTable>
    </PageSection>
    <DonateForm
      title="Dotuj miksturę"
      label="Mikstura"
      field="potionId"
      :action="donate"
      :options="
        data.backpack.map((potion) => ({
          value: potion.id,
          label: `${potion.name} (moc: ${potion.power}) × ${potion.amount}`,
          max: potion.amount,
        }))
      "
    />
  </TribePage>
</template>
