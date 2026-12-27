<script setup lang="ts">
import { formatNumber, itemBonuses, RESOURCE_LABELS } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, GamePage, PageSection, RadioField, RichText, SelectField } from '@/ui'
import CostList from './CostList.vue'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import { smithGroupLabel } from './groups'
import StockList from './StockList.vue'

const MINERALS = ['adamantium', 'crystal', 'meteor'] as const
type Mineral = (typeof MINERALS)[number]
const page = useGameQuery((api) => api.crafting.smelter.reinforcing)
const reinforce = useAction((api) => api.crafting.smelter.reinforce, {
  onSuccess: () => (itemId.value = null),
})
const itemId = ref<number | null>(null)
const mineral = ref<Mineral | null>('adamantium')
const item = computed(() => page.data.value?.items.find((i) => i.id === itemId.value))
</script>

<template>
  <GamePage v-slot="{ data }" title="Wzmacnianie ekwipunku" :query="page">
    <CraftTabs workshop="smelter" />
    <RichText :source="content.smelter.reinforce" />
    <p v-if="!data.artisan" class="empty">Tylko rzemieślnik może wzmacniać przedmioty.</p>
    <p v-else-if="!data.items.length" class="empty">Nie masz w plecaku niczego, co można by wzmocnić.</p>
    <PageSection v-else title="Wzmocnij przedmiot">
      <div class="columns">
        <ActionForm
          :action="reinforce"
          :input="{ itemId, mineral }"
          submit="Wzmocnij"
          confirm="Nieudana próba zniszczy przedmiot. Wzmacniać?"
        >
          <SelectField
            v-model="itemId"
            name="itemId"
            label="Przedmiot"
            placeholder="Wybierz przedmiot"
            :options="
              data.items.map((i) => ({
                value: i.id,
                label: `${i.name} (${itemBonuses(i).join(', ')}) × ${i.amount}`,
                group: smithGroupLabel(i.type),
              }))
            "
          />
          <RadioField
            v-model="mineral"
            label="Minerał"
            :options="
              MINERALS.map((value) => ({
                value,
                label: item ? `${RESOURCE_LABELS[value]}: ${formatNumber(item.costs[value])}` : RESOURCE_LABELS[value],
              }))
            "
          />
          <p v-if="item && mineral">
            Potrzeba {{ item.minLevel }} energii oraz
            <CostList :costs="{ [mineral]: item.costs[mineral] }" :stock="data.stock" />
          </p>
        </ActionForm>
        <StockList :stock="data.stock" :energy="data.energy" />
      </div>
    </PageSection>
  </GamePage>
</template>
