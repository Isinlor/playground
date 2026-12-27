<script setup lang="ts">
import { formatNumber, PLACES, RESOURCE_LABELS, type Resource } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage, PageSection, RichText, SelectField } from '@/ui'
import CostList from './CostList.vue'
import CraftTabs from './CraftTabs.vue'
import content from './content.json'
import { SMITH_GROUPS, smithGroupLabel } from './groups'
import UnfinishedWork from './UnfinishedWork.vue'

const smithy = useGameQuery((api) => api.crafting.smithy.overview)
const forge = useAction((api) => api.crafting.smithy.forge, { onSuccess: () => (energy.value = null) })
const resume = useAction((api) => api.crafting.smithy.resume)

type Metal = 'copper' | 'bronze' | 'brass' | 'iron' | 'steel'
const planId = ref<number | null>(null)
const metal = ref<Metal | null>('copper')
const energy = ref<number | null>(null)

const plan = computed(() => smithy.data.value?.plans.find((p) => p.id === planId.value))
const stock = computed<Partial<Record<Resource, number>>>(() =>
  Object.fromEntries((smithy.data.value?.metals ?? []).map((m) => [m.metal, m.amount])),
)
const planOptions = computed(() =>
  SMITH_GROUPS.flatMap((group) => smithy.data.value?.plans.filter((p) => p.type === group.type) ?? []).map(
    (p) => ({ value: p.id, label: `${p.name} (poziom ${p.level})`, group: smithGroupLabel(p.type) }),
  ),
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Kuźnia" :query="smithy">
    <CraftTabs workshop="smithy" />
    <RichText :source="content.smithy.intro" />
    <UnfinishedWork v-if="data.work" :work="data.work" :energy="data.energy" :action="resume" />
    <PageSection v-else title="Wykonywanie przedmiotów">
      <RichText :source="content.smithy.work" />
      <p v-if="!data.plans.length" class="empty">
        Nie masz jeszcze żadnych planów. <RouterLink :to="`${PLACES.smithy.path}/plany`">Kup pierwszy plan</RouterLink>.
      </p>
      <ActionForm v-else :action="forge" :input="{ planId, metal, energy }" submit="Wykonuj">
        <SelectField v-model="planId" name="planId" label="Przedmiot" placeholder="Wybierz plan" :options="planOptions" />
        <SelectField
          v-model="metal"
          name="metal"
          label="Metal"
          :options="
            data.metals.map((m) => ({ value: m.metal, label: `${RESOURCE_LABELS[m.metal]} (${formatNumber(m.amount)})` }))
          "
        />
        <p v-if="plan && metal">
          Jedna próba: {{ plan.energy }} energii oraz <CostList :costs="{ [metal]: plan.bars }" :stock="stock" />
        </p>
        <AmountField
          v-model="energy"
          name="energy"
          label="Energia do zużycia"
          hint="Mniej niż na jedną próbę oznacza pracę na raty"
          :max="Math.floor(data.energy)"
        />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
