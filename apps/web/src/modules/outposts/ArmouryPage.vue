<script setup lang="ts">
import { formatNumber, OUTPOST_UNITS, type OutpostUnit, type Resource } from '@orodlin/shared'
import { computed, reactive } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage, PageSection, ResourceAmount, RichText } from '@/ui'
import content from './content.json'
import ImprovementForm from './ImprovementForm.vue'
import OutpostTabs from './OutpostTabs.vue'

const armoury = useGameQuery((api) => api.outposts.armoury)
const UNITS = Object.entries(OUTPOST_UNITS).map(([key, unit]) => ({ key: key as OutpostUnit, ...unit }))

const order = reactive<Record<OutpostUnit, number | null>>({
  warriors: null,
  archers: null,
  barricades: null,
  catapults: null,
})
const hire = useAction((api) => api.outposts.hire, {
  onSuccess: () => {
    for (const { key } of UNITS) order[key] = null
  },
})
const input = computed(() => ({
  warriors: order.warriors ?? 0,
  archers: order.archers ?? 0,
  barricades: order.barricades ?? 0,
  catapults: order.catapults ?? 0,
}))
const sum = computed(() => UNITS.reduce((total, unit) => total + input.value[unit.key] * unit.price, 0))
const placesFor = (unit: OutpostUnit, free: { troops: number; machines: number }, gold: number) =>
  Math.min(
    unit === 'warriors' || unit === 'archers' ? free.troops : free.machines,
    Math.floor(gold / OUTPOST_UNITS[unit].price),
  )
</script>

<template>
  <GamePage v-slot="{ data }" title="Komnata Zbrojeń" :query="armoury">
    <OutpostTabs />
    <RichText :source="content.armoury" />
    <p>
      Posiadasz strażnicę na poziomie <strong>{{ data.size }}</strong>, legowisk: <strong>{{ data.lairs }}</strong>,
      kwater: <strong>{{ data.barracks }}</strong>. Możesz jeszcze pomieścić
      <strong>{{ formatNumber(data.free.troops) }}</strong> żołnierzy oraz
      <strong>{{ formatNumber(data.free.machines) }}</strong> katapult lub barykad.
    </p>
    <p class="actions">
      <span>Skarbiec strażnicy: <ResourceAmount resource="gold" :amount="data.gold" /></span>
      <span>Przy sobie:</span>
      <ResourceAmount
        v-for="(amount, resource) in data.resources"
        :key="resource"
        :resource="resource as Resource"
        :amount="amount"
      />
    </p>
    <PageSection title="Rozbudowa strażnicy">
      <div class="columns">
        <ImprovementForm
          title="Rozmiar"
          kind="size"
          label="O ile poziomów"
          submit="Rozbuduj"
          :current="data.size"
          :affordable="data.affordable.size"
        />
        <ImprovementForm
          title="Legowiska Bestii"
          kind="lairs"
          label="Ile legowisk"
          submit="Kup legowiska"
          :current="data.lairs"
          :affordable="data.affordable.lairs"
        />
        <ImprovementForm
          title="Kwatery Weteranów"
          kind="barracks"
          label="Ile kwater"
          submit="Kup kwatery"
          :current="data.barracks"
          :affordable="data.affordable.barracks"
        />
      </div>
    </PageSection>
    <PageSection title="Rozbudowa armii">
      <ActionForm :action="hire" :input="input" submit="Kup wojska">
        <AmountField
          v-for="unit in UNITS"
          :key="unit.key"
          v-model="order[unit.key]"
          :name="unit.key"
          :label="`Ile ${unit.label}`"
          :hint="`${unit.effect}, ${unit.price} sztuk złota za jednostkę`"
          :max="placesFor(unit.key, data.free, data.gold)"
        />
        <p>Razem: <ResourceAmount resource="gold" :amount="sum" /></p>
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
