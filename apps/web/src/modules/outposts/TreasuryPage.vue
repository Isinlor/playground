<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage, PageSection, RichText, StatList } from '@/ui'
import content from './content.json'
import OutpostTabs from './OutpostTabs.vue'

const treasury = useGameQuery((api) => api.outposts.treasury)
const depositAmount = ref<number | null>(null)
const withdrawAmount = ref<number | null>(null)
const deposit = useAction((api) => api.outposts.deposit, { onSuccess: () => (depositAmount.value = null) })
const withdraw = useAction((api) => api.outposts.withdraw, { onSuccess: () => (withdrawAmount.value = null) })
</script>

<template>
  <GamePage v-slot="{ data }" title="Skarbiec strażnicy" :query="treasury">
    <OutpostTabs />
    <RichText :source="content.treasury" />
    <StatList
      label="Stan skarbca"
      :items="[
        { label: 'Złoto w strażnicy', value: formatNumber(data.gold) },
        { label: 'Złoto przy sobie', value: formatNumber(data.mine) },
      ]"
    />
    <div class="columns">
      <PageSection title="Wypłata">
        <ActionForm :action="withdraw" :input="{ amount: withdrawAmount }" submit="Zabierz">
          <AmountField v-model="withdrawAmount" name="amount" label="Sztuk złota ze strażnicy" :max="data.gold" />
        </ActionForm>
      </PageSection>
      <PageSection title="Wpłata">
        <ActionForm :action="deposit" :input="{ amount: depositAmount }" submit="Dodaj">
          <AmountField v-model="depositAmount" name="amount" label="Sztuk złota do strażnicy" :max="data.mine" />
        </ActionForm>
      </PageSection>
    </div>
  </GamePage>
</template>
