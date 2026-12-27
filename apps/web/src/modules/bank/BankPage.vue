<script setup lang="ts">
import {
  formatNumber,
  itemBonuses,
  RESOURCE_GROUP_LABELS,
  RESOURCE_LABELS,
  RESOURCES,
  resourceGroupOf,
} from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, ActionForm, AmountField, GamePage, PageSection, ResourceAmount, StatList } from '@/ui'
import BankTabs from './BankTabs.vue'
import SendForm from './SendForm.vue'

type Bank = Outputs['bank']['overview']
const bank = useGameQuery((api) => api.bank.overview)

const withdrawAmount = ref<number | null>(null)
const depositAmount = ref<number | null>(null)
const withdraw = useAction((api) => api.bank.withdraw, { onSuccess: () => (withdrawAmount.value = null) })
const deposit = useAction((api) => api.bank.deposit, { onSuccess: () => (depositAmount.value = null) })
const sendGold = useAction((api) => api.bank.sendGold)
const sendResource = useAction((api) => api.bank.sendResource)
const sendItem = useAction((api) => api.bank.sendItem)
const sendPotion = useAction((api) => api.bank.sendPotion)
const upgradeSafe = useAction((api) => api.bank.upgradeSafe)

const resourceOptions = (data: Bank) =>
  RESOURCES.filter((resource) => data.resources[resource] > 0).map((resource) => ({
    value: resource,
    label: `${RESOURCE_LABELS[resource]} (${formatNumber(data.resources[resource])})`,
    group: RESOURCE_GROUP_LABELS[resourceGroupOf(resource)],
    max: data.resources[resource],
  }))
const itemOptions = (data: Bank) =>
  data.items.map((item) => ({
    value: item.id,
    label: `${item.name} (${itemBonuses(item).join(', ')}) × ${item.amount}`,
    max: item.amount,
  }))
const potionOptions = (data: Bank) =>
  data.potions.map((potion) => ({
    value: potion.id,
    label: `${potion.name} (+${potion.power}) × ${potion.amount}`,
    max: potion.amount,
  }))
</script>

<template>
  <GamePage v-slot="{ data }" title="Skarbiec" :query="bank">
    <BankTabs />
    <p>
      Witaj w Skarbcu. Możesz przechować tutaj swoje złoto, aby nie stracić go w walce z innymi. Możesz również przesłać
      nieco złota, minerałów lub przedmiotów innemu mieszkańcowi.
    </p>
    <StatList
      label="Stan konta"
      :items="[
        { label: 'Złoto przy sobie', value: formatNumber(data.gold) },
        { label: 'Złoto w skarbcu', value: formatNumber(data.bank) },
        ...(data.deposits
          ? [
              { label: 'Lokaty u krasnoludów', value: formatNumber(data.deposits.total) },
              { label: 'Przewidywana wypłata z lokat', value: formatNumber(data.deposits.expected) },
            ]
          : []),
      ]"
    />
    <div class="columns">
      <PageSection title="Wpłata">
        <ActionForm :action="deposit" :input="{ amount: depositAmount }" submit="Zdeponuj">
          <AmountField v-model="depositAmount" name="amount" label="Ile złota zdeponować" :max="data.gold" />
        </ActionForm>
      </PageSection>
      <PageSection title="Wypłata">
        <ActionForm :action="withdraw" :input="{ amount: withdrawAmount }" submit="Wycofaj">
          <AmountField v-model="withdrawAmount" name="amount" label="Ile złota wycofać" :max="data.bank" />
        </ActionForm>
      </PageSection>
      <SendForm title="Przekaż złoto" :action="sendGold" :max="data.bank" />
      <SendForm
        title="Przekaż surowce"
        :action="sendResource"
        :what="{ field: 'resource', label: 'Surowiec', options: resourceOptions(data) }"
      />
      <SendForm
        title="Przekaż przedmioty"
        :action="sendItem"
        :what="{ field: 'itemId', label: 'Przedmiot', options: itemOptions(data) }"
      />
      <SendForm
        title="Przekaż mikstury"
        :action="sendPotion"
        :what="{ field: 'potionId', label: 'Mikstura', options: potionOptions(data) }"
      />
    </div>
    <PageSection title="Zabezpieczenia skrytki">
      <p>
        Skrytka chroni Twoje astralne elementy przed złodziejami. Poziom zabezpieczeń:
        <strong>{{ data.safe.level }}</strong> z {{ data.safe.max }}.
      </p>
      <template v-if="data.safe.next">
        <p class="actions">
          Cena następnego poziomu:
          <ResourceAmount resource="gold" :amount="data.safe.next.gold" />
          <ResourceAmount resource="mithril" :amount="data.safe.next.mithril" />
          <ResourceAmount resource="adamantium" :amount="data.safe.next.adamantium" />
          <ResourceAmount resource="crystal" :amount="data.safe.next.crystal" />
        </p>
        <ActionButton :action="upgradeSafe" :input="undefined">Zwiększ zabezpieczenia</ActionButton>
      </template>
      <p v-else>Osiągnąłeś maksymalny poziom zabezpieczeń.</p>
    </PageSection>
  </GamePage>
</template>
