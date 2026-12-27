<script setup lang="ts">
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import { ActionButton, AmountField } from '@/ui'

defineProps<{ gold: number; bank: number }>()
const amount = ref<number | null>(null)
const clear = { onSuccess: () => (amount.value = null) }
const deposit = useAction((api) => api.bank.deposit, clear)
const withdraw = useAction((api) => api.bank.withdraw, clear)
</script>

<template>
  <section class="form" aria-label="Szybki skarbiec">
    <AmountField v-model="amount" label="Kwota" />
    <div class="actions">
      <ActionButton variant="small" :action="deposit" :input="{ amount: amount ?? gold }" :disabled="!amount && !gold">
        Wpłać
      </ActionButton>
      <ActionButton variant="quiet small" :action="withdraw" :input="{ amount: amount ?? bank }" :disabled="!amount && !bank">
        Wypłać
      </ActionButton>
    </div>
  </section>
</template>
