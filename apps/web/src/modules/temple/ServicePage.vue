<script setup lang="ts">
import { DEITY_LABELS } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, AmountField, GamePage } from '@/ui'
import FaithStatus from './FaithStatus.vue'
import TempleTabs from './TempleTabs.vue'

/** Pół punktu energii daje jeden Punkt Wiary. */
const FAITH_PER_ENERGY = 2
const temple = useGameQuery((api) => api.temple.overview)
const serve = useAction((api) => api.temple.serve)
const faith = ref<number | null>(null)
</script>

<template>
  <GamePage v-slot="{ data }" title="Służba w świątyni" :query="temple">
    <TempleTabs />
    <FaithStatus :temple="data" />
    <template v-if="data.deity">
      <p>
        Pracując dla świątyni, sprawiasz, że {{ DEITY_LABELS[data.deity] }} spogląda na Ciebie przychylniejszym okiem. Za
        każde 0,5 energii zdobywasz 1 Punkt Wiary. Czy chcesz służyć w świątyni?
      </p>
      <ActionForm :action="serve" :input="{ faith }" submit="Pracuj" inline @done="faith = null">
        <AmountField
          v-model="faith"
          name="faith"
          label="Ile Punktów Wiary chcesz uzyskać"
          :max="Math.floor(data.energy * FAITH_PER_ENERGY)"
        />
      </ActionForm>
    </template>
    <p v-else class="empty">Nie możesz pracować w świątyni, ponieważ jesteś ateistą!</p>
  </GamePage>
</template>
