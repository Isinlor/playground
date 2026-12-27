<script setup lang="ts">
import { formatDecimal, STAT_GENITIVE, STAT_LABELS, STATS, type Stat } from '@orodlin/shared'
import { reactive } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, AmountField, GamePage, PageSection } from '@/ui'

const overview = useGameQuery((api) => api.combat.astralPoints.overview)
const none = () => Object.fromEntries(STATS.map((stat) => [stat, 0])) as Record<Stat, number | null>
const points = reactive(none())
const clear = () => Object.assign(points, none())
const spend = useAction((api) => api.combat.astralPoints.spend, { onSuccess: clear })
const reclaim = useAction((api) => api.combat.astralPoints.reclaim)
</script>

<template>
  <GamePage v-slot="{ data }" title="Astralne Punkty" :query="overview">
    <p v-if="data.ap === 0">Nie posiadasz żadnych AP do rozdysponowania!</p>
    <PageSection v-else title="Rozdaj punkty">
      <p>
        Tutaj możesz użyć AP do zwiększenia swoich statystyk. Wpisz w odpowiednie pola ilości AP, jakie chcesz przeznaczyć na
        rozwinięcie poszczególnych cech. Aktualnie posiadasz <strong data-testid="ap">{{ data.ap }}</strong> AP.
      </p>
      <ActionForm :action="spend" :input="points" submit="Dodaj">
        <div class="cards">
          <AmountField
            v-for="stat in STATS"
            :key="stat"
            v-model="points[stat]"
            :name="stat"
            :label="STAT_LABELS[stat]"
            :hint="`+${formatDecimal(data.gains[stat])} ${STAT_GENITIVE[stat]} za 1 AP`"
          />
        </div>
      </ActionForm>
    </PageSection>
    <PageSection v-if="data.canReclaim" title="Odzyskaj punkty">
      <p>Możesz także odzyskać użyte do tej pory AP i przydzielić je ponownie.</p>
      <ActionButton
        variant="quiet"
        :action="reclaim"
        confirm="Pamiętaj! Przywrócenie AP wiąże się z utratą cech otrzymanych przez przydzielenie tych punktów. Odzyskać je?"
      >
        Odzyskaj AP
      </ActionButton>
    </PageSection>
  </GamePage>
</template>
