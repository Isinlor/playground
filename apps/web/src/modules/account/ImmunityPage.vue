<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { useAction } from '@/lib/query'
import { ActionButton } from '@/ui'
import SettingsPage from './SettingsPage.vue'

const take = useAction((api) => api.account.takeImmunity)
const drop = useAction((api) => api.account.dropImmunity)
</script>

<template>
  <SettingsPage v-slot="{ data }" title="Immunitet">
    <p v-if="!data.class">
      Musisz najpierw wybrać klasę postaci! <RouterLink to="/kreator-postaci">Wybierz klasę</RouterLink>
    </p>
    <p v-else-if="data.class !== 'artisan'">
      <strong>Immunitet</strong> jest specjalną opieką, jaką władcy otaczają rzemieślników wytwarzających swoje dobra
      na ziemiach Królestwa Orodlin. Rzemieślnicy, którzy zgodzą się na taką opiekę, nie mogą być atakowani przez
      innych mieszkańców, a sami mogą walczyć jedynie z potworami.
      <strong>Jako że obrałeś drogę walki lub złodziejstwa, nie możesz posiadać immunitetu.</strong>
    </p>
    <template v-else>
      <p>
        Jeśli nie chcesz, by w Twojej pracy przeszkadzali Ci mieszkańcy pragnący wyzwać Cię na pojedynek, władcy
        oferują Ci ochronę. Pod ich opieką żaden mieszkaniec nie napadnie Cię, sam jednak będziesz mógł walczyć
        jedynie z potworami. Zanim się zdecydujesz na ochronę władców, pamiętaj, że rezygnacja z niej spowoduje bardzo
        znaczące osłabienie Twej postaci.
      </p>
      <template v-if="data.immune">
        <p>
          Posiadasz już immunitet. Teraz możesz go zdjąć, ale wiąże się to z utratą statystyk (-25% aktualnych
          wartości).
        </p>
        <ActionButton
          :action="drop"
          :input="undefined"
          variant="danger"
          confirm="Czy na pewno chcesz zdjąć immunitet?"
        >
          Zdejmij immunitet
        </ActionButton>
      </template>
      <ActionButton v-else :action="take" :input="undefined" confirm="Czy na pewno chcesz wziąć immunitet?">
        Weź immunitet
      </ActionButton>
    </template>
  </SettingsPage>
</template>
