<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage } from '@/ui'
</script>

<template>
  <GamePage title="Partnerzy">
    <p>
      Tutaj znajdziesz strony, z którymi nawiązaliśmy współpracę. Jeżeli chcesz umieścić na tej liście swoją,
      <RouterLink to="/kontakt">skontaktuj się z nami</RouterLink>. Gorąco zachęcamy też do
      <RouterLink to="/materialy-promocyjne">promowania Orodlinu</RouterLink>!
    </p>
    <p class="empty">Tymczasowo brak stron partnerskich.</p>
  </GamePage>
</template>
