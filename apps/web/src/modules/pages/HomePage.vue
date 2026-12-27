<script setup lang="ts">
import { RouterLink } from 'vue-router'
import { GamePage } from '@/ui'
</script>

<template>
  <GamePage title="Witaj w Orodlinie">
    <p>Orodlin to gra fabularna rozgrywana w przeglądarce. Stwórz postać, zamieszkaj w Meredith albo Agarakar i zapisz się w kronikach królestwa.</p>
    <div class="actions">
      <RouterLink class="btn" to="/rejestracja">Załóż konto</RouterLink>
      <RouterLink class="btn quiet" to="/logowanie">Zaloguj się</RouterLink>
    </div>
  </GamePage>
</template>
