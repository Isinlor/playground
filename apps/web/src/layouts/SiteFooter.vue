<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
</script>

<template>
  <footer class="footer">
    <p>
      <RouterLink to="/regulamin">Regulamin</RouterLink> · <RouterLink to="/zespol">Zespół</RouterLink> ·
      <RouterLink to="/wymagania">Wymagania</RouterLink> · <RouterLink to="/kontakt">Kontakt</RouterLink> ·
      <RouterLink to="/dotacje">Dotuj nas</RouterLink> · <RouterLink :to="PLACES.quest.path">Samouczek</RouterLink> ·
      <a href="/rss.xml">RSS</a>
    </p>
    <p>
      Orodlin, na podstawie silnika Vallheru. Wolne oprogramowanie na licencji
      <a href="https://www.gnu.org/licenses/agpl-3.0.html" target="_blank" rel="noopener noreferrer">GNU AGPL</a>.
    </p>
  </footer>
</template>
