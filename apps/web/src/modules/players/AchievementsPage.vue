<script setup lang="ts">
import { PLACES } from '@orodlin/shared'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { GamePage } from '@/ui'
import content from './content.json'

const { me } = useMe()
</script>

<template>
  <GamePage title="Osiągnięcia">
    <p>{{ content.achievements }}</p>
    <ul v-if="me">
      <li>
        <RouterLink :to="`${PLACES.achievements.path}/gracz/${me.id}`">Moje osiągnięcia</RouterLink>
        ({{ me.achievements.done }}/{{ me.achievements.all }})
      </li>
      <li><RouterLink :to="`${PLACES.achievements.path}/krainy`">Przeglądaj statystyki krainy</RouterLink></li>
    </ul>
  </GamePage>
</template>
