<script setup lang="ts">
import { ref } from 'vue'
import { useGameQuery } from '@/lib/query'
import { GamePage, PageNav, PlayerLink } from '@/ui'

const page = ref(1)
const shared = useGameQuery(
  (api) => api.admin.investigation.sharedIps,
  () => ({ page: page.value }),
  { keepPrevious: true },
)
</script>

<template>
  <GamePage v-slot="{ data }" title="Szpiegowanie IP" :query="shared">
    <p>Adresy, z których korzysta więcej niż jeden gracz. Gracze zablokowani po ID nie są tu liczeni.</p>
    <table v-if="data.addresses.length" class="table" aria-label="Wspólne adresy">
      <thead>
        <tr><th scope="col">IP</th><th scope="col">Gracze</th></tr>
      </thead>
      <tbody>
        <tr v-for="address in data.addresses" :key="address.ip">
          <th scope="row">{{ address.ip }}</th>
          <td>
            <ul class="plain">
              <li v-for="player in address.players" :key="player.id">
                <PlayerLink :player="player" /> <span class="muted">ID {{ player.id }}</span>
              </li>
            </ul>
          </td>
        </tr>
      </tbody>
    </table>
    <p v-else class="empty">Każdy gracz ma własny adres.</p>
    <PageNav v-model="page" :pages="data.pages" />
  </GamePage>
</template>
