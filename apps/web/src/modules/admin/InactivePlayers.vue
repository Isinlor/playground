<script setup lang="ts">
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, PageSection, PlayerLink } from '@/ui'

const inactive = useGameQuery((api) => api.admin.accounts.inactive)
const removeAll = useAction((api) => api.admin.accounts.removeInactive)
</script>

<template>
  <PageSection title="Wykasuj nieaktywnych graczy">
    <p>
      Do skasowania kwalifikują się gracze nieobecni od ponad 22 dni oraz konta, na które nikt nie zalogował się przez
      3 dni od założenia, także należące do władz. Konta zamrożone zostają.
    </p>
    <template v-if="inactive.data.value">
      <template v-if="inactive.data.value.length">
        <ul class="columns" aria-label="Nieaktywni gracze">
          <li v-for="player in inactive.data.value" :key="player.id">
            <PlayerLink :player="player" /> <span v-if="player.neverLogged" class="muted">nigdy się nie zalogował</span>
          </li>
        </ul>
        <ActionButton
          :action="removeAll"
          :input="undefined"
          variant="danger"
          :confirm="`Znikną na zawsze konta tylu graczy: ${inactive.data.value.length}. Na pewno chcesz wykonać tę akcję?`"
        >
          Skasuj nieaktywnych
        </ActionButton>
      </template>
      <p v-else class="empty">Obecnie nie ma nieaktywnych graczy do usunięcia.</p>
    </template>
  </PageSection>
</template>
