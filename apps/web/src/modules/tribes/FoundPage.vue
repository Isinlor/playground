<script setup lang="ts">
import { formatNumber, TRIBE_TAG_LENGTH } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionForm, GamePage, StatList, TextField } from '@/ui'

const directory = useGameQuery((api) => api.tribes.list)
const found = useAction((api) => api.tribes.found)
const name = ref('')
const tag = ref('')
</script>

<template>
  <GamePage v-slot="{ data }" title="Załóż klan" :query="directory">
    <p v-if="data.affiliation">
      {{
        data.affiliation.active
          ? 'Nie możesz zakładać klanu, ponieważ jesteś już w innym.'
          : 'Najpierw wycofaj swoje podanie do klanu.'
      }}
    </p>
    <template v-else>
      <p>Tutaj możesz stworzyć nowy klan. Podaj wymagane dane:</p>
      <StatList
        label="Koszt"
        :items="[
          { label: 'Cena założenia klanu', value: `${formatNumber(data.price)} sztuk złota` },
          { label: 'Złoto przy sobie', value: formatNumber(data.gold) },
        ]"
      />
      <ActionForm :action="found" :input="{ name, tag }" submit="Załóż klan">
        <TextField v-model="name" name="name" label="Nazwa klanu" :maxlength="40" />
        <TextField
          v-model="tag"
          name="tag"
          label="Tag klanowy"
          :hint="`Najwyżej ${TRIBE_TAG_LENGTH} znaki; pojawi się przed imieniem każdego klanowicza. Może zostać pusty.`"
          :maxlength="TRIBE_TAG_LENGTH"
        />
      </ActionForm>
    </template>
    <RouterLink to="/klany">Powrót do listy klanów</RouterLink>
  </GamePage>
</template>
