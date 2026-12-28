<script setup lang="ts">
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import { ActionButton, ActionForm, GamePage, PageSection, TextField } from '@/ui'
import GameGate from './GameGate.vue'
import MetaTagsForm from './MetaTagsForm.vue'

const world = useGameQuery((api) => api.admin.world.status)
const setGate = useAction((api) => api.admin.world.setAdminGate)
const setRegistration = useAction((api) => api.admin.world.setRegistration)
const startEra = useAction((api) => api.admin.world.newEra)
const registrationReason = ref('')
const phrase = ref('')
</script>

<template>
  <GamePage v-slot="{ data }" title="Ustawienia gry" :query="world">
    <PageSection title="Zamknij/otwórz grę">
      <GameGate :action="setGate" :closed="data.closedByAdmin" insiders="grupy władców" />
    </PageSection>

    <PageSection title="Zablokuj/odblokuj rejestrację">
      <template v-if="data.registrationOpen">
        <p>Nowi gracze mogą się rejestrować.</p>
        <ActionForm
          :action="setRegistration"
          :input="{ open: false, reason: registrationReason }"
          submit="Zablokuj rejestrację"
          @done="registrationReason = ''"
        >
          <TextField v-model="registrationReason" name="reason" label="Przyczyna zablokowania rejestracji" :maxlength="500" />
        </ActionForm>
      </template>
      <template v-else>
        <p>Rejestracja jest zablokowana. Przyczyna: {{ data.registrationClosedReason }}</p>
        <ActionButton :action="setRegistration" :input="{ open: true, reason: '' }">Odblokuj rejestrację</ActionButton>
      </template>
    </PageSection>

    <PageSection title="Edytuj znaczniki meta">
      <MetaTagsForm :keywords="data.metaKeywords" :description="data.metaDescription" />
    </PageSection>

    <PageSection title="Nowa era">
      <p>Trwa era {{ data.era }}, dzień {{ data.day }}.</p>
      <p>
        W nowej erze wszyscy tworzą swoje postacie od nowa. Gracze zachowują konto, imię, wiek, profil, wizerunek, rangi,
        reputację i osiągnięcia. Znikają umiejętności, złoto, przedmioty, surowce, domy, klany, śluby, wiadomości, dzienniki
        i ankiety, a także konta graczy zablokowanych po ID lub adresie e-mail. <strong>Tego nie da się cofnąć.</strong>
      </p>
      <p v-if="data.closedByAdmin === null" class="muted">Najpierw zamknij grę: nowej ery nie można zacząć, gdy ktoś gra.</p>
      <ActionForm
        v-else
        :action="startEra"
        :input="{ phrase: phrase as 'NOWA ERA' }"
        submit="Rozpocznij nową erę"
        variant="danger"
        :confirm="`Zakończyć erę ${data.era}? Dorobek wszystkich graczy przepadnie na zawsze.`"
        @done="phrase = ''"
      >
        <TextField v-model="phrase" name="phrase" label="Przepisz słowa: NOWA ERA" autocomplete="off" />
      </ActionForm>
    </PageSection>
  </GamePage>
</template>
