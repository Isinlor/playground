<script setup lang="ts">
import { formatDecimal } from '@orodlin/shared'
import { ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import { ActionButton, ActionForm, GamePage, PageSection, SelectField } from '@/ui'

type Spell = Outputs['magic']['spellbook']['overview']['battle'][number]
const book = useGameQuery((api) => api.magic.spellbook.overview)
const activate = useAction((api) => api.magic.spellbook.activate)
const deactivate = useAction((api) => api.magic.spellbook.deactivate)
const cast = useAction((api) => api.magic.spellbook.cast, { onSuccess: () => (itemId.value = null) })
const spellId = ref<number | null>(null)
const itemId = ref<number | null>(null)

const KINDS = [
  { key: 'battle', title: 'Czary bojowe', active: 'Czar bojowy', effect: 'x Inteligencja obrażeń' },
  { key: 'defence', title: 'Czary obronne', active: 'Czar obronny', effect: 'x Siła Woli obrony' },
] as const
const activeOf = (spells: readonly Spell[]) => spells.find((spell) => spell.active)
const inactiveOf = (spells: readonly Spell[]) => spells.filter((spell) => !spell.active)
</script>

<template>
  <GamePage v-slot="{ data }" title="Księga Czarów" :query="book">
    <p v-if="!data.isMage" class="muted">Nie możesz używać czarów, ponieważ nie jesteś magiem!</p>
    <PageSection title="Obecnie używane czary">
      <ul>
        <li v-for="kind in KINDS" :key="kind.key">
          {{ kind.active }}:
          <template v-if="activeOf(data[kind.key])">
            <strong>{{ activeOf(data[kind.key])!.name }}</strong> (+{{ formatDecimal(activeOf(data[kind.key])!.power) }} {{ kind.effect }})
            <ActionButton variant="link" :action="deactivate" :input="{ spellId: activeOf(data[kind.key])!.id }">
              Deaktywuj czar
            </ActionButton>
          </template>
          <template v-else>brak</template>
        </li>
      </ul>
    </PageSection>
    <PageSection v-for="kind in KINDS" :key="kind.key" :title="kind.title">
      <p v-if="!inactiveOf(data[kind.key]).length" class="empty">
        Nie masz w księdze {{ data[kind.key].length ? 'innych' : '' }} takich czarów.
      </p>
      <ul v-else>
        <li v-for="spell in inactiveOf(data[kind.key])" :key="spell.id">
          {{ spell.name }} (+{{ formatDecimal(spell.power) }} {{ kind.effect }}, poziom {{ spell.level }})
          <ActionButton variant="link" :action="activate" :input="{ spellId: spell.id }">Aktywuj czar</ActionButton>
        </li>
      </ul>
    </PageSection>
    <PageSection title="Czary użytkowe">
      <p v-if="!data.utility.length" class="empty">Nie masz w księdze takich czarów.</p>
      <template v-else>
        <ul>
          <li v-for="spell in data.utility" :key="spell.id">{{ spell.name }}: {{ spell.effect }}</li>
        </ul>
        <p>Czar kosztuje tyle energii i punktów magii, ile wynosi jego poziom. Nieudany niszczy przedmiot!</p>
        <ActionForm :action="cast" :input="{ spellId, itemId }" submit="Rzuć ten czar">
          <SelectField
            v-model="spellId"
            name="spellId"
            label="Czar"
            placeholder="Wybierz czar"
            :options="data.utility.map((spell) => ({ value: spell.id, label: `${spell.name} (poziom ${spell.level})` }))"
          />
          <SelectField
            v-model="itemId"
            name="itemId"
            label="Przedmiot"
            placeholder="Wybierz przedmiot"
            :options="data.items.map((item) => ({ value: item.id, label: `${item.name} (${item.amount} szt.)` }))"
          />
        </ActionForm>
      </template>
    </PageSection>
    <p>Nowe czary kupisz w <RouterLink to="/magiczna-wieza">Magicznej wieży</RouterLink>.</p>
  </GamePage>
</template>
