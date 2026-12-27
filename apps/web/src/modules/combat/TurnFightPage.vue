<script setup lang="ts">
import { formatDecimal, formatNumber } from '@orodlin/shared'
import { computed, ref } from 'vue'
import { RouterLink } from 'vue-router'
import { useMe } from '@/lib/me'
import { useAction, useGameQuery } from '@/lib/query'
import type { Inputs, Outputs } from '@/lib/trpc'
import {
  ActionButton,
  GameMeter,
  GamePage,
  PageSection,
  RadioField,
  RichText,
  SelectField,
  StatList,
} from '@/ui'
import FightReport from './FightReport.vue'

type Fight = NonNullable<Outputs['combat']['fight']['state']>
type FightAction = Inputs['combat']['fight']['act']['action']

const { me } = useMe()
const fight = useGameQuery((api) => api.combat.fight.state)
const act = useAction((api) => api.combat.fight.act)
const leave = useAction((api) => api.combat.fight.leave)

const chosenTarget = ref<number | null>(null)
const spellId = ref<number | null>(null)
const potionId = ref<number | null>(null)
const quiverId = ref<number | null>(null)
const weaponId = ref<number | null>(null)

const standing = computed(() => fight.data.value?.foes.filter((foe) => foe.hp > 0) ?? [])
/** Wybrany przeciwnik, a gdy padł, pierwszy, który jeszcze stoi. */
const target = computed({
  get: () =>
    standing.value.find((foe) => foe.index === chosenTarget.value)?.index ?? standing.value[0]?.index ?? 0,
  set: (index: number | null) => (chosenTarget.value = index),
})

const ATTACKS = {
  normal: { label: 'Normalny atak', hint: 'statystyki bez zmian' },
  defensive: { label: 'Defensywny atak', hint: '-15% obrażeń, -10% trafienia, +15% obrony, +10% uniku' },
  aggressive: { label: 'Agresywny atak', hint: '+15% obrażeń, +10% trafienia, -15% obrony, -10% uniku' },
  rage: { label: 'Szał bojowy', hint: '+100% obrażeń, brak obrony; 2 punkty akcji' },
} as const
const costOf = (stance: keyof typeof ATTACKS) => (stance === 'rage' ? 2 : 1)

const statsOf = (data: Fight) => [
  { label: 'Runda', value: data.maxRounds === null ? data.round : `${data.round} / ${data.maxRounds}` },
  { label: 'Punkty akcji', value: data.points },
  { label: 'Zmęczenie', value: `${formatDecimal(data.exhaustion)} / ${formatDecimal(data.endurance)}` },
  ...(data.arrows === null ? [] : [{ label: 'Strzał w kołczanie', value: data.arrows }]),
]
/** Akcja z listy rozwijanej: bez wyboru nie ma czego wysłać. */
const choice = (type: 'cast' | 'drink' | 'reload' | 'weapon', id: number | null): { action: FightAction } =>
  type === 'cast'
    ? { action: { type, target: target.value, spellId: id ?? 0 } }
    : type === 'drink'
      ? { action: { type, potionId: id ?? 0 } }
      : { action: { type, itemId: id ?? 0 } }
</script>

<template>
  <GamePage v-slot="{ data }" title="Walka" :query="fight">
    <template v-if="!data">
      <p>Z nikim teraz nie walczysz.</p>
      <p><RouterLink to="/arena">Idź na arenę</RouterLink></p>
    </template>
    <template v-else-if="data.result">
      <FightReport title="Koniec walki" :report="data.log" :summary="data.result.summary" />
      <div class="actions"><ActionButton :action="leave">Dalej</ActionButton></div>
    </template>
    <template v-else>
      <StatList label="Stan walki" :items="statsOf(data)" />
      <PageSection title="Ostatnie ciosy">
        <p v-if="!data.log.length" class="muted">Stoisz naprzeciw wroga. Nikt jeszcze nie zadał ciosu.</p>
        <ul v-else>
          <li v-for="(line, index) in data.log" :key="index"><RichText :source="line" inline /></li>
        </ul>
      </PageSection>
      <PageSection title="Przeciwnicy">
        <ul class="cards">
          <li v-for="foe in data.foes" :key="foe.index" class="card">
            <strong>{{ foe.index + 1 }}. {{ foe.name }}</strong>
            <span class="muted"> poziom {{ foe.level }}</span>
            <GameMeter :label="`Życie: ${foe.index + 1}. ${foe.name}`" :value="foe.hp" :max="foe.maxHp" tone="hp" />
          </li>
        </ul>
        <RadioField
          v-if="standing.length > 1"
          v-model="target"
          label="Atakuj potwora"
          :options="
            standing.map((foe) => ({
              value: foe.index,
              label: `${foe.index + 1}. ${foe.name}, życia: ${formatNumber(foe.hp)}`,
            }))
          "
        />
      </PageSection>
      <PageSection title="Atak">
        <div v-for="stance in data.stances" :key="stance" class="choice">
          <ActionButton
            :action="act"
            :input="{ action: { type: 'attack', target, stance } }"
            :disabled="data.points < costOf(stance)"
          >
            {{ ATTACKS[stance].label }}
          </ActionButton>
          <span class="muted">{{ ATTACKS[stance].hint }}</span>
        </div>
        <div v-if="data.spells.length" class="choice">
          <SelectField
            v-model="spellId"
            label="Atak czarem"
            placeholder="Wybierz czar"
            :options="data.spells.map((spell) => ({ value: spell.id, label: `${spell.name} (moc ${formatDecimal(spell.power)})` }))"
          />
          <ActionButton :action="act" :input="choice('cast', spellId)" :disabled="!spellId">Rzuć czar</ActionButton>
        </div>
      </PageSection>
      <PageSection title="Inne działania">
        <div v-if="data.potions.length" class="choice">
          <SelectField
            v-model="potionId"
            label="Mikstura"
            placeholder="Wybierz miksturę"
            :options="
              data.potions.map((potion) => ({
                value: potion.id,
                label: `${potion.name} (moc ${potion.power}, ilość ${potion.amount})`,
              }))
            "
          />
          <ActionButton variant="quiet" :action="act" :input="choice('drink', potionId)" :disabled="!potionId">
            Wypij miksturę
          </ActionButton>
        </div>
        <div v-if="data.quivers.length" class="choice">
          <SelectField
            v-model="quiverId"
            label="Strzały"
            placeholder="Wybierz strzały"
            :options="
              data.quivers.map((item) => ({
                value: item.id,
                label: `${item.name} (siła ${item.power}, ${item.durability} szt.)`,
              }))
            "
          />
          <ActionButton variant="quiet" :action="act" :input="choice('reload', quiverId)" :disabled="!quiverId">
            Załaduj kołczan
          </ActionButton>
        </div>
        <div v-if="data.weapons.length" class="choice">
          <SelectField
            v-model="weaponId"
            label="Broń z plecaka (zmiana kosztuje 2 punkty akcji)"
            placeholder="Wybierz broń"
            :options="data.weapons.map((item) => ({ value: item.id, label: `${item.name} (siła ${item.power})` }))"
          />
          <ActionButton
            variant="quiet"
            :action="act"
            :input="choice('weapon', weaponId)"
            :disabled="!weaponId || data.points < 2"
          >
            Zmień broń
          </ActionButton>
        </div>
        <div class="choice">
          <ActionButton variant="quiet" :action="act" :input="{ action: { type: 'rest' } }">Odpocznij</ActionButton>
          <span class="muted">-{{ formatDecimal(data.endurance / 10) }} zmęczenia; kończy rundę</span>
        </div>
        <div class="choice">
          <ActionButton variant="danger" :action="act" :input="{ action: { type: 'escape' } }">Uciekaj</ActionButton>
          <span class="muted">kończy rundę, nawet gdy się nie uda</span>
        </div>
      </PageSection>
      <p v-if="me && me.hp <= 0">Ktoś zadał ci śmiertelny cios. Wykonaj dowolny ruch, by zakończyć walkę.</p>
    </template>
  </GamePage>
</template>

<style scoped>
.choice {
  display: flex;
  flex-wrap: wrap;
  gap: 0.5rem 0.75rem;
  align-items: end;
  margin-block: 0.5rem;
}
.choice > .muted {
  align-self: center;
}
</style>
