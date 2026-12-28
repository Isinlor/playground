<script setup lang="ts">
import { formatNumber } from '@orodlin/shared'
import { ref } from 'vue'
import { useAction } from '@/lib/query'
import type { Inputs, Outputs } from '@/lib/trpc'
import { ActionButton, ActionForm, RichText, TextField } from '@/ui'

type Scene = NonNullable<Outputs['quests']['current']['scene']>
const props = defineProps<{ scene: Scene }>()

const move = useAction((api) => api.quests.move)
const forfeit = useAction((api) => api.quests.forfeit)
const leave = useAction((api) => api.quests.leave)
const answer = ref('')

const step = (chosen: Inputs['quests']['move']['move']) => ({ node: props.scene.node, move: chosen })
const signed = (amount: number) => (amount > 0 ? '+' : '−') + formatNumber(Math.abs(amount))
</script>

<template>
  <article>
    <h2 v-if="scene.heading">{{ scene.heading }}</h2>
    <img v-if="scene.image" class="picture" :src="scene.image.src" :alt="scene.image.alt" />
    <RichText :source="scene.text" class="tale" />
    <ul v-if="scene.changes.length" class="changes" aria-label="Zmiany">
      <li v-for="{ label, amount } in scene.changes" :key="label" :class="amount > 0 ? 'gain' : 'loss'">
        {{ label }} <strong>{{ signed(amount) }}</strong>
      </li>
    </ul>

    <div v-if="scene.type === 'text'" class="actions">
      <ActionButton :action="move" :input="step({ type: 'next' })">Dalej</ActionButton>
    </div>
    <ul v-else-if="scene.type === 'choice'" class="options" aria-label="Co robisz?">
      <li v-for="(option, index) in scene.options" :key="option.label">
        <ActionButton :action="move" :input="step({ type: 'choose', option: index })" variant="quiet">
          <span>
            {{ option.label }}
            <template v-if="option.cost">({{ formatNumber(option.cost) }} sztuk złota)</template>
          </span>
        </ActionButton>
      </li>
    </ul>
    <ActionForm v-else-if="scene.type === 'riddle'" :action="move" :input="step({ type: 'answer', answer })" submit="Wyślij">
      <TextField
        v-model="answer"
        name="move"
        label="Twoja odpowiedź"
        :hint="`Próba ${scene.attempt} z ${scene.attempts}`"
        :maxlength="100"
        autocomplete="off"
      />
    </ActionForm>
    <div v-else-if="scene.type === 'fight'" class="actions">
      <ActionButton :action="move" :input="step({ type: 'fight' })">Walcz</ActionButton>
      <span class="muted">Walka kosztuje 1 punkt energii.</span>
    </div>
    <div v-else class="actions">
      <ActionButton :action="leave">Zakończ przygodę</ActionButton>
    </div>

    <footer v-if="scene.type !== 'end'" class="forfeit">
      <ActionButton
        :action="forfeit"
        variant="quiet small"
        confirm="Jeśli utkniesz, możesz zrezygnować z przygody. Nie wiadomo, jakie zakończenie przewidział na taki wypadek jej autor, a drugi raz może się już nie przydarzyć. Na pewno rezygnujesz?"
      >
        Rezygnuję z przygody
      </ActionButton>
    </footer>
  </article>
</template>

<style scoped>
.picture {
  display: block;
  max-width: 100%;
  max-height: 28rem;
  margin: 0 auto 1rem;
}
.tale {
  max-width: 46rem;
}
.changes,
.options {
  display: grid;
  gap: 0.4rem;
  max-width: 46rem;
  margin: 0 0 1rem;
  padding: 0;
  list-style: none;
}
.changes {
  display: flex;
  flex-wrap: wrap;
  gap: 0.25rem 1.25rem;
}
.gain strong {
  color: var(--ok);
}
.loss strong {
  color: var(--bad);
}
.options :deep(.btn) {
  justify-content: start;
  width: 100%;
  padding-block: 0.45rem;
  font-weight: 400;
  text-align: left;
}
.forfeit {
  margin-top: 1.25rem;
  padding-top: 0.75rem;
  border-top: 1px solid var(--line-soft);
}
</style>
