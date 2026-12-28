<script setup lang="ts">
import {
  ASTRAL,
  ASTRAL_COMPONENT_KINDS,
  ASTRAL_MACHINE,
  ASTRAL_PLAN_KINDS,
  type AstralKind,
  astralLabel,
  formatNumber,
  isAstralPlanKind,
  type Resource,
} from '@orodlin/shared'
import { ref } from 'vue'
import { useAction, useGameQuery } from '@/lib/query'
import type { Outputs } from '@/lib/trpc'
import {
  ActionButton,
  ActionForm,
  AmountField,
  DataTable,
  GameMeter,
  PageSection,
  ResourceAmount,
} from '@/ui'
import AstralTransfer from './AstralTransfer.vue'
import TribePage from './TribePage.vue'

type Astral = Outputs['tribes']['astral']['overview']
const astral = useGameQuery((api) => api.tribes.astral.overview)
const merge = useAction((api) => api.tribes.astral.merge)
const donate = useAction((api) => api.tribes.astral.donate)
const donatePlan = useAction((api) => api.tribes.astral.donatePlan)
const donateAll = useAction((api) => api.tribes.astral.donateAll)
const give = useAction((api) => api.tribes.astral.give)
const givePlan = useAction((api) => api.tribes.astral.givePlan)
const upgradeSafe = useAction((api) => api.tribes.astral.upgradeSafe)
const energy = ref<number | null>(null)
const buildMachine = useAction((api) => api.tribes.astral.buildMachine, {
  onSuccess: () => (energy.value = null),
})

const planRows = (data: Astral) =>
  ASTRAL_PLAN_KINDS.flatMap((kind) =>
    ASTRAL[kind].names.map((name, tier) => {
      const pieces = data.tribe.pieces.filter((piece) => piece.kind === kind && piece.tier === tier)
      const missing = Array.from({ length: ASTRAL[kind].pieces }, (_, piece) => piece).filter(
        (piece) => !pieces.some((owned) => owned.piece === piece),
      )
      return {
        kind,
        tier,
        name,
        group: ASTRAL[kind].group,
        found: pieces.length,
        needed: ASTRAL[kind].pieces,
        missing: missing.map((piece) => piece + 1).join(', '),
        complete: data.tribe.plans.find((plan) => plan.kind === kind && plan.tier === tier)?.amount ?? 0,
      }
    }),
  )
const componentRows = (data: Astral) =>
  ASTRAL_COMPONENT_KINDS.flatMap((kind) =>
    ASTRAL[kind].names.map((_, tier) => ({
      kind,
      tier,
      name: astralLabel(kind, tier),
      group: ASTRAL[kind].group,
      amount: amountOf(data, kind, tier),
      needed: ASTRAL_MACHINE.components[kind][tier]!,
    })),
  )
const amountOf = (data: Astral, kind: AstralKind, tier: number) =>
  data.tribe.pieces.find((piece) => piece.kind === kind && piece.tier === tier)?.amount ?? 0
const HOARDS = [
  { what: 'pieces', label: 'Przekaż wszystkie fragmenty', name: 'wszystkie swoje fragmenty planów' },
  { what: 'components', label: 'Przekaż wszystkie komponenty', name: 'wszystkie swoje gotowe komponenty' },
  { what: 'plans', label: 'Przekaż wszystkie kompletne plany', name: 'wszystkie swoje kompletne plany' },
] as const
const hasHoard = (data: Astral, what: (typeof HOARDS)[number]['what']) =>
  what === 'plans'
    ? data.mine.plans.length > 0
    : data.mine.pieces.some((piece) => isAstralPlanKind(piece.kind) === (what === 'pieces'))
</script>

<template>
  <TribePage v-slot="{ data }" title="Magazyn astralny" :query="astral">
    <p>
      Witaj w astralnym skarbcu klanu. Tutaj są składowane mapy, plany oraz przepisy astralne należące do klanu,
      niezbędne do stworzenia astralnej machiny. Każdy członek klanu może ofiarować klanowi jakiś komponent astralny,
      ale tylko przywódca lub osoba upoważniona przez niego może darować dany komponent innym graczom.
    </p>
    <PageSection title="Mapy, plany, przepisy i wzory">
      <DataTable
        label="Mapy, plany, przepisy i wzory"
        :columns="[
          { key: 'name', label: 'Nazwa', sortable: true },
          { key: 'group', label: 'Rodzaj', sortable: true },
          { key: 'found', label: 'Fragmenty', numeric: true, sortable: true },
          { key: 'missing', label: 'Brakujące numery' },
          { key: 'complete', label: 'Kompletne', numeric: true, sortable: true },
          ...(data.canManage ? [{ key: 'merge', label: '' }] : []),
        ]"
        :rows="planRows(data)"
        :row-key="(row) => `${row.kind}${row.tier}`"
      >
        <template #found="{ row }">{{ row.found }} / {{ row.needed }}</template>
        <template #merge="{ row }">
          <ActionButton v-if="row.found === row.needed" variant="small" :action="merge" :input="{ kind: row.kind, tier: row.tier }">
            Połącz
          </ActionButton>
        </template>
      </DataTable>
    </PageSection>
    <PageSection title="Komponenty">
      <DataTable
        label="Komponenty"
        :columns="[
          { key: 'name', label: 'Nazwa', sortable: true },
          { key: 'group', label: 'Rodzaj', sortable: true },
          { key: 'amount', label: 'Ilość', numeric: true, sortable: true },
          { key: 'needed', label: 'Potrzeba do machiny', numeric: true, sortable: true },
        ]"
        :rows="componentRows(data)"
        :row-key="(row) => `${row.kind}${row.tier}`"
      />
    </PageSection>
    <div class="columns">
      <PageSection title="Dotuj klan">
        <AstralTransfer :owned="data.mine" :piece-action="donate" :plan-action="donatePlan" submit="Dotuj" />
        <div class="actions">
          <template v-for="hoard in HOARDS" :key="hoard.what">
            <ActionButton
              v-if="hasHoard(data, hoard.what)"
              variant="quiet small"
              :action="donateAll"
              :input="{ what: hoard.what }"
              :confirm="`Przekazać klanowi ${hoard.name}?`"
            >
              {{ hoard.label }}
            </ActionButton>
          </template>
        </div>
      </PageSection>
      <PageSection v-if="data.canManage" title="Daj przedmiot graczowi">
        <AstralTransfer :owned="data.tribe" :piece-action="give" :plan-action="givePlan" submit="Przekaż" to-player />
      </PageSection>
    </div>
    <PageSection title="Sejf na astralne komponenty">
      <p>Im lepszy sejf, tym trudniej go okraść. Poziom zabezpieczeń: <strong>{{ data.safe.level }}</strong> z 3.</p>
      <template v-if="data.canManage && data.safe.next">
        <p class="actions">
          Koszt rozbudowy na {{ data.safe.level + 1 }}. poziom:
          <ResourceAmount
            v-for="(amount, goods) in data.safe.next"
            :key="goods"
            :resource="goods as Resource | 'gold'"
            :amount="amount"
          />
        </p>
        <ActionButton :action="upgradeSafe" :input="undefined">Rozbuduj sejf</ActionButton>
      </template>
    </PageSection>
    <PageSection title="Budowa astralnej machiny">
      <GameMeter label="Postęp budowy" :value="data.machine.used" :max="ASTRAL_MACHINE.energy" />
      <p>
        Wykonano {{ String(data.machine.percent).replace('.', ',') }}% prac. Na dziś przeznaczono już
        {{ data.machine.directed }} z {{ formatNumber(ASTRAL_MACHINE.dailyEnergy) }} punktów energii; wejdą one do
        machiny przy głównym resecie.
      </p>
      <p v-if="data.machine.obstacle" class="muted">{{ data.machine.obstacle }}</p>
      <ActionForm v-else inline :action="buildMachine" :input="{ energy }" submit="Buduj machinę">
        <AmountField v-model="energy" name="energy" label="Ile energii" :max="Math.max(0, Math.floor(data.energy))" />
      </ActionForm>
    </PageSection>
  </TribePage>
</template>
