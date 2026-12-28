import { rng } from '../../../core/rng.ts'
import { defineQuest } from '../dsl.ts'
import { IN_SEWERS } from './defaults.ts'

export const sewerWanderer = defineQuest({
  title: 'Zagubiony wędrowiec',
  defaults: IN_SEWERS,
  start: 'darkness',
  nodes: {
    darkness: {
      type: 'text',
      text: `Trzymasz kurczowo pochodnię, jednak w korytarzu panują tak wielkie ciemności, że płomień oświetla zaledwie kilka najbliższych metrów. Ostrożnie posuwasz się naprzód, wiedząc, że za każdym krokiem może czaić się niebezpieczeństwo. Co chwilę napotykasz spłoszone szczury i inne małe stworzenia, które z piskiem uciekają w głąb labiryntu. Wybierasz z uwagą kolejne korytarze, starając się zapamiętać drogę powrotną. Nagle zauważasz kilka walających się beczek, a obok nich leżący w pozycji embrionalnej szkielet humanoida…`,
      next: 'purse',
    },
    purse: {
      type: 'end',
      text: `– [i]Pewnie zgubił się i zmarł z głodu[/i] – stwierdzasz z niesmakiem. Przełamujesz obrzydzenie i przeszukujesz zwłoki. Znajdujesz małą sakiewkę ze złotem. {Zadowolony|Zadowolona} chowasz znalezisko do plecaka.`,
      effects: (hero) => ({ gold: rng.int(5, 50) * hero.level }),
      goto: 'sewers',
    },
  },
})
