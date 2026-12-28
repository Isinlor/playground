import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

export const fireMarket = defineQuest({
  title: 'Wielki pożar: targowisko',
  defaults: retired('market'),
  start: 'stalls',
  nodes: {
    stalls: {
      type: 'text',
      image: { src: '/images/quests/fabular_events/burning.jpg', alt: 'Płonące stragany' },
      text: `Z przerażeniem obserwujesz, jak płonie szereg straganów. Jednego dnia dobytek życia wielu mieszkańców Orodlinu przestał istnieć. Widzisz szlochających kupców, którzy nadal nie mogą uwierzyć w to, co się stało. Kilku bardziej rozgarniętych pachołków stara się jeszcze uratować, co się da. Na miejsce przybyła także Gwardia Królewska, by rozpocząć szybkie dochodzenie i zapobiec plądrowaniu przez szabrowników. Jakiś zdenerwowany krasnolud drze się na sierżanta, dowódcę oddziału…`,
      next: 'witness',
    },
    witness: {
      type: 'text',
      text: `– [i]Panie, to była napaść. To jacyś spiskowcy. Czarni, zamaskowani, atletyczni, poruszający się cicho jak koty. To były demony[/i] – krzyczy niczym w amoku, opluwając cierpliwie słuchającego żołnierza. – [i]Nie chcieli łapówki, niczego nie zabierali, po prostu palili… A potem uciekli, bogowie raczą wiedzieć gdzie…[/i]`,
      next: 'ownStall',
    },
    ownStall: {
      type: 'end',
      text: 'Tobie to wystarczyło. Biegniesz w panice zobaczyć, co z Twoim straganem…',
      goto: 'market',
    },
  },
})
