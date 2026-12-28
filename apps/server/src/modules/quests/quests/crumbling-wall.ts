import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

/** Początek opowieści o kamieniu filozoficznym. */
export const crumblingWall = defineQuest({
  title: 'Światło za murem',
  defaults: retired('anywhere'),
  start: 'fall',
  nodes: {
    fall: {
      type: 'text',
      text: `W chłodną i ciemną noc jedyną pociechą był kufel grzańca, a zaraz po nim ciepłe łóżko lub towarzystwo drugiej osoby. By jednak dotrzeć do swojego (lub czyjegoś) łóżka, należało zazwyczaj przejść spory dystans, który dla osób upojonych trunkami bywał nie lada wyzwaniem. Idąc więc dzielnie ulicą w stanie mniejszego lub większego upojenia, nasz przechodzień zawędrował w końcu na rynek, nieopodal dzielnicy mieszkalnej, i leniwie wsparł się o stary mur dla chwili wytchnienia.

Mur niespodziewanie ukruszył się pod tym naporem, a jego kamienie wpadły w niebezpiecznie ciemne wnętrze, ciągnąc z sobą także naszego zaskoczonego, upojonego przechodnia. Po chwili spadania uderzył o podłoże, tracąc na jakiś czas świadomość.

Gdy raczył się zbudzić, już nieco trzeźwy i obolały bardziej od upadku niźli kaca, rozejrzał się po swoim otoczeniu. Niewielka dziura, przez którą wpadł, była widoczna w dziwnym półmroku pomieszczenia i na upartego dałoby się wspiąć i spróbować szczęścia, by uciec z tego ciemnego padołu. Pachniało tu stęchlizną oraz czymś niebezpiecznym, strach więc było zostawać dłużej…`,
      next: 'glow',
    },
    glow: {
      type: 'choice',
      text: `Jednak kawałek dalej, gdzieś za ciemnym zakrętem, nasz nieszczęsny przechodzień spostrzegł blade światło. Cisza nie wskazywała na obecność innych osób, a jednak coś się tam tliło. Teraz pytanie: czy skoro już tu wpadł, to pójdzie sprawdzić źródło światła, czy też wygramoli się znów na ulicę, by powrócić do nudnego spaceru do domu?`,
      options: [
        { label: 'Wyjdź na ulicę', to: 'street' },
        { label: 'Sprawdź źródło światła', to: 'light' },
      ],
    },
    street: {
      type: 'end',
      text: `„Chrzanić to”, zabrzmiało cicho w głowie przechodnia, który ostrożnie wspiął się po murze, tu na dole stabilniejszym niż na ulicy. Po długiej chwili niebezpiecznej wspinaczki wyszedł z dziury, by przywitać poranne słońce. Odetchnął miejskim powietrzem i dzielnie ruszył do domu, by po chwili wtopić się w narastający tłum innych przechodniów.`,
      goto: 'city',
    },
    light: {
      type: 'end',
      text: `Przechodzień stwierdził, że gramoląc się w tajemniczą dziurę, nie ryzykuje wiele bardziej niż powrotem do domu i wystawieniem się na wyrzuty swojej drugiej połówki. Zaciekawiony światłem, począł sunąć na kolanach w stronę wejścia…`,
      goto: 'alchemy',
    },
  },
})
