import { rng } from '../../../core/rng.ts'
import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

/** Zaklęcie wyczerpuje maga: pochłania 100 punktów magii i jeszcze trochę. */
const spellCost = () => 100 + rng.int(1, 50)

export const fireMonuments = defineQuest({
  title: 'Wielki pożar: odbudowa Ekranu',
  defaults: retired('monuments'),
  start: 'workers',
  nodes: {
    workers: {
      type: 'choice',
      text: `W chwilę po wejściu do środka zauważasz niewielką grupkę robotników skrzętnie krzątających się przy wielkim artefakcie, a także kilku magów zawzięcie studiujących jakieś stare księgi.`,
      options: [
        { label: 'Podchodzisz do najbliżej stojącej osoby, by zapytać, co się tu dzieje…', to: 'gnome' },
        {
          label:
            'Z zaciekawieniem przyglądasz się poczynaniom zgromadzonych tu person, nie oddalając się od wejścia.',
          to: 'foreman',
        },
        {
          label:
            'Uznajesz, że nie interesuje Cię całe to zamieszanie, i zmierzasz w sobie tylko znanym kierunku.',
          to: 'walkOut',
        },
      ],
    },
    walkOut: {
      type: 'end',
      text: `Wychodzisz na zatłoczoną ulicę… Na chwilkę jeszcze obracasz głowę, by rzucić okiem na wielką płytę i robotników próbujących przymocować ją do ściany.`,
      goto: 'city',
    },
    gnome: {
      type: 'text',
      text: `Zagadnięty przez Ciebie gnom nie zwraca uwagi na mówiącą do niego osobę, jest zbyt zajęty bazgraniem po jakimś projekcie. Postanawiasz więc zapytać jednego z magów, który akurat wstał, by rozprostować kości.`,
      next: 'busyMage',
    },
    busyMage: {
      type: 'text',
      text: `– [i]Hmmm? Jak to nie wiesz, co się tu dzieje? Przecież od kilku dni staramy się uporządkować to miejsce! Ale Was, zwykłych mieszkańców, pewnie nie interesuje, co się w mieście wyprawia! Hm? Myślisz pewnie, że to tak łatwo odtworzyć Ekran? Nasi najlepsi budowniczowie starają się, jak mogą, by zbudować tak znamienity artefakt, a królewscy magowie nieprzerwanie przygotowują się do Wielkiego Umagicznienia! {Wybacz Pan|Wybacz Pani}, ale jestem zajęty![/i]`,
      next: 'frustrated',
    },
    frustrated: {
      type: 'end',
      text: `{Sfrustrowany|Sfrustrowana}, wychodzisz na ulicę, lecz po Twej głowie krążą myśli związane tylko i wyłącznie z Ekranem. Niestety, nie było Ci dane zostać aż do końca odbudowy.`,
      goto: 'city',
    },
    foreman: {
      type: 'choice',
      text: `Obserwujesz, jak robotnicy próbują zawiesić ogromną płytę przy suficie. Po jakimś czasie zauważa Cię jeden z brygadzistów. – [i]Co waść tu robi? Kolejny robotnik? Czy mag może?[/i]`,
      options: [
        { label: '„Ja? Do roboty przychodzę… Mam się tu stawić.”', to: 'hired' },
        { label: '„Ja tylko przechodzę… Chcę zobaczyć, czym się tutaj zajmujecie.”', to: 'passerBy' },
        {
          label:
            '„Milcz, niemagiczna istoto! Zaprowadź mnie lepiej do nadzorującego grupę magiczną! Ale migiem! Nie chcesz chyba zginąć od mego zaklęcia?”',
          to: 'mage',
        },
      ],
    },
    hired: {
      type: 'text',
      text: `– [i]No i na co czekasz? Hę? Biegnij od razu pod to ustrojstwo i pomóż reszcie wciągnąć je wyżej, żeby dało się przymocować, ale migiem![/i]`,
      next: 'rope',
    },
    rope: {
      type: 'text',
      text: `Brygadzista zagonił Cię do pracy, nie słuchając nawet tego, co mówisz. Po chwili stoisz przed ogromnym ekranem, trzymając w rękach grubą linę… Na znak pociągasz ją, ile tylko sił w ramionach. Po kilkudziesięciu minutach ekran wisi już na miejscu, przymocowany nieznaną Ci techniką.`,
      next: 'wages',
    },
    wages: {
      type: 'end',
      text: `– [i]No, no! {Spisałeś się, młody|Spisałaś się, młoda}![/i] – mówi do Ciebie brygadzista – [i]idź teraz do tamtego typka w śmiesznym fraku, siedzącego przy wyjściu, dostaniesz swoją pensję.[/i]
Bez zastanowienia podchodzisz do dziwnie ubranego człowieka, który z uznaniem klepie Cię po ramieniu i… oddala się.`,
      goto: 'monuments',
    },
    passerBy: {
      type: 'text',
      text: `– [i]A skoro tylko przechodzisz, to może łaskawie wyjdziesz stąd, hę? Nie przeszkadzaj nam! Robota nagli, a jeszcze dziś mamy to ukończyć![/i]`,
      next: 'escorted',
    },
    escorted: {
      type: 'end',
      text: 'Brygadzista odprowadza Cię przed wejście i zamyka za Tobą drzwi.',
      goto: 'city',
    },
    mage: {
      type: 'text',
      text: `– [i]{Wybacz, Panie|Wybacz, Pani}! Tyle tej hołoty się tu kręci, że nie jest człowiek w stanie wszystkiego upilnować! Proszę dołączyć do pozostałych![/i] – brygadzista zrobił uprzejmy ukłon i wskazał resztę magów. Gdy tylko znalazł się za Twoimi plecami, cicho zaklął i wyraził swoje zdanie na temat magików.`,
      next: 'spell',
    },
    spell: {
      type: 'text',
      text: `Siadasz koło magów i zaczynasz studiować zaklęcie. Okazuje się niezwykle trudne… Potrzebuje wielkiej mocy, więc przygotowano cały czar, a właściwie serię przeróżnych czarów rzucanych w odpowiedniej kolejności przez odpowiednie grupy osób. Na końcu najstarszy z magów ma dopełnić dzieła zaklęciem wiążącym. Po niecałej godzinie wszystko jest gotowe… Można zaczynać.`,
      effects: () => ({ mana: -spellCost() }),
      next: 'casting',
    },
    casting: { type: 'test', passes: (hero) => hero.mana > 0, pass: 'cast', fail: 'exhausted' },
    cast: {
      type: 'end',
      text: `Słyszysz, jak kolejne grupy magów wymawiają swe zaklęcia. Nikt Cię tu nie zna, lecz nikt nie zwraca na to uwagi: możesz pomóc w odbudowie Wielkiego Ekranu. Gdy nadchodzi Twoja kolej, rzucasz zaklęcie. Po wyczerpaniu znacznej części mocy kręci Ci się w głowie, lecz wciąż stoisz. Otrząsasz się i podchodzisz do starego maga, który rzecze: – [i]Dobra robota, {bracie|siostro}. Królestwo Orodlinu potrzebuje takich ludzi jak Ty. Teraz odpocznij i zregeneruj swoje siły.[/i]`,
      goto: 'monuments',
    },
    exhausted: {
      type: 'end',
      text: `Trzęsąc się, podchodzisz do ustawiających się magów. W Twoim umyśle kłębią się ciągle te same myśli: „Nie znam się na takiej magii! Nie dam rady!”, lecz jest już za późno. Magowie zaczynają wypowiadać zaklęcia, a gdy nadchodzi Twoja kolej, jąkając się, wypowiadasz powierzoną Ci kwestię… Po chwili robi Ci się duszno, a przed Twymi oczami pojawia się mrok. Osuwasz się na posadzkę, słysząc jakby z oddali głos maga: – [i]Kolejna osoba, która nie podołała wyzwaniu… Odnieście ją do uzdrowiciela![/i]`,
      effects: (hero) => ({ hp: -hero.hp }),
      goto: 'hospital',
    },
  },
})
