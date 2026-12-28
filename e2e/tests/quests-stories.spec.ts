import { eq } from 'drizzle-orm'
import { expect, type PlayerSetup, type Session, test } from '../support/fixtures.ts'
import { finish, follow, hasTaken, inEncounter, lookAround, openQuest, type Step } from '../support/quests.ts'

/** Przejście jednej z dróg zadania: od wejścia na stronę, na której się zaczyna, do zakończenia. */
interface Story {
  name: string
  quest: string
  /** Strona, na której zadanie zaczyna się samo; bez niej zaczyna się w kanałach. */
  from?: string
  setup?: PlayerSetup
  opening: string
  /** Rzuty po rozpoczęciu zadania. */
  rolls?: number[]
  steps: Step[]
  changes?: string[]
  to: string
  after?: (hero: Session) => Promise<void>
}
const NEXT = 'Dalej'

const STORIES: Story[] = [
  {
    name: 'korytarz bez niczego ciekawego',
    quest: 'sewer-corridor',
    opening: 'ciemnym, wąskim korytarzem',
    steps: [[NEXT, 'nie napotykasz niczego interesującego']],
    to: '/kanaly',
  },
  {
    name: 'głaz zabija',
    quest: 'sewer-boulder',
    setup: { hp: 12, gender: 'female' },
    opening: 'masz już dość nudnego przesiadywania',
    steps: [
      [NEXT, 'Szkielety…'],
      [NEXT, 'Zachęcona perspektywą znalezienia skarbu'],
    ],
    changes: ['Punkty życia −12'],
    to: '/uzdrowiciel',
    after: async (hero) => expect((await hero.row()).hp).toBe(0),
  },
  {
    name: 'rozbrojona błyskawica daje doświadczenie zależne od poziomu',
    quest: 'sewer-lightning',
    setup: { level: 9, exp: 0 },
    opening: 'pogmatwanym systemie korytarzy',
    rolls: [4],
    steps: [
      [NEXT, 'natrafiasz na rozwidlenia'],
      [NEXT, 'stertą śmieci i gruzu'],
      [NEXT, 'aktywator błyskawicy'],
      [NEXT, 'Otrzymujesz punkty doświadczenia: 36.'],
    ],
    changes: ['Doświadczenie +36'],
    to: '/kanaly',
    after: async (hero) => expect((await hero.row()).exp).toBe(36),
  },
  {
    name: 'mithril ze szkatułki',
    quest: 'sewer-casket',
    setup: { resources: { mithril: 10 } },
    opening: 'posadzka jest z nieco lepszego materiału',
    rolls: [6],
    steps: [
      [NEXT, 'okute żelazem drzwi'],
      [NEXT, 'mała szkatułka'],
      [NEXT, 'grudki mithrilu'],
    ],
    changes: ['Mithril +6'],
    to: '/kanaly',
    after: async (hero) => expect((await hero.resources()).mithril).toBe(16),
  },
  {
    name: 'sakiewka zagubionego wędrowca',
    quest: 'sewer-wanderer',
    setup: { level: 3, gold: 100 },
    opening: 'szkielet humanoida',
    rolls: [50],
    steps: [[NEXT, 'małą sakiewkę ze złotem']],
    changes: ['Złoto +150'],
    to: '/kanaly',
    after: async (hero) => expect((await hero.row()).gold).toBe(250),
  },
  {
    name: 'uważny bohater rozbraja pułapkę w świątyni',
    quest: 'sewer-shrine',
    setup: { intelligence: 100, agility: 151 },
    opening: 'intuicja podpowiada Ci',
    rolls: [200],
    steps: [
      [NEXT, 'kwasową pułapkę, którą udaje Ci się rozbroić'],
      [NEXT, 'zardzewiały sztylet'],
      [NEXT, 'nie znajdujesz niczego wartego Twojej uwagi'],
    ],
    to: '/kanaly',
  },
  {
    name: 'nieuważny traci połowę życia',
    quest: 'sewer-shrine',
    setup: { intelligence: 100, agility: 150, hp: 15 },
    opening: 'intuicja podpowiada Ci',
    rolls: [200],
    steps: [
      [NEXT, 'zielonkawy obłok'],
      [NEXT, 'Wstajesz ostrożnie'],
    ],
    to: '/kanaly',
    after: async (hero) => expect((await hero.row()).hp).toBe(8),
  },
  {
    name: 'meteoryt w pracowni pod miastem',
    quest: 'sewer-study',
    opening: 'nie skończę jak Gregor',
    rolls: [10],
    steps: [
      [NEXT, 'solidnych drewnianych drzwi'],
      [NEXT, 'opasłe księgi'],
      [NEXT, 'kilka grudek gwiezdnego metalu'],
    ],
    changes: ['Meteoryt +10'],
    to: '/kanaly',
    after: async (hero) => expect((await hero.resources()).meteor).toBe(10),
  },

  {
    name: 'górnik czeka na potwory i ginie',
    quest: 'mine-gas',
    from: '/kopalnia-gorska',
    setup: { location: 'mountains' },
    opening: 'spluwasz na dłonie',
    steps: [
      [NEXT, 'kanapki z jajkiem'],
      ['smród jakichś potworów', 'walące się na Ciebie bloki skalne'],
    ],
    to: '/gory',
    after: async (hero) => expect(await hero.row()).toMatchObject({ hp: 0, location: 'mountains' }),
  },
  {
    name: 'szybki górnik ucieka przed wybuchem',
    quest: 'mine-gas',
    from: '/kopalnia-gorska',
    setup: { location: 'mountains', speed: 41, level: 5, exp: 0, resources: { mithril: 0 } },
    opening: 'spluwasz na dłonie',
    rolls: [40, 77],
    steps: [
      [NEXT, 'kanapki z jajkiem'],
      ['gaz kopalniany', 'ostrzegali Cię w karczmie'],
      [NEXT, 'W ostatnim momencie wybiegasz'],
    ],
    changes: ['Doświadczenie +50', 'Mithril +77'],
    to: '/kopalnia-gorska',
    after: async (hero) => {
      expect((await hero.row()).exp).toBe(50)
      expect((await hero.resources()).mithril).toBe(77)
    },
  },
  {
    name: 'ranny górnik wychodzi z kopalni z mithrilem',
    quest: 'mine-gas',
    from: '/kopalnia-gorska',
    setup: { location: 'mountains', speed: 40, hp: 31, level: 5, exp: 0, resources: { mithril: 0 } },
    opening: 'spluwasz na dłonie',
    rolls: [40, 30, 50],
    steps: [
      [NEXT, 'kanapki z jajkiem'],
      ['gaz kopalniany', 'ostrzegali Cię w karczmie'],
      [NEXT, 'wybuch rzuca Cię na ścianę'],
      [NEXT, 'Mimo odniesionych obrażeń'],
    ],
    changes: ['Doświadczenie +25', 'Mithril +50'],
    to: '/kopalnia-gorska',
    after: async (hero) => expect(await hero.row()).toMatchObject({ hp: 1, exp: 25 }),
  },
  {
    name: 'wybuch zabija powolnego górnika',
    quest: 'mine-gas',
    from: '/kopalnia-gorska',
    setup: { location: 'mountains', speed: 1, hp: 30 },
    opening: 'spluwasz na dłonie',
    rolls: [1, 200],
    steps: [
      [NEXT, 'kanapki z jajkiem'],
      ['gaz kopalniany', 'ostrzegali Cię w karczmie'],
      [NEXT, 'wybuch rzuca Cię na ścianę'],
      [NEXT, 'szelest szat Pustelnika'],
    ],
    to: '/gory',
    after: async (hero) => expect((await hero.row()).hp).toBe(0),
  },

  {
    name: 'chorobę można odespać',
    quest: 'stomach-fever',
    from: '/miasto',
    setup: { energy: 25 },
    opening: 'silny ból odzywa się w okolicach',
    steps: [
      [NEXT, 'straszliwy skurcz'],
      ['Udajesz się do domu', 'katorżnicza tułaczka'],
    ],
    changes: ['Energia −10'],
    to: '/domy',
    after: async (hero) => expect((await hero.row()).energy).toBe(15),
  },
  {
    name: 'lekarz każe sobie płacić',
    quest: 'stomach-fever',
    from: '/miasto',
    setup: { level: 2, gold: 5000 },
    opening: 'silny ból odzywa się w okolicach',
    steps: [
      [NEXT, 'straszliwy skurcz'],
      ['Kierujesz swe kroki do szpitala', 'siwiejący gnom'],
      [NEXT, 'Żołądkowa febra'],
      [NEXT, 'płacisz tyle złota: 2 000.'],
    ],
    changes: ['Złoto −2 000'],
    to: '/domy',
    after: async (hero) => expect((await hero.row()).gold).toBe(3000),
  },
  {
    name: 'lekarz leczy też na kredyt',
    quest: 'stomach-fever',
    from: '/miasto',
    setup: { level: 2, gold: 700 },
    opening: 'silny ból odzywa się w okolicach',
    steps: [
      [NEXT, 'straszliwy skurcz'],
      ['Kierujesz swe kroki do szpitala', 'siwiejący gnom'],
      [NEXT, 'Żołądkowa febra'],
      [NEXT, 'płacisz tyle złota: 2 000.'],
    ],
    to: '/domy',
    after: async (hero) => expect((await hero.row()).gold).toBe(-1300),
  },
  {
    name: 'gorzałka kończy się w przytułku',
    quest: 'stomach-fever',
    from: '/miasto',
    setup: { energy: 20, gold: 101, gender: 'female' },
    opening: 'silny ból odzywa się w okolicach',
    steps: [
      [NEXT, 'straszliwy skurcz'],
      ['Idziesz do tawerny', 'kieliszek siwuchy'],
      [NEXT, 'Mocne ręce Barnaby'],
      [NEXT, 'co uważałaś za łóżko'],
    ],
    changes: ['Energia −30', 'Złoto −50'],
    to: '/przytulek',
    after: async (hero) => expect(await hero.row()).toMatchObject({ energy: -10, gold: 51 }),
  },

  {
    name: 'królewski wysłannik',
    quest: 'royal-envoy',
    from: '/notatnik',
    opening: 'głos królewskiego wysłannika',
    steps: [[NEXT, 'Musi być nas więcej!']],
    to: '/zmiany',
  },
  {
    name: 'z dziury w murze na ulicę',
    quest: 'crumbling-wall',
    from: '/notatnik',
    opening: 'kufel grzańca',
    steps: [
      [NEXT, 'blade światło'],
      ['Wyjdź na ulicę', '„Chrzanić to”'],
    ],
    to: '/miasto',
  },
  {
    name: 'z dziury w murze do pracowni alchemicznej',
    quest: 'crumbling-wall',
    from: '/notatnik',
    opening: 'kufel grzańca',
    steps: [
      [NEXT, 'blade światło'],
      ['Sprawdź źródło światła', 'sunąć na kolanach'],
    ],
    to: '/alchemia',
  },
  {
    name: 'ulotka wyrzucona',
    quest: 'beauty-contest',
    from: '/miasto',
    opening: 'Gobliński w 3 tygodnie!',
    steps: [
      [NEXT, 'Konkurs na Miss i Mistera'],
      ['Odrzucasz ulotkę precz', 'wciskacze ulotek'],
    ],
    to: '/tawerna',
  },
  {
    name: 'kandydat na Mistera',
    quest: 'beauty-contest',
    from: '/miasto',
    opening: 'Gobliński w 3 tygodnie!',
    steps: [
      [NEXT, 'Konkurs na Miss i Mistera'],
      ['Uważasz się za mężczyznę', 'Widzisz tę klatę?'],
    ],
    to: '/wladze',
  },
  {
    name: 'kandydatka na Miss',
    quest: 'beauty-contest',
    from: '/miasto',
    opening: 'Gobliński w 3 tygodnie!',
    steps: [
      [NEXT, 'Konkurs na Miss i Mistera'],
      ['Uważasz się za kobietę', 'Witaj, kochana Oksio!'],
    ],
    to: '/wladze',
  },

  {
    name: 'kto pożar omija, ten czyta plotki',
    quest: 'adventurers-hall',
    from: '/miasto',
    opening: 'A było to tak…',
    steps: [
      [NEXT, 'zapach spalenizny'],
      ['„To nie moja sprawa”', 'nie słyszysz nawoływań o pomoc'],
    ],
    to: '/plotki',
  },
  {
    name: 'rezygnacja przed płonącym budynkiem',
    quest: 'adventurers-hall',
    from: '/miasto',
    opening: 'A było to tak…',
    steps: [
      [NEXT, 'zapach spalenizny'],
      ['Szukasz osoby kierującej', 'musisz poszukać w środku'],
      ['Rezygnujesz', 'nie słyszysz nawoływań o pomoc'],
    ],
    to: '/plotki',
  },
  {
    name: 'gaszenie sali Awanturników',
    quest: 'adventurers-hall',
    from: '/miasto',
    opening: 'A było to tak…',
    steps: [
      [NEXT, 'zapach spalenizny'],
      ['Szukasz osoby kierującej', 'musisz poszukać w środku'],
      ['Wchodzisz do środka', 'dymu, który gryzie w oczy'],
      [NEXT, 'Wielka Księga Awanturników doszczętnie spłonęła'],
      [NEXT, 'odstawiasz wiadro'],
    ],
    to: '/plotki',
  },

  {
    name: 'ostrożny wędrowiec wraca do Agarakar',
    quest: 'prophet',
    from: '/gory',
    setup: { location: 'mountains' },
    opening: 'śmierci Proroka',
    steps: [
      [NEXT, 'Nie wchodzić! Miejsce zbrodni!'],
      ['Boisz się możliwych sankcji', 'wrodzone tchórzostwo'],
    ],
    to: '/miasto',
    after: async (hero) => expect((await hero.row()).location).toBe('ardulith'),
  },
  {
    name: 'znalazca noża ginie w zasadzce',
    quest: 'prophet',
    from: '/gory',
    setup: { location: 'mountains' },
    opening: 'śmierci Proroka',
    steps: [
      [NEXT, 'Nie wchodzić! Miejsce zbrodni!'],
      ['Bez względu na konsekwencje', 'domyślać się położenia ciała'],
      [NEXT, 'obsydianowy nóż'],
      ['Chowasz znalezisko za pazuchę', 'nim zgasło światło'],
    ],
    to: '/gory',
    after: async (hero) => expect((await hero.row()).hp).toBe(0),
  },
  {
    name: 'łapówka dla strażników',
    quest: 'prophet',
    from: '/gory',
    setup: { location: 'mountains', gold: 2500 },
    opening: 'śmierci Proroka',
    steps: [
      [NEXT, 'Nie wchodzić! Miejsce zbrodni!'],
      ['Bez względu na konsekwencje', 'domyślać się położenia ciała'],
      [NEXT, 'obsydianowy nóż'],
      ['Prowadzisz poszukiwania dalej', 'podnieś ręce do góry'],
      [NEXT, 'Czytać nie umiesz?'],
      ['proponujesz łapówkę', 'tysiączek piechotą nie chodzi'],
      [NEXT, 'Lepiej, żeby strażnicy nie zaczęli się zastanawiać'],
    ],
    to: '/gory',
    after: async (hero) => expect(await hero.row()).toMatchObject({ gold: 500, location: 'mountains' }),
  },

  {
    name: 'obojętność na plotki o statkach',
    quest: 'missing-ships-sailor',
    from: '/miasto',
    opening: 'dopadły Cię szepty',
    steps: [
      [NEXT, 'Zastanawiasz się, co zrobić'],
      ['Nie zwracasz uwagi', 'miejski gwar i ścisk'],
    ],
    to: '/miasto',
  },
  {
    name: 'opowieść ocalałego z „Celestynki”',
    quest: 'missing-ships-sailor',
    from: '/miasto',
    opening: 'dopadły Cię szepty',
    steps: [
      [NEXT, 'Zastanawiasz się, co zrobić'],
      ['Z ciekawością przystajesz', 'Snorri Vyyrdsen'],
      [NEXT, 'pokręcić się jeszcze po okolicy'],
    ],
    to: '/plotki',
  },
  {
    name: 'żebrak odprawiony z kwitkiem',
    quest: 'missing-ships-beggar',
    from: '/miasto',
    opening: 'dzielnicy portowej',
    steps: [
      [NEXT, 'Rzuć trochę grosza'],
      ['Zejdź mi z drogi', 'podchodzi do kogoś innego'],
    ],
    to: '/wiesci',
  },
  {
    name: 'pusta sakiewka zniechęca żebraka',
    quest: 'missing-ships-beggar',
    from: '/miasto',
    setup: { gold: 0 },
    opening: 'dzielnicy portowej',
    steps: [
      [NEXT, 'Rzuć trochę grosza'],
      ['Wręczasz mu 1 sztukę złota', 'nie masz grosza przy sobie'],
    ],
    to: '/wiesci',
  },
  {
    name: 'moneta bez opowieści',
    quest: 'missing-ships-beggar',
    from: '/miasto',
    setup: { gold: 1 },
    opening: 'dzielnicy portowej',
    steps: [
      [NEXT, 'Rzuć trochę grosza'],
      ['Wręczasz mu 1 sztukę złota', 'opowiem Ci pewną historię'],
      ['Nie mam na to czasu', 'podchodzi do kogoś innego'],
    ],
    to: '/wiesci',
    after: async (hero) => expect((await hero.row()).gold).toBe(0),
  },
  {
    name: 'opowieść żebraka z „Lewiatana”',
    quest: 'missing-ships-beggar',
    from: '/miasto',
    setup: { gold: 10, gender: 'female' },
    opening: 'dzielnicy portowej',
    steps: [
      [NEXT, 'Dobra pani!'],
      ['Wręczasz mu 1 sztukę złota', 'opowiem Ci pewną historię'],
      ['Zamieniam się w słuch', 'duma królewskiej floty'],
      [NEXT, 'Armand de Vigorr'],
      [NEXT, 'Nowa technika abordażu'],
      [NEXT, 'powróciłaś do swoich obowiązków'],
    ],
    to: '/plotki',
    after: async (hero) => expect((await hero.row()).gold).toBe(9),
  },

  {
    name: 'noc w ogniu',
    quest: 'fire-city',
    from: '/wiesci',
    opening: 'Budzi Cię dziwny, ostry zapach',
    steps: [
      [NEXT, 'panuje chaos'],
      [NEXT, 'przepowiedniach Lucjanny'],
    ],
    to: '/wiesci',
  },
  {
    name: 'płonące targowisko',
    quest: 'fire-market',
    from: '/targowisko',
    opening: 'płonie szereg straganów',
    steps: [
      [NEXT, 'to była napaść'],
      [NEXT, 'co z Twoim straganem'],
    ],
    to: '/targowisko',
  },
  {
    name: 'zgliszcza składu bez pytań',
    quest: 'fire-warehouse',
    from: '/krolewski-sklad',
    opening: 'obraz niesamowitego zniszczenia',
    steps: [
      [NEXT, 'Wszystko stracone'],
      [NEXT, 'zastanawiasz, co dalej zrobić'],
      ['nie masz co tutaj robić', 'Odwracasz się na pięcie'],
    ],
    to: '/miasto',
  },
  {
    name: 'opowieść gnoma ze składu',
    quest: 'fire-warehouse',
    from: '/krolewski-sklad',
    opening: 'obraz niesamowitego zniszczenia',
    steps: [
      [NEXT, 'Wszystko stracone'],
      [NEXT, 'zastanawiasz, co dalej zrobić'],
      ['Pytasz gnoma', 'zorganizowana akcja'],
      [NEXT, 'Pocieszasz nieco gnoma'],
    ],
    to: '/miasto',
  },
  {
    name: 'heroldowie ogłaszają zmiany',
    quest: 'fire-heralds',
    from: '/wiesci',
    opening: 'tylko wybiło południe',
    steps: [
      [NEXT, 'kolejny papirus'],
      [NEXT, 'na wpół zgniła rzepa'],
      [NEXT, 'odczytać po zachodzie słońca'],
      [NEXT, 'wszedł na piwo'],
      [NEXT, 'Władca Solostran odchodzi'],
    ],
    to: '/wiesci',
  },
  {
    name: 'obwieszczenie Rady Lordów',
    quest: 'fire-decree',
    from: '/wiesci',
    opening: 'dźwięki trąbek',
    steps: [
      [NEXT, 'wyznacza się nagrodę'],
      [NEXT, 'herold ruszył w kierunku zamku'],
    ],
    to: '/wiesci',
  },
  {
    name: 'odbudowa Ekranu: rozmowa z magiem',
    quest: 'fire-monuments',
    from: '/posagi',
    opening: 'grupkę robotników',
    steps: [
      ['Podchodzisz do najbliżej stojącej osoby', 'zbyt zajęty bazgraniem'],
      [NEXT, 'Wielkiego Umagicznienia'],
      [NEXT, 'Sfrustrowany, wychodzisz na ulicę'],
    ],
    to: '/miasto',
  },
  {
    name: 'odbudowa Ekranu: wyjście bez słowa',
    quest: 'fire-monuments',
    from: '/posagi',
    opening: 'grupkę robotników',
    steps: [['nie interesuje Cię całe to zamieszanie', 'Wychodzisz na zatłoczoną ulicę']],
    to: '/miasto',
  },
  {
    name: 'odbudowa Ekranu: robotnik',
    quest: 'fire-monuments',
    from: '/posagi',
    opening: 'grupkę robotników',
    steps: [
      ['Z zaciekawieniem przyglądasz się', 'Co waść tu robi?'],
      ['Do roboty przychodzę', 'No i na co czekasz?'],
      [NEXT, 'trzymając w rękach grubą linę'],
      [NEXT, 'dostaniesz swoją pensję'],
    ],
    to: '/posagi',
  },
  {
    name: 'odbudowa Ekranu: przechodzień',
    quest: 'fire-monuments',
    from: '/posagi',
    opening: 'grupkę robotników',
    steps: [
      ['Z zaciekawieniem przyglądasz się', 'Co waść tu robi?'],
      ['Ja tylko przechodzę', 'Nie przeszkadzaj nam!'],
      [NEXT, 'zamyka za Tobą drzwi'],
    ],
    to: '/miasto',
  },
  {
    name: 'odbudowa Ekranu: potężny mag',
    quest: 'fire-monuments',
    from: '/posagi',
    setup: { class: 'mage', mana: 151, gender: 'female' },
    opening: 'grupkę robotników',
    rolls: [50],
    steps: [
      ['Z zaciekawieniem przyglądasz się', 'Co waść tu robi?'],
      ['Milcz, niemagiczna istoto!', 'Wybacz, Pani!'],
      [NEXT, 'studiować zaklęcie'],
      [NEXT, 'Dobra robota, siostro'],
    ],
    to: '/posagi',
    after: async (hero) => expect(await hero.row()).toMatchObject({ mana: 1 }),
  },
  {
    name: 'odbudowa Ekranu: komu brakło mocy',
    quest: 'fire-monuments',
    from: '/posagi',
    setup: { class: 'mage', mana: 101 },
    opening: 'grupkę robotników',
    rolls: [1],
    steps: [
      ['Z zaciekawieniem przyglądasz się', 'Co waść tu robi?'],
      ['Milcz, niemagiczna istoto!', 'Wybacz, Panie!'],
      [NEXT, 'studiować zaklęcie'],
      [NEXT, 'nie podołała wyzwaniu'],
    ],
    to: '/uzdrowiciel',
    after: async (hero) => expect(await hero.row()).toMatchObject({ mana: 0, hp: 0 }),
  },
  {
    name: 'nadpalona Sala audiencyjna: ciche wyjście',
    quest: 'fire-audience-hall',
    from: '/wladze',
    opening: 'zniszczone zdobienia',
    steps: [
      [NEXT, 'opartego o jedną z kolumn elfa'],
      ['nie będziesz przeszkadzać', 'przenikliwym wzrokiem elfa'],
    ],
    to: '/miasto',
  },
  {
    name: 'nadpalona Sala audiencyjna: dość utyskiwania',
    quest: 'fire-audience-hall',
    from: '/wladze',
    setup: { gender: 'female' },
    opening: 'zniszczone zdobienia',
    steps: [
      [NEXT, 'opartego o jedną z kolumn elfa'],
      ['Postanawiasz podejść do elfa', 'zamyka swoją ciężką księgę'],
      [NEXT, 'Z choinki się urwałaś?'],
      [NEXT, 'zbulwersowany'],
      ['Masz dość utyskiwania', 'rzeźby Lażeleta Słeje'],
    ],
    to: '/miasto',
  },
  {
    name: 'nadpalona Sala audiencyjna: znawca sztuki',
    quest: 'fire-audience-hall',
    from: '/wladze',
    opening: 'zniszczone zdobienia',
    steps: [
      [NEXT, 'opartego o jedną z kolumn elfa'],
      ['Postanawiasz podejść do elfa', 'zamyka swoją ciężką księgę'],
      [NEXT, 'Z choinki się urwałeś?'],
      [NEXT, 'zbulwersowany'],
      ['Robisz oburzoną minę', 'Sam Pan widzi!'],
      [NEXT, 'długi pergamin'],
    ],
    to: '/wladze',
  },
  ...(
    [
      ['fire-audience-notice', '/wladze', '/wladze', 'wszystkie audiencje zostają odwołane'],
      ['fire-monuments-notice', '/posagi', '/posagi', 'kawałków szkliwa'],
      ['fire-jail-notice', '/lochy', '/lochy', 'Wszyscy przestępcy uciekli'],
      ['fire-library-notice', '/biblioteka', '/biblioteka', 'bastion kultury'],
      ['fire-temple-notice', '/swiatynia', '/swiatynia', 'Pożar, jaki zapanował w mieście'],
    ] as const
  ).map(([quest, to, from, opening]) => ({
    name: `obwieszczenie ${to}`,
    quest,
    from,
    opening,
    steps: [],
    to,
  })),

  ...(
    [
      ['Tak!”, po czym otwierasz prezent', 'pakunek okryty płachtą', ['Adamantium +200'], [6, 200]],
      ['Bez słowa odkładasz pismo', 'nie zawierała absolutnie nic', [], []],
      ['Nie!” – rzucasz z przekorą', 'brudną bryłkę węgla', ['Bryły węgla +1'], []],
    ] as const
  ).map(([answer, ending, changes, rolls]) => ({
    name: `Śniedziad: ${ending}`,
    quest: 'sniedziad',
    from: '/notatnik',
    setup: { level: 2 },
    opening: 'tajemnicza istota przemierza całą krainę',
    rolls: [...rolls],
    steps: [
      [NEXT, 'Ho! Ho! Ho!'],
      [NEXT, 'postanowiłem rozesłać Wam skromne upominki'],
      [NEXT, 'tego roku grzeczny?'],
      [answer, ending],
    ] as Step[],
    changes: [...changes],
    to: '/wiesci',
  })),
]

for (const story of STORIES) {
  test(`${story.quest}: ${story.name}`, async ({ game }) => {
    const { quest, from, setup, opening, rolls = [], steps, changes = [], to } = story
    await openQuest(game, quest, { day: null })
    const hero = await game.play({ ...setup, quests: [quest] })
    if (from) await hero.goto(from)
    else {
      // Liczba logowań dzieli się przez wylosowaną piątkę, a szczęście jest pełne: 500 na 500.
      await hero.set({ logins: 30 })
      await hero.goto('/kanaly')
      await hero.roll(5, 500, 100)
      await hero.page.getByRole('button', { name: 'Tak, zwiedzaj kanały' }).click()
    }
    await expect(hero.page).toHaveURL('/zadanie')
    await expect(hero.page.getByRole('article')).toContainText(opening)
    await hero.roll(...rolls)
    await follow(hero, steps)
    const summary = hero.page.getByRole('list', { name: 'Zmiany' })
    for (const change of changes) await expect(summary).toContainText(change)
    expect(await hasTaken(game, hero, quest)).toBe(true)
    await finish(hero, to)
    expect(await inEncounter(game, hero)).toBe(false)
    await story.after?.(hero)
    // Kto ma zadanie za sobą, więcej go nie spotka.
    if (from) await hero.goto(from)
    else expect(await lookAround(game, hero, 'sewers')).toBeNull()
    await expect(hero.page).toHaveURL(from ?? to)
  })
}

test('prophet: strażnicy wezmą łapówkę na kredyt, a przed lochami nie ratuje nawet rezygnacja', async ({
  game,
}) => {
  await openQuest(game, 'prophet')
  const caught: Step[] = [
    [NEXT, 'Nie wchodzić! Miejsce zbrodni!'],
    ['Bez względu na konsekwencje', 'domyślać się położenia ciała'],
    [NEXT, 'obsydianowy nóż'],
    ['Prowadzisz poszukiwania dalej', 'podnieś ręce do góry'],
    [NEXT, 'Czytać nie umiesz?'],
  ]
  const setup: PlayerSetup = { quests: ['prophet'], location: 'mountains', level: 7, gold: 1999 }
  const debtor = await game.play(setup)
  await debtor.goto('/gory')
  await follow(debtor, [
    ...caught,
    ['proponujesz łapówkę', 'tysiączek piechotą nie chodzi'],
    [NEXT, 'Lepiej, żeby strażnicy nie zaczęli się zastanawiać'],
  ])
  expect((await debtor.row()).gold).toBe(-1)

  const liar = await game.play(setup)
  await liar.goto('/gory')
  await follow(liar, [...caught, ['Próbujesz kłamstwa', 'Kiedy mnie wypuścicie?']])
  expect((await liar.row()).location).toBe('mountains')
  await liar.page.getByRole('button', { name: 'Rezygnuję z przygody' }).click()
  await liar.page.getByRole('button', { name: 'Potwierdź' }).click()
  await expect(liar.page.getByRole('article')).toContainText('Wyjdziesz stąd za 5 resetów')
  const { jailSentences } = game.schema
  const [sentence] = await game.db.select().from(jailSentences).where(eq(jailSentences.playerId, liar.id))
  expect(sentence).toMatchObject({
    verdict: 'Utrudnianie śledztwa w sprawie Proroka',
    duration: 5,
    bail: 7000,
    returnTo: 'ardulith',
  })
  expect((await liar.row()).location).toBe('jail')
  await finish(liar, '/lochy')
})
