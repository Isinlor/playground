import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

const BRIBE = 2000
const BAIL_PER_LEVEL = 1000
const LOWEST_BAIL = 5000
const JAIL_RESETS = 5

/** Śledztwo po śmierci Proroka (kwiecień 2012). */
export const prophet = defineQuest({
  title: 'Śmierć Proroka',
  defaults: retired('mountains', 33),
  start: 'evening',
  nodes: {
    evening: {
      type: 'text',
      text: `To był zwyczajny wieczór, jakich wiele pod koniec tygodnia, kiedy pracy jest mniej i można poświęcić czas na spacer po górach. {Postanowiłeś|Postanowiłaś} z tego skorzystać i {wybrałeś|wybrałaś} się w Góry Migotliwe. Od kilku dni trąbi się o tej całej śmierci Proroka, {zdecydowałeś|zdecydowałaś} się więc {sam|sama} to sprawdzić i odwiedzić miejsce rzekomego znalezienia jego ciała, szczególnie że nie było ono zupełnie niedostępne, a położone dość blisko szlaku.`,
      next: 'fence',
    },
    fence: {
      type: 'choice',
      text: `Kiedy {dotarłeś|dotarłaś} na miejsce, {zauważyłeś|zauważyłaś}, że rzeczywiście coś musiało się tu wydarzyć. Otoczono je rachitycznym ogrodzeniem, na którym wisiała tabliczka: „Nie wchodzić! Miejsce zbrodni! Wejście na teren będzie uznane za utrudnianie śledztwa i surowo karane!”. Prawdopodobnie nie chciano, żeby jakiekolwiek ślady mogące pomóc w śledztwie zostały zadeptane lub przemieszczone. {Nie zauważyłeś|Nie zauważyłaś} jednak żadnego strażnika, który pilnowałby tego miejsca.`,
      options: [
        {
          label:
            'Bez względu na konsekwencje postanawiasz wejść za ogrodzenie i rozpocząć własne śledztwo, badając poszlaki, które zachowały się po zabraniu stąd ciała. Szczególnie że strażnika ani widu, ani słychu.',
          to: 'search',
        },
        {
          label:
            'Boisz się możliwych sankcji i wracasz tą samą drogą, jakby nigdy Cię tu nie było. A nuż strażnik siedzi w krzakach i tylko czeka, aż ktoś spróbuje złamać zakaz?',
          to: 'goBack',
        },
      ],
    },
    goBack: {
      type: 'end',
      text: `Wracając, {spotkałeś|spotkałaś} kilka osób idących w przeciwnym kierunku. Może jednak należało się rozejrzeć po okolicy? A może, {gdybyś coś znalazł|gdybyś coś znalazła}, trafiłaby się jakaś nagroda? Jednak Twoje wrodzone tchórzostwo… ekhm… rozwaga i ostrożność… nakazały Ci wrócić do miasta i zająć się sprawami, które nie każą władzom krainy zainteresować się Twoją osobą mocniej, niż to konieczne.`,
      effects: { location: 'ardulith' },
      goto: 'city',
    },
    search: {
      type: 'text',
      text: `Będąc już na odgrodzonym terenie, bacznie obserwujesz, czy aby nie pojawia się strażnik. Lustrując dokładnie ziemię pod sobą, starasz się jednocześnie nie zadeptać żadnych śladów. W zasadzie niemal niczego nie widać: ziemia w górach jest mocno zmarznięta i ciężko zostawić w niej jakikolwiek odcisk. Po wygniecionej trawie możesz jedynie domyślać się położenia ciała Proroka, które musiało tutaj leżeć dość długo.`,
      next: 'knife',
    },
    knife: {
      type: 'choice',
      text: `Wtem! {Nadepnąłeś|Nadepnęłaś} na coś twardego, czego w późnowieczornym świetle na pewno {nie zauważyłbyś|nie zauważyłabyś} leżącego na ziemi (właściwie nawet w ziemi: było lekko zagłębione, jakby wgniecione wielką stopą, po której nie zostały jednak ślady). Podnosisz tę rzecz, by obejrzeć ją dokładniej w świetle księżyca. Okazuje się, że to obsydianowy nóż, jeden z tych wielkich, brzydko ociosanych majchrów, jakich używają górskie trolle.`,
      options: [
        {
          label:
            'Chowasz znalezisko za pazuchę i oddalasz się z miejsca poszukiwań tempem cokolwiek zbliżonym do biegu. Już zbyt długo wystawiasz swoje szczęście na próbę.',
          to: 'ambush',
        },
        {
          label:
            'Prowadzisz poszukiwania dalej, w nadziei na znalezienie czegoś, co mogłoby jeszcze bardziej rozjaśnić sytuację.',
          to: 'blade',
        },
      ],
    },
    ambush: {
      type: 'end',
      text: `Biegnąc w dół traktu, {usłyszałeś|usłyszałaś} lekkie stuknięcie, po czym {poczułeś|poczułaś} dość nieprzyjemne pieczenie między łopatkami. Nagle nogi zaplątały Ci się i odmówiły posłuszeństwa. To była ostatnia rzecz, jaką {poczułeś|poczułaś}, nim zgasło światło.`,
      effects: (hero) => ({ hp: -hero.hp }),
      goto: 'mountains',
    },
    blade: {
      type: 'text',
      text: `To dziwne, że {nie usłyszałeś|nie usłyszałaś} kroków za swoimi plecami. Z ferworu poszukiwawczego wybił Cię dopiero dotyk czegoś ostrego i zimnego w okolicach karku. – [i]Spokojnie. Odłóż wszystko, podnieś ręce do góry i powoli się odwróć.[/i] Tak, to miejsce zdecydowanie było pilnowane. Szkoda, że jednak {nie posłuchałeś|nie posłuchałaś} głosu rozsądku.`,
      next: 'guards',
    },
    guards: {
      type: 'choice',
      text: `– [i]Czytać nie umiesz?[/i] – jeden ze strażników wskazał tabliczkę. – [i]Guza szukasz? To teren objęty ścisłą ochroną i nie wolno Ci tu przebywać![/i] – warknął.`,
      options: [
        {
          label:
            'Próbujesz dogadać się ze strażnikami i proponujesz łapówkę: po tysiąc sztuk złota dla każdego z nich.',
          to: 'bribe',
        },
        {
          label:
            'Próbujesz kłamstwa: tłumaczysz, że jesteś ze specjalnego wydziału śledczego i strażnicy muszą pozwolić Ci przeprowadzić tutaj konieczne działania.',
          to: 'dungeon',
        },
      ],
    },
    bribe: {
      type: 'text',
      text: `– [i]No cóż, tysiączek piechotą nie chodzi… To w zasadzie druga pensja…[/i] – zastanawiali się obaj. – [i]Dobra, dawaj. Nikt tu nie chce mieć kłopotów. Ani my, ani Ty chyba tym bardziej. Tylko cicho sza! Niczego tutaj {nie widziałeś|nie widziałaś} i niczego nikomu nie powiesz! A jako zabezpieczenie lepiej zostaw nam swój adres i imię… A teraz znikaj![/i]`,
      next: 'free',
    },
    free: {
      type: 'end',
      text: `Bardzo {zdziwiony|zdziwiona} i nie dowierzając swojemu szczęściu, {zacząłeś|zaczęłaś} biec w dół, nie oglądając się za siebie. Lepiej, żeby strażnicy nie zaczęli się zastanawiać, czy dobrze zrobili…`,
      effects: { gold: -BRIBE },
      goto: 'mountains',
    },
    dungeon: {
      type: 'text',
      text: `– [i]Taak? Specjalna komórka? Tylko że my dostaliśmy od szefa straży wyraźne rozkazy, żeby nie wpuszczać tutaj NIKOGO, bez względu na to, za kogo się poda! Józek, dawaj {go|ją}![/i] – Cios obucha skutecznie Cię ogłuszył. {Obudziłeś|Obudziłaś} się w dość śmierdzącym lochu, za towarzystwo mając kilka szczurów i wiadro na ewentualne potrzeby…

Po kilku chwilach nawoływań do drzwi podszedł strażnik. – [i]Kiedy mnie wypuścicie?[/i] – {zapytałeś|zapytałaś}. – [i]Kiedy przyjdzie na to pora. Ale chyba zdążysz pożałować tego, że {chciałeś|chciałaś} się bawić w wielkiego detektywa. Hehe![/i] – Z tymi słowami odszedł i nikt się już Tobą nie przejmował.`,
      next: 'sentence',
    },
    sentence: {
      type: 'end',
      text: `Po pewnym czasie {dowiedziałeś|dowiedziałaś} się jednak, że nie zdążysz się w lochach nabawić lumbago. Wyjdziesz stąd za ${JAIL_RESETS} resetów z racji niskiej szkodliwości Twojego czynu: {nie zdążyłeś|nie zdążyłaś} niczego zniszczyć, a sztylet zdążono Ci odebrać. Uznano też, że bez Ciebie by go nie znaleziono. A wiedza, jaką masz, pozostanie w Twojej głowie do wykorzystania…`,
      effects: (hero) => ({
        jail: {
          verdict: 'Utrudnianie śledztwa w sprawie Proroka',
          duration: JAIL_RESETS,
          bail: Math.max(LOWEST_BAIL, hero.level * BAIL_PER_LEVEL),
        },
      }),
      goto: 'jail',
    },
  },
})
