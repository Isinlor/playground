import type { Player } from '../../../core/schema.ts'
import { type ChoiceNode, defineQuest, type EndNode, type Quest } from '../dsl.ts'

/** Tyle logowań uchodzi za „pierwsze kroki”: do tej pory gra przypomina o poradniku. */
const TEASED_LOGINS = 30
/** Kto zalogował się nie więcej razy, tego poradnik wita sam. */
const GREETED_LOGINS = 5

const RULES = 'I. Zasady gry'
const CHARACTER = 'II. Tworzenie postaci'
const INTERFACE = 'III. Interfejs gry'
const MORE = 'IV. Więcej informacji'

const gate: EndNode = {
  type: 'end',
  text: `Przed sobą widzisz wielkie, żeliwne wrota osadzone w kamiennym murze. Nie zatrzymujesz się, przekraczasz próg miasta. Oczy ciekawskich mieszkańców podążają za Tobą, lecz gdy na nich spojrzysz, odwracają wzrok. Kroczysz dalej, zbliżając się do miejskiego rynku.`,
  goto: 'city',
}
const crossroads = <Node extends string>(next: Node): ChoiceNode<Node | 'contents' | 'gate'> => ({
  type: 'choice',
  text: 'Co teraz?',
  options: [
    { label: 'Dalej', to: next },
    { label: 'Przenieś mnie do spisu zawartości', to: 'contents' },
    { label: 'Wiem już wszystko, przenieś mnie do gry!', to: 'gate' },
  ],
})

/** Poradnik dla nowych graczy. */
export const tutorial = defineQuest({
  title: 'Samouczek',
  teaser: 'Pierwsze kroki w krainie? Zapraszamy do samouczka dla nowych graczy!',
  repeatable: true,
  when: (player) => player.logins <= TEASED_LOGINS,
  defaults: { enabled: true, place: 'anywhere', chance: 100, day: null },
  start: 'welcome',
  nodes: {
    welcome: {
      type: 'text',
      heading: 'Witaj w naszym świecie!',
      text: `Ponieważ jesteś tu {nowy|nowa}, postaramy się podzielić z Tobą przydatnymi wskazówkami dotyczącymi naszej gry. Nie lekceważ rad otrzymanych tutaj. Świat, który Ci oferujemy, jest niezwykle rozbudowany i czasem trudno się w nim połapać.

Zawsze będziesz {mógł|mogła} powrócić do tego poradnika, więc nie martw się, jeśli coś przeoczysz albo o czymś zapomnisz. Przez pierwsze kilkadziesiąt logowań odnośnik do niego będzie się pojawiał w widocznym miejscu, a potem znajdziesz go u dołu strony pod nazwą „Samouczek”.`,
      next: 'contents',
    },
    contents: {
      type: 'choice',
      heading: 'Spis zawartości',
      text: 'O czym chcesz się dowiedzieć?',
      options: [
        { label: RULES, to: 'energy' },
        { label: CHARACTER, to: 'profession' },
        { label: INTERFACE, to: 'place' },
        { label: MORE, to: 'sources' },
      ],
    },

    energy: {
      type: 'text',
      heading: RULES,
      text: `[b]1. System rozgrywki[/b]

Rozgrywka w Orodlinie opiera się na akcjach, które gracz wykonuje kosztem [b]energii[/b]. Pochłaniają ją przede wszystkim działania powodujące przyrost umiejętności oraz kilka takich, które tego przyrostu nie dają: walka (z graczami lub potworami), czynności rzemieślnicze (wytwarzanie uzbrojenia i pierścieni, przetapianie złomu w sztabki, sianie i zbieranie ziół i tym podobne), jak również pozyskiwanie materiałów (górnictwo, drwalnictwo i wszelkie inne zbieractwo, także zwiedzanie lasu, gór, kanałów pod miastem i innych miejsc).

Energię można też przeznaczyć na oczyszczanie miasta, za co dostaje się trochę złota, lub na hazard w [b]Rozbrykanych Fircykach[/b] (przyjmuje tam Jednocyca Ladacznica, bardzo interesująca pani!). Możesz wreszcie sprawdzić, co się dzieje w kanałach pod miastem: czasem można w nich znaleźć coś interesującego.`,
      next: 'resets',
    },
    resets: {
      type: 'text',
      heading: RULES,
      text: `[b]2. Energia i resety[/b]

Spytasz zapewne: „Co się stanie, gdy energia się skończy?”. Istotnie, jest to bardzo ważne pytanie. Zaraz po zarejestrowaniu dysponujesz pewną jej ilością; przychodzi jednak moment, gdy zwiedzisz już pobliskie kopalnie, zabijesz wszystkie dostępne na arenie szczury, przeszukasz najbliższe zakamarki kanałów, a nawet odwiedzisz szanowną panią Jednocycą, i Twoja energia spadnie do zera. Udaj się wtedy do [b]Tawerny[/b] (tylko uważaj z zamawianiem piwa, niektórzy karczmarze je… chrzczą) i dołącz do towarzystwa.

Orodlin jest w pewnym sensie grą turową, a energia przyrasta cyklicznie o ilość zależną od postaci. Dzieje się to podczas tak zwanych [b]resetów[/b]. W ciągu jednego dnia Twoja energia odnowi się jedenaście razy: o godzinie 8, 10, 12, 14, 16, 18, 20, 21, 22 i 23, a o północy podczas [b]resetu głównego[/b].

Ile masz energii, zobaczysz na pasku nad stroną. Nie możesz jej gromadzić bez końca: zapas rośnie najwyżej do ilości, jaką dają resety z siedmiu dni. Lepiej więc nie pozwalaj sobie na nieaktywność dłuższą niż tydzień, bo inni gracze zyskają nad Tobą przewagę.`,
      next: 'rest',
    },
    rest: {
      type: 'text',
      heading: RULES,
      text: `[b]3. Inne sposoby na zdobycie energii[/b]

Oprócz resetów energię możesz zyskać, raz dziennie odpoczywając w swoim [b]domu[/b]. Żeby to zrobić, musisz mieć w nim sypialnię albo mieszkać kątem w domu, który ją ma (nie ma spania w spiżarni! W ten sposób na pewno nie wypoczniesz!). Ilość energii odzyskiwanej podczas takiej sjesty zależy od wielkości domu oraz od tego, jak jest ładny i zadbany. Ciężko jest skutecznie odpocząć w ruderze, w której są tylko dwie izby oddzielone zasłoną z koca, a wiatr wieje przez szpary w ścianach. Lepiej regenerować siły w pięknej, dużej rezydencji.

Energię możesz też zdobyć, wymieniając na [b]Markecie Valarów[/b] Valary, czyli specjalne punkty otrzymywane za pomoc w promocji gry.`,
      next: 'background',
    },
    background: {
      type: 'text',
      heading: RULES,
      text: `[b]4. O resetach ciąg dalszy[/b]

Wiesz już mniej więcej, czym są resety. Oprócz energii odnawiają się podczas nich [b]Punkty Wiary[/b] i dzieje się wiele innych rzeczy „w tle”: w strażnicach przybywa punktów akcji i mija zmęczenie armii, w domach przyrastają punkty budowlane, martwym graczom w niewyjaśniony dotąd sposób wracają siły życiowe, a co siedem dni odbywa się losowanie Wielkiej Loterii… Reset główny robi to samo, co zwykły, a dodatkowo postarza postacie o jeden dzień.`,
      next: 'era',
    },
    era: {
      type: 'text',
      heading: RULES,
      text: `[b]5. Co to jest era?[/b]

Zapewne Twojej uwadze nie umknęło, że u góry strony widnieje numer ery i dnia. Należy się tu wyjaśnienie: [b]rozgrywka w Orodlinie nie jest ciągła[/b], lecz dzieli się na ery. Każda z nich kończy się, gdy ktoś z graczy pokona legendarnego [b]Strażnika Skarbu[/b] oraz gdy któryś z klanów wybuduje monumentalną budowlę, [b]Astralną Machinę[/b]. Oba warunki muszą być spełnione.

Gdy era dobiegnie końca, po jakimś czasie (nie od razu, graczom należy się trochę odpoczynku od rywalizacji) rozpoczyna się kolejna. Wszystkie cechy postaci, jej umiejętności, bogactwa i budynki przepadają. Rywalizacja rozpoczyna się od początku i znów wszyscy mają takie same szanse, by zostać najlepszymi w swojej profesji.`,
      next: 'afterRules',
    },
    afterRules: crossroads('profession'),

    profession: {
      type: 'text',
      heading: CHARACTER,
      text: `[b]1. Wstęp[/b]

W naszej krainie bez gotowej postaci niewiele zrobisz: nie pozwolą na to ani reguły, ani fabuła. Zacznij od decyzji, czym Twoja postać będzie się zajmować. Ten wybór jest najważniejszy, bo w głównej mierze zdecyduje o pozostałych: rasie, klasie, wyznaniu. Choć masz pełną dowolność, niektóre klasy i rasy mają do danego zajęcia wrodzone predyspozycje i nie wybierając ich, od razu stajesz na gorszej pozycji. Możesz oczywiście zostać krasnoludzkim magiem, jeśli masz taki kaprys, ale dość dziwnie to brzmi… Ogranicza Cię jedynie wyobraźnia!`,
      next: 'races',
    },
    races: {
      type: 'text',
      heading: CHARACTER,
      text: `[b]2. Rasy[/b]

W naszym pięknym świecie żyją obok siebie ludzie, elfy, krasnoludy, niziołki, jaszczuroludzie i gnomy. Każda z tych ras ma swoje mocne strony i ograniczenia. Spróbuj na przykład, będąc krasnoludem, godnie siąść na krześle w karczmie i wyglądać poważnie, pijąc piwo… To naprawdę trudne, gdy blat sięga Ci nosa. Poza tym niektóre rasy są silniejsze, inne zręczniejsze lub szybsze. Dokładniejsze opisy znajdziesz w [b]kreatorze postaci[/b] i w [url=/encyklopedia/rasy]encyklopedii[/url]. Wybierz rozważnie, bo od rasy zależy, w czym Twoja postać będzie najlepsza.`,
      next: 'classes',
    },
    classes: {
      type: 'text',
      heading: CHARACTER,
      text: `[b]3. Klasy[/b]

Walką zajmują się wojownicy, barbarzyńcy i magowie. Wojownicy i barbarzyńcy używają oręża i noszą zbroje, a magowie używają magii i ubierają się z większym smakiem. Barbarzyńcy cechują się dodatkowo pewną odpornością na magię, co przydaje się, gdy na ich drodze stanie czarodziej. Każdy kij ma jednak dwa końce: nie mogą korzystać z magicznych przedmiotów.

Rzemieślnicy produkują sprzęt dla klas walczących. Wytwarzają białą broń, łuki i pancerze, które magowie mogą potem zakląć, a także magiczne pierścienie podnoszące cechy oraz mikstury i trucizny przydatne w walce. Niektórzy skupiają się na materiałach: zbierają drewno, uprawiają zioła, pracują w kopalniach albo chodzą po odludnych miejscach w poszukiwaniu rzadkich surowców, choć zbieractwem z powodzeniem mogą się zajmować także inne klasy.

Ostatnia klasa to łotrzykowie. Poza walką na arenie mogą okradać i szpiegować niczego niepodejrzewających obywateli, a nawet dopuszczać się skrytobójstwa. Co więcej, lubią się przebierać za kogoś zupełnie innego. Niby rzemieślnik, niby chce Ci pokazać swój nowy towar, a tu – łup! – i leżysz w ciemnym zaułku z rozłupaną czaszką i pustą sakiewką… a najczęściej nawet sakiewkę zabiorą. A potem się dziwią, że ich nikt nie lubi.`,
      next: 'deities',
    },
    deities: {
      type: 'text',
      heading: CHARACTER,
      text: `[b]4. Bóstwa[/b]

Nad krainą czuwa cały Panteon. Każde bóstwo opiekuje się innymi dziedzinami: jedno sprzyja wojownikom, inne hutnikom albo zielarzom. Wierni zbierają Punkty Wiary, a kto modli się w [b]Świątyni[/b], może w zamian otrzymać błogosławieństwo: chwilowe wzmocnienie jednej z cech lub umiejętności. Wybierz więc patrona, który pomoże Ci w Twojej profesji. Możesz też pozostać ateistą, wtedy jednak na żadną boską pomoc nie licz.

Wyznanie da się później zmienić, ale bogowie nie lubią zdrajców: każda kolejna zmiana kosztuje więcej Punktów Wiary. Opisy wszystkich bóstw znajdziesz w kreatorze postaci i w [url=/encyklopedia/bostwa]encyklopedii[/url].`,
      next: 'afterCharacter',
    },
    afterCharacter: crossroads('place'),

    place: {
      type: 'text',
      heading: INTERFACE,
      image: { src: '/images/tutorial/lokacja.png', alt: 'Widok miasta pośrodku strony' },
      text: `[b]1. Widok lokacji[/b]

Pokrótce opowiemy teraz, co i gdzie się znajduje. Centralnym punktem gry jest [b]widok lokacji[/b], w której właśnie przebywasz. Zawsze zobaczysz go w samym środku strony. Odnośniki prowadzą stąd do kolejnych miejsc: w mieście do sklepów i warsztatów, a poza jego murami do lasu albo w góry.`,
      next: 'menu',
    },
    menu: {
      type: 'text',
      heading: INTERFACE,
      image: { src: '/images/tutorial/menu.png', alt: 'Menu główne' },
      text: `[b]2. Menu główne[/b]

Poruszając się po odnośnikach w widoku lokacji, dotrzesz właściwie wszędzie. Nie zawsze jest to jednak najszybsza droga, dlatego u góry strony znajduje się [b]menu główne[/b]. Pierwsza zakładka zawsze prowadzi do miejsca, w którym jesteś, a pozostałe i ich kolejność wybierasz w [b]opcjach konta[/b]. Ułóż je według własnych potrzeb: wojownicy będą zaglądać gdzie indziej niż, dajmy na to, kowale.`,
      next: 'account',
    },
    account: {
      type: 'text',
      heading: INTERFACE,
      image: { src: '/images/tutorial/opcje-konta.png', alt: 'Odnośnik do opcji konta' },
      text: `[b]3. Opcje konta[/b]

Do [b]opcji konta[/b] prowadzi odnośnik po lewej stronie, tuż pod Twoim awatarem. Oprócz menu głównego ustawisz tam wiele innych rzeczy, między innymi możesz:
• zmienić imię, adres e-mail oraz dane kontaktowe,
• dodać lub zmienić profil i opis swojej postaci,
• zresetować swoją postać,
• wziąć immunitet, dzięki któremu nikt nie będzie mógł Cię atakować.`,
      next: 'navigation',
    },
    navigation: {
      type: 'text',
      heading: INTERFACE,
      image: { src: '/images/tutorial/nawigacja.png', alt: 'Panel nawigacji po lewej stronie' },
      text: `[b]4. Panel nawigacji[/b]

Z lewej strony widoku lokacji znajduje się [b]panel nawigacji[/b]. W jego górnej części są sprawy Twojej postaci: wiadomości, dziennik, statystyki, ekwipunek czy osiągnięcia. Niżej, zależnie od okoliczności, zobaczysz szybki skarbiec, swój klan i własne odnośniki, a pod nazwą „Kraina” mapę, rankingi, encyklopedię i pomoc. Tam też pojawią się specjalne panele, jeśli kiedyś otrzymasz wysoką rangę w Królestwie.`,
      next: 'vitals',
    },
    vitals: {
      type: 'text',
      heading: INTERFACE,
      image: { src: '/images/tutorial/pasek-statystyk.png', alt: 'Pasek statystyk' },
      text: `[b]5. Pasek statystyk[/b]

Bezpośrednio pod menu głównym widnieją najważniejsze informacje o Twojej postaci:
• zdrowie, a u maga także mana,
• poziom i doświadczenie potrzebne do następnego,
• energia i miejsce pobytu,
• złoto w sakiewce i w skarbcu,
• mithril i Punkty Wiary.

Pasek odświeża się po każdym Twoim ruchu, więc nie musisz nigdzie zaglądać, by sprawdzić, czy starczy Ci sił na kolejną wyprawę.`,
      next: 'residents',
    },
    residents: {
      type: 'text',
      heading: INTERFACE,
      image: { src: '/images/tutorial/lista-graczy.png', alt: 'Lista graczy przebywających w krainie' },
      text: `[b]6. Lista graczy[/b]

Po prawej stronie widoku lokacji znajduje się [b]lista postaci[/b] przebywających właśnie w grze, razem z ikonami ich rang. Dzięki temu wiesz, kto jest dostępny, i możesz się do tej osoby odezwać w nadziei na szybką odpowiedź. Wybierz imię, by zobaczyć jej profil, albo porozmawiaj z nią na żywo w [b]Tawernie[/b].`,
      next: 'afterInterface',
    },
    afterInterface: crossroads('sources'),

    sources: {
      type: 'text',
      heading: MORE,
      text: `[b]1. Przydatne odnośniki[/b]

Podane wyżej informacje to jedynie część wiedzy, jakiej możesz potrzebować w trakcie swojej przygody z Orodlinem. Jeśli potrzebujesz dalszych wskazówek, masz do dyspozycji:
• [url=/encyklopedia]Encyklopedię[/url] z opisami ras, klas, bóstw, chowańców i surowców,
• [url=/pomoc]Pomoc[/url], która wyjaśnia, co można robić w każdym miejscu,
• [url=/faq]FAQ[/url], czyli odpowiedzi na najczęściej zadawane pytania o mechanikę gry,
• [url=/fabularny-faq]Fabularny FAQ[/url], który dotyczy świata i odgrywania postaci.`,
      next: 'afterMore',
    },
    afterMore: {
      type: 'choice',
      text: 'Co teraz?',
      options: [
        { label: 'Przenieś mnie do spisu zawartości', to: 'contents' },
        { label: 'Koniec', to: 'gate' },
      ],
    },
    gate,
    forfeit: gate,
  },
})

/** Ten sam poradnik, który sam wita gracza zaraz po stworzeniu postaci. */
export const firstSteps: Quest = {
  ...tutorial,
  title: 'Pierwsze kroki',
  teaser: undefined,
  repeatable: false,
  when: (player: Player, taken) => player.logins <= GREETED_LOGINS && !taken.has('tutorial'),
}
