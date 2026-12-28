import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

const DOCTOR_FEE_PER_LEVEL = 1000

export const stomachFever = defineQuest({
  title: 'Żołądkowa febra',
  defaults: retired('city'),
  start: 'pain',
  nodes: {
    pain: {
      type: 'text',
      text: `Kroczysz spokojnie ulicami miasta. Nagle tępy i niezwykle silny ból odzywa się w okolicach Twojego podbrzusza. Nogi odmawiają Ci posłuszeństwa i, chwyciwszy się oburącz za brzuch, padasz ciężko na kolana. Masz wrażenie, jakby coś rozrywało Ci żołądek od środka: twarz wykrzywia grymas bólu, a z ust dobiega cichy jęk, któremu natychmiast wtóruje nieprzyjemny bulgot dobywający się z okolic jelit. Z trudem powstajesz na nogi. Stawiając ciężkie kroki, poszukujesz intuicyjnie wychodka…`,
      next: 'relief',
    },
    relief: {
      type: 'choice',
      text: `W końcu straszliwy skurcz ku Twej uldze opuszcza Cię na moment. Dyszysz ciężko, nadal trzymając się za brzuch i wyczekując kolejnego ataku. Pot zdążył już zrosić Ci czoło maleńkimi kropelkami. Nie masz zupełnie pojęcia, co jest przyczyną tej nagłej dolegliwości, wiesz jednak, że musisz coś z nią zrobić.`,
      options: [
        { label: 'Udajesz się do domu (albo przytułku), by odespać niemoc.', to: 'home' },
        { label: 'Kierujesz swe kroki do szpitala w nadziei na pomoc któregoś z lekarzy.', to: 'doctor' },
        { label: 'Idziesz do tawerny, aby zabić dolegliwość mocą podłej gorzałki.', to: 'tavern' },
      ],
    },
    home: {
      type: 'end',
      text: `Krążysz po mieście, chwiejąc się i raz po raz skręcając w bolesnych konwulsjach. Minuty ciągną Ci się jak godziny, a uliczki, które przechodzi się kilkoma krokami, są teraz jak wielomilowe trasy. Twoja katorżnicza tułaczka ciągnie się w nieskończoność. Gdy Twój organizm na dobre trawi gorączka, a Ty nie masz już siły jęczeć i zginać się wpół z bólu, wreszcie trafiasz pod drzwi swojej izby. Nie zdejmując ubrania, rzucasz się na łóżko, by natychmiast zapaść w chorobowe majaki i niespokojny sen.`,
      effects: { energy: -10 },
      goto: 'houses',
    },
    doctor: {
      type: 'text',
      text: `Stękając i jęcząc, trafiasz do siedziby najbliższego medyka. Łomoczesz w drzwi, bo ból staje się nie do wytrzymania: pragniesz, aby lekarz jak najszybciej zajął się Twoim problemem. Po chwili otwiera Ci siwiejący gnom odziany w biały fartuch, na którym widnieją krwawe plamy. Lustruje Cię wzrokiem swoich świńskich oczek, łypiąc zza okrągłych okularów i drapiąc się po łbie. Po chwili spluwa na bok, cedząc szpetne przekleństwo, odwraca się do Ciebie plecami i, krocząc w głąb gabinetu, rzuca przez ramię w Twoją stronę:
– [i]Proszę wejść… I zamknąć szybko drzwi, bo po nogach przeciąg ciągnie…[/i]`,
      next: 'examination',
    },
    examination: {
      type: 'text',
      text: `Cyrulik gestem wskazuje Ci drewnianą ławę, po czym znika na zapleczu. Po chwili wychodzi ze skrzynką dziwnych narzędzi i instrumentów. Widząc, gdzie siedzisz, przewraca oczyma i skrzeczy zgryźliwie:
– [i]Nie siadać. Proszę się położyć… na brzuchu…[/i]
Badanie jest długie i wyjątkowo bolesne. Lekarz nie dba o delikatność i pobiera próbki najróżniejszych płynów z Twojego ciała. W końcu podchodzi do drewnianego cebrzyka i opłukuje dłonie, dając do zrozumienia, że można się odziać. Gdy to czynisz, słyszysz diagnozę:
– [i]Żołądkowa febra, nieprzyjemny syf… Proszę wsadzać sobie te czopki i pić podany napar. Jak szczęście sprzyja, to po kilku dniach leżenia ból minie… A, i trzymać nocnik blisko łóżka…[/i]`,
      next: 'bill',
    },
    bill: {
      type: 'end',
      text: 'Za wizytę u lekarza płacisz tyle złota: {złoto}.',
      effects: (hero) => ({ gold: -DOCTOR_FEE_PER_LEVEL * hero.level }),
      goto: 'houses',
    },
    tavern: {
      type: 'text',
      text: `Wchodzisz do tawerny, łamiąc się wpół i postękując z bólu. Przemierzasz izbę chwiejnym krokiem. W końcu docierasz do szynku i półszeptem zamawiasz kieliszek siwuchy. Chwytasz go, gdy nagle potężny skurcz wstrząsa Twym ciałem. Łapiesz się kurczowo lady, gdy po raz kolejny uginają się pod Tobą kolana. Wtedy następuje najgorsze…
Dziwne ciepło powoli rozpływa się po Twych udach, sunąc w stronę ziemi. Zamierasz w bezruchu i dopiero po chwili zdajesz sobie sprawę, co się właściwie dzieje. Twój organizm, zmęczony bólem jelit, w końcu kapituluje. Ostra woń uryny momentalnie dociera do Twych nozdrzy, by po chwili przebić się przez panujący w tawernie odór kapusty, spoconych ciał i na wpół strawionego piwa. Pozostali bywalcy szybko lokalizują źródło nieprzyjemnego zapachu, a ich irytacja narasta w bardzo szybkim tempie. Lada chwila, prócz straszliwego wstydu, będziesz mieć na głowie poważniejszy problem…`,
      next: 'thrownOut',
    },
    thrownOut: {
      type: 'text',
      text: `Uścisk żelaznych dłoni natychmiast ląduje na Twych barkach. Mocne ręce Barnaby momentalnie unoszą Cię do góry. Czujesz, jak drżą z wysiłku: tawerniany osiłek wyjątkowo się stara, by trzymać Cię jak najdalej od siebie. Gorączka trawi Twe ciało na dobre, więc rejestrujesz tylko, jak suniesz między ławami, stołami i odsuwającymi się z odrazą bywalcami tawerny. Po chwili czujesz na twarzy podmuch świeżego powietrza, po czym nagle Twe ciało staje się dziwnie lekkie i bezwładne. Orientujesz się, że wyrzucono Cię z tawerny, dopiero wtedy, gdy twarzą upadasz na twardy bruk ulicy. Przetaczając się i turlając, wpadasz w końcu do rynsztoka, po czym, czując przyjemny chłód pomyj, zwijasz się w kłębek i tracisz przytomność…`,
      next: 'poorhouse',
    },
    poorhouse: {
      type: 'end',
      text: `Budzi Cię tępy ból żołądka. Mimo wszystko stanowi on tylko wspomnienie tego, co męczyło Cię kilka lub kilkanaście godzin wcześniej. Przesuwasz dłońmi po twarzy, zdrapując resztki błota i zlewek, jakie zdążyły na Tobie zaschnąć. Powoli dociera do Ciebie, co się ostatnio działo: z powodu wysokiej gorączki pamiętasz tylko szereg oderwanych obrazków. Z głuchym jękiem podnosisz się z łoża. Dopiero teraz spostrzegasz, że cały pokój wygląda obskurnie, a to, co {uważałeś|uważałaś} za łóżko, jest tylko posłaniem na ziemi. Szybko zdajesz sobie sprawę, że jesteś w przytułku dla ubogich. Sięgasz po swoje rzeczy, chcąc jak najszybciej opuścić tę dziurę i się umyć. Sakiewka jest jednak dziwnie lekka. Chowasz twarz w dłoniach w wyrazie bezsilności: najwidoczniej ktoś w międzyczasie przywłaszczył sobie zawartość Twego mieszka. Cóż, przynajmniej zostawiono Ci buty…`,
      effects: (hero) => ({ energy: -30, gold: -Math.floor(hero.gold / 2) }),
      goto: 'poorhouse',
    },
  },
})
