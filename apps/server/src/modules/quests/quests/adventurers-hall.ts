import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

const WALK_AWAY = `Czym prędzej oddalasz się w swoją stronę. Już po chwili nie słyszysz nawoływań o pomoc, a swąd dymu zanika w miarę, jak oddalasz się od siedziby władz.`
const RUMOUR = `Później, tego samego dnia, dociera do Ciebie plotka na temat pożaru oraz otwarcia pobliskiej piwnicy dla wszystkich.`

/** Pożar, w którym spłonął spis awanturników i razem z nim cała ranga (kwiecień 2012). */
export const adventurersHall = defineQuest({
  title: 'Pożar w sali Awanturników',
  defaults: retired('city', 33),
  start: 'opening',
  nodes: {
    opening: { type: 'text', text: 'A było to tak…', next: 'smoke' },
    smoke: {
      type: 'choice',
      text: `Dzień zapowiadał się dobrze, chociaż słońce ukryte było za warstwą chmur. Co prawda nie było jakoś specjalnie paskudnie, w końcu wiosna była tuż-tuż, jednak coś zdawało się wisieć w powietrzu. Niewiele się tym {przejmowałeś|przejmowałaś}, dopóki {nie znalazłeś|nie znalazłaś} się obok siedziby władz. Wtedy to do Twoich nozdrzy dotarł wpierw mocny zapach spalenizny, a potem {dostrzegłeś|dostrzegłaś} gęsty, czarny dym wydobywający się z budynku i snujący się po okolicznych uliczkach. Wokół kręciło się mnóstwo osób, część kompletnie zdezorientowana i spanikowana. Ktoś krzyczał, że trzeba pomocy, kto inny snuł spekulacje na temat przyczyny pożaru, obwiniając za całe zajście „chędożone szyszkojady i odmieńce”. Z jeszcze innej strony dobiegała ostra dyskusja na temat zachowania środków ostrożności przez władze. Trzeba było jednak działać! Niektórzy już biegali z wiadrami pełnymi wody, próbując ugasić pożar. Cóż czynisz?`,
      options: [
        { label: 'Szukasz osoby kierującej grupą ratowniczą.', to: 'helper' },
        { label: '„To nie moja sprawa”, myślisz sobie i oddalasz się w swoją stronę.', to: 'walkAway' },
      ],
    },
    walkAway: { type: 'end', text: `${WALK_AWAY} ${RUMOUR}`, goto: 'gossip' },
    helper: {
      type: 'choice',
      text: `Rozglądasz się w poszukiwaniu kogoś, kto kierowałby gaszącymi pożar. Nie dostrzegając nikogo, kto by na taką osobę wyglądał, postanawiasz zapytać jednego z pomocników. Ten informuje Cię, że musisz poszukać w środku.`,
      options: [
        { label: 'Wchodzisz do środka bez względu na wszystko.', to: 'inside' },
        { label: 'Rezygnujesz, uznając, że to jednak zbyt niebezpieczne.', to: 'walkAway' },
      ],
    },
    inside: {
      type: 'text',
      text: `Wkraczasz do budynku. Korytarz i hol są pełne dymu, który gryzie w oczy i wyciska łzy. Kierując się głosami, podążasz w stronę Sali Awanturników. To tam zawsze otrzymywało się ten jakże zaszczytny tytuł i było się wpisywanym do Wielkiej Księgi. Kiedy wkraczasz do pomieszczenia, prawie nic nie widzisz za sprawą czarnych kłębów dymu, ale jakimś cudem odnajdujesz odpowiednią osobę. Ta informuje Cię, że ogień zaprószono celowo, ale ważniejsze od dyskusji na ten temat jest teraz gaszenie.`,
      next: 'buckets',
    },
    buckets: {
      type: 'text',
      text: `Razem z resztą mieszkańców biegasz od studni do Sali Awanturników, nosząc wiadra z wodą. Ogień na szczęście już się tak bardzo nie panoszy i po kilku chwilach zostaje stłumiony. Kiedy dym się rozwiewa, okazuje się, że Wielka Księga Awanturników doszczętnie spłonęła, podobnie jak wszelkie odpisy z niej. Cała sala nadaje się teraz wyłącznie do gruntownego remontu, a spisu awanturników nie da się już odzyskać.`,
      next: 'afterwards',
    },
    afterwards: {
      type: 'end',
      text: `{Zmęczony|Zmęczona} i {osmolony|osmolona}, odstawiasz wiadro i ruszasz w swoją stronę. Swąd dymu zanika w miarę, jak oddalasz się od siedziby władz. ${RUMOUR}`,
      goto: 'gossip',
    },
  },
})
