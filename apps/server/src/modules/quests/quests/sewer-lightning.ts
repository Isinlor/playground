import { rng } from '../../../core/rng.ts'
import { defineQuest } from '../dsl.ts'
import { IN_SEWERS } from './defaults.ts'

export const sewerLightning = defineQuest({
  title: 'Aktywator błyskawicy',
  defaults: IN_SEWERS,
  start: 'labyrinth',
  nodes: {
    labyrinth: {
      type: 'text',
      text: `Przygryzasz wargi z wielkiego napięcia. W końcu jesteś {sam|sama} w nieskończenie pogmatwanym systemie korytarzy tworzących kanały. Początkowo ten labirynt miał służyć jako wielki system kanalizacyjny dla starożytnych budowniczych Meredith. Jednak po wielkim spustoszeniu, jakiego doznała stolica królestwa, budowy nigdy nie dokończono, a opuszczone korytarze wypełniły się wszelkiego rodzaju plugastwem. Tak, dobrze pamiętasz wykład z historii Meredith i w sumie już nawet nie wiesz, co Cię skłoniło, by zejść w głąb przeklętego labiryntu…`,
      next: 'crossroads',
    },
    crossroads: {
      type: 'text',
      text: `Idziesz jednak ciągle do przodu. Co chwilę przystajesz, wsłuchując się w otaczający Cię bezmiar. Zdajesz sobie sprawę, że to na nic, ponieważ blask Twojej pochodni widać z odległości kilku kilometrów, musisz jednak zachować ostrożność. Po paru minutach odpoczynku i intensywnego nasłuchiwania ruszasz do przodu. Kilkakrotnie natrafiasz na rozwidlenia.`,
      next: 'rubble',
    },
    rubble: {
      type: 'text',
      text: `Intuicyjnie wybierasz kolejne kierunki dalszej wędrówki. Powoli zaczyna Cię niepokoić, że jak dotąd {nie napotkałeś|nie napotkałaś} niczego poza stertą śmieci i gruzu. A przecież pamiętasz, jak wielu śmiałków wracało z wielkimi bogactwami, od których ponoć roi się w kanałach. Nie zapominasz jednak także o tych, którzy nie mieli tyle szczęścia co ci pierwsi.`,
      next: 'trap',
    },
    trap: {
      type: 'text',
      text: `Nagle zainteresowało Cię małe wgłębienie na jednej ze ścian. Zbliżasz się i zauważasz misternie ukrytą pułapkę: aktywator błyskawicy, która zostałaby wypuszczona, gdybyś tylko {przekroczył|przekroczyła} niewidzialną granicę. {Zadowolony|Zadowolona} ze swojej spostrzegawczości, postanawiasz rozbroić pułapkę…`,
      next: 'disarmed',
    },
    disarmed: {
      type: 'end',
      text: `Udaje Ci się rozbroić pułapkę.

Otrzymujesz punkty doświadczenia: {doświadczenie}.`,
      effects: (hero) => ({ exp: rng.int(1, 5) * hero.level }),
      goto: 'sewers',
    },
  },
})
