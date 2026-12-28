import { rng } from '../../../core/rng.ts'
import { defineQuest } from '../dsl.ts'
import { IN_SEWERS } from './defaults.ts'

const SHRINE = `Widzisz przewrócony kamienny ołtarz z wykutymi na nim pentagramami, obok którego leży szkielet. Przyglądasz mu się dokładniej. Okazuje się, że pomiędzy żebrami tkwi zardzewiały sztylet, niegdyś wbity w serce. Wygląda na to, że była tutaj kiedyś tajemna świątynia nekromantów, a pozostałości po makabrycznym rytuale przetrwały do dziś. Nie chcąc pozostać w upadłej świątyni dłużej, niż to konieczne, nerwowo rozglądasz się po kątach.`
const WAY_BACK = `Niestety, nie znajdujesz niczego wartego Twojej uwagi. Wychodzisz z komnaty i podążasz z powrotem tą samą drogą, którą {przyszedłeś|przyszłaś}.`

export const sewerShrine = defineQuest({
  title: 'Świątynia nekromantów',
  defaults: IN_SEWERS,
  start: 'intuition',
  nodes: {
    intuition: {
      type: 'text',
      text: `Jeden z korytarzy przykuł Twoją uwagę bardziej niż inne. Nie wiesz, co dokładnie ciągnie Cię ku temu miejscu, ale intuicja podpowiada Ci, że właśnie tam warto iść. Kierujesz się ostrożnie w wybraną przed chwilą stronę. Po kilku minutach powolnej wędrówki korytarz zaczyna się zwężać i prowadzić w dół. Czujesz kwaśny zapach zatęchłego powietrza. W oddali widzisz, że na końcu wąskiego holu znajduje się wejście do przestronnej komnaty. Powoli podchodzisz na skraj pomieszczenia i sprawdzasz ściany dookoła, czy nie ma tam zdradziecko ukrytej pułapki…`,
      next: 'search',
    },
    search: {
      type: 'test',
      passes: (hero) => hero.intelligence / 2 + hero.agility > rng.int(80, 200),
      pass: 'disarmed',
      fail: 'poisoned',
    },
    disarmed: {
      type: 'text',
      text: `Twoje przypuszczenia się sprawdziły. W pobliżu zniszczonej lewej futryny drzwi umieszczono małą kwasową pułapkę, którą udaje Ci się rozbroić.`,
      next: 'altar',
    },
    altar: {
      type: 'text',
      text: `Następnie rozglądasz się powoli i dokładnie po sali. ${SHRINE}`,
      next: 'emptyHanded',
    },
    emptyHanded: { type: 'end', text: WAY_BACK, goto: 'sewers' },
    poisoned: {
      type: 'text',
      text: `Przeszukujesz uważnie ściany, jednak niczego nie znajdujesz. Ostrożnie wchodzisz do komnaty. Nagle z lewej strony dochodzi do Ciebie cichy syk. Odwracasz się i widzisz wydobywający się ze ściany zielonkawy obłok. Zaczynasz się krztusić, nie mając czym oddychać. Rozumiesz już, że {nie byłeś|nie byłaś} na tyle {uważny|uważna}, by wykryć czające się niebezpieczeństwo. Padasz {zemdlony|zemdlona} na ziemię. Dopiero po kilku chwilach odzyskujesz przytomność, ale czujesz mdłości i wielkie osłabienie…`,
      // Zostaje połowa życia, zaokrąglona w górę.
      effects: (hero) => ({ hp: -Math.floor(hero.hp / 2) }),
      next: 'escape',
    },
    escape: {
      type: 'end',
      text: `Wstajesz ostrożnie. Mimo osłabienia rozglądasz się powoli i dokładnie po sali. ${SHRINE} ${WAY_BACK}`,
      goto: 'sewers',
    },
  },
})
