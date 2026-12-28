import { rng } from '../../../core/rng.ts'
import { defineQuest } from '../dsl.ts'
import { IN_SEWERS } from './defaults.ts'

export const sewerCasket = defineQuest({
  title: 'Szkatułka pod łóżkiem',
  defaults: IN_SEWERS,
  start: 'floor',
  nodes: {
    floor: {
      type: 'text',
      text: `Twoje kroki dudnią donośnym echem, ponieważ w tym miejscu posadzka jest z nieco lepszego materiału. Ten fakt przykuwa Twoją uwagę. Zbliżasz się do miejsca, w którym kiedyś były pomieszczenia mieszkalne.`,
      next: 'door',
    },
    door: {
      type: 'text',
      text: `– [i]Być może pozostały tutaj jakieś cenne przedmioty, które z chęcią {schowałbym|schowałabym} do mojej podróżnej torby[/i] – uśmiechasz się z przekąsem. Robisz kilka kroków naprzód i Twoim oczom ukazują się ciężkie, okute żelazem drzwi. Przyglądasz im się uważnie, czy nie zainstalowano tam jakichś pułapek. Po dokładnych oględzinach decydujesz się je otworzyć i wejść do pomieszczenia. Drzwi okazują się dość ciężkie i wymaga to od Ciebie nie lada wysiłku. Ostatecznie wchodzisz do środka, oświetlając wnętrze pochodnią…`,
      next: 'casket',
    },
    casket: {
      type: 'text',
      text: `Pomieszczenie splądrowano już dawno temu. Twoją uwagę przykuwa jednak mała szkatułka, która leży pod złamanym łóżkiem. {Zaciekawiony|Zaciekawiona} podnosisz ostrożnie tajemniczy przedmiot i sprawdzasz jego zawartość…`,
      next: 'mithril',
    },
    mithril: {
      type: 'end',
      text: 'Ku swojej radości znajdujesz tam grudki mithrilu, które pospiesznie chowasz do plecaka.',
      effects: () => ({ resources: { mithril: rng.int(3, 6) } }),
      goto: 'sewers',
    },
  },
})
