import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

export const fireWarehouse = defineQuest({
  title: 'Wielki pożar: Królewski Skład',
  defaults: retired('warehouse'),
  start: 'ruins',
  nodes: {
    ruins: {
      type: 'text',
      image: { src: '/images/quests/fabular_events/MK_ruins.jpg', alt: 'Zgliszcza Królewskiego Składu' },
      text: `Już gdy zbliżasz się do Królewskiego Składu, widzisz obraz niesamowitego zniszczenia. Z głównego magazynu surowców pozostało jedynie kilka wystających, sczerniałych kikutów. Gdzieniegdzie dymi się jeszcze zawalony i częściowo spalony dach. Wokół zgliszcz krząta się kilkunastu robotników próbujących uratować, co się da… Jednak ogień strawił większość dóbr. Najbardziej ucierpiały składy drewna i nasion. W miejscu, gdzie znajdowało się niegdyś wejście do budynku, siedzi i szlocha gnom. Jego wygląd doskonale odzwierciedla dramatyczne wydarzenia, jakie miały tu niedawno miejsce. Koszulę ma podartą i w wielu miejscach nadpaloną, włosy potargane, a brwi całkowicie spalone…`,
      next: 'gnome',
    },
    gnome: {
      type: 'text',
      text: `– [i]Wszystko stracone… sosna, wiąz, nasiona…[/i] – chlipie. – [i]I co ja teraz zrobię? Co ja powiem Władcom? Wywalą mnie na zbity pysk. Zwłaszcza Storm będzie wściekły. Jak ja teraz wyżywię gromadkę dzieci…[/i] – jego płacz przechodzi w spazm…`,
      next: 'decision',
    },
    decision: {
      type: 'choice',
      text: 'Rozglądasz się już jakiś czas po okolicy i zastanawiasz, co dalej zrobić…',
      options: [
        { label: 'W sumie nie masz co tutaj robić. Idziesz poszukać czegoś ciekawszego.', to: 'leave' },
        { label: 'Pytasz gnoma, co konkretnie się stało.', to: 'attack' },
      ],
    },
    leave: {
      type: 'end',
      text: 'Odwracasz się na pięcie i idziesz w kierunku centrum miasta.',
      goto: 'city',
    },
    attack: {
      type: 'text',
      text: `– [i]To była jakaś zorganizowana akcja…[/i] – gnom zdołał się nieco uspokoić i opowiada z uniesieniem – [i]było ich z kilkunastu. Wszyscy zamaskowani i uzbrojeni w takie dziwne, zakrzywione miecze. Wpadli do magazynu gromadą. Każdy z nich miał w ręku pochodnię. Zaczęli podpalać wszystko, co się da. Nie minęła minuta, a cały skład płonął. Nie zdążyłem nawet zabrać księgi rachunkowej. A oni jakby zapadli się pod ziemię…[/i]`,
      next: 'worry',
    },
    worry: {
      type: 'end',
      text: `{Usłyszałeś|Usłyszałaś} już wystarczająco dużo, aby cała ta historia Cię zaniepokoiła. Pocieszasz nieco gnoma i idziesz w kierunku miasta. Może tam dowiesz się czegoś więcej.`,
      goto: 'city',
    },
  },
})
