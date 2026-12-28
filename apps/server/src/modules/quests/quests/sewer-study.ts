import { rng } from '../../../core/rng.ts'
import { defineQuest } from '../dsl.ts'
import { IN_SEWERS } from './defaults.ts'

export const sewerStudy = defineQuest({
  title: 'Pracownia pod miastem',
  defaults: IN_SEWERS,
  start: 'runes',
  nodes: {
    runes: {
      type: 'text',
      text: `Przygryzasz nerwowo wargi.
– [i]Ten korytarz musi się wreszcie skończyć[/i] – mruczysz błagalnie do {samego|samej} siebie.
Minęło już ładnych parę godzin, a Ty wciąż nie widzisz oznak końca swojej wędrówki. Twoja cierpliwość jest już na wyczerpaniu, kiedy wreszcie dostrzegasz zmianę kształtu tunelu. Na ścianach zaczynają się pojawiać jakieś runy i inskrypcje, co niewątpliwie świadczy, że {natrafiłeś|natrafiłaś} na coś ciekawego.
– [i]Mam tylko nadzieję, że nie skończę jak Gregor…[/i] – przypominasz sobie rodzinne opowieści o pewnym rycerzu zaszlachtowanym przez sukkuba podczas wędrówki po kanałach.`,
      next: 'door',
    },
    door: {
      type: 'text',
      text: `Wkrótce dochodzisz do solidnych drewnianych drzwi, które ku Twojemu zadowoleniu są lekko uchylone. Sprawdzasz uważnie, czy nie ma tutaj żadnych pułapek. Po kilku chwilach przyglądania się drzwiom postanawiasz otworzyć je szerzej i wejść do pomieszczenia. Choć są stare, przesunięcie ich wymaga od Ciebie nie lada wysiłku. Wreszcie udaje Ci się je odsunąć na tyle, że możesz swobodnie wejść do środka.`,
      next: 'bookcases',
    },
    bookcases: {
      type: 'text',
      text: `Twoim oczom ukazuje się mała komnata wypełniona po brzegi regałami, na których leżą stare, opasłe księgi. Widzisz także biurko oraz stół alchemiczny. {Zadowolony|Zadowolona}, zaczynasz metodycznie przeczesywać cały pokój, nie chcąc przegapić żadnej cennej rzeczy. Najpierw sprawdzasz liczne regały, jednak znajdujące się na nich księgi są tak stare, że rozsypują się w trakcie przeglądania. Niestety, nie znajdujesz wśród nich niczego istotnego…`,
      next: 'alchemy',
    },
    alchemy: {
      type: 'text',
      text: `– [i]Może przy stole alchemicznym znajdę coś ciekawszego[/i] – szepczesz z nadzieją w głosie.
Przekładasz wiele małych fiolek, słoiczków i kolbek. Niestety, większość z nich jest pusta i zakurzona, po prostu nieprzydatna. Szperasz jeszcze jakąś chwilę, aż {sfrustrowany|sfrustrowana} stwierdzasz, że tutaj także nie ma nic wartościowego, co można by zabrać do Meredith.`,
      next: 'desk',
    },
    desk: {
      type: 'end',
      text: `Pozostało Ci do przeszukania biurko, na którym wala się sterta starych zwojów i papirusów. Sprawdzając każdy po kolei, nie potrafisz ocenić, czy są wartościowe, bo zapisano je w nieznanym Ci starożytnym języku. Już {miałeś|miałaś} wstać i odejść z niczym, gdy {zobaczyłeś|zobaczyłaś} maleńką przegródkę ukrytą po lewej stronie biurka. {Zaintrygowany|Zaintrygowana} wyciągasz zawartość skrytki. Okazuje się, że znajduje się tam kilka grudek gwiezdnego metalu. Chowasz znalezisko i {zadowolony|zadowolona} wychodzisz z pomieszczenia.`,
      effects: () => ({ resources: { meteor: rng.int(5, 10) } }),
      goto: 'sewers',
    },
  },
})
