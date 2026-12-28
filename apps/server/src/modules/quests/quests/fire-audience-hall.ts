import { defineQuest } from '../dsl.ts'
import { retired } from './defaults.ts'

export const fireAudienceHall = defineQuest({
  title: 'Wielki pożar: Sala audiencyjna',
  defaults: retired('staff'),
  start: 'hall',
  nodes: {
    hall: {
      type: 'text',
      text: `Wchodzisz do wnętrza dużego gmachu, który w środku nie wygląda już tak dumnie jak z zewnątrz. Co rusz zauważasz spalone obrazy, zniszczone zdobienia… Wędrujesz wzdłuż osmolonych kolumn, szukając urzędników, których potrzebujesz…`,
      next: 'elf',
    },
    elf: {
      type: 'choice',
      text: `Idąc tak, zastanawiasz się, czy ten zdewastowany budynek nadal pełni jeszcze swoje funkcje publiczne… Po krótkim marszu dostrzegasz opartego o jedną z kolumn elfa, który rozgląda się po budynku i zawzięcie coś notuje… Gdy podnosi na Ciebie wzrok, tylko wzdycha i kręci głową, ciągle pochłonięty zapiskami…`,
      options: [
        {
          label:
            'Stwierdzasz, że nie będziesz przeszkadzać w szacowaniu szkód i po prostu opuścisz nadpalony budynek…',
          to: 'leave',
        },
        { label: 'Postanawiasz podejść do elfa i spytać go o godziny pracy urzędników…', to: 'question' },
      ],
    },
    leave: {
      type: 'end',
      text: '{Odprowadzony|Odprowadzona} przenikliwym wzrokiem elfa, opuszczasz salę audiencyjną…',
      goto: 'city',
    },
    question: {
      type: 'text',
      text: `Postanawiasz przerwać urzędnikowi pracę i pytasz o godziny przyjęć. Elf z hukiem zamyka swoją ciężką księgę i podnosi wzrok na Twoją skromną osobę…`,
      next: 'outrage',
    },
    outrage: {
      type: 'text',
      text: `– [i]A Ty to co? Z choinki się {urwałeś|urwałaś}? Pożar! Pożar był! Wybuch! Spłonęło tyle arcydzieł sztuki zdobiących tę salę! Z pięknego portretu marszałka Lismarcka został tylko popiół! Popiersie zacnego męża stanu i dzielnego rycerza Roderyka z Almaganu, rzeźbione jeszcze przez La Ginoueta z Savois, to teraz kupa gruzu! Rozumiesz? Pojmujesz? Tak! Rzeźbił to sam mistrz La Ginouet i to nie była!… Powtarzam! Nie była podróbka![/i]`,
      next: 'sculptor',
    },
    sculptor: {
      type: 'choice',
      text: `Elf wydaje się potwornie zbulwersowany dokonanym aktem wandalizmu… Czy też raczej sabotażu… Dywersji? Właściwie ciężko stwierdzić, ale fakt jest oczywisty: wnętrze pięknej sali zniszczono.`,
      options: [
        {
          label:
            'Masz dość utyskiwania elfa. Szukasz urzędników, a co Cię niby obchodzi jakiś cholerny Leżłinet Sawła, czy jak on tam miał! Wychodzisz.',
          to: 'grumble',
        },
        {
          label:
            'Robisz oburzoną minę, pełną zdegustowania i niesmaku, po czym wykrzykujesz z odrazą: „Co za łotry! Dzieło mistrza Leżłajet Sabuła zniszczone!”',
          to: 'approval',
        },
      ],
    },
    grumble: {
      type: 'end',
      text: `Opuszczasz salę audiencyjną, przy okazji mrucząc pod nosem, w którym miejscu masz rzeźby Lażeleta Słeje…`,
      goto: 'city',
    },
    approval: {
      type: 'text',
      text: `Urzędnik spogląda na Ciebie z uznaniem… Widocznie niesłusznie {wziął Cię za zwykłego barbarzyńcę|wziął Cię za zwykłą barbarzynkę}…
– [i]{Sam Pan widzi|Sama Pani widzi}! Straszna zbrodnia… Ale niech tylko się zajmie nimi czcigodna władza! Niech tylko…! To na pewno te chuligany z portu! Na pewno! Kręcili się tu jacyś! Ha! Myślą, że ja nie wiem! Jeden duży, łysawy, drugi mniejszy! Plugawi ludzie![/i] – elf spluwa na podłogę z odrazą, ale zaraz zaczyna wycierać posadzkę butem, przypominając sobie, że urzędnikowi nie przystoi takie zachowanie. – [i]{Chce Pan|Chce Pani}, to {niech Pan|niech Pani} idzie do tych, co ich szuka. Sala znów będzie funkcjonalna… Popiersia zacnego Roderyka z Almaganu nic nie zwróci, ale Królestwo musi trwać nadal…[/i]`,
      next: 'parchment',
    },
    parchment: {
      type: 'end',
      text: `Elf przybija do kolumny długi pergamin ze spisem wszystkich urzędników oraz pór ich przyjmowania. Odchodzi, splatając ręce za sobą, ciągle jeszcze kręcąc głową i pokrzykując o Lażaletach i tym podobnych…`,
      goto: 'staff',
    },
  },
})
