import type { PlaceKey } from '@orodlin/shared'
import { defineQuest, type EndNode, type Quest, type QuestPlace } from '../dsl.ts'
import { retired } from './defaults.ts'

/** Obwieszczenie zastępujące podczas pożaru cały budynek: jeden ekran, po którym gracz wchodzi do środka. */
const notice = (title: string, place: QuestPlace & PlaceKey, text: string, image?: EndNode['image']): Quest =>
  defineQuest({
    title: `Wielki pożar: ${title}`,
    defaults: retired(place),
    start: 'notice',
    nodes: { notice: { type: 'end', text, image, goto: place } },
  })

export const fireAudienceNotice = notice(
  'odwołane audiencje',
  'staff',
  `Z powodu pożaru i chaosu, jaki powstał w Królestwie, wszystkie audiencje zostają odwołane. Mieszkańców Królestwa prosi się o pozostanie w domach, nieopuszczanie miasta i zachowanie spokoju.`,
)

export const fireMonumentsNotice = notice(
  'zgliszcza Ekranu',
  'monuments',
  `Widzisz jedynie zgliszcza. Po dawnej tablicy ogłoszeń pozostało jedynie kilka stopionych przez ogień kawałków szkliwa. Minie wiele czasu, zanim magiczny artefakt zostanie odbudowany.`,
)

export const fireJailNotice = notice(
  'lochy',
  'jail',
  `Miejskie lochy zostały podpalone przez nieznanych sprawców. Wszyscy przestępcy uciekli…

Gwardia Królewska niestrudzenie doprowadza ich z powrotem, ale wystarczy chwila nieuwagi (na przykład przybycie kolejnej grupki gapiów), by udało im się czmychnąć.`,
)

export const fireLibraryNotice = notice(
  'Biblioteka',
  'library',
  `Biblioteka: bastion kultury, wyspa wiedzy, oaza sztuki. Miejsce otwarte dla wszystkich, nikogo niefaworyzujące ani nikogo nieszykanujące.

Od lat spełniała swoją funkcję, nie biorąc udziału w walkach o władzę, wyznawców ani wpływy. Tym większe było zaskoczenie, gdy po zapadnięciu nocy silna eksplozja zburzyła jedną ze ścian. Wysuszonym kartom ksiąg nie potrzeba było wiele, by zająć się ogniem, który w błyskawicznym tempie opanował cały budynek. Pożar nie trwał długo, ale jego skutki były dotkliwe. Wiedza gromadzona od lat została utracona, zredukowana do popiołu.

Sam budynek był w tragicznym stanie: zapadnięty dach, poczerniałe ściany i wypalone dziury w miejscach dawnych okien były świadectwem siły żywiołu. I o ile odbudowa gmachu nie stanowiła większego problemu, o tyle zniszczone przez ogień książki, zwoje, mapy oraz inne dokumenty były nie lada stratą dla Królestwa.`,
  { src: '/images/quests/fabular_events/burning.jpg', alt: 'Płonąca Biblioteka' },
)

export const fireTempleNotice = notice(
  'Świątynia',
  'temple',
  `Pożar, jaki zapanował w mieście, dotarł także do Świątyni. Nadpalony został dach oraz kilka naw. Dlatego naczelni kapłani poszukują ochotników do prac naprawczych. Każda pomocna dłoń będzie stanowić nieocenioną pomoc przy odbudowie Świątyni, ku chwale całego Panteonu Bóstw Orodlinu.`,
)
