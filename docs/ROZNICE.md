# Różnice względem wersji w PHP

Zasady, wzory i teksty są przeniesione z kodu PHP. Ta lista wymienia miejsca, w których nowa wersja celowo działa inaczej:
najczęściej dlatego, że stara miała tam błąd, dawała się oszukać albo liczyła na odświeżanie strony.

## Wszędzie

- Każda akcja to jedna transakcja. Odmowa niczego nie zabiera, a dwa równoczesne kliknięcia nie wydadzą tych samych pieniędzy dwa razy.
- Rozpoczęta walka, wydarzenie albo pytanie na Moście Śmierci czeka w bazie, aż gracz je dokończy. Zamknięcie przeglądarki
  nie zabija postaci i nie pozwala uciec przed skutkami.
- Teksty graczy są zapisywane jako BBCode, bez HTML.
- Krótkie komunikaty mówią do postaci w jej rodzaju. Z długich opowieści odmieniają się tylko zadania.
- Hasła są haszowane przez Argon2, sesje siedzą w bazie, a konto można połączyć z Google lub Facebookiem.

## Konto, gracze, poczta i czat

- Zmiana adresu e-mail wymaga hasła, a restart postaci jednorazowego linku ważnego dobę. Konto można usunąć samemu.
- Restart więźnia przenosi go do Altary. W starej wersji zostawał w lochach bez wyroku, więc nigdy z nich nie wychodził.
  Po karnym wyczyszczeniu konta gracz nadal zbiera zioła; stara wersja gubiła je bez śladu.
- Trzy podpisy na fora to nowe obrazki SVG, bo tła w poprzedniej wersji były puste.
- Zgłoszenie błędu trafia jako list do osób z uprawnieniami technicznymi.
- Każdy nowy list zaczyna własny wątek. Blokada poczty nałożona przez obsługę naprawdę działa.
- Usunięcie wpisu z dziennika naprawdę go usuwa. Wpis zachowany można odznaczyć, a stare wpisy usunąć za jednym razem.
- Czat pokazuje ostatnie 50 wypowiedzi. W karczmie klanu działa wyrzucanie gości; stara wersja kończyła je błędem.

## Walka i magia

- Po 15 minutach bezczynności w walce inni mogą zaatakować. Postawa trwa do następnego ruchu, a własne ataki też męczą.
- Szybka walka powtarza się najwyżej 100 razy na kliknięcie, a energię zabierają tylko walki, które się odbyły.
- Szczegółowe raporty to prywatna strona trzymana 14 dni; stara wersja wysyłała je pocztą od „Herolda”.
- Działają `blood_frenzy` i `rusty_weapons`. Nieudany czar zabiera, tak jak w PHP, tylko turę i manę. Stary kod miał też utratę całej many i wybuch raniący maga, ale losował `rand(1,10)` i porównywał z progami 70 i 90, więc nigdy do nich nie dochodził. Autor zapewne chciał `rand(1,100)`; z takim losowaniem mag gotowy na Strażnika Skarbu przegrywa z nim mniej więcej co dziesiątą walkę. Trafienie i cios krytyczny przeliczają się, gdy sprzęt się zepsuje.
- Zaklinanie odmawia przed pobraniem kosztu. Mikstury leczniczej nie wypije ktoś zdrowy, a trucizny nikt.
- Rozejm po resecie liczy się od rzeczywistej godziny resetu i trwa 5 minut.

## Rzemiosło i Valary

- Dokańczanie rozpoczętej pracy nie daje już lepszych przedmiotów niż wykonanie jej za jednym razem.
- Energia jest pobierana tylko za wykonaną pracę, a błogosławieństwo znika dopiero przy próbie, której mogło pomóc.
- Relikty jubilerskie można robić na raty. Złomowanie oddaje sztabki według planu przedmiotu, więc nie da się na nim zarobić.
- Valary, które nie wystarczają na cały punkt, zostają u gracza. Zmiana nazwy przedmiotu nie zmienia jego kruszcu.

## Handel, sprzęt i domy

- Kupujący wysyła cenę, którą widział. Jeśli sprzedający zdążył ją zmienić, transakcja nie dojdzie do skutku.
- Oferty łączą się tylko przy tym samym towarze i tej samej cenie.
- „Wycofaj wszystko” dotyczy wyłącznie ofert z targu.
- Kradzież mikstur daje złodziejowi tyle, ile stracił sprzedawca. Pierścienie też można ukraść.
- Zioła neyla, rianon i orianis zniknęły, bo w poprzedniej wersji nie dało się ich zdobyć.
- Szafy są osobne w każdym mieście, a początkowy zapas Królewskiego Składu jest poprawny.

## Chowańce i kasyno

- Nagroda 1,2× należy się tylko na arenie magicznej.
- Martwego chowańca nie da się szpiegować ani zabić. Masowe akcje udają się w całości albo wcale.
- Kasyno zna wszystkie 52 karty (dotąd 51). Zakryta karta krupiera nie trafia do przeglądarki. Odejście od stołu nie kończy gry.

## Społeczność

- Kaplica ma formularze zamiast komend `!` i da się w niej wziąć ślub: w starej wersji rozmowa podczas ceremonii kończyła się
  błędem. Goście zostają w kaplicy do najbliższego resetu. Zawartego małżeństwa nie da się anulować.
- Oświadczyny złożone przez gracza, który usunął konto, znikają.
- Opublikowanych artykułów nie można zmieniać, a pustego numeru gazety wydać.
- Statystyki krainy, posągi i ranking są liczone na bieżąco. Pomoc, FAQ, encyklopedia, mapa i ranking są dostępne bez logowania.

## Wyprawy i podróże

- Walka i ucieczka zabierają najwyżej tyle energii, ile zostało.
- Zepsute, powtórzone i nieaktualne zagadki odpadły. Odpowiedź nie zależy od wielkości liter ani od przecinka w liczbie.
- Mapa astralna zużywa się przy wejściu na plan.
- Kto przegra wyścig po skarb za Portalem, wraca z niczym.

## Klany i strażnice

- Brak uprawnienia naprawdę blokuje. Rangi, członkowie i armie muszą należeć do własnego klanu, a przywództwa nie dostanie
  ktoś, kto dopiero prosi o przyjęcie.
- Klan musi mieć nazwę, bo bez niej nie dałoby się do niego wejść.
- Kto odchodzi z klanu, dostaje rangę, zostaje przyjęty albo odrzucony, temu mówi o tym dziennik. Przywódca dowiaduje się
  o odejściach, a o wydanych elementach astralnych tylko raz.
- Szczęśliwy zwycięzca wojny zabiera dodatkowe fragmenty astralne, a sojusznicy, którym należałoby się więcej, niż zrabowano,
  dzielą między siebie cały łup. W starej wersji takie bitwy kończyły się błędem.
- Usunięcie konta przywódcy przekazuje klan członkowi z najdłuższym stażem.
- Gdy strażnica zmaleje, kupiec odkupuje najwyżej tyle machin, ile w niej stoi. Dziennik uprzedza, że nieopłacona strażnica
  niszczeje.
- Jednego pierścienia nie da się założyć weteranowi na obie ręce.

## Łotrzykowie i lochy

- Zabić można tylko tę bestię w cudzej strażnicy, którą łotrzyk wcześniej wypatrzył. Lista jest na profilu właściciela.
- Gracze młodsi niż 4 dni są chronieni; stary opis mówił o trzech.
- Lochy podają dokładną porę zwolnienia, licząc 11 resetów na dobę.

## Władze

- Lista uprawnień jest stała, więc rangami zarządza się w jednej tabeli. Nikt nie nada uprawnienia, którego sam nie ma,
  nie ukarze kogoś stojącego wyżej i nie odbierze władzy ostatniemu administratorowi.
- Sędzia naprawdę rozdaje rangi prawników i ławników; w starej wersji ta strona kończyła się błędem.
- Działania władz trafiają do osobnego dziennika. Jego wyczyszczenie zostawia wpis, kto to zrobił.
- Blokada konta od razu kończy sesje. Blokada poczty zawiadamia gracza, a ułaskawiony więzień dowiaduje się, komu zawdzięcza wolność.
- Wielokrotne konta wykrywa porównanie logowań, rejestracji i skrzynek; równe hasła nie dają już takich samych skrótów.
- Listy e-mail do wszystkich wychodzą w tle. Restart serwera w trakcie wysyłki przerywa ją.
- Nową erę można zacząć tylko przy zamkniętej grze i po wpisaniu „NOWA ERA”. Konta, profile, rangi, reputacja i osiągnięcia
  zostają, a dorobek, klany i strażnice przepadają. Znikają też konta zbanowane po ID lub adresie e-mail.

## Zadania i zdarzenia losowe

- Zadanie zaczyna się tylko tam, gdzie gracz naprawdę jest, a panel mistrza gry włącza je i zmienia ich miejsce, szansę i dzień.
- Nikt nie traci w zadaniu więcej złota, energii ani życia, niż ma. Łapówka u strażników Proroka wymaga pieniędzy, a rezygnacja
  nie ratuje przed lochami.
- Ucieczka z zagazowanej kopalni naprawdę daje mithril, a doświadczenie zależy od tego, jak się skończyła.
- Samouczek opisuje nowy wygląd gry. Sam wita gracza dopiero po stworzeniu postaci.
- Liczba osób objętych zdarzeniem obejmuje tylko te, którym naprawdę coś się stało.
- Herold ogłasza zdarzenia w Wieściach. Stara wersja miała te opowieści, ale nigdy ich nie pokazała.

## Czego brakuje

- Konta i dorobek graczy ze starej bazy MySQL nie są przenoszone.
- W otrzymanej paczce 110 obrazków było pustych (potwory, chowańce, rasy). Gra ich nie pokazuje; wystarczy podstawić
  prawdziwe pliki i dodać je na odpowiednich stronach. Ryciny budynków klanowych i medale miały tylko zepsutą
  przezroczystość, więc zostały naprawione.
- `laboratory.php` był niedokończonym szkicem, do którego nic nie prowadziło, więc nie ma odpowiednika.
- Adresy rankingów na stronie „Głosuj na nas!” są przepisane ze starej wersji i nie były sprawdzane.
