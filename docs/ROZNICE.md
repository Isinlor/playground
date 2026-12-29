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

Wzory, kolejność rzutów i osobliwości silnika są takie jak w PHP; sprawdza je `pnpm parity` (patrz README). Różni się to:

- W walce turowej można zmienić broń i kołczan bez strat. PHP kasowało nową broń przy pierwszym zadrapaniu, a z pęku
  strzał zostawiało tylko jeden kołczan.
- Przejście na inną stronę w trakcie walki nie zabija postaci. Po 15 minutach bezczynności w walce inni mogą zaatakować.
- Zatrutej broni, pustego kołczanu ani obcego czaru nie da się użyć, podmieniając numer w formularzu.
- Pokonany w pojedynku nie traci kawałka mapy skarbów. PHP ogłaszało taki łup, ale go nie zapisywało.
- Szczegółowe raporty to prywatna strona trzymana 14 dni; stara wersja wysyłała je pocztą od „Herolda”.

## Rzemiosło i Valary

- Huta podaje przy sztabkach tyle energii, ile naprawdę pobierze. Stara strona liczyła szacunek z innego wzoru niż samo wytapianie.
- Kurs Valarów zmienia się od razu po głównym resecie. Stara wersja pamiętała poprzedni dzień ery nawet przez cztery godziny.
- Zioła zbiera się tylko w mieście, w którym rosną. Stara wersja pilnowała tego na liście pól, ale nie przy samym zbiorze.

## Handel, sprzęt i domy

- Kupujący wysyła cenę, którą widział. Jeśli sprzedający zdążył ją zmienić, transakcja nie dojdzie do skutku.
- Wycofanie wszystkich ofert oddaje każdą rzecz raz. Stara wersja potrafiła przy tym rozmnożyć towar.
- Nasiona dokłada się do oferty z zapasu nasion; stara wersja zabierała zamiast nich illani. Wystawionej mikstury nie da
  się „dołożyć” do niej samej, bo towar przepadał.
- Strzały w szafie liczą się co do sztuki, więc przekładanie kołczanów nie dodaje ani nie odbiera strzał.
- Cenę chowańca na targu zmienia tylko jego właściciel, a w świątyni służy się pełnymi punktami.
- Współlokator dziedziczy po restarcie właściciela tylko domy w miastach, w których sam nie mieszka. W starej wersji
  drugi dom w tym samym mieście i tak był niedostępny.
- Zioła neyla, rianon i orianis zniknęły, bo w poprzedniej wersji nie dało się ich zdobyć.

## Kasyno

- Zakryta karta krupiera nie trafia do przeglądarki. Odejście od stołu nie kończy gry.

## Społeczność

- Kaplica ma formularze zamiast komend `!` i da się w niej wziąć ślub: w starej wersji rozmowa podczas ceremonii kończyła się
  błędem. Goście zostają w kaplicy do najbliższego resetu. Zawartego małżeństwa nie da się anulować.
- Oświadczyny złożone przez gracza, który usunął konto, znikają.
- Opublikowanych artykułów nie można zmieniać, a pustego numeru gazety wydać.
- Statystyki krainy, posągi i ranking są liczone na bieżąco. Pomoc, FAQ, encyklopedia, mapa i ranking są dostępne bez logowania.

## Wyprawy i podróże

- Na Moście Śmierci wystarczy poprawna odpowiedź. PHP miało w kilku literówki i uznawało tylko „Mroczny Palladyn” czy „Wileki Skorpion”.
- Nieudana ucieczka przed potworem zawsze kończy się walką. W PHP strona czasem ogłaszała przy tym, że się powiodła.
- Banda piratów, przed którą się uciekło, nie rozmnaża następnego spotkanego potwora.
- Mapa astralna zużywa się przy wejściu na plan, a nie po walce, której i tak nie da się uniknąć.
- Nagrodę ze Strażnika Skarbu odbiera tylko ten, kto go pokonał; w PHP wystarczał adres strony.
- Szatę Pierwszych, jedną z tych nagród, można założyć. W PHP miała typ, którego gra nie znała.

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
  Te, których w PHP nie dało się spotkać, są na początku wyłączone.
- Ucieczka z zagazowanej kopalni daje mithril, a doświadczenie zależy od tego, jak się skończyła. W PHP brakowało tego ekranu.
- Samouczek opisuje nowy wygląd gry.
- O zarazie wśród chowańców właściciel dowiaduje się z dziennika. W PHP ten wpis przepadał przez zepsute zapytanie.

## Czego brakuje

- Konta i dorobek graczy ze starej bazy MySQL nie są przenoszone.
- W otrzymanej paczce 110 obrazków było pustych (potwory, chowańce, rasy). Gra ich nie pokazuje; wystarczy podstawić
  prawdziwe pliki i dodać je na odpowiednich stronach. Ryciny budynków klanowych i medale miały tylko zepsutą
  przezroczystość, więc zostały naprawione.
- `laboratory.php` był niedokończonym szkicem, do którego nic nie prowadziło, więc nie ma odpowiednika.
- Adresy rankingów na stronie „Głosuj na nas!” są przepisane ze starej wersji i nie były sprawdzane.
