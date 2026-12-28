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
- Trzy podpisy na fora to nowe obrazki SVG, bo tła w poprzedniej wersji były puste.
- Zgłoszenie błędu trafia jako list do osób z uprawnieniami technicznymi.
- Każdy nowy list zaczyna własny wątek. Blokada poczty nałożona przez obsługę naprawdę działa.
- Usunięcie wpisu z dziennika naprawdę go usuwa, a wpisy zachowane przetrwają czyszczenie.
- Karczmarz odpowiada na każde „Karczmarzu…”; czat pokazuje ostatnie 50 wypowiedzi.
- Licznik odwiedzin profilu liczy tylko cudze wizyty. Po usunięciu konta małżonka zostaje wdowiec albo wdowa.
- Polecenia graczy są, tak jak dotąd, tylko liczone: stara wersja nie wypłacała za nie nagrody.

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

- W ankiecie głosuje się raz na konto.
- Kaplica ma formularze zamiast komend `!`. Data ślubu musi być w przyszłości, a zawartego małżeństwa nie da się anulować.
- Opublikowanych artykułów nie można zmieniać, a pustego numeru gazety wydać.
- Własnych tekstów w Bibliotece nie można oceniać.
- Statystyki krainy, posągi i ranking są liczone na bieżąco. Pomoc, FAQ, encyklopedia, mapa i ranking są dostępne bez logowania.

## Wyprawy i podróże

- Na Moście Śmierci wystarczy poprawna odpowiedź. PHP miało w kilku literówki i uznawało tylko „Mroczny Palladyn” czy „Wileki Skorpion”.
- Nieudana ucieczka przed potworem zawsze kończy się walką. W PHP strona czasem ogłaszała przy tym, że się powiodła.
- Banda piratów, przed którą się uciekło, nie rozmnaża następnego spotkanego potwora.
- Mapa astralna zużywa się przy wejściu na plan, a nie po walce, której i tak nie da się uniknąć.
- Nagrodę ze Strażnika Skarbu odbiera tylko ten, kto go pokonał; w PHP wystarczał adres strony.
- Szatę Pierwszych, jedną z tych nagród, można założyć. W PHP miała typ, którego gra nie znała.

## Klany i strażnice

- Brak uprawnienia naprawdę blokuje. Rangi, członkowie i armie muszą należeć do własnego klanu, a przywódcy nie można usunąć.
- W wojnie klanów walczą tylko mieszkańcy koszar, także sojusznicy. Sprzęt idzie do walki od najlepszego i może przepaść.
- Zwycięzca zabiera jeden element astralny, a nie cały zapas. Machina zużywa komponenty i bez kompletu nie ruszy.
- Nazwa i skrót klanu są niepowtarzalne bez względu na wielkość liter.
- Chowańce z upadłej strażnicy wracają na Polanę, a zabite w bitwie przepadają.
- Usunięcie konta przywódcy przekazuje klan członkowi z najdłuższym stażem.

## Łotrzykowie i lochy

- Okradanie klanu przynosi łup. W starej wersji udział zaokrąglał się do zera, więc złodziej zawsze wracał z niczym.
- Poziomy zabezpieczeń skrytki naprawdę chronią przed włamaniem.
- Wybór łupu, tematu albo magazynu bez dość wysokiej umiejętności kończy się odmową, a nie losowaniem po cichu.
- Kradzież mikstury z sakiewki zabiera dokładnie jedną sztukę. Skradzione strzały trafiają do kołczanów złodzieja.
- Zabić można tylko tę bestię w cudzej strażnicy, którą łotrzyk wcześniej wypatrzył. Lista jest na profilu właściciela.
- Gracze młodsi niż 4 dni są chronieni; stary opis mówił o trzech. Odporni łotrzykowie nie mogą też szpiegować.
- Kaucja nigdy nie obniża zdrowia więźnia. Lochy podają dokładną porę zwolnienia, licząc 11 resetów na dobę.

## Władze

- Lista uprawnień jest stała, więc rangami zarządza się w jednej tabeli. Nikt nie nada uprawnienia, którego sam nie ma,
  nie ukarze kogoś stojącego wyżej i nie odbierze władzy ostatniemu administratorowi.
- Działania władz trafiają do osobnego dziennika. Jego wyczyszczenie zostawia wpis, kto to zrobił.
- Blokada konta od razu kończy sesje. Blokada poczty zawiadamia gracza.
- Wielokrotne konta wykrywa porównanie logowań, rejestracji i skrzynek; równe hasła nie dają już takich samych skrótów.
- Listy e-mail do wszystkich wychodzą w tle. Restart serwera w trakcie wysyłki przerywa ją.
- Nową erę można zacząć tylko przy zamkniętej grze i po wpisaniu „NOWA ERA”. Konta, profile, rangi, reputacja i osiągnięcia
  zostają, a dorobek, klany i strażnice przepadają. Znikają też konta zbanowane po ID lub adresie e-mail.
- Tak jak dotąd grzywna może wpędzić gracza w długi, a przy kaucji 0 każdy może uwolnić więźnia za darmo.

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
