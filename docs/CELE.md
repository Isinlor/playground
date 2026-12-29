# Dwa główne cele gry

W każdej erze jest jeden bohater i jeden zwycięski klan. Oba miejsca zwalnia dopiero nowa era, którą ogłasza administrator.

## Strażnik Skarbu

**Droga.** Gracz zbiera w kanałach pod Meredith 10 kawałków mapy skarbów i idzie za starcem ze stajni, który tę mapę zabiera.
W portalu wybiera walkę albo odwrót.

- Odwrót bez walki, śmierć i zdobycie skarbu odsyłają do Meredith i zabierają całą energię.
- Kto ucieknie w trakcie walki, nie traci energii i stoi nadal przed skarbcem, więc może od razu spróbować jeszcze raz.

**Przeciwnik.** 100 000 życia i po 25 000 siły, zręczności, szybkości i wytrzymałości, zawsze dokładnie tyle samo. Walka jest
turowa, bez ciosów krytycznych i bez limitu rund. Strażnik jest szybszy od każdego żołnierza, więc zadaje po kilka ciosów na
rundę. O wyniku decyduje więc to, czy obrona gracza przekracza 25 000.

**Kto może wygrać.** Wojownik, barbarzyńca i mag. Tak wyglądały zwycięskie postacie, wyhodowane od pierwszego poziomu:

| Klasa       | Poziom | Najważniejsze cechy                                   | Broń                                          | Rundy | Życie po walce |
| ----------- | ------ | ----------------------------------------------------- | --------------------------------------------- | ----- | -------------- |
| Wojownik    | 217    | siła 19 089, wytrzymałość 24 918, zręczność 3839      | łuk kompozytowy i strzały dziewięciu rodzajów | 142   | 1975 / 2607    |
| Barbarzyńca | 231    | siła 26 565, wytrzymałość 24 886, zręczność 2699      | miecz i tarcza ze sklepu                      | 75    | 2769 / 3005    |
| Mag         | 215    | inteligencja 18 652, siła woli 12 975, zręczność 4850 | najsilniejszy znany czar bojowy               | 32    | 1101 / 1299    |

To postacie z pierwszej ery, w której cała trójka budowała też machinę. Gdy gracz zajmuje się tylko własnym rozwojem, idzie to
szybciej: barbarzyńca stanął przed Strażnikiem w drugiej erze 684. dnia na poziomie 231, a mag w trzeciej 480. dnia
na poziomie 201.

Na co uważać:

- Łuk traci wytrzymałość przy każdym strzale, a sklepowy ma jej 40 i pęka w trakcie walki. Kompozytowy („Łuk ćwiczebny”
  z sosny, leszczyny, cisu i wiązu) wytrzymuje 640 strzałów.
- Kołczan mieści 35 strzał, a walka trwa dłużej, więc łucznik bierze po kołczanie wielu rodzajów. W PHP zmiana kołczanu
  w walce kasowała resztę pęku, dlatego wojownik z tabeli sięgał po każdy rodzaj tylko raz. Bez strzał zostaje mu ucieczka.
- Magowie zużyli w wygranych walkach 2882 i 6944 punkty many. Bez many zostają im pięści, więc zapas musi starczyć także
  na nieudane czary.

**Nagroda.** Pierwszy zwycięzca wybiera jeden z czterech artefaktów, dostaje rangę bohatera i miejsce w galerii. Następni
w tej samej erze zastają pusty skarbiec i wracają przez portal z pustymi rękami.

Wszystkie cztery artefakty są magiczne, a barbarzyńca nie może nosić magicznych przedmiotów. Tak było też w wersji PHP: może
mieć artefakt w plecaku, ale nie może go założyć.

## Astralna Machina

Klan musi mieć magazyn astralny, zebrać 128 komponentów i włożyć w budowę 20 000 energii, najwyżej 1000 dziennie. Sama budowa
trwa więc co najmniej 20 dni.

| Komponenty           | Potrzeba            | Skąd                                                               |
| -------------------- | ------------------- | ------------------------------------------------------------------ |
| Magiczne składniki   | 8, 8, 6, 6, 4, 4, 2 | z ciał strażników siedmiu astralnych planów (szansa od 90% do 60%) |
| Magiczne konstrukcje | 10, 8, 6, 4, 2      | kuźnia; liczy się suma kowalstwa i stolarstwa                      |
| Magiczne mikstury    | 10, 8, 6, 4, 2      | pracownia alchemiczna                                              |
| Magiczna biżuteria   | 10, 8, 6, 4, 2      | pracownia jubilerska                                               |

- Na każdy astralny plan prowadzi mapa z 5 fragmentów, a każdy komponent powstaje z planu z 15 fragmentów. Fragmenty
  wypadają podczas wędrówek, więc klan zbiera je wspólnie w magazynie.
- Szansa na udany komponent to `umiejętność × (5 − poziom) / 20`, licząc poziomy od zera, najwyżej 95%.
- Całość kosztuje około 400 000 energii klanu. Najdłużej trwają drewno, metale i kryształy, dlatego opłaca się podział ról:
  kowal, jubiler i alchemik, który także rąbie drewno i wytapia metale.

Trzy postacie zaczynające od zera, które jednocześnie rosły na Strażnika, ukończyły machinę 855. dnia. Zwycięski klan trafia do
Hali Chwały, a drugiej machiny w tej erze nikt już nie zbuduje. Z magazynu znikają magiczne składniki; konstrukcje, mikstury
i biżuteria zostają, tak jak w PHP.

## Jak to sprawdzamy

- `e2e/tests/objectives.global.spec.ts` rozgrywa oba cele w przeglądarce z prawdziwymi kośćmi, zaczynając od gotowych postaci.
- `pnpm playthrough` gra od pierwszego dnia przez publiczne API, bez zmian w bazie poza resetami i nadaniem administratora:
  w pierwszej erze oba cele trzema postaciami, w drugiej barbarzyńca, w trzeciej mag. `PLAYTHROUGH_RESUME=1` wznawia przerwaną
  rozgrywkę. Liczby powyżej pochodzą z jednej rozgrywki bez przerw, a nie ze średniej z wielu.
- `pnpm parity --areas objectives` toczy walki ze Strażnikiem i strażnikami astralnych planów w PHP i w nowej grze. Rozgrywka
  zapisuje w `e2e/parity/winners.json` każdą postać tuż przed walką, więc porównanie powtarza walki tych samych zwycięzców.
