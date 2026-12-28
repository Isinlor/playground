# Dwa główne cele gry

W każdej erze jest jeden bohater i jeden zwycięski klan. Oba miejsca zwalnia dopiero nowa era, którą ogłasza administrator.

## Strażnik Skarbu

**Droga.** Gracz zbiera w kanałach pod Meredith 10 kawałków mapy skarbów, idzie za starcem ze stajni i w portalu wybiera
walkę. Mapa przepada przy każdym wyniku, a walka albo ucieczka zabiera całą energię.

**Przeciwnik.** 100 000 życia i po 25 000 siły, zręczności, szybkości i wytrzymałości, zawsze dokładnie tyle samo. Walka jest
turowa, bez ciosów krytycznych i bez limitu rund. Strażnik jest szybszy od każdego żołnierza, więc zadaje po kilka ciosów na
rundę. O wyniku decyduje więc to, czy obrona gracza przekracza 25 000.

**Kto może wygrać.** Wojownik, barbarzyńca i mag. Tak wyglądały zwycięskie postacie, wyhodowane od pierwszego poziomu:

| Klasa       | Poziom | Najważniejsze cechy                                   | Broń                                      | Rundy | Życie po walce |
| ----------- | ------ | ----------------------------------------------------- | ----------------------------------------- | ----- | -------------- |
| Wojownik    | 219    | siła 20 041, wytrzymałość 26 210, zręczność 4004      | łuk kompozytowy i 25 zapasowych kołczanów | 55    | 2382 / 2631    |
| Barbarzyńca | 229    | siła 26 546, wytrzymałość 25 370, zręczność 2714      | miecz i tarcza ze sklepu                  | 93    | 2692 / 2979    |
| Mag         | 231    | inteligencja 22 843, siła woli 15 891, zręczność 6423 | najsilniejszy znany czar bojowy           | 14    | 1334 / 1395    |

To postacie z pierwszej ery, w której cała trójka budowała też machinę. Gdy gracz zajmuje się tylko własnym rozwojem, idzie to
szybciej: barbarzyńca wygrał w drugiej erze 679. dnia na poziomie 232, a mag w trzeciej 475. dnia na poziomie 197.

Na co uważać:

- Łuk traci wytrzymałość przy każdym strzale, a sklepowy ma jej 40 i pęka w trakcie walki. Kompozytowy („Łuk ćwiczebny”
  z sosny, leszczyny, cisu i wiązu) wytrzymuje 640 strzałów.
- Bez strzał łucznikowi zostaje ucieczka. W próbnej rozgrywce wojownik stracił tak pierwszą mapę.
- Mag zużył w wygranej walce 1313 punktów many. Bez many zostają mu pięści, więc zapas musi starczyć także na nieudane czary.

**Nagroda.** Pierwszy zwycięzca wybiera jeden z czterech artefaktów, dostaje rangę bohatera i miejsce w galerii. Następni
w tej samej erze wracają z pustymi rękami.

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

Trzy postacie zaczynające od zera, które jednocześnie rosły na Strażnika, ukończyły machinę 893. dnia. Zwycięski klan trafia do
Hali Chwały, komponenty znikają z magazynu, a drugiej machiny w tej erze nikt już nie zbuduje.

## Jak to sprawdzamy

- `e2e/tests/objectives.global.spec.ts` rozgrywa oba cele w przeglądarce z prawdziwymi kośćmi, zaczynając od gotowych postaci.
- `pnpm playthrough` gra od pierwszego dnia przez publiczne API, bez zmian w bazie poza resetami i nadaniem administratora:
  w pierwszej erze oba cele trzema postaciami, w drugiej barbarzyńca, w trzeciej mag. `PLAYTHROUGH_RESUME=1` wznawia przerwaną
  rozgrywkę. Program powstał razem z rozgrywką i był w jej trakcie poprawiany, więc wynik z tabel to jedna rozgrywka
  z przerwami, a nie średnia z wielu.
