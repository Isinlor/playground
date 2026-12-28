# Architektura

Orodlin to monorepo pnpm w TypeScripcie:

| Katalog           | Zawartość                                                                                                        |
| ----------------- | ---------------------------------------------------------------------------------------------------------------- |
| `packages/shared` | Słowniki (rasy, surowce, umiejętności), mapa miejsc `PLACES`, walidacja, BBCode, wzory używane przez obie strony |
| `apps/server`     | Fastify + tRPC + Drizzle (PostgreSQL); cała logika gry                                                           |
| `apps/web`        | Vue 3 + Vite; tylko wyświetla stan i wysyła akcje                                                                |
| `e2e`             | Testy Playwright, które grają w prawdziwą grę w przeglądarce                                                     |

Interfejs jest po polsku, więc teksty leżą wprost w szablonach i komunikatach serwera.

## Serwer

### Moduł

Każda dziedzina gry ma katalog `apps/server/src/modules/<nazwa>/`:

- `schema.ts` – tabele należące tylko do tej dziedziny (wspólne są w `core/schema.ts`);
- `router.ts` – strony (query) i akcje (mutation);
- `hooks.ts` – `seed`, `every` (każdy reset), `daily` (reset o północy), `resetPlayer` (restart postaci);
- `service.ts` – funkcje dla innych modułów. Moduły wołają się tylko przez `service.ts`.

### Strony i akcje

```ts
export const bankRouter = router({
  overview: page.meta({ at: 'town' }).query(({ ctx }) => ({ gold: ctx.me.gold })),

  deposit: action
    .meta({ at: 'town' })
    .input(z.object({ amount: rules.amount }))
    .mutation(async ({ ctx, input }) => {
      await ctx.actor.pay(input.amount) // rzuca GameError, gdy brakuje złota
      await ctx.actor.earnToBank(input.amount)
      return done(`Zdeponowałeś ${formatNumber(input.amount)} sztuk złota.`)
    }),
})
```

- `page` daje `ctx.me`, `ctx.db`, `ctx.permissions`. Zapytanie niczego nie zmienia.
- `action` otwiera transakcję i blokuje wiersz gracza (`FOR UPDATE`). `ctx.actor` ma metody `pay`, `earn`,
  `spendEnergy`, `take`, `give`, `raise`, `gainExp`, `log`, `update`. Rzucony błąd cofa wszystko.
- Drugiego gracza wczytuje się przez `lockPlayer` / `lockPlayers`. Akcja, która zmienia obu graczy, podaje w `meta.locks`
  nazwę pola z numerem drugiego (`meta({ locks: 'playerId' })`): obaj zostają wtedy zablokowani w stałej kolejności,
  zanim akcja się zacznie, więc dwóch atakujących się nawzajem graczy nie zakleszczy bazy. Gdy wystarczy mu coś dodać, użyj `giveGold`,
  `giveResource`, `addItem`: nie wymagają blokady.
- Warunki wstępne podaje `meta`: `at`, `can`, `staffAnywhere`, `alive`, `during`, `incomplete` (opis w `core/trpc.ts`).
- Odmowa to `fail('…')`, `forbid()`, `notFound()` albo `must(wartość, '…')`.
- Akcja zwraca `done(komunikat, { tone?, goto?, …dane })`. Klient pokazuje komunikat, a `goto` przenosi gracza.
- Losowość pochodzi wyłącznie z `rng` (`core/rng.ts`). Dzięki temu testy mogą ustalić wynik rzutu.
- Tekst gracza jest BBCode. Trafia do bazy bez zmian, a na ekran przez `renderBBCode`. HTML nie jest nigdzie zapisywany.
  Nazwy wstawiane do dziennika przechodzą przez `escapeBBCode`, gracze przez `playerTag`.

### Rynki

Lista ofert ma jeden wzorzec, od bazy po tabelę. Serwer opisuje wejście przez `marketInput(kolumny, filtry)`, składa zapytanie
z własnymi warunkami i oddaje je do `marketPage` (`core/market.ts`), które sortuje, liczy oferty i zwraca jedną stronę.
Klient trzyma sortowanie, stronę i filtry w `useListing`, przekazuje `listing.input` do `useGameQuery` z opcją `keepPrevious`
(stara strona zostaje na ekranie, aż przyjdzie nowa) i rysuje całość z `FilterForm`, `DataTable remote` i `PageNav`.
Zakup wysyła cenę, którą gracz widział, a serwer odmawia, gdy sprzedawca ją w tym czasie zmienił.
Przykład: `modules/cores/market.ts` i `CoreMarketPage.vue`.

Rynki przedmiotów, pierścieni, minerałów, ziół, mikstur i elementów astralnych to jeden kram (`modules/market/stall.ts`).
Każdy rynek opisuje obiektem `Stall`, skąd towar się bierze, dokąd wraca i jak się nazywa, a `stallActions` tworzy z tego
wystawienie, dołożenie, zmianę ceny, wycofanie, zakup i kradzież. Stronę rysuje wspólny `MarketPage.vue`.
Kradzieże wykonuje `commitTheft` z `modules/rogue/service.ts`: miejsce kradzieży podaje szansę, łup i wyrok.

### Przebiegi wieloetapowe

Walka turowa, wyprawa i zadanie zapisują stan w tabeli `encounters` (`saveEncounter`, `endEncounter`). Dopóki trwa
przebieg, inne akcje są odrzucane, chyba że mają `meta.during` z jego rodzajem. Klient pokazuje wtedy odnośnik powrotny.

### Walka

Silnik (`modules/combat/engine.ts`) nie zna bazy: dostaje zdjęcia uczestników, rozgrywa ciosy przez `rng` i zwraca ich
nowy stan oraz opis w BBCode. Odwzorowuje klasy `Fighter` i `Monster` z PHP co do rzutu, więc każdą zmianę zasad trzeba
sprawdzić przez `pnpm parity walka pojedynek Strażnik astralny`. Zapisem skutków (życie, mana, zużycie, umiejętności, łup, śmierć) zajmują się trzy tryby
walki. Inne moduły korzystają tylko z `modules/combat/service.ts`:

```ts
// 1. Przeciwnicy: z okolicy i poziomu, z listy numerów albo wymyśleni na miejscu (`MonsterSpec`).
const range = { location: actor.row.location, minLevel: 5, maxLevel: 12 }
const enemies = await pickMonsters(tx, actor.row, range, { count: 3 })

// 2a. Cała walka od razu. Wynik i zdobycze są już zapisane; energię pobiera wywołujący.
const { outcome, summary, report } = await quickFight(actor, enemies, { repeat: 1, statLoss: true })

// 2b. Walka turowa na stronie `/walka`. Po niej gracz wraca na `returnTo`…
return done('Potwór staje ci na drodze!', { goto: await startTurnFight(actor, enemies, { returnTo: '/gory' }) })

// …albo historię ciągnie moduł, który walkę rozpoczął (rejestracja raz, na poziomie pliku z routerem).
onFightEnd('portal', async (actor, { outcome, data, foes }) => {
  if (outcome !== 'victory') return { goto: '/miasto' }
  await saveEncounter(actor.tx, actor.id, { kind: 'portal', path: '/portal', state: nextRoom(data) })
  return { message: 'Droga wolna.', goto: '/portal' }
})
await startTurnFight(actor, enemies, { returnTo: '/portal', origin: 'portal', data: { room: 3 } })
```

- `outcome` to `victory`, `defeat`, `draw` (po 24 rundach) albo, tylko w walce turowej, `escape`.
- `startTurnFight` zapisuje przebieg `fight` w miejscu dotychczasowego, więc własny stan trzeba przekazać w `data`
  (JSON). Funkcja z `onFightEnd` działa w transakcji akcji „Dalej”, gdy gracz zamyka opis walki; przebiegu `fight` już
  wtedy nie ma. Skutki walki, także śmierć, zapisały się wcześniej, z ostatnim ciosem.
- Zasady (`FightRules`) można zmienić dla obu trybów: `criticals`, `statLoss` (śmierć odbiera część cechy), a w walce
  turowej także `maxRounds: null` (walka do końca) i `pace` (na arenie i w zadaniach tempo liczy się nieco inaczej).
- Szybka walka przyjmuje tylko stado: wszystkie `enemies` to ten sam `MonsterSpec`, a ich życie jest wspólne. W walce
  turowej każdy potwór jest osobnym celem i mogą być różne.
- `escapeBeforeFight(actor, enemies)` rozstrzyga ucieczkę, zanim walka się zacznie; po nieudanej trzeba ją rozpocząć.
- `duel(actor, defenderId)` to pojedynek graczy z wszystkimi odmowami, łupem i wpisami w obu dziennikach. Akcja, która
  go wywołuje, musi mieć `meta.locks`.
- `healingCost`, `pricePerHp` i `resurrect` zwracają cenę lub gotowy komunikat i rzucają odmowy.
- Każde błogosławieństwo wyczerpuje się w pierwszej walce; rzemieślnicze daje w niej zręczność.
- Na walkę wpływają dwa zdarzenia świata, oba tylko na magów: `magic_breakthrough` i `antimagic_field`.

W testach kolejność rzutów jest stała. Gotowe zestawy (`summoned`, `strike`, `punch`…) są w `e2e/support/combat.ts`.

### Zadania

Zadanie (`modules/quests/quests/*.ts`) to dane: graf ekranów wraz z tekstami, opisany przez `defineQuest`. TypeScript sprawdza,
czy każde przejście prowadzi do istniejącego ekranu, a `engine.test.ts`, czy do każdego da się dojść. Nowe zadanie to jeden
plik i jeden wpis w `registry.ts`; kolejność wpisów to pierwszeństwo.

```ts
export const oldBridge = defineQuest({
  title: 'Stary most',
  defaults: { enabled: true, place: 'forest', chance: 10, day: null }, // gdzie, jak często i czy tylko jednego dnia roku
  start: 'toll',
  nodes: {
    toll: {
      type: 'choice',
      text: 'Troll patrzy na Ciebie z góry. {Zapłaciłeś|Zapłaciłaś} kiedyś mniej…',
      options: [
        { label: 'Płacę', to: 'across' },
        { label: 'Skaczę!', to: 'jump' },
      ],
    },
    jump: { type: 'test', passes: ({ agility }) => agility > rng.int(1, 100), pass: 'across', fail: 'river' },
    across: { type: 'end', text: 'Droga wolna.', effects: { exp: 20, gold: -100 }, goto: 'forest' },
    river: {
      type: 'end',
      text: 'Woda jest zimna.',
      effects: ({ hp }) => ({ hp: -Math.ceil(hp / 2) }),
      goto: 'forest',
    },
  },
})
```

- Ekrany: `text`, `choice`, `test` (cichy), `riddle` (trzy próby), `fight` (walka turowa) i `end`. Skutki wejścia na ekran
  liczy silnik, a `journey.ts` zapisuje je i pokazuje graczowi. Życie i magia
  nie spadną poniżej zera, ale złoto i energia mogą.
- Zadanie z zaproszeniem (`teaser`) gracz zaczyna sam. Pozostałe zaczynają się podczas odwiedzin strony: zapytanie
  `shell.quests` mówi, że coś tu może czekać, a losuje dopiero mutacja `quests.visit`. Akcje wędrówek wołają
  `startRandomQuest(actor, 'sewers')` i przekazują wynik do `goto`.
- Mistrzowie gry włączają zadania i zmieniają ich miejsce, szansę i dzień na stronie `/panel/zadania`.
- Każde zadanie spotyka gracza raz (`taken_quests`). W testach postać ma wszystkie za sobą; `game.play({ quests: ['prophet'] })`
  wymienia te, które jeszcze na nią czekają.

### Zdarzenia losowe

Po głównym resecie `modules/events/chance.ts` losuje, czy coś się wydarzy. Zdarzenia w krainie (`realm-events.ts`) trwają
w tabeli `world_events`, a mechaniki sprawdzają je przez `activeEvent(tx, 'rich_mine')`. Zdarzenia graczy (`player-events.ts`)
raz zmieniają dorobek wylosowanych osób; skutek opisuje moduł, do którego dorobek należy, np. `flood` w `modules/gathering`.
W testach `game.reset('main')` daje spokojny dzień, a `game.reset('main', [2, 1, 9, 3, 7])` sprowadza zdarzenie: pożar lasu.

### Resety

`runReset('small' | 'main')` wykonuje w jednej transakcji haki wszystkich modułów. Uruchamia go harmonogram w procesie
serwera albo zewnętrzny cron przez `pnpm --filter @orodlin/server cli reset <rodzaj>`.

### Na żywo

`publish(tx, playerTopic(id), 'log')` wysyła zdarzenie przez `NOTIFY`, a subskrypcja `shell.live` przekazuje je
przeglądarce. Ładunek jest nazwą modułu, którego zapytania trzeba odświeżyć.

## Klient

- `modules/<nazwa>/routes.ts` eksportuje `routes`; plik jest wczytywany automatycznie. Ścieżki pochodzą z `PLACES`.
- `useGameQuery((api) => api.bank.overview)` pobiera dane, `useAction((api) => api.bank.deposit)` wykonuje akcję:
  pokazuje komunikat, odświeża dane i obsługuje `goto`.
- Zestaw kontrolek jest w `@/ui`: `GamePage`, `PageSection`, `ActionButton`, `ActionForm`, pola formularzy, `DataTable`,
  `RichText`, `PlayerLink`… Nowe strony składają się z nich; style są w `src/styles`.
- `GamePage` obsługuje wczytywanie i odmowę dostępu, więc strona opisuje tylko stan gotowy.

## Testy E2E

```ts
test('wpłata złota', async ({ game }) => {
  const hero = await game.play({ gold: 5000 }) // nowa postać i jej okno przeglądarki
  await hero.goto('/skarbiec')
  await hero.page.getByLabel('Ile złota zdeponować', { exact: true }).fill('3k')
  await hero.act('Zdeponuj', 'Zdeponowałeś 3 000 sztuk złota') // klika i czeka na nowy komunikat
  expect((await hero.row()).bank).toBe(13_000)
})
```

- Stan początkowy przygotowuje się w bazie (`game.play`, `hero.giveItem`, `hero.set`), a badaną akcję wykonuje klikaniem.
- `hero.roll(…)` ustala wyniki kolejnych rzutów, więc sprawdzamy i sukces, i porażkę.
- Test zmieniający cały świat (reset, ustawienia) trafia do `*.global.spec.ts`; takie pliki działają pojedynczo.
- `pnpm e2e` buduje klienta raz i uruchamia obok siebie części z osobnymi serwerami i bazami: testy równoległe podzielone na
  `E2E_PARTS` (domyślnie 2) i testy świata. Na końcu sprawdza pokrycie ze wszystkich części: każda mutacja i każde zapytanie
  API musi zostać wykonane przez przeglądarkę.
- Wybrane testy i moduły: `COVERAGE=bank,city pnpm --filter @orodlin/e2e e2e:only bank city`. Gdy wśród wybranych są testy
  świata, uruchom je osobno (`--project=global`), bo resety zmieniają postacie pozostałych.
- `E2E_PORT` wybiera port i osobną bazę. Dwa przebiegi naraz potrzebują gotowego klienta: `pnpm build` i `E2E_PREBUILT=true`.
