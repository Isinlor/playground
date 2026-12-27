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
- Drugiego gracza wczytuje się przez `lockPlayer` / `lockPlayers`. Gdy wystarczy mu coś dodać, użyj `giveGold`,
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
- `pnpm e2e` uruchamia całość i na końcu sprawdza pokrycie: każda mutacja i każde zapytanie API musi zostać wykonane
  przez przeglądarkę. Wybrane moduły: `COVERAGE=bank,city pnpm --filter @orodlin/e2e e2e:only bank city`.
- `E2E_PORT` wybiera port i osobną bazę, więc przebiegi mogą działać równolegle.
