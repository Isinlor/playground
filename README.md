# Orodlin

Polska tekstowa gra RPG w przeglądarce. To wersja 2 napisana od nowa w TypeScripcie: Vue 3 w przeglądarce, Fastify i tRPC
na serwerze, PostgreSQL jako baza. Zasady, teksty i grafika pochodzą z poprzedniej wersji w PHP.

## Uruchomienie

Potrzebne są Node 22, pnpm 10 (`corepack enable`) i PostgreSQL 16.

```bash
pnpm install
```

```bash
cp .env.example apps/server/.env
```

Serwer wczytuje `apps/server/.env` sam. Ustaw w tym pliku `DATABASE_URL`, a potem przygotuj bazę:

```bash
pnpm db:migrate && pnpm db:seed
```

```bash
pnpm --filter @orodlin/server cli create-admin --name "Władca" --email wladca@example.com --password "dlugie-haslo-1"
```

```bash
pnpm dev
```

Gra działa pod adresem <http://localhost:5173>, a API pod <http://localhost:3000>. Bez `SMTP_URL` listy e-mail (potwierdzenia,
zmiana hasła) trafiają do logu serwera.

### Docker

```bash
docker compose up --build
```

Kontener sam tworzy schemat bazy i świat gry, a potem wystawia całość na porcie 3000. Konto administratora:

```bash
docker compose exec game node --import tsx src/cli.ts create-admin --name "Władca" --email wladca@example.com --password "dlugie-haslo-1"
```

### Ustawienia

Wszystkie zmienne środowiskowe opisuje [`apps/server/src/env.ts`](apps/server/src/env.ts), a przykład leży w
[`.env.example`](.env.example). Logowanie przez Google i Facebooka oraz reCAPTCHA włączają się po podaniu kluczy.

Resety (główny o północy i dziesięć mniejszych w ciągu dnia) uruchamia sam serwer. Jeśli wolisz zewnętrzny harmonogram, ustaw `SCHEDULER=false`
i wywołuj `pnpm --filter @orodlin/server cli reset small` albo `reset main`.

## Praca nad kodem

| Polecenie          | Co robi                                                                             |
| ------------------ | ----------------------------------------------------------------------------------- |
| `pnpm lint`        | Biome: styl i błędy; `pnpm format` poprawia to, co się da                           |
| `pnpm typecheck`   | TypeScript we wszystkich pakietach                                                  |
| `pnpm test`        | testy jednostkowe zasad gry (Vitest)                                                |
| `pnpm e2e`         | wszystkie testy Playwright; kończą się błędem, gdy którejś akcji nikt nie sprawdził |
| `pnpm playthrough` | cała gra trzema postaciami od pierwszego dnia do obu głównych celów (na żądanie)    |
| `pnpm parity`      | te same akcje w nowej grze i w oryginale w PHP; porównuje ich skutki (na żądanie)   |
| `pnpm db:generate` | nowa migracja po zmianie tabel w `schema.ts`                                        |

Pojedyncze pliki testów uruchamia `pnpm --filter @orodlin/e2e e2e:only bank`. Testy same zakładają osobną bazę
`orodlin_e2e_<port>` w PostgreSQL wskazanym przez `DATABASE_URL`.

### Porównanie z oryginałem

`pnpm parity` wykonuje te same akcje z tego samego stanu w obu grach. Skutki stałe muszą być równe, a losowe pochodzić
z tego samego rozkładu. Potrzebny jest Docker i rozpakowany kod gry w PHP; oryginał działa w kontenerze bez dostępu do
internetu, na PHP 5.5 i MySQL 5.5.

```bash
export LEGACY_HOST=$(e2e/parity/original/up.sh /ścieżka/do/gry-w-php)
pnpm parity:serve --fresh
```

W drugim terminalu, z tym samym `LEGACY_HOST`, `pnpm parity` sprawdza wszystko, a `pnpm parity walka` tylko scenariusze,
które mają w nazwie „walka”. `--areas combat,tribes` ogranicza porównanie do plików z `e2e/parity/scenarios`, dzięki czemu
kilka obszarów można sprawdzać naraz, każdy z osobnym `E2E_PORT` i własnym kontenerem. Scenariusze z resetami świata
potrzebują też `LEGACY_CONTAINER=orodlin-original`.

Budowę projektu i zasady pisania modułów opisuje [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md), a miejsca, w których gra celowo
działa inaczej niż wersja w PHP, wymienia [docs/ROZNICE.md](docs/ROZNICE.md).
Jak zdobywa się oba główne cele gry, opisuje [docs/CELE.md](docs/CELE.md).

## Dane

Baza zaczyna od pustego świata: potwory, przedmioty, zaklęcia, plany, zagadki i role pochodzą z poprzedniej wersji, a gracze
i ich dorobek nie. Konta ze starej bazy MySQL nie są przenoszone.

## Licencja i autorzy

Orodlin jest rozwinięciem gry Vallheru, a ta wersja powstała na podstawie jej kodu w PHP.
Autorów wymienia strona „Zespół” w grze. Kod jest udostępniony na licencji [AGPL-3.0](LICENSE).
