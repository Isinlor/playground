# Offline development harness

Run the full client without the real server. `offline.html` loads `client/dev/offline-main.ts`, which wires
the real client modules (store, HUD, modals, adventure view, minimap, battle view) to `OfflineNet`, an
in-browser simulation of the game server built on the shared rules (`shared/worldgen`, `rules`,
`pathfinding`, `visibility`, `battle/engine`, `battle/ai`). Login is skipped: the store receives
`authOk`, `init`, a full `sync`, `you`, `time`, chat history, leaderboard, orders and alliances right away.

Files (agent `client-harness`): `client/dev/offline.ts`, `client/dev/offline-main.ts`, `offline.html`,
`scripts/shot.cjs`, this document.

## Quick start

```sh
# Vite 8 refuses a second dev server for the same project unless you bypass its lock.
npx vite --port 5181 --strictPort --bypass-lock      # use your own port
# open http://localhost:5181/offline.html
node scripts/shot.cjs /offline.html my-prefix-map.png --port=5181
```

## Query parameters

| param | default | effect |
|---|---|---|
| `seed` | `1234` | world seed (64x64 world from `generateWorld`) |
| `size` | `64` | map size 64..192 |
| `faction` | `dominion` | your faction: `dominion`, `sylvan`, `covenant` |
| `day` | `60000` | real-time day length in ms (new day: income, movement, mana; week every 7 days) |
| `ally` | off | `ally=1`: start in the alliance "Order of the Dawn" [DAWN] with Thornic (shared vision, alliance chat) |
| `battle` | off | `battle=1`: start a battle against the nearest monster right away; `battle=hero` (rival scout), `battle=town` (nearest neutral garrison), `battle=<creatureId>` (spawns that monster next to you, sized for a fair fight) |
| `town` | off | `town=1`: `bridge.openTown(homeTown)` after start-up |
| `open` | - | open a dialog after start-up: `town`, `hero`, `exchange` (your two heroes), `garrison` (hero + home garrison), `spellbook`, `market`, `alliance`, `leaderboard`, `kingdom`, `levelup` (grants xp if needed), `dwelling` (parks your hero on the nearest map dwelling) |
| `rich` | off | `rich=1`: 99 999 gold and 999 of every other resource |
| `build` | - | extra buildings in your home town: `build=market,guild1,guild2` or `build=all` |
| `xp` | `0` | extra xp for your first hero (pending level-up choices), e.g. `xp=5000` |
| `explore` | off | `explore=1`: the whole map is explored |
| `wander` | off | `wander=1`: the rival scout near your start walks around every 5 s (foreign `heroPath`s) |
| `lag` | `20` | simulated network latency in ms (both directions) |
| `login` | off | `login=1`: show the login screen first; any register/login is accepted |

## The world

- Player `p1` "You" claims the first start site (`prepareStartTown`) with a starting hero on the town gate
  (`newHero` + `startingArmy`) and a second hero of the other class right next to it (`hireArmy`).
- Rivals: `p2` Ravenna (online, leads "The Iron Pact" [IRON], which has invited you), `p3` Thornic (online,
  no alliance; with `ally=1` your ally), `p4` Maelis (offline). Each has a start town and a hero.
  One of Ravenna's heroes (the "scout", `server.scoutId`) stands 3.5-5.5 tiles from your gate, visible and
  attackable (PvP battle against an AI defender).
- Chat history, three trading-post orders and the leaderboard are pre-filled.

## What is simulated

Messages are JSON-cloned in both directions and delivered asynchronously, like a socket.

- `move`: `buildNavGrid` + `findPath`, walk with `stepCost` while movement lasts, SPEC 2.3 stop rules (own hero
  -> `meet`, ally blocks, enemy hero / monster / guarded tile / garrisoned town -> battle, empty town -> capture,
  visit tile -> interaction). Sends `heroPath`, then a `sync`.
- Interactions: resource / chest / artifact pickups (`pickup` events), mines (`mineCaptured`), dwellings
  (`dwelling` event; `recruitDwelling`), shrines, statues, wells, portals, own towns (`townEntered`, guild
  spells, mana).
- Battles: `createBattle` (+ `splitMonsterStacks`), the AI plays auto sides (`chooseAIAction`), `battleAction`
  (`applyAction`, `auto` toggle), one `battle` message per action with all events. On the end: survivors,
  monster removal, xp + `processLevelUps` (`levelUp` events), soulharvest, mana write-back, defeated/retreated
  hero sent home (movement 0), artifacts to the PvP winner, town capture, `battleOver` summary.
- `build`, `recruit` (garrison or `toHero`), `hireHero`, `trade` (NPC market), `transfer` (SPEC 2.7 rules),
  `levelUp`, `equip`, `unequip`, `castAdventure` (farsight, waygate), `recruitDwelling`, `dismissHero`,
  `restart`. Invalid requests answer `error` with a readable message.
- Chat: echo; a rival answers after ~1.5 s (global / whisper / alliance). Whispers to offline players fail.
- Alliances: create, invite (free online bots join after 2 s, others decline by whisper), join, leave.
- Trading post: post (escrow), accept, cancel; Ravenna accepts fair offers after 4 s.
- `requestLeaderboard`, `ping`/`pong`, leaderboard broadcast every 30 s.
- Day timer: income, movement, mana regen, `builtToday`, wells; weekly growth (towns, dwellings, monsters,
  tavern offers). Sends `time` + `newDay` / `newWeek` events.
- View: vision from your (and allies') heroes/towns/mines/dwellings, explored bitset, objects with an explored
  tile, own heroes full, allied/visible heroes public, foreign towns sanitized. Diffed per entity like the
  real server's sync.

## Scripting from tests / the console

`window.__game = { store, net, bridge, server }` (`server === net.server`, an `OfflineServer`):

```js
const { store, net, server } = window.__game;
net.send({ t: 'move', heroId: store.myHeroes()[0].id, x: 50, y: 40 });
server.startSampleBattle('monster');      // 'hero' | 'town' | creature id
server.nextDay(); server.nextWeek();
server.giveResources({ gold: 5000 });
server.giveXp('h1', 2000);
server.teleport('h1', 30, 30);
server.revealAll();
server.spawnMonster('gravehound', 12);
server.parkOnDwelling('h1');
net.simulateDisconnect(3000);             // connection flag drops, then a full resume
net.whenReady(() => { /* first initial state applied */ });
```

## `scripts/shot.cjs`

```sh
node scripts/shot.cjs <url|/path> <out.png> [--wait=ms] [--eval="js"] [--waitfor="js"] [--click=x,y]
     [--rclick=x,y] [--dblclick=x,y] [--move=x,y] [--press=Key] [--type=text] [--clicksel=css] [--shot=mid.png]
     [--w=1440 --h=900] [--dpr=1] [--port=5181] [--full] [--selector=css] [--clip=x,y,w,h] [--strict] [--quiet]
```

Steps run in the given order after the page (and `window.__game.store.map`) is ready. Bare output names go
to `screenshots/`. Console errors, page errors and failed requests are always printed; `--strict` exits 1 on any.

## Limitations

- One human player; rivals are bots that never move (except the scout with `wander=1`) or attack you.
- The human is always the attacker (side 0); PvP turn timers and the PvE idle auto-switch are not simulated.
- No persistence (reload = new world), no rate limits, no newcomer protection, no order expiry.
- Simplified bot behaviour for chat, alliances and trades.
