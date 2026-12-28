# Beating the Orodlin Guardian as fast as possible

The same question as for [Vallheru](../vallheru/README.md), asked about Orodlin, a heavily changed descendant of it: how fast can
three cooperating accounts kill the Guardian of the Treasure (*Strażnik Skarbu*)? Everything here refers to the source archive
`marecki-orodlin-0e496ef099f6`, which is not part of this repository.

## Results

| Route | Time to the first Guardian kill |
|---|---|
| Glitch: walk through the portal and open the reward page without fighting | **20 hours** on average; five runs in the real game took 4, 12, 13, 16 and 24 hours |
| Normal play: hobbit mage with two craftsmen | **100.0 days** in a complete game in the real engine, 97.0 to 99.1 in three that got the casino money on day 1; the simulator says 98 on average |

## Orodlin against Vallheru

| | Vallheru | Orodlin |
|---|---|---|
| The Guardian | 5,000 in every attribute, 50,000 health, at most 24 rounds | 25,000 in every attribute, 100,000 health, no limit |
| How he is beaten | dodge everything for 24 rounds; 30 attempts a day at 2–7% each | so much magical armour that a blow costs 1 to 4 health; one attempt, some 17,000 rounds long, with a near certain end |
| Level of the mage at the end | 100 | 185 |
| Normal play, simulated average | 106 days | **98 days** |
| … 9 out of 10 games done by | 109 | 100 |
| … 99 out of 100 done by | 118 | 105.2 |
| Glitch | 2–4 seconds | 20 hours |
| Energy | one bar a day, in 72 small ticks | eleven bars a day, at fixed hours |
| Attributes | bought with energy and gold at the school | only from ability points at a new level |
| Gold | the bottleneck; a thief paid by the guilds earns it | irrelevant from day 3: blackjack pays the player 4% a hand |
| Best race and class | hobbit mage | hobbit mage |
| Best helpers | craftsman and thief | two craftsmen as sparring partners |
| What luck decides | when the guild pays for the first big theft | whether the first 30,000 gold survive the casino |
| Page requests of a whole game | about 50,000 | 200,000–260,000, most of them at the blackjack table |

What the two games share: a mage wins, a hobbit is the best mage, helpers matter mostly in the first half, and the
quickest way to the reward is a missing check.

## Normal play

| Days | Mage | Helpers |
|---|---|---|
| 1–3 | saves its energy: nobody can be attacked in the first two days | the gnome sits at the blackjack table with the 10,000 gold each account starts with. Seven of ten games own 300 million by day 3, nine out of ten by day 5 |
| 3–33 | kills whichever helper is at least one level ahead: level 13 on day 5, 20 on day 10, 32 on day 20. A third of the ability points goes to agility at first, then nearly all to intelligence and wisdom | kill each other with bow and arrows, one climbing at a time, to level 48 and 47; every storey that points, wood and mithril allow goes onto the shared house |
| 33–67 | hunts pirates in the cave (level 61 on day 40, 79 on day 50, 92 on day 60) and picks up maps on the way | let the mage win duels, one after another, with the energy they saved |
| 67–80 | level 100: the last spells and the last staff. Hunts at the beach, where a point of energy pays up to 7,000 experience | fetch missing maps; one mines mithril and the other cuts wood, so the house grows from 31 to about 100 storeys |
| 80–98 | two to three levels a day, 141 on day 80, 168 on day 90. Intelligence stops near 10,900, the rest goes to wisdom | the gnome turns leftover ore into a ring of intelligence or two |
| 98 | prayer for wisdom, 10 maps, the portal, about 17,000 rounds: 5,400 spells, 1,700 health potions, 9,100 mana potions | watch |

`./bin/osim run strategies/best.txt --every 1` prints this day by day. Half of the games reach level 25 by day 14, 50 by day 35,
75 by day 47, 100 by day 67 and 150 by day 83.

### What each part is worth

Days added when one thing is changed and nothing else is tuned again:

| Change | Average | Slowest 1% |
|---|---|---|
| No duels at all | not done by day 200 | not done by day 200 |
| Everybody attacks whoever is worth most experience, whatever the victims lose | +65.1 | not done by day 200 |
| Helpers never stop to feed the mage | +25.0 | +43.8 |
| No house | +6.2 | +7.6 |
| Helpers stop levelling at 35 instead of 50 | +4.5 | +5.5 |
| A stronger spell before the last fight, to keep it short | +1.8 | +2.1 |
| No mining, wood or rings | +0.7 | +1.2 |
| No rings only | +0.0 | +0.4 |
| 3,000 casino hands a day instead of 20,000 | +1.9 | +51.5 |
| 3 seconds a click in the last fight instead of 1 | +0.4 | +0.5 |

The second line shows how much the plan depends on that rule; an earlier plan tuned without it needed about 102 days.

Fewer casino hands, with the plan tuned again for each limit:

| Hands a day | Average | Slowest 1% |
|---|---|---|
| 20,000 | 98.4 | 105.2 |
| 1,000 | 105 | 133 |
| 300 | 132 | 199 |
| none | 221 | 226 |

### Teams

Average days after a short tuning run for each team, over 400 games (differences below half a day are noise):

| Team | Days |
|---|---|
| Hobbit mage, human craftsman, human craftsman | 98.5 |
| Hobbit mage, human craftsman, dwarf craftsman | 98.6 |
| Hobbit mage, gnome craftsman, gnome craftsman | 98.7 |
| Hobbit mage, lizardman craftsman, gnome craftsman | 98.7 |
| **Hobbit mage, human craftsman, gnome craftsman** (the same short tuning) | 98.7 |
| Hobbit mage, human craftsman, hobbit craftsman | 99.0 |
| Hobbit mage, dwarf craftsman, gnome craftsman | 99.5 |
| Elf mage, human craftsman, gnome craftsman | 102.6 |
| Gnome mage, human craftsman, gnome craftsman | 105.9 |
| Human mage, human craftsman, gnome craftsman | 107.4 |
| Hobbit mage, dwarf warrior, gnome craftsman | 107.8 |
| Hobbit mage, elf thief, gnome craftsman | 108.1 |
| Hobbit mage, human barbarian, gnome craftsman | 108.3 |
| Hobbit mage, hobbit mage, gnome craftsman | 109.3 |
| Dwarf mage, human craftsman, gnome craftsman | 111.1 |
| Lizardman mage, human craftsman, gnome craftsman | 115.2 |

The race of the craftsmen changes the result by a day at most, the race of the mage by up to 17.

### Bad luck

| Simulated games | Average | 50% done by | 90% | 95% | 99% |
|---|---|---|---|---|---|
| First plan with the spell finish | 102.2 | 100.9 | 103.3 | 108.0 | 149.1 |
| This plan | **98.4** | 98.1 | 100 | 101.2 | **105.2** |

(The first row comes from a version of the simulator that undercharged for the house and made duels too short, so its true figures are about a day worse.)

Three kinds of games used to go wrong:

- **Three equals.** A death costs 2% of the experience collected so far. When all three characters have the same level and
  are close to the next one, they lose as much by dying as they win by killing, and nobody moves for weeks. One
  game in a hundred ended after day 149. Now only the character closest to its next level attacks, its victims are those who have just
  levelled up and have nothing to lose, and the mage attacks only helpers
  at least one level above its own.
- **A helper out of reach.** The gambler stays at level 1 until the money is there. If the other helper meanwhile climbs to level 4, no duel between them
  can ever go the gambler's way, and both helpers stand still for good. This happened once in some thousands of games, and in one of 30 games with
  only 3,000 hands a day. Now nobody climbs while the other helper is out of reach: the same level at first, one level apart from level 4 and two from level 7.
- **A broke gambler.** One game in six loses the first 30,000 gold. The three accounts then work at the landfill for 27 gold per energy,
  8,000 gold a day together, and the gambler tries again with every few thousand. Every day without money is a day lost; the slowest
  of 6,000 games ended on day 138. Small stakes are the only protection: 1,000 gold, the minimum at level 1. The gambler stays at level 1 until
  the fortune is made, because the minimum grows with the level. Searching the labyrinth would pay 39 gold per energy; the plan does not use that yet.

The rest is `optimize --risk 6`, which counts a game that ends 14 days late ten times.

## Glitches

- **The reward without the fight.** `portal.php` gives out the reward on `?action1=fight&step=sword` and never asks whether the
  Guardian is dead. All it takes is to stand at the portal, and that takes 10 maps. Three new accounts search with all the energy they
  have, one gets the maps through the bank and opens the page. That takes about 1,900 searches at one map in 183, or 20 hours on average (8 out of 10 times between
  7 and 34). `engine/glitch.py whole_game` does it.
- **A stand-in for the Guardian.** The portal continues whatever fight is stored in the session. Start an arena fight against
  a weasel, walk through the portal, and the weasel stands where the Guardian should be. This needs the 10 maps too.
- **Fights without energy.** `battle.php` does not check the energy when the first request already names an action: three fights left a new character at −72.
- **Goblins that pay like a Cyclops.** A fight by turns that is left open stays in the session, and every later quick fight is against that
  monster, whoever is met. After one open fight against a level 230 Cyclops, eleven of the next twelve monsters paid 112,341 experience, goblins included
  (the twelfth fight was lost). About one meeting in twelve at the beach is a real Cyclops.

`engine/glitch.py` shows all four. None of them is used in the normal plan.

## Checking against the real game

`engine/setup.sh` runs the original PHP code with its database on the local machine. `engine/validate.py` puts the same characters into both games and compares:

| Situation | Real game | Simulator |
|---|---|---|
| 600 duels in a row at level 14: shooting and dodging learnt per 150 | 8.0 and 4.2 | 7.9 and 4.0 |
| 250 duels, level 20 archer against level 22 | 78.8% won | 79.8% |
| 300 fights at the beach, level 100 mage | 68.0% won | 69.0% |
| 300 fights at the beach, level 125 mage | 75.7% won, 88,300 experience | 76.5% won, 89,300 experience |
| Energy between two meetings in the cave and at the beach | 7.2 and 1.7 | 7.5 and 1.75 |
| 200 energy in the mine | 1,015 mithril | 1,001 mithril |
| Rings made with skill 245 | 95% succeed, power 176 | 95% succeed, power 182 |

`engine/play.py` then played whole games, click by click, until the page said that the Guardian was dead:

| Game | Plan and bot | Money | Guardian dead after | Level | Rounds of the last fight | Page requests |
|---|---|---|---|---|---|---|
| 1 | earlier plan | casino | 106.4 days | 192 | 9,706 | 237,377 |
| 2 | previous plan | casino | 100.1 days | 185 | 13,627 | 259,958 |
| 3 | previous plan | casino | 100.1 days | 185 | 32,807 | 231,573 |
| 4 | previous plan, corrected bot | 300 million on day 1 | 97.0 days | 185 | 16,227 | 112,258 |
| 5 | previous plan, corrected bot | 300 million on day 1 | 98.3 days | 184 | 59,518 | 138,789 |
| 6 | **final plan**, corrected bot | casino | 100.0 days | 185 | 21,965 | 197,994 |
| 7 | **final plan**, all corrections | 300 million on day 1 | 99.1 days | 185 | 19,207 | 100,330 |

The games with 300 million on day 1 were given the gold that the casino usually yields by day 3, to save up to an hour of blackjack.

Bugs in the bot and in the simulator cost some of them time:

- Game 1 lost about 3.5 days because the mage had always spent its energy before it checked whether it could afford the prayer.
- Game 3 lost four last fights. The bot rested whenever the mage was tired, and a mage with an endurance of 9 is always tired.
- In games 1 to 3 the helpers' bows broke in the middle of one duel in twenty, which wasted the energy, and the duels were longer than simulated.
  Two rules were wrong in the simulator: dodging grows with the Fibonacci numbers (1, 2, 3, 5, 8 dodges in a fight), and a hit for 1 damage teaches no shooting.
- Game 6 lost one to two days. On day 35 the mage had no energy left to rest, stood there without mana, and the helpers wasted about 170 duels on it.
  In the simulator a rest without energy was free. Now the helpers wait.

In games 4, 5 and 7, where none of this happened, the level of the mage stayed within three of the simulated average up to day 70 and within six after that.
They ended after 98.1 days on average; the simulator gives 98.4 for games that still have to earn the money.

## Iterating on strategies

```bash
make                                                              # needs g++ with C++17
./bin/osim run strategies/best.txt --every 5                      # diary of one game
./bin/osim compare strategies/best.txt strategies/new.txt         # 400 games each: average, median, unlucky tail
./bin/osim compare strategies/best.txt --cap 40 --no-house        # any setting can be changed on the command line
./bin/osim optimize strategies/best.txt --seconds 300 --risk 6 --out strategies/new.txt
./bin/osim optimize strategies/best.txt --players "elf mage, human artisan, gnome artisan" --out strategies/elf.txt
```

One game takes about 11 ms on one core. A strategy is a text file with one setting and its explanation per line. The optimizer is CMA-ES; every
generation plays new random games, and a plan replaces the best one only after winning on 160 separate ones.
`--hands N` limits the casino hands per day, `--click S` sets the seconds a click takes in the last fight, `--no-house` and `--no-duels` switch
features off.

| File | Contents |
|---|---|
| `sim/rules.hpp`, `sim/monsters.inc` | experience, races, classes, prices, spells, monsters |
| `sim/fight.hpp` | the hunting fights, blow by blow |
| `sim/world.hpp` | the strategy format, the duels, the casino, the crafts, the last fight and the whole game reset by reset |
| `sim/main.cpp`, `sim/cma.hpp` | command line and optimizer |
| `sim/casino.cpp` | works out the best blackjack play against this dealer and writes `sim/hands.inc` |
| `sim/curve.cpp`, `sim/arena.cpp` | experience per energy of every hunting ground and of the arena |
| `engine/setup.sh` | installs and starts the real game locally (PHP 5.6, MariaDB) from the zip file |
| `engine/play.py` | plays a strategy in the real game: `osim play` decides, this clicks |
| `engine/validate.py` | plays the same situations in both and compares |
| `engine/glitch.py` | the shortcuts |

```bash
eval "$(engine/setup.sh start marecki-orodlin-0e496ef099f6.zip /tmp/orodlin | tail -1)"
python3 engine/validate.py
python3 engine/play.py strategies/best.txt --log /tmp/game.jsonl       # needs a fresh server
engine/setup.sh stop /tmp/orodlin
```

## How the game works, as far as speed is concerned

*Energy.* Eleven resets a day (00, 08, 10, 12, 14, 16, 18, 20, 21, 22, 23 o'clock), and each one fills in a full bar of
7 + 0.4 per level for a mage, 10 + 0.5 per level for a craftsman. Up to 77 bars can be saved.

*Attributes.* There is no school. Every level brings ability points, so experience is the only thing that counts, and the plan is a
race to level 185.

*Experience.* Early on nothing beats killing a character of one's own level or above. The three accounts kill each other thousands of times;
being revived costs 75 gold per level and 2% of the experience since the last level, and each death also takes 1% of a level's worth of an
attribute. From about level 40 the mage earns more by hunting: pirates in the cave, then the monsters of level 130 to 230 at the
beach, which pay by their own level and die to quick fights with level 100 spells.

*Gold.* The blackjack table in the pirate town pays 4% of the stake on average to a player who knows the odds, because every 21 pays 3 to 2, drawn or dealt.
The house books more on a lost hand than it takes in, so its bank grows too and never runs dry. About 34,000 hands turn 30,000 gold into 300 million. That pays for every revival, spell, staff and storey.

*The last fight.* The Guardian lands 96% of his five blows a round, so dodging does not work. What works is wisdom: the
level 100 shield spell adds twice the wisdom, the level 100 staff ten times the level, a prayer another twelve times the level. When the sum is near 25,000,
his blows do 1 to a few points of damage. The level 100 attack spell does twice the intelligence plus ten times the level plus a random part, so that intelligence near
11,000 is enough to hurt him now and then. The rest is patience: 17,000 rounds, most of them spent drinking health and mana potions that have piled up in the shops.
Poisoned weapons would be faster on paper, but a weapon wears out with every hit and cannot be replaced during the fight.

## What the simulator leaves out

- Quests, random events, clans and other players, who could buy up the potions or shoot the helpers.
- A player who is awake at every reset is assumed. The first five minutes after a reset are closed for duels, which the plan does not notice.
- About 34,000 hands of blackjack in a few days are a job for a script. See the table above for what fewer hands cost.
- The optimizer found the best plan it could, which is not a proof that no faster one exists.
