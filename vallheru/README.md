# Beating the Vallheru Guardian as fast as possible

Tools for finding the fastest way to kill the Guardian of the Treasure (*Strażnik Skarbu*), the end goal of
[Vallheru](https://github.com/Isinlor/vallheru-engine), with three cooperating accounts.

## Results

| Route | Time to the first Guardian kill |
|---|---|
| Glitch: one new account, about 70–120 page requests | **2–4 seconds**, played start to finish in the real game |
| Normal play: hobbit mage with two helpers | **114 days**, median of seven complete games in the real engine (best 105, worst 142); the simulator says 107 |

### Normal play

The main character is a **hobbit mage**. Both helpers start as craftsmen; on day 10 one of them resets the account
and becomes a **thief**. Their race hardly matters.

| Days | Main character | Craftsman | Thief |
|---|---|---|---|
| 0–10 | half arena, half training; most gold goes into the house in Ardulith until it gives back 75% of a bar a day (day 8–10) | lodges there; takes every meteorite job, sells the ore; rings with the spare energy | still a craftsman, doing the same from its own house in Altara |
| 10–22 | arena against monsters about 1.5–2 times its level; wisdom for mana, some agility | the same; up to 200,000 gold is set aside as bail money | trains agility and intelligence; steals only what the Hunters' Guilds ask for |
| 22–40 | the first big guild payment (day 22–49, half of the time by day 33) buys the level 20 staff; training shifts to intelligence | jobs only while the team has under 3 million; rings up to level 24 | puts all energy into agility and intelligence |
| 40–68 | almost only training: agility and intelligence to about 1,800 each | loses duels to the main character, 5–10 XP per craftsman level each time | trains to about 1,000 agility and 580 intelligence |
| 68–100 | 40–50% arena, from level 45 to 100; new spells and staffs as they unlock | from day 90 searches the labyrinth for the 20 maps and hands them over by losing duels | spars with the main character (dodge skill) |
| 100+ | level 100, about 4,100 agility and 2,600 intelligence: a blessing for agility, then an attempt every other energy tick, 30 a day at 2–7% each | spars | spars |

`./bin/vsim run strategies/best.txt --every 1` prints this day by day. Milestones (medians): level 20 on day 23, 40 on day 53, 70 on day 86, 100 on day 105.

What each part is worth, in days added to the average when it is removed from this plan or changed (nothing else re-tuned):

| Change | Days |
|---|---|
| No thief: both helpers stay craftsmen | +79 |
| No house | +67 |
| Late game built around the defensive spell | +50 |
| No wisdom (mana) training | +36 |
| No bail money set aside | +30 |
| No rings: craftsmen level only through jobs | +15 |
| Craftsman does not lose duels on purpose | +9.4 |
| Thief from day 0 | +8.2 |
| Second thief from day 50 | +7.4 |
| No sparring | +3.3 |
| Own house for the craftsman | +1.4 |
| Thief from day 20 | +0.8 |

Best plan found for each race and class, in days with average fight results (rolling every fight adds about half a day). All but the
hobbit mage got only a minute or two of optimization, so treat them as upper bounds. The plans are in `strategies/`:

| Race | Mage | Barbarian | Warrior |
|---|---|---|---|
| Hobbit | **107** | 141 | 189 |
| Elf | 112 | 161 | 234 |
| Human | 135 | 164 | 209 |
| Gnome | 142 | 171 | 228 |
| Lizardman | 154 | 164 | 193 |
| Dwarf | 170 | 158 | 191 |

### The glitch

`battle.php` checks that a turn-based fight has at most 20 monsters, and never checks for a negative number.

1. Create a character and start a fight against **−20,000** monsters: the energy "cost" pays out 20,000 energy.
2. Walk away from the fight, die, pay 50 gold to be revived. The −20,000 stays in the session.
3. Search the labyrinth until all 20 maps are found (60–115 requests).
4. Travel to the portal and attack once. The game sets up as many Guardians as the session says, and −20,000 of them
   means none, so the first attack finds nobody left to fight and hands over the victory.

`engine/glitch.py` does this through the game's own pages. The fix is one line in the turn-based branch of `battle.php`:
`checkvalue($_POST['razy']);` before the `> 20` test, as the quick-fight branch already does for its own field. With that line
added, the local copy refuses the negative number and normal fights still work.

A second hole: `reset.php` has its address check commented out. Anyone can load it during minutes :00, :20 and :40, and
**every load is another energy tick for everybody**. Fifty loads in one minute gave 48.5 energy, 17 hours' worth, in the
local copy.

## Iterating on strategies

```bash
make                                                              # needs g++ with C++17
./bin/vsim run strategies/best.txt                                # play it: diary of all three characters + expected day
./bin/vsim run strategies/best.txt --set "second_house=90;feed_until=1"   # try a change
./bin/vsim optimize strategies/best.txt --seconds 60 --out strategies/new.txt
./bin/vsim sweep strategies/best.txt --seconds 60 --out strategies        # every race and class
./bin/vsim verify strategies/best.txt                             # roll every single fight
./bin/vsim guardian --level 100 --agi 4750 --int 2100 --wis 1200 --guard 100 --spell 100 --staff 100 --skill 200 --con 170 --hp 500 --miss 450
./bin/vsim run strategies/best.txt --city any                     # let the main character hunt in both cities (default: Ardulith only)
./bin/vsim arena --level 60 --agi 1500 --int 1400 --spell 60 --staff 40 --skill 50 --miss 60 --con 70 --spd 40 --hp 300 --from 50 --to 80
```

A full game of about 100 days takes about 6 milliseconds per core, so four cores play some 710 games a second. The optimizer is CMA-ES on fresh random seeds in every
generation, and a plan replaces the best one only if it wins on 400 separate validation seeds. Give repeated runs different `--seed` values.

A strategy is a small text file. `fight`, `train_agility`, `train_damage` and `train_wisdom` have nine values, one per
milestone of energy the main character has spent (listed in the file header); three-value settings are for
levels 1, 40 and 100. Every line carries its own explanation. `--set` overrides any of them, `--race`, `--class` and
`--helpers thief,craftsman` change the team, and `--no-spar`, `--no-jobs`, `--no-house` switch features off.

| File | Contents |
|---|---|
| `sim/rules.hpp` | costs, experience, training, race and class tables |
| `sim/combat.hpp` | roll-by-roll ports of the PHP fights, and fast formulas for them |
| `sim/thieves.hpp` | shop theft and the Hunters' Guild |
| `sim/world.hpp` | the strategy format and the day-by-day game of three accounts |
| `sim/main.cpp` | command line and optimizer |
| `engine/setup.sh` | installs and starts the real PHP game locally (PHP 5.6, MariaDB) |
| `engine/validate.py` | plays the same situations in the real game and in the simulator |
| `engine/play.py` | plays a whole strategy in the real game with three fresh accounts |
| `engine/clock.php` | moves the real game's clock with the game's own reset functions |
| `engine/glitch.py` | the glitch run, start to finish |

## Checking against the real game

```bash
eval "$(engine/setup.sh start /tmp/vallheru | tail -1)"
python3 engine/validate.py            # about five minutes; add test names to run some of them, SAMPLES=0.3 for a quick look
python3 engine/glitch.py
python3 engine/play.py --log /tmp/game.jsonl      # the whole plan until the Guardian falls, about 15 minutes; needs a fresh server
engine/setup.sh stop /tmp/vallheru
```

`validate.py` covers 11 areas: arena and Guardian fights (dodging and warded builds, with and without a blessing),
sparring, duels, training, resting, theft, bail and guild pay, ring crafting, craftsman jobs and the price of
meteorite. All of them agree within sampling error.

`play.py` plays the complete plan: it registers three accounts and sends only page requests that a player could send,
in eight sessions a day. Decisions such as what to fight and train come from `vsim advise`, the simulator's own rules
applied to the state of the real accounts. SQL is used to create the accounts, to deliver the account-reset code
(there is no mail server) and to read state; `clock.php` calls the game's own reset functions instead of waiting 20
minutes per energy tick.

Seven games, all won, 54,000–75,000 page requests each:

| Guardian dead on day | First guild payment over 700,000 gold | Level 40 | Level 70 | Attempts start | Guardian fights | Simulated games paid within 3 days of the same date, average |
|---|---|---|---|---|---|---|
| **105.2** | day 17 | day 47 | day 84 | day 105 | 7 | 107 |
| **111.1** | day 40 | day 54 | day 87 | day 111 | 2 | 108 |
| **112.9** | day 37 | day 54 | day 89 | day 111 | 52 | 107 |
| **113.7** | day 41 | day 55 | day 91 | day 111 | 50 | 108 |
| **116.6** | day 35 | day 55 | day 90 | day 116 | 18 | 107 |
| **140.2** | day 67 | day 69 | day 108 | day 140 | 8 | 126 |
| **142.3** | day 70 | day 72 | day 114 | day 142 | 10 | 131 |

- The date of the first big Hunters' Guild payment decides most of the spread. It depends on which items the guilds ask for and on the thief not getting caught.
- With a payment by day 41 the real games took 112 days on average, 4–5 more than simulated ones.
- Two of seven games had to wait until day 67–70. The simulator gives that only about 2% of its games, so it understates the bad luck.
- The first four games ran with an older death-odds formula in `vsim advise`; the last three used the committed version.

## How the game works, as far as speed is concerned

*Which version.* In the newest commit of the repository the portal to the Guardian is switched off
(`travel.php`: "Ta opcja jest na razie wyłączona"), so he cannot be fought at all. Everything here uses commit `2b708b1`
(18 August 2012), the last one before that change.

*The goal.* Collect 20 map pieces in the labyrinth, travel to the portal, win one turn-based fight. The Guardian has
5,000 in every stat and 50,000 hit points, and the fight must end within 24 rounds. He attacks five times a round and
one hit is 5,000 minus condition and defence, which kills outright. Losing costs all current energy, 50 gold per level and
1/200 of one stat, so one can try again at the next energy tick.

*Time is energy.* Energy arrives every 20 minutes, one full bar (70 + 2.1 per level) a day. A house adds up to 71% of a bar.
Everything else (training, fighting, praying, exploring) is paid in energy, so the plan is a budget:

- **Hitting him.** He dodges with 5,000 − agility − magic skill − level percent. A level 100 mage with skill 200 needs
  4,700 agility, 600 of which can come from a 6-energy blessing in the temple.
- **Hurting him.** A level 100 spell does 3 × intelligence + 1,000 (level 100 staff) + 1–1,000 − 5,000.
- **Surviving him.** Dodge is capped at 96% per attack, so an unprotected mage survives a 14-round fight about 5% of the time.
  The alternative is the defensive spell, which absorbs 3 × wisdom + 1,000: near 1,280 wisdom he
  does 1 damage per hit.

*Why level.* Level 100 unlocks the best spells and the staff, quadruples the energy bar and makes training cheaper in gold.

*What two helpers are good for.* Gold early on, since training is priced by the stat trained; the 20 maps; experience
(a craftsman who loses a duel hands over 5–10 XP per level); and dodge skill, which the main character gains for free whenever a fast, tough
helper attacks and fails to hit.

## What the simulator leaves out

- It plays in steps of a day, with average fight results and random guild orders. `verify` rolls every fight instead and comes out
  half a day slower on average.
- A poor start feeds on itself in the real game more than in the simulator: less gold means less training, more deaths in the arena
  (6–9 a day instead of 2–5 around days 10–30) and higher hospital bills. The tables above are simulated, so real times are several days longer.
- Rings with stat bonuses and smithed shields are not used. A rough estimate puts them at 1–2 days at most.
- Quests, random events in the labyrinth, clans and other players are ignored.
- The optimizer found the best plan it could, which is not a proof that no faster one exists.
