# Beating the Vallheru Guardian as fast as possible

Tools for finding the fastest way to kill the Guardian of the Treasure (*Strażnik Skarbu*), the end goal of
[Vallheru](https://github.com/Isinlor/vallheru-engine), with three cooperating accounts.
[The same for Orodlin](../orodlin/README.md), a descendant of this game, comes with a comparison of the two.

## Results

| Route | Time to the first Guardian kill |
|---|---|
| Glitch: one new account, about 70–120 page requests | **2–4 seconds**, played start to finish in the real game |
| Normal play: hobbit mage with two helpers | **108 days**, median of seven complete games in the real engine (105.5 to 126.5); the simulator says 105 |

### Normal play

The main character is a **hobbit mage**. Both helpers start as craftsmen; on day 11 one of them resets the account
and becomes a **thief**. Their race hardly matters.

| Days | Main character | Craftsman | Thief |
|---|---|---|---|
| 0–11 | training and some arena; much of the gold goes into the house in Ardulith until it gives back 75% of a bar a day (day 8–10) | lodges there; takes every meteorite job, sells the ore; rings with the spare energy | still a craftsman, living on the same jobs |
| 11–23 | half arena, against monsters about 1.5–2 times its level; wisdom for mana, some agility; the level 20 staff | the same; up to 400,000 gold is set aside as bail money, more the stronger the thief gets | gets 28% of the free gold for agility and intelligence, **saves the energy it has no gold for**; steals only what the Hunters' Guilds ask for |
| 23–41 | the first big guild payment, by day 32 in half of the games and by day 41 in nine out of ten; then almost only training | jobs only while the team has under 3 million; rings up to level 23 | spends the saved energy on training once the gold is there; own house in Altara from day 31 |
| 41–68 | training: agility to about 1,600 and intelligence to about 1,300 | loses duels to the main character, 5–10 XP per craftsman level each time | trains to about 1,100 agility and 840 intelligence |
| 68–100 | 40–50% arena, from level 45 to 90; new spells and staffs as they unlock | from day 89 searches the labyrinth for the 20 maps and hands them over by losing duels | spars with the main character (dodge skill) |
| 100+ | level 95–100, about 4,100 agility and 2,400 intelligence: a blessing for agility, then an attempt every other energy tick, 30 a day at 2–7% each | spars | spars |

`./bin/vsim run strategies/best.txt --every 1` prints this day by day. Milestones (medians): level 20 on day 24, 40 on day 55, 70 on day 88, 100 on day 105.

What each part is worth, in days added when it is removed from this plan or changed (nothing else re-tuned, every fight rolled):

| Change | Average | Unluckiest 10% |
|---|---|---|
| No thief: both helpers stay craftsmen | +84 | +86 |
| No house | +66 | +67 |
| Late game built around the defensive spell | +17 | +20 |
| Craftsman does not lose duels on purpose | +11 | +9.8 |
| Second thief from day 50 | +6.7 | +7.4 |
| Thief from day 0 | +4.0 | +6.7 |
| No rings: craftsmen level only through jobs | +3.7 | +3.9 |
| No wisdom (mana) training | +2.4 | +5.9 |
| No sparring | +2.4 | +2.4 |
| Thief from day 20 | +1.5 | +2.5 |
| Jobs accepted at twice the risk | +0.9 | +2.3 |
| No bail money set aside | +0.6 | +2.0 |
| Thief never escapes from jail | +0.3 | +1.0 |
| Thief does not save up energy | +0.3 | +1.2 |
| Own house for the craftsman | +0.1 | +0.6 |

Best plan found for each race and class, in days with every fight rolled. All but the hobbit mage got only a minute or two of
optimization, with an earlier and slightly different version of the simulator, so treat them as upper bounds. The plans are in `strategies/`:

| Race | Mage | Barbarian | Warrior |
|---|---|---|---|
| Hobbit | **106** | 142 | 200 |
| Elf | 112 | 162 | 237 |
| Human | 137 | 168 | 208 |
| Gnome | 142 | 178 | 244 |
| Lizardman | 155 | 170 | 191 |
| Dwarf | 169 | 160 | 196 |

### Bad luck

The thief earns nearly all the gold, and the first big payment depends on what the guilds ask for and on not getting caught.
An earlier version of this plan (commit `a88b34d`) finished on day 140 and 142 when that payment came on day 67 and 70. What changed:

- **Escaping from jail.** `jail.php?escape` costs one crime point, no gold and no energy, and a thief whose agility + intelligence +
  thievery + speed exceeds 20 × level fails only once in 20 × level tries. Bail costs 1,000 gold per level each time. The thief now escapes
  whenever the gold runs out, so a failed raid no longer leaves the thief in jail or the team without a next try.
- **Saved energy.** Helpers can bank energy without limit. A thief without gold saves it and trains several days' worth right after the first payment.
- **A share set aside.** The thief's part of the training money waits until its energy has arrived. Before, the main character spent it.
- **Safer raids.** A job is accepted if it needs at most 69% of the thefts that crime points and gold allow (before: 130% of the crime points).
- **Tuning for the slow games**, with `optimize --risk 10` (see below).

| Simulated games, every fight rolled | Average | 50% done by | 90% | 95% | 99% |
|---|---|---|---|---|---|
| Earlier plan, no escapes | 110.5 | 107.0 | 119.6 | 129.6 | 154.3 |
| This plan | **106.0** | 105.3 | 108.9 | **111.5** | **118.0** |

The same test in the real game, with no guild job for the thief before day 50 (`play.py --dry-until 50`), two games each:

| | First payment | Guardian dead on day |
|---|---|---|
| Earlier plan and bot | day 57, day 76 | 143.4, 151.4 |
| This plan and bot | day 51, day 60 | **113.1**, **119.9** |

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
./bin/vsim optimize strategies/best.txt --roll --risk 10 --seeds 16 --seconds 560   # care about the unlucky games, not only the average
./bin/vsim run strategies/best.txt --roll --ledger --seeds 300    # where the gold comes from and goes to until the first big payment
./bin/vsim verify strategies/best.txt                             # roll every single fight
./bin/vsim guardian --level 100 --agi 4750 --int 2100 --wis 1200 --guard 100 --spell 100 --staff 100 --skill 200 --con 170 --hp 500 --miss 450
./bin/vsim run strategies/best.txt --city any                     # let the main character hunt in both cities (default: Ardulith only)
./bin/vsim arena --level 60 --agi 1500 --int 1400 --spell 60 --staff 40 --skill 50 --miss 60 --con 70 --spd 40 --hp 300 --from 50 --to 80
```

A full game of about 100 days takes about 6 milliseconds per core, so four cores play some 600 games a second. The optimizer is CMA-ES on fresh random seeds in every
generation, and a plan replaces the best one only if it wins on 400 separate validation seeds. Give repeated runs different `--seed` values.

`--risk R` minimizes R·log(average of e^(days/R)) instead of the average number of days. With R = 10, a game that ends 23 days
late counts ten times as much as one that ends on time.

A strategy is a small text file. `fight`, `train_agility`, `train_damage` and `train_wisdom` have nine values, one per
milestone of energy the main character has spent (listed in the file header); three-value settings are for
levels 1, 40 and 100. Every line carries its own explanation. `--set` overrides any of them, `--race`, `--class` and
`--helpers thief,craftsman` change the team, and `--no-spar`, `--no-jobs`, `--no-house`, `--no-escape` switch features off.

| File | Contents |
|---|---|
| `sim/rules.hpp` | costs, experience, training, race and class tables |
| `sim/combat.hpp` | roll-by-roll ports of the PHP fights, and fast formulas for them |
| `sim/thieves.hpp` | shop theft, jail and the Hunters' Guild |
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
python3 engine/validate.py            # about five minutes; add test names to run some of them, SAMPLES=0.3 for a quick look (small samples can raise a false alarm)
python3 engine/glitch.py
python3 engine/play.py --log /tmp/game.jsonl      # the whole plan until the Guardian falls, about 10 minutes; needs a fresh server
engine/setup.sh stop /tmp/vallheru
```

`validate.py` covers 11 areas: arena and Guardian fights (dodging and warded builds, with and without a blessing),
sparring, duels, training, resting, theft, bail, escape from jail and guild pay, ring crafting, craftsman jobs and the price of
meteorite. All of them agree within sampling error.

`play.py` plays the complete plan: it registers three accounts and sends only page requests that a player could send,
in eight sessions a day. Decisions such as what to fight and train come from `vsim advise`, the simulator's own rules
applied to the state of the real accounts. SQL is used to create the accounts, to deliver the account-reset code
(there is no mail server) and to read state; `clock.php` calls the game's own reset functions instead of waiting 20
minutes per energy tick.

Seven games with the committed plan and bot, all won, 48,000–56,000 page requests each:

| Guardian dead on day | First guild payment over 700,000 gold | Level 40 | Level 70 | Attempts start | Guardian fights | Simulated games paid within 3 days of the same date, average |
|---|---|---|---|---|---|---|
| **105.5** | day 28 | day 52 | day 87 | day 104 | 46 | 105 |
| **106.3** | day 29 | day 51 | day 88 | day 106 | 8 | 105 |
| **106.8** | day 31 | day 53 | day 87 | day 105 | 47 | 105 |
| **108.2** | day 35 | day 57 | day 89 | day 107 | 29 | 106 |
| **109.2** | day 24 | day 67 | day 88 | day 109 | 6 | 104 |
| **115.7** | day 50 | day 57 | day 94 | day 115 | 19 | 112 |
| **126.5** | day 64 | day 56 | day 95 | day 123 | 68 | 123 |

- Average 111 days, median 108. The seven games with the earlier plan averaged 120 days, median 114, and ranged from 105 to 142.
- The date of the first big Hunters' Guild payment still decides most of the spread, but a payment on day 64 now means day 126 where day 67–70 used to mean 140–142.
- With a payment by day 35 the real games took 107 days on average, about 2 more than simulated ones.
- Two of seven games were paid on day 50 or later. In the simulator that happens in 2.4% of the games. The theft odds, the guilds' offers and
  the thief's strength while waiting agree with the real game, so this may be chance; seven games are too few to tell.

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

- It plays in steps of a day, with average fight results and random guild orders. `verify` and `--roll` roll every fight instead.
- Income and costs up to the first big payment were adjusted to the ledgers of real games (`--ledger` prints the simulated one). Real games
  still take a few days longer than simulated ones.
- Rings with stat bonuses and smithed shields are not used. A rough estimate puts them at 1–2 days at most.
- Quests, random events in the labyrinth, clans and other players are ignored.
- The optimizer found the best plan it could, which is not a proof that no faster one exists.
