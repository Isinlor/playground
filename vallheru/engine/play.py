"""Play a whole strategy in the real PHP game: three fresh accounts, only page requests a player could send.

usage: play.py [FILE] [--log OUT.jsonl] [--days 160] [--stop-day N] [--verbose]
Needs a fresh server started by setup.sh; see VALLHERU_URL / VALLHERU_SOCKET in game.py.

The database is only read, with three exceptions: the accounts are created directly (as after a confirmed
registration), the code of an account reset is inserted because no mail server delivers it, and time is moved
forward by calling the reset functions that the game's own cron script calls.
Decisions (what to fight, train, buy) come from `vsim advise`, i.e. from the code the simulator uses.
"""
import argparse
import http.client
import json
import math
import os
import re
import subprocess
import sys
import time
import urllib.parse

from game import SOCKET, SQL, URL, message

HERE = os.path.dirname(os.path.abspath(__file__))
VSIM = os.path.join(HERE, "../bin/vsim")
A, R = "Altara", "Ardulith"
STATS = ["agility", "inteli", "szyb", "wytrz", "wisdom"]  # order of the advice: agility, damage, speed, condition, wisdom
MINERALS = {"copperore": 0, "zincore": 1, "tinore": 2, "ironore": 3, "copper": 4, "bronze": 5, "brass": 6, "iron": 7, "steel": 8, "coal": 9,
            "adamantium": 10, "meteor": 11, "crystal": 12, "pine": 13, "hazel": 14, "yew": 15, "elm": 16}
HERBS = {"illani": 18, "illanias": 19, "nutari": 20, "dynallca": 21, "ilani_seeds": 22, "illanias_seeds": 23, "nutari_seeds": 24, "dynallca_seeds": 25}
PRICE_NAME = {"ilani_seeds": "illani_seeds"}
COLUMNS = ("level exp credits bank energy max_energy hp max_hp pm platinum maps agility strength inteli wisdom szyb wytrz magia unik atak ap newbie "
           "crime craftmission jeweller thievery miejsce fight bless blessval klasa rasa houserest deity pw").split()


class Pipe:
    """A child process that answers one line (or a marked block) per request."""

    def __init__(self, args):
        self.p = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1, encoding="utf-8")

    def ask(self, line, end=None):
        self.p.stdin.write(line + "\n")
        self.p.stdin.flush()
        out = []
        while True:
            s = self.p.stdout.readline()
            if not s:
                raise RuntimeError(f"{self.p.args[0]} stopped after: {line[:300]}")
            s = s.rstrip("\n")
            if end is None or s == end:
                return s if end is None else out
            out.append(s)


class DB(Pipe):
    def __init__(self):
        super().__init__(SQL + ["-S", SOCKET, "--unbuffered", "--force"])

    def rows(self, query):
        return [r.split("\t") for r in self.ask(query.rstrip(";") + "; select '@end@';", "@end@")]

    def one(self, query, default=None):
        r = self.rows(query)
        return r[0][0] if r else default


def num(v):
    try:
        return float(v)
    except ValueError:
        return v


# when the team plays, in 20-minute ticks after 10 o'clock: after every small reset (new mana, crime points and
# guild orders) and once more just before the next day
PLAY = (0, 12, 18, 24, 30, 36, 42, 71)
EVENTS = ("podchodzi do ciebie staruszek", "Drogę zastępuje ci niewielka", "Twoją uwagę przykuł widok", "przeganiasz Staruszka", "staruszek odchodzi")


class Account:
    """One player: sends page requests and re-reads its own database row after each of them."""

    def __init__(self, team, pid, email):
        self.team, self.db, self.id, self.email = team, team.db, pid, email
        self.cookie, self.used, self.requests = "", {}, 0
        self.host = urllib.parse.urlparse(URL).netloc
        self.credit = {}  # fractions of ability points and training left over from rounding
        if "logout.php" not in self.http("updates.php", {"email": email, "pass": "test"}):
            raise RuntimeError(f"login failed for {email}")
        self.sync()

    def http(self, path, data=None):
        c = http.client.HTTPConnection(self.host, timeout=120)
        head = {"Cookie": self.cookie, "Referer": f"{URL}/{path.split('?')[0]}", "Accept-Language": "pl", "User-Agent": "Mozilla/5.0"}
        body = None
        if data is not None:
            body = urllib.parse.urlencode(data)
            head["Content-Type"] = "application/x-www-form-urlencoded"
        c.request("GET" if data is None else "POST", f"/{path}", body, head)
        r = c.getresponse()
        for k, v in r.getheaders():
            if k.lower() == "set-cookie" and v.startswith("PHPSESSID="):
                self.cookie = v.split(";")[0]
        page = r.read().decode("utf-8", "replace")
        c.close()
        self.requests += 1
        return page

    def sync(self):
        row = self.db.rows("select " + ",".join(f"`{c}`" for c in COLUMNS) + f" from players where id={self.id}")[0]
        for k, v in zip(COLUMNS, row):
            setattr(self, k, v if k in ("miejsce", "bless", "klasa", "rasa", "houserest", "deity") else num(v))

    def do(self, path, data=None, why=None):
        """Request a page; answer street events first, book the energy it cost under `why`."""
        before, gold = self.energy, self.gold
        for _ in range(8):
            page = self.http(path, data)
            if self.team.verbose:
                print(f"    {self.id} {path} {data or ''} -> {re.split('.tatystyki gry', message(page))[0][-260:]}")
            if not any(e in page for e in EVENTS):
                break
            self.team.count("street events")
            state = self.db.one(f"select state from revent where pid={self.id}")
            if state in ("1", "6"):
                self.http("stats.php", {"revent": "Nie"})
            elif state == "8":
                self.sync()
                self.brawl("stats.php")
        self.sync()
        if not path.startswith("bank"):
            key = path.split(".")[0] + (" " + data["train"] if data and "train" in data else " sale" if "sell" in path or "sprzedaj" in path else "")
            self.team.money[key] = self.team.money.get(key, 0) + self.gold - gold
        if why:
            self.used[why] = self.used.get(why, 0) + before - self.energy
        return page

    # -- basics
    @property
    def alive(self):
        return self.hp > 0

    @property
    def gold(self):
        return self.credits + self.bank

    @property
    def blessed(self):
        return self.bless not in ("", "NULL")

    def revive(self):
        if not self.alive and self.need(50 * self.level):
            self.do("hospital.php?action=ressurect")
            self.team.count(f"revivals {self.id}")
        return self.alive

    def need(self, gold):
        """Have at least this much in the purse, with help from the main character."""
        gold = math.ceil(gold)
        if self.credits >= gold:
            return True
        if self.bank and self.miejsce in (A, R):
            self.do("bank.php?action=withdraw", {"with": int(self.bank)})
        for other in self.team.accounts:
            lack = gold - int(self.credits)
            if lack <= 0:
                break
            if other is not self and other.credits > 0:
                other.give(self, min(lack, int(other.credits)))
        return self.credits >= gold

    def give(self, other, gold):
        gold = int(min(gold, self.credits))
        if gold < 1 or self.miejsce not in (A, R):
            return
        self.do("bank.php?action=deposit", {"dep": gold})
        self.do("bank.php?action=donation", {"player": other.id, "with": gold, "title": ""})
        other.sync()
        if other.miejsce in (A, R):
            other.do("bank.php?action=withdraw", {"with": int(other.bank)})

    def brawl(self, url):
        """A turn-based fight that cannot be avoided."""
        spell = self.db.one(f"select id from czary where gracz={self.id} and typ='B' order by poziom desc limit 1")
        for _ in range(80):
            self.sync()
            if self.fight == 0 or not self.alive:
                break
            if spell and self.pm > 0:
                self.http(url, {"action": "cast", "monster": 1, "castspell": spell})
            else:
                self.http(url, {"action": "escape"})
        self.sync()
        self.team.count(f"street fights {'won' if self.alive else 'lost'}")
        self.revive()

    def travel(self, city):
        if self.miejsce == city:
            return True
        if not self.revive():
            return False
        for _ in range(4):
            how = "caravan" if self.need(1000) else "walk"
            if how == "walk" and self.energy < 5:
                return False
            url = f"travel.php?akcja={'city2' if city == R else 'powrot'}&step={how}"
            self.do(url, why="travel")
            self.team.count("journeys")
            if self.fight == 99999:
                self.team.count("bandits")
                self.need(50 * self.level + 1000)
                self.do(url + "&step2=pay")
                if self.fight:
                    self.brawl(url)
            if self.miejsce == city:
                return True
            self.revive()
        return False

    def create(self, race, klass):
        self.do("stats.php?action=gender", {"gender": "M"})
        self.do(f"rasa.php?rasa={race}&step=wybierz")
        self.do(f"klasa.php?klasa={klass}&step=wybierz")
        if not self.rasa or not self.klasa:
            raise RuntimeError(f"could not choose race and class for player {self.id}")

    def raise_stats(self, weights):
        """Ability points can only be spent whole: the fractions are carried over."""
        n = int(self.ap)
        if n < 1:
            return
        total = sum(weights) or 1
        keep = self.credit.setdefault("ap", dict.fromkeys(STATS, 0.0))
        for s, w in zip(STATS, weights):
            keep[s] += n * w / total
        give = dict.fromkeys(STATS, 0)
        for _ in range(n):
            s = max(STATS, key=lambda k: keep[k] - give[k])
            give[s] += 1
        for s in STATS:
            keep[s] -= give[s]
        self.do("ap.php?step=add", dict(agility=give["agility"], inteli=give["inteli"], szyb=give["szyb"], wytrz=give["wytrz"], wisdom=give["wisdom"], strength=0))

    def rep_energy(self, stat):
        return {"agility": .2, "wytrz": .2, "szyb": .4, "strength": .4}.get(stat) or (.2 if self.klasa == "Mag" else .3)

    def rep_cost(self, stat, reps):
        rate = (.9 if self.miejsce == R and stat in ("inteli", "wisdom") else 1) / (math.log10(self.level) + 1)
        return reps * (getattr(self, stat) + .03 * reps) * rate + reps * .5

    def train(self, stat, reps, gold, why="training"):
        """At most `reps` repetitions for at most `gold`; returns the number done."""
        reps = min(int(reps + 1e-6), int(self.energy / self.rep_energy(stat) + 1e-6))
        if reps < 1 or not self.revive():
            return 0
        if self.rep_cost(stat, reps) > gold:
            rate = (.9 if self.miejsce == R and stat in ("inteli", "wisdom") else 1) / (math.log10(self.level) + 1)
            x = getattr(self, stat) + .5 / rate
            reps = min(reps, int((math.sqrt(x * x + .12 * max(0, gold) / rate) - x) / .06))
        if reps < 1 or not self.need(self.rep_cost(stat, reps)):
            return 0
        before = getattr(self, stat)
        self.do("train.php?action=train", {"rep": reps, "train": stat}, why)
        if getattr(self, stat) <= before:
            self.team.count("failed trainings")
            return 0
        return reps

    # -- houses
    def house(self):
        r = self.db.rows(f"select id,size,build,value,points,bedroom,used,locator from houses where owner={self.id} and location='{self.miejsce}'")
        return dict(zip(["id", "size", "build", "value", "points", "bedroom", "used", "locator"], [num(v) for v in r[0]])) if r else None

    def build(self, spare, lodger=None):
        """Spend building points: a house, a bedroom, rooms for a lodger, then one percent of rest per point."""
        h = self.house()
        if not h:
            if self.platinum < 20:
                return
            self.do("house.php?action=land&step=buy")
            h = self.house()
        if h["build"] == 0 and h["points"] >= 10 and self.need(1000):
            self.do("house.php?action=build&step=new&step2=make", {"name": "home"})
            h = self.house()
        if h["build"] and h["bedroom"] == "N" and h["points"] >= 10 and spare() >= 10000 and self.need(10000):
            self.do("house.php?action=build&step=bedroom")
            h = self.house()
        if h["bedroom"] != "Y":
            return
        if lodger and not h["locator"]:
            # a room costs 10 points and up to 10 percent of value, so rooms come before furniture;
            # the page offers the second tenant from the fourth room on
            while h["build"] < 4:
                if h["points"] < 10 or spare() < 2000 * h["build"] or not self.need(2000 * h["build"]):
                    return
                self.do("house.php?action=land&step=buy")
                self.do("house.php?action=build&step=add")
                h = self.house()
            if "step=locator" not in self.do("house.php?action=my"):
                raise RuntimeError("the page does not offer a second tenant")
            self.do("house.php?action=my&step=locator&step2=change", {"lid": lodger.id, "loc": "add"})
        up = min(h["points"], 75 - h["value"], spare() // 1000)
        if up >= 1 and self.need(1000 * up):
            self.do("house.php?action=build&step=upgrade&step2=make", {"points": int(up)})

    def rest(self):
        """Sleep in the house of this city, once per main reset."""
        if self.houserest == "N" and self.alive:
            v = self.db.one(f"select value from houses where bedroom='Y' and location='{self.miejsce}' and (owner={self.id} or locator={self.id})")
            if v and float(v) >= 2:
                self.do("house.php?action=my&step=bedroom&step2=rest", why="rest")

    # -- items
    def equipped(self, kind):
        return self.db.one(f"select id from equipment where owner={self.id} and type='{kind}' and status='E'")

    def sword(self):
        if self.equipped("W"):
            return True
        spare = self.db.one(f"select id from equipment where owner={self.id} and type='W' and status='U' and minlev<={self.level} and wt>0 order by minlev limit 1")
        if spare:
            self.do(f"equip.php?equip={spare}")
        return bool(self.equipped("W"))


class Team:
    dry_until = 0  # stress test: day before which the guilds have no job for the thief

    def __init__(self, strategy, verbose=False, resume=None):
        self.verbose, self.db = verbose, DB()
        self.clock = Pipe(["php5.6", "-d", "date.timezone=Europe/Warsaw", os.path.join(HERE, "clock.php"), os.path.join(os.path.dirname(SOCKET), "game")])
        self.oracle = Pipe([VSIM, "advise", strategy])
        self.plan = {}
        for line in open(strategy):
            k, _, v = line.split("#")[0].partition("=")
            if v:
                self.plan[k.strip()] = [num(x) for x in v.split()]
        team = [self.plan[k] for k in ("race", "class", "helpers", "helper_races")]
        if team != [["hobbit"], ["mage"], ["craftsman", "craftsman"], ["hobbit", "hobbit"]] or self.x("own_house") < 89.5 or self.x("switch_day") < 59.5:
            sys.exit("only plans for a hobbit mage, a craftsman and a craftsman who becomes a thief are implemented")
        self.counts, self.money, self.ticks = {}, {}, 0
        if not resume:
            self.tick("main")  # gives the warehouse its first prices, as on any server that has been up for a day
            self.db.rows("delete from players; alter table players auto_increment=1; " + "".join(
                f"insert into players (user,email,pass,refs,ip) values ('{u}','{u}@x.invalid',md5('test'),0,'127.0.0.1'); " for u in ("adm", "main", "h1", "h2")))
        self.resume, self.ticks = resume, round(resume["day"] * 72) if resume else 0
        self.main, self.h1, self.h2 = [Account(self, i, f"{u}@x.invalid") for i, u in ((2, "main"), (3, "h1"), (4, "h2"))]
        self.accounts = [self.main, self.h1, self.h2]
        self.helpers = [self.h1, self.h2]
        self.spent, self.offer, self.fed, self.arena_due = resume["spent"] if resume else 0.0, {}, 0, 0.0
        self.day, self.session = self.ticks // 72, 0
        self.expect = []
        self.due = 0.0  # gold set aside for the thief's training: the share he had no energy for yet
        q = "select id,poziom,cena from czary where gracz=0 and typ='{}' and status='S' order by poziom"
        self.shop = {k: [[int(x) for x in r] for r in self.db.rows(q.format(k))] for k in "BO"}
        self.power = {int(l): float(o) for l, o in self.db.rows("select poziom,obr from czary where gracz=0 and typ='B' and status='S'")}
        self.shop["T"] = [[int(x) for x in r] for r in self.db.rows("select id,minlev,cost from mage_items where type='T' order by minlev")]

    def x(self, name, i=0):
        v = self.plan[name]
        return v[min(i, len(v) - 1)]

    def count(self, what, n=1):
        self.counts[what] = self.counts.get(what, 0) + n

    def tick(self, kind):
        self.clock.ask(kind)
        self.ticks += 1

    @property
    def gold(self):
        return sum(a.gold for a in self.accounts)

    def second_house(self):
        return self.x("second_house") <= min(self.day, 89)

    def reserved(self):
        builders = (self.main, self.h2) if self.second_house() else (self.main,)
        return 10000 * sum(1 for a in builders if not self.db.rows(f"select id from houses where owner={a.id} and bedroom='Y'"))

    def free_gold(self):
        a = self.h2
        bail = 1000 * self.x("bail_fund") * min(1, (a.agility + a.inteli + a.thievery) / self.x("bail_ready")) if a.klasa == "Złodziej" else 0
        return max(0.0, self.gold - self.reserved() - bail - self.due)

    # -- the main character
    def spells(self, typ):
        return {int(r[0]): int(r[1]) for r in self.db.rows(f"select poziom,id from czary where gracz={self.main.id} and typ='{typ}'")}

    def advise(self, block=0, **extra):
        m = self.main
        staff = self.db.one(f"select max(minlev) from equipment where owner={m.id} and type='T'")
        state = dict(level=m.level, xp=m.exp, magic=m.magia, miss=m.unik, agi=m.agility, str=m.strength, int=m.inteli, wis=m.wisdom, spd=m.szyb, con=m.wytrz,
                     max_energy=m.max_energy, max_hp=m.max_hp, spent=self.spent, gold=self.gold, day=self.day, spell=max(self.spells("B"), default=0),
                     guard=max(self.spells("O"), default=0), staff=0 if staff in (None, "NULL") else staff, block=block, mana=m.pm, city=ord("R" if m.miejsce == R else "A"))
        state.update(extra)
        return json.loads(self.oracle.ask(" ".join(f"{k}={float(v):.10g}" for k, v in state.items())))

    def buy_gear(self):
        m, cap = self.main, self.x("gear_budget")

        def buy(kind, item):
            if m.need(item[2]):
                m.do(f"wieza.php?buy={item[0]}&type={'I' if kind == 'T' else 'S'}")

        while True:
            have = max(self.spells("B"), default=0)
            ok = [s for s in self.shop["B"] if have < s[1] <= min(m.level, m.magia + max(1, self.x("spell_ahead"))) and s[2] <= (self.gold * cap if have else self.gold)]
            if not ok or not buy("B", ok[-1]) and max(self.spells("B"), default=0) == have:
                break
        staff = float(self.db.one(f"select ifnull(max(minlev),0) from equipment where owner={m.id} and type='T'"))
        if staff:
            have = max(self.spells("O"), default=0)
            ok = [s for s in self.shop["O"] if have < s[1] <= m.level and s[2] <= self.gold * (.5 if m.level >= 90 else .1)]
            if ok:
                buy("O", ok[-1])
        ok = [s for s in self.shop["T"] if staff < s[1] <= m.level and s[2] <= self.gold * cap]
        if ok:
            buy("T", ok[-1])
            best = self.db.rows(f"select id from equipment where owner={m.id} and type='T' and status='U' order by minlev desc limit 1")
            if best:
                m.do(f"equip.php?equip={best[0][0]}")
        self.cast("O", max(self.spells("O"), default=0))

    def cast(self, typ, level):
        """Put the spell of this level into use (0: none)."""
        m, now = self.main, self.db.rows(f"select id,poziom from czary where gracz={self.main.id} and typ='{typ}' and status='E'")
        if level and (not now or int(now[0][1]) != level):
            m.do(f"czary.php?naucz={self.spells(typ)[level]}")
        elif not level and now:
            m.do(f"czary.php?deakt={now[0][0]}")

    def duel_spell(self, foe):
        """Craftsmen are fragile: the cheapest spell that fells one with a single hit saves mana. Returns its level."""
        m, own = self.main, sorted(self.spells("B"))
        level = next((l for l in own if self.power[l] * m.inteli > foe.max_hp + foe.wytrz + 5), None) or max(l for l in own if l <= max(m.magia + 3, 1))
        self.cast("B", level)
        return level

    def level_up(self):
        if self.main.ap >= 1:
            self.main.raise_stats(self.advise()["ap"])

    def practise(self, energy, weights):
        """Train the main character; energy that cannot be paid for is returned."""
        m, total = self.main, sum(weights) or 1
        keep = m.credit.setdefault("train", dict.fromkeys(STATS, 0.0))
        for s, w in zip(STATS, weights):
            keep[s] += energy * w / total
        cost = sum(m.rep_cost(s, keep[s] / m.rep_energy(s)) for s in STATS)
        k = min(1.0, self.free_gold() / cost) if cost > 0 else 1
        before = m.energy
        for s in STATS:
            e = m.rep_energy(s)
            keep[s] -= e * m.train(s, keep[s] * k / e, self.free_gold())
        back = 0.0
        if k < 1:  # drop what there is no gold for
            back = sum(keep.values())
            for s in STATS:
                keep[s] = 0.0
        self.spent += before - m.energy
        return back

    def arena(self, energy, patience=0):
        """Fight for `energy`; once only `patience` of it is left, wait for the mana of the next small reset."""
        m, left = self.main, min(energy, self.main.energy)
        for _ in range(60):
            self.level_up()
            if left < 1 or m.energy < 1 or not m.revive():
                break
            foe = self.h1 if self.h1.klasa == "Rzemieślnik" and self.h1.level > m.level and self.h1.miejsce == m.miejsce else None
            duel = foe and m.newbie == 0 and foe.newbie == 0 and self.gold >= 50 * foe.level and self.spells("B")
            tip = self.advise(block=left, victim=foe.level if duel else 0)
            prey = tip.get("prey")
            if duel and tip.get("duel", -9) > (prey["score"] if prey else 0) and foe.revive():
                if self.duel_spell(foe) > m.pm / 3 and (left < patience or not self.refill(m.inteli + m.wisdom - m.pm)):
                    break
                before = m.energy
                m.do(f"battle.php?battle={foe.id}", why="duels")
                foe.sync()
                self.count("duels won by main" if not foe.alive else "duels not won by main")
                left -= before - m.energy
                self.spent += before - m.energy
                continue
            if not prey:
                break
            unit = 1 + prey["level"] // 20
            group = min(prey["number"], int(min(left, m.energy) / unit + 1e-6))
            if group < 1:
                break
            self.cast("B", prey["spell"])
            walks = min(20, int(min(left, m.energy) / (unit * group) + 1e-6))
            if m.level < 60 and prey["xp"] > 0:
                walks = min(walks, max(1, math.ceil(1.05 * (50 * m.level ** 2 - m.exp + 50 * (m.level + 1) ** 2) / prey["xp"])))
            use = prey["mana"] * group / prey["number"]
            if use > 0 and m.pm < use * walks:
                walks = max(1, min(walks, int(m.pm / use)))
                if m.pm < use + prey["spell"] and (left < patience or not self.refill(max(use * 5, prey["spell"]))):
                    break
            before, gold = m.energy, m.credits
            m.do("battle.php?action=monster", {"fight": "Walcz", "mid": prey["id"], "razy": group, "times": walks}, "arena")
            if m.energy >= before:
                self.count("failed walks")
                if self.verbose:
                    print("failed", prey, m.energy, m.hp, m.pm)
                break
            left -= before - m.energy
            self.spent += before - m.energy
            self.prey = f"level {prey['level']} x{group}"
            if not m.alive:
                self.count("arena deaths")
            elif 5 < m.max_hp - m.hp <= 50 and m.hp < m.max_hp * .8 and m.need((m.max_hp - m.hp) * m.level):
                m.do("hospital.php?action=heal")
        self.level_up()
        return max(0.0, left)

    def refill(self, mana):
        """rest.php: 10 mana per energy."""
        m = self.main
        n = int(min(mana, m.inteli + m.wisdom - m.pm, m.energy * 10))
        if n < 1:
            return False
        before = m.energy
        m.do("rest.php?akcja=all", {"pm": n}, "mana")
        self.spent += before - m.energy
        return m.energy < before

    def outpost(self):
        """Guard jobs: 5 energy each, seven lists per main reset."""
        m = self.main
        rank = ["dowódcę patrolu", "karawany do", "patrolu na drodze", "adeptów", "kryjówkę bandytów"]
        while m.level < self.x("jobs_until") and m.craftmission > 0 and m.energy >= 5 and m.revive():
            page = m.do("outpost.php?step=first")
            offers = re.findall(r"outpost\.php\?step=([0-2])", page)
            texts = [t for t in re.split(r"<br\s*/?>|</li>|</form>|<li>", page) if "Potrzebujemy" in t or "Ostatni" in t or "Namierzy" in t or "Ktoś o" in t]
            best = min(range(len(texts)), key=lambda i: next((k for k, w in enumerate(rank) if w in texts[i]), 9), default=0)
            if not offers:
                break
            before = m.energy
            m.do(f"outpost.php?step={offers[min(best, len(offers) - 1)]}", why="outpost jobs")
            self.spent += before - m.energy
            if m.fight:
                m.brawl("outpost.php?step=fight")
        self.level_up()

    # -- the craftsmen
    def prices(self):
        return {r[0]: float(r[1]) for r in self.db.rows("select setting,value from settings") if len(r) > 1 and re.fullmatch(r"\d+(\.\d+)?", r[1])}

    WORK = (("rudy miedzi", "copperore", 2, 50.5, 60), ("cynku", "zincore", 4, 50.5, 120), ("cyny", "tinore", 6, 50.5, 180), ("rudy żelaza", "ironore", 10, 50.5, 240),
            ("brył węgla", "coal", 16, 50.5, 300), ("adamantium", "adamantium", 20, 50.5, 360), ("kryształów", "crystal", 24, 50.5, 420), ("meteorytu", "meteor", 28, 50.5, 480),
            ("sosnowego", "pine", 2, 50.5, 60), ("Nasiona Illanias", "illanias_seeds", 20, 15.5, 200), ("Nasiona Illani", "illani_seeds", 20, 15.5, 200),
            ("Nasiona Nutari", "nutari_seeds", 20, 15.5, 200), ("Nasiona Dynallca", "dynallca_seeds", 20, 15.5, 200), ("Illanias", "illanias", 20, 30.5, 200),
            ("Illani", "illani", 20, 30.5, 200), ("Nutari", "nutari", 20, 30.5, 200), ("Dynallca", "dynallca", 20, 30.5, 200))

    def jobs(self, a):
        """crafts.php: draw a list, keep the best offer until there is energy for it, take it."""
        price = self.prices()
        wage = self.x("min_wage")
        to_come = a.energy + a.max_energy * (1 - self.ticks % 72 / 72)
        if to_come < 17 * a.craftmission:  # too little energy for all lists: the small jobs and meteorite pay best
            wage = max(wage, 9 * a.level + 35)
        if self.gold >= 1e6 * self.x("rich"):
            self.offer.pop(a.id, None)
            return
        while a.revive():
            if a.id not in self.offer:
                if a.craftmission < 1:
                    break
                page = a.do("crafts.php?step=first")
                best = None
                for slot, text in enumerate(re.findall(r"Potrzebujemy [^<(]*", page)):
                    for word, item, energy, amount, xp in self.WORK:
                        if word in text and f"crafts.php?step={slot}" in page:
                            value = .9 * (energy * a.level * 10 + amount * price.get(item, 0)) - wage * energy
                            if value > 0 and (best is None or value > best[0]):
                                best = (value, slot, energy, item)
                            break
                if not best:
                    continue
                self.offer[a.id] = best
            _, slot, energy, item = self.offer[a.id]
            if a.energy < energy:
                break
            del self.offer[a.id]
            a.do(f"crafts.php?step={slot}", why="jobs")
            self.count(f"jobs {item}")

    def sell(self, a, keep):
        price = self.prices()
        have = {}
        for table, key, items in (("minerals", "owner", MINERALS), ("herbs", "gracz", HERBS)):
            r = self.db.rows(f"select {','.join(items)} from {table} where {key}={a.id}")
            if r:
                have.update({k: (float(v), items[k]) for k, v in zip(items, r[0])})
        for k, (n, i) in have.items():
            n = int(n - keep.get(k, 0))
            if n > 0 and price.get(PRICE_NAME.get(k, k), 0) > 0:
                a.do(f"warehouse.php?action=sell&item={i}&action2=sell", {"amount": n})

    def pool(self, a, keep=2000):
        if a.credits > keep + 1000:
            a.give(self.main, a.credits - keep)

    PLANS = [(1, 2, 100), (5, 3, 1000), (10, 4, 2500), (15, 5, 5000), (20, 6, 10000), (25, 7, 20000), (30, 8, 40000)]

    def stock(self, a):
        r = self.db.rows(f"select adamantium,crystal,meteor from minerals where owner={a.id}")
        return dict(zip(("adamantium", "crystal", "meteor"), [int(float(v)) for v in r[0]])) if r else dict(adamantium=0, crystal=0, meteor=0)

    def fetch(self, a, item, amount):
        """Buy ore back from the warehouse when the craftsman has too little of it."""
        lack = amount - self.stock(a)[item]
        if lack <= 0:
            return True
        store = float(self.db.one(f"select ifnull(max(amount),0) from warehouse where reset=1 and mineral='{item}'"))
        if store >= lack and a.need(2 * lack * self.prices().get(item, 1e9)):
            a.do(f"warehouse.php?action=buy&item={MINERALS[item]}&action2=buy", {"amount": lack})
        return self.stock(a)[item] >= amount

    def rings(self, a, energy):
        """jeweller.php: plain rings teach the trade, rings with a bonus give 100 XP per energy."""
        energy = min(energy, a.energy)
        if a.miejsce != R or energy < 2 or not a.revive():
            return
        own = {r[1]: int(r[0]) for r in self.db.rows(f"select id,level from jeweller where owner={a.id} and name!='pierścień'")}
        if not self.db.rows(f"select id from jeweller where owner={a.id} and name='pierścień'") and a.need(50):
            a.do("jeweller.php?step=plans&buy=1")

        def plain(n):
            n = int(min(n, a.energy))
            if n > 0 and not self.fetch(a, "adamantium", n):
                n = min(n, self.stock(a)["adamantium"])
            if n > 0:
                a.do("jeweller.php?step=make&make=Y", {"amount": n}, "rings")

        if a.jeweller < .95:
            plain(min(energy, math.ceil((.95 - a.jeweller) / .02)))
            energy = min(energy, a.energy)
            if a.jeweller < .95:
                return
        level = max([l for l, _, _ in self.PLANS if l == 1 or a.jeweller / l * 50 >= 90])
        level = min(level, max([l for l, _, c in self.PLANS if c <= .2 * self.free_gold() or str(l) in own] or [1]))
        if str(level) not in own:
            plan = next(p for p in self.PLANS if p[0] == level)
            if a.need(plan[2]):
                a.do(f"jeweller.php?step=plans&buy={plan[1]}")
            own = {r[1]: int(r[0]) for r in self.db.rows(f"select id,level from jeweller where owner={a.id} and name!='pierścień'")}
            if str(level) not in own:
                return
        n = int(energy / (2 * level + 1.1))
        blanks = int(self.db.one(f"select ifnull(max(amount),0) from equipment where owner={a.id} and name='pierścień' and status='U'"))
        n = max(n, min(blanks, int(energy / (2 * level))))
        if n < 1:
            return
        if blanks < n:
            plain((n - blanks) * 1.06 + 1)
            blanks = int(self.db.one(f"select ifnull(max(amount),0) from equipment where owner={a.id} and name='pierścień' and status='U'"))
        n = min(n, blanks, int(a.energy / (2 * level)))
        for item, per in (("adamantium", level), ("crystal", -(-level // 2)), ("meteor", -(-level // 4))):
            if n > 0 and not self.fetch(a, item, per * n):
                n = min(n, self.stock(a)[item] // per)
        if n > 0:
            a.do("jeweller.php?step=make2&action=create", {"make": own[str(level)], "amount": 2 * level * n}, "rings")

    def explore(self, a, energy):
        """Labyrinth: mithril for building plots, later the maps. Offers of quests are declined."""
        steps = int(min(energy, a.energy) / .3 + 1e-6)
        while steps > 0 and a.travel(A) and a.revive():
            before = a.energy
            a.do("grid.php?action=explore", {"amount": steps}, "labyrinth")
            for _ in range(12):  # turn a quest down
                q = self.db.rows(f"select quest,action from questaction where player={a.id} and action!='end'")
                if not q and a.miejsce == A:
                    break
                quest = int(q[0][0]) if q else 0
                if quest == 9:
                    a.http("grid.php?step=quest", {"action": "escape"} if a.fight else None)
                else:
                    a.http("grid.php?step=quest", {"box1": 3 if quest == 1 else 1 if quest == 8 else 2})
                a.sync()
                self.count("quest pages")
            if a.energy >= before:
                break
            steps = int(min(energy - (before - a.energy), a.energy) / .3 + 1e-6)
            energy -= before - a.energy

    def lose(self, a, fights):
        """The helper attacks the main character and loses: XP for the winner, one fight in 20 also a map."""
        m = self.main
        while fights >= 1 and a.energy >= 1 and a.level <= m.level and a.miejsce == m.miejsce and m.newbie == 0 and a.newbie == 0:
            if not a.alive:
                if self.fed + 50 * a.level > self.budget:
                    break
                self.fed += 50 * a.level
                if a.credits < 50 * a.level:  # one transfer for several revivals
                    m.give(a, 50 * a.level * min(12, fights))
            if not a.revive() or not m.revive() or not a.sword():
                break
            if self.duel_spell(a) > m.pm / 3 and not self.refill(200):
                break
            a.do(f"battle.php?battle={m.id}", why="losing duels")
            m.sync()
            self.count("duels lost by helpers" if not a.alive else "duels not lost by helpers")
            fights -= 1
            self.level_up()

    def swords(self, a, n):
        """The weapon shop is in Altara: the second helper buys copper swords and sends them by bank."""
        have = int(self.db.one(f"select ifnull(sum(amount),0) from equipment where owner={a.id} and type='W'"))
        buyer = self.h2 if self.h2.miejsce == A else a if a.miejsce == A else None
        if have >= n or not buyer or not buyer.need(100 * (n - have)):
            return
        for _ in range(n - have):
            buyer.do("weapons.php?buy=61")
        if buyer is not a:
            item = self.db.rows(f"select id,amount from equipment where owner={buyer.id} and type='W' and status='U' and minlev=1 and wt=maxwt order by amount desc limit 1")
            if item:
                buyer.do("bank.php?action=items", {"player": a.id, "item": item[0][0], "amount": min(int(item[0][1]), n - have), "title": ""})

    # -- the thief
    def become_thief(self):
        a = self.h2
        a.travel(A)
        self.sell(a, {})
        self.pool(a, 0)
        self.offer.pop(a.id, None)
        # account.php mails this code to the player; there is no mail server here
        self.db.rows(f"insert into reset (player,code,type) values ({a.id},123456,'P')")
        a.http(f"preset.php?id={a.id}&code=123456")
        a.sync()
        a.create("hobbit", "zlodziej")
        a.raise_stats([1, 0, 0, 0, 0])

    def orders(self):
        a = self.h2
        S = a.agility + a.inteli + a.thievery
        out = []
        if self.day < self.dry_until:
            return out
        for city, key in ((A, "hunteraltara"), (R, "hunterardulith")):
            q = (self.db.one(f"select value from settings where setting='{key}'") or "").split(";")
            if q[0] != "I" or len(q) < 4 or q[3] != "0":
                continue
            item = self.db.rows(f"select name,cost,minlev,type from equipment where id={q[1]} and owner=0")
            if not item or "z miedzi" not in item[0][0]:
                continue
            name, cost, lev, typ = item[0][0], float(item[0][1]), int(item[0][2]), item[0][3]
            have = int(self.db.one(f"select ifnull(max(amount),0) from equipment where owner={a.id} and status='U' and name='{name}'"))
            p = max(0.0, min(1.0, (1.1 * S - 1) / (100 * lev)))
            out.append(dict(city=city, id=q[1], want=int(q[2]), have=have, cost=cost, page="weapons.php" if typ == "W" else "armor.php", p=p, name=name))
        return out

    def free(self, a):
        """Out of jail: with bail while there is gold, else by escaping, which costs a crime point and nearly always works."""
        for _ in range(20):
            cell = self.db.rows(f"select id,cost from jail where prisoner={a.id}")
            if a.miejsce != "Lochy" or not cell:
                return True
            bail = float(cell[0][1])
            rich = self.gold >= bail
            payer = self.main if self.main.miejsce in (A, R) else self.h1
            if a.crime >= 1 and (a.crime > self.x("escape") or not rich):
                a.do("jail.php?escape", why="escape")
                self.count("escapes" if a.miejsce != "Lochy" else "failed escapes")
            elif rich and payer.need(bail):
                payer.do(f"jail.php?prisoner={cell[0][0]}&step=confirm")
                a.sync()
            else:
                return False
        return a.miejsce != "Lochy"

    def serve(self):
        """Steal for the Hunters' Guild orders that pay: the rules of GuildMarket in sim/thieves.hpp."""
        a = self.h2
        if a.miejsce == "Lochy" and not self.free(a):
            return
        S = a.agility + a.inteli + a.thievery
        shop = [(float(r[0]), int(r[1])) for r in self.db.rows("select cost,minlev from equipment where owner=0 and status='S'")]
        top = max(c * 1.2 * max(0, min(1, (1.1 * S - 1) / (100 * l))) for c, l in shop)
        reserve = self.x("reserve") * min(1, self.gold / (self.x("poor") * 1e6 + 1))
        for o in self.orders():
            need = max(0, o["want"] - o["have"])
            if need:
                if o["p"] <= 0:
                    continue
                crimes, bail = need / o["p"], 1000 * a.level
                fails = crimes - need
                tries = min(a.crime, (a.crime + self.gold // (bail + 200)) / (2 - o["p"]))  # what crime points and gold allow
                fee = max(0, fails - max(0, a.crime - crimes - self.x("escape"))) * bail + fails * 200
                trip = 3000 if o["city"] == R else 0
                value = o["cost"] * o["want"] - fee - trip
                if value <= 0 or value / crimes < reserve * top or crimes > self.x("gamble") * tries or trip > self.gold:
                    continue
                self.count("guild jobs tried")
                while need and (a.crime >= 2 or a.crime >= 1 and self.gold >= bail + 200) and a.travel(A) and a.revive():
                    if not a.equipped("E"):
                        kit = self.db.one(f"select id from equipment where owner={a.id} and type='E' and status='U'")
                        if not kit and a.need(200):
                            a.do("thieves.php?step=shop&buy=1", {"amount": 1})
                            kit = self.db.one(f"select id from equipment where owner={a.id} and type='E' and status='U'")
                        if kit:
                            a.do(f"equip.php?equip={kit}")
                    a.do(f"{o['page']}?steal={o['id']}")
                    if a.miejsce == "Lochy":
                        self.count("arrests")
                        if not self.free(a):
                            return
                        bail = 1000 * a.level
                    else:
                        self.count("thefts")
                    need = o["want"] - int(self.db.one(f"select ifnull(max(amount),0) from equipment where owner={a.id} and status='U' and name='{o['name']}'"))
            if need <= 0 and a.energy >= 1 and a.revive() and a.travel(o["city"]):
                before = a.credits
                a.do("hunters.php?step=quest", why="guild")
                if a.credits > before:
                    self.count("guild orders")
                    self.count("guild gold", int(a.credits - before))

    def spar(self, a):
        """Draws against a harmless main character: he learns to dodge."""
        m = self.main
        if m.newbie or a.newbie or a.level > m.level or m.agility + m.unik - a.agility - a.atak < 60 or a.energy < 3:
            return
        for stat, to in (("szyb", m.szyb * self.x("spar_speed") * 1.01), ("wytrz", 25 * math.ceil(self.x("spar_speed") * 1.005))):
            a.train(stat, (to - getattr(a, stat)) / .06 + .99, self.free_gold())
        self.swords(a, 1 + int(a.energy / 7))
        if not a.travel(m.miejsce):
            return
        self.cast("B", 0)
        while a.energy >= 1 and a.sword() and a.revive() and m.revive():
            a.do(f"battle.php?battle={m.id}", why="sparring")
            m.sync()
            self.count("sparring fights")
            if m.hp < m.max_hp * .5:
                m.do("hospital.php?action=heal")
                if m.hp < m.max_hp * .5:
                    break

    # -- one play session, eight times a day
    def helper(self, i):
        a = self.helpers[i]
        a.sync()
        if a.miejsce == "Lochy" and not self.free(a):
            return
        spare = lambda: self.gold - 1000
        craftsman = a.klasa == "Rzemieślnik"
        if i == 1 and craftsman and self.day >= self.x("switch_day", 1):
            self.become_thief()
            craftsman = False
        home = A if i == 1 else R
        plots = 0 if i and not self.second_house() or self.db.rows(f"select id from houses where owner={a.id if i else self.main.id}") else 20
        if craftsman:
            a.raise_stats([0, 1, 0, 0, 0])  # stays easy to defeat
            if a.miejsce == home:
                a.rest()
            self.jobs(a)
            if plots and a.platinum < plots:
                self.explore(a, min(a.energy, (plots - a.platinum) / .6 + 3))
            if i == 0 and plots and self.main.platinum < 20 and a.platinum >= 20:
                a.do("bank.php?action=mithril", {"player": self.main.id, "mithril": 20, "title": ""})
                self.main.sync()
                plots = 0
            if a.platinum >= 20 or not plots:
                a.travel(home)
        else:
            a.raise_stats([1, 0, 0, 0, 0])
            self.serve()
            if plots and a.platinum < plots and a.miejsce != "Lochy":
                self.explore(a, min(a.energy, (plots - a.platinum) / .6 + 3))
                a.travel(home)
        if i == 1 and self.second_house() and a.miejsce == home:
            a.build(spare)
        a.rest()
        if craftsman:
            crafting = i == 0 and a.level < self.x("craft_level")
            self.jobs(a)
            if crafting and self.day >= 1 and not plots:
                # rings get what the day's jobs leave over: about 17 energy for every list still to come
                before = a.energy
                self.rings(a, a.energy - 17 * (a.craftmission + (a.id in self.offer)) + a.max_energy * (1 - self.ticks % 72 / 72))
                self.ring_energy = getattr(self, "ring_energy", 0) + before - a.energy
            use = dict(adamantium=100, crystal=50, meteor=15) if crafting else {}
            self.sell(a, use)
            if self.session == 7 and self.db.rows(f"select id from equipment where owner={a.id} and type='I' and status='U' and minlev>0"):
                a.do("equip.php?sprzedaj=I")
            self.pool(a)
        else:
            if a.agility + a.inteli < self.x("helper_target", 1):
                share = self.x("helper_agility")
                kept, self.due = self.due, 0.0
                pot = self.free_gold()
                kept = min(kept, pot)
                budget = kept + (pot - kept) * self.x("helper_gold") / 2
                before = self.gold
                a.train("agility", a.energy * share / .2, budget * share)
                a.train("inteli", a.energy / .3, budget * (1 - share))
                day = a.max_energy * (share / .2 * a.rep_cost("agility", 1) + (1 - share) / .3 * a.rep_cost("inteli", 1))
                self.due = max(0.0, min(budget - (before - self.gold), day))
            else:
                self.due = 0.0
            saving = self.day < self.x("save_until") and a.agility + a.inteli < self.x("helper_target", 1)
            if not saving and (self.session == 7 or a.miejsce == self.main.miejsce):
                self.spar(a)
                a.travel(A)
            self.pool(a)
        return a

    def feed(self):
        """What the craftsman does with energy that neither jobs nor rings use."""
        a, m = self.h1, self.main
        last = self.day >= self.x("maps_day")
        if last and m.maps + a.maps < 20:
            self.explore(a, a.energy)
            a.travel(m.miejsce)
        # a revival costs 2% of the experience towards the next level, so rings come first and duels afterwards
        if a.newbie == 0 and m.level < self.x("feed_until") and self.x("craft_level") <= a.level <= m.level and a.miejsce == m.miejsce and self.spells("B"):
            busy = 14 if a.id in self.offer or a.craftmission > 0 and self.gold < 1e6 * self.x("rich") else 0
            if a.energy > busy:
                self.swords(a, 2)
                self.lose(a, a.energy - busy)
        elif a.newbie == 0 and a.maps > 0 and last:
            self.swords(a, 2)
            self.lose(a, 400)
        elif m.level >= self.x("feed_until") and m.maps >= 20:
            self.spar(a)

    def play(self):
        m = self.main
        for a in self.accounts:
            a.sync()
        if self.session == 0:
            self.fed, self.budget = 0, self.free_gold() * self.x("feed_gold")
        if m.miejsce == R:
            urgent = (m.house() or {"value": 0})["value"] < self.x("house_until")
            m.build(lambda: self.gold - 1000 if urgent else self.gold * .1, self.h1)
        self.helper(0)
        self.helper(1)
        if m.miejsce == A and m.platinum >= 20 and not self.db.rows(f"select id from houses where owner={m.id}"):
            m.travel(R)
        self.level_up()
        self.buy_gear()
        if m.level < self.x("jobs_until"):
            self.outpost()
        m.rest()
        tip = self.advise()
        energy = max(0.0, m.energy - self.arena_due)
        rest = self.practise(energy * (1 - tip["fight"]), tip["train"])
        self.arena_due = self.arena(self.arena_due + energy * tip["fight"] + .8 * rest, .6 * m.max_energy)
        self.feed()

    # -- the end game
    def guardian(self):
        """Pray, enter the portal, cast until somebody falls. True when it is the Guardian."""
        m = self.main
        spell = self.spells("B")
        spell = spell[max(spell)]
        if not m.blessed:
            if m.pw < 7:
                m.do("temple.php?temp=sluzba&dalej=1", {"rep": int(7 - m.pw)}, "prayer")
            m.do("temple.php?temp=modlitwa&modl=tak", {"pray": {"agility": 0, "inteli": 2, "wisdom": 3}[self.pray], "praytype": 6}, "prayer")
            self.count("prayers")
            m.revive()
            if not m.blessed:
                return False
        if m.energy <= 0 or not m.revive():
            return False
        m.do("travel.php?akcja=tak")
        m.do("portal.php?action1=fight")
        self.count("Guardian fights")
        casts = 0
        while m.fight == 999 and m.alive and casts < 60:
            m.do("portal.php?action1=fight", {"action": "cast", "monster": 1, "castspell": spell})
            casts += 1
        if m.alive and m.fight == 0 and m.miejsce == "Portal":
            self.victory = message(m.do("portal.php?action1=fight&step=portal"))
            return True
        m.used["Guardian"] = m.used.get("Guardian", 0) + 1
        return False

    def odds(self):
        m = self.main
        if m.maps < 20:
            return 0, "agility"
        t = self.advise(maps=20)
        return t["guardian"], t["pray"]

    def days(self):
        return self.ticks / 72

    def hunt(self, limit):
        """Every 20 minutes: repair what defeats took away if it matters, pray and fight.

        A defeat costs 1/200 of a random stat and all energy that is left. The dodge chance falls from 96% to
        almost nothing within 100 points of agility, so the night's rest is spent on a margin above the goal."""
        m = self.main
        goal = {s: getattr(m, s) for s in ("agility", "inteli")}
        while self.days() < limit:
            t = self.ticks % 72
            for a in self.accounts:
                a.sync()
            m.revive()
            if t in PLAY[:-1]:
                self.serve()
                self.pool(self.h2)
                if t == 0 and self.days() > self.first:
                    self.odd, self.pray = self.odds()
                    self.log()
            if m.houserest == "N" and m.revive():  # the bed is in Ardulith, the portal in Altara
                m.travel(R)
                m.rest()
                if m.pw < 140:
                    m.do("temple.php?temp=sluzba&dalej=1", {"rep": int(140 - m.pw)}, "prayer")
                for s, margin in (("agility", .015 * m.agility), ("inteli", 1e9)):
                    m.train(s, (goal[s] + margin - getattr(m, s)) / .06, self.free_gold(), "repairs")
                goal = {s: max(goal[s], getattr(m, s) / (1.01 if s == "agility" else 1)) for s in goal}
                m.travel(A)
            while m.energy >= .2:
                self.odd, self.pray = self.odds()
                if self.odd < .6 * self.advise(maps=20, agi=max(goal["agility"], m.agility), int=max(goal["inteli"], m.inteli))["guardian"]:
                    if not sum(m.train(s, (goal[s] - getattr(m, s)) / .06 + .99, self.free_gold(), "repairs") for s in goal if goal[s] > getattr(m, s)):
                        break
                    continue
                if m.energy < (.1 if m.blessed else 6.1 if m.pw >= 7 else 7.6):
                    break
                if self.guardian():
                    return True
                m.revive()
            self.advance()
        return False

    def advance(self):
        """One energy tick, with the resets that fall on it."""
        t = self.ticks % 72 + 1
        self.tick("main" if t == 72 else "small" if t in PLAY[1:-1] else "energy")
        self.day = self.ticks // 72

    def log(self, **extra):
        m, a, b = self.main, self.h1, self.h2
        house = {r[0]: int(r[1]) for r in self.db.rows("select owner,value from houses where bedroom='Y'")}
        staff = self.db.one(f"select ifnull(max(minlev),0) from equipment where owner={m.id} and type='T'")
        row = dict(day=round(self.days(), 2), level=int(m.level), agi=round(m.agility), int=round(m.inteli), wis=round(m.wisdom), spd=round(m.szyb), con=round(m.wytrz),
                   magic=round(m.magia, 1), dodge=round(m.unik, 1), gold=int(self.gold), spent=round(self.spent), spell=max(self.spells("B"), default=0),
                   guard=max(self.spells("O"), default=0), staff=int(staff), maps=int(m.maps + a.maps), house=[house.get(str(p.id), 0) for p in self.accounts],
                   prey=getattr(self, "prey", ""), h1=f"L{a.level:.0f} jewel {a.jeweller:.1f}", h2=f"L{b.level:.0f} A{b.agility:.0f}+I{b.inteli:.0f}+T{b.thievery:.0f}",
                   chance=getattr(self, "odd", 0), used=[{k: round(v) for k, v in p.used.items() if abs(v) >= 1} for p in self.accounts], events=self.counts,
                   money={k: round(v) for k, v in self.money.items() if abs(v) >= 100},
                   requests=sum(p.requests for p in self.accounts), seconds=round(time.time() - self.t0), **extra)
        for p in self.accounts:
            p.used = {}
            p.do("log.php?akcja=wyczysc")  # every page counts the diary entries
        self.counts, self.money = {}, {}
        self.rows.append(row)
        if self.out:
            self.out.write(json.dumps(row, ensure_ascii=False) + "\n")
            self.out.flush()
        print(f"{row['day']:6.2f} L{row['level']:<3} agi {row['agi']:>4} int {row['int']:>4} wis {row['wis']:>3} magic {row['magic']:>5} dodge {row['dodge']:>5} gold {row['gold']:>9} "
              f"gear {row['spell']}/{row['guard']}/{row['staff']} house {row['house']} maps {row['maps']} | {row['h1']} | {row['h2']} | {row['prey']}", flush=True)
        return row

    def run(self, limit, out=None, stop=None):
        self.out, self.rows, self.t0 = out, [], time.time()
        self.odd, self.pray = 0, "agility"
        if not self.resume:
            for a, klass in ((self.main, "mag"), (self.h1, "craftsman"), (self.h2, "craftsman")):
                a.create("hobbit", klass)
        self.level_up()
        wait = []
        while self.days() < limit:
            t = self.ticks % 72
            if t in PLAY:
                self.session = PLAY.index(t)
                if t == 0 and self.ticks and self.ticks != round(72 * (self.resume or {"day": 0})["day"]):
                    for a in self.accounts:
                        a.sync()
                    self.odd, self.pray = self.odds()
                    self.log()
                    if stop and self.day >= stop:
                        return None
                    if self.odd > 1e-4:
                        m = self.main
                        per_day = m.max_energy / (7.5 + m.max_energy / 144)
                        wait.append(1 / (self.odd * per_day))
                        if len(wait) > 1 and wait[-1] - wait[-1] ** 2 / wait[-2] < 1:
                            self.main.travel(A)
                            if self.main.deity in ("", "NULL"):
                                self.main.do("deity.php?deity=karserth&step=wybierz")
                            self.first = self.days()
                            print(f"attempts start on day {self.days():.2f}: chance {100 * self.odd:.2f}%, about {per_day:.0f} a day")
                            if not self.hunt(limit):
                                return None
                            end = self.log(guardian="dead", attempts_from=self.first)
                            print(f"the Guardian fell on day {self.days():.2f}")
                            return end["day"]
                self.play()
            self.advance()
        return None


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("file", nargs="?", default=os.path.join(HERE, "../strategies/best.txt"))
    p.add_argument("--log")
    p.add_argument("--days", type=float, default=160)
    p.add_argument("--stop-day", type=int)
    p.add_argument("--resume", metavar="OUT.jsonl", help="go on from the last day of this log, on the same server")
    p.add_argument("--dry-until", type=int, default=0, metavar="DAY", help="stress test: the guilds have no job for the thief before this day")
    p.add_argument("--verbose", action="store_true")
    o = p.parse_args()
    resume = json.loads(open(o.resume).readlines()[-1]) if o.resume else None
    team = Team(o.file, o.verbose, resume)
    team.dry_until = o.dry_until
    day = team.run(o.days, open(o.log, "a" if o.resume == o.log else "w") if o.log else None, o.stop_day)
    if day is None and not o.stop_day:
        sys.exit("the Guardian survived")


if __name__ == "__main__":
    main()
