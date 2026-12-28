"""Play a whole strategy in the real PHP game: three fresh accounts, only page requests a player could send.

usage: play.py FILE [--hands 20000] [--log OUT.jsonl] [--days 200] [--verbose]
Needs a fresh server started by setup.sh and the variables that it prints.

`osim play` makes the decisions with the code of the simulator and prints one action per line; this program carries it
out in the game and answers with the state of the three players. The database is only read. Two exceptions: the
accounts are created directly (as after a confirmed registration), and time is moved forward by the game's reset.php.
"""
import collections, argparse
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
OSIM, CASINO = os.path.join(HERE, "../bin/osim"), os.path.join(HERE, "../bin/casino")
DIR = os.environ.get("ORODLIN_DIR") or os.path.dirname(SOCKET)
RACES = {"human": "human", "elf": "elf", "dwarf": "dwarf", "hobbit": "hobbit", "lizardman": "reptilion", "gnome": "gnome"}
CLASSES = {"mage": "mage", "artisan": "artisan", "warrior": "warrior", "barbarian": "barbarian", "thief": "thief"}
STATS = ("strength", "agility", "szyb", "wytrz", "inteli", "wisdom")
COLUMNS = ("level exp ap energy max_energy hp max_hp pm age " + " ".join(STATS) +
           " magia atak shoot unik mining lumberjack jeweller maps credits bank platinum miejsce fight houserest pw bless klasa").split()
TEXT = ("miejsce", "houserest", "bless", "klasa")
HOME, PIRATES, ELVES, MOUNTAINS = "Altara", "Town3", "Ardulith", "Góry"
CARDS = {"two": 2, "three": 3, "four": 4, "five": 5, "six": 6, "seven": 7, "eight": 8, "nine": 9, "ten": 10, "jack": 10, "queen": 10, "king": 10, "ace": 11}
ITEMS = {"adamantium": 10, "meteor": 11, "crystal": 12, "pine": 13, "mithril": 17}   # numbers used by warehouse.php
PURSE = 30000


class Pipe:
    """A child process that answers one line (or a marked block) per request."""

    def __init__(self, args):
        self.p = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1, encoding="utf-8")

    def ask(self, line, end):
        self.p.stdin.write(line + "\n")
        self.p.stdin.flush()
        out = []
        while True:
            s = self.p.stdout.readline()
            if not s:
                raise RuntimeError(f"{self.p.args[0]} stopped after: {line[:300]}")
            if s.rstrip("\n") == end:
                return out
            out.append(s.rstrip("\n"))


class DB(Pipe):
    def __init__(self):
        super().__init__(SQL + ["-S", SOCKET, "--unbuffered", "--force"])

    def rows(self, query):
        return [r.split("\t") for r in self.ask(query + "; select '@end@';", "@end@")]

    def one(self, query, default=None):
        r = self.rows(query)
        return r[0][0] if r else default


class Account:
    def __init__(self, game, pid):
        self.game, self.db, self.id = game, game.db, pid
        self.email = self.db.one(f"select email from players where id={pid}")
        self.host, self.cookie, self.clicks = urllib.parse.urlparse(URL).netloc, "", 0
        self.login()

    def login(self):
        self.cookie = ""
        self.request("stats.php", {"email": self.email, "pass": "test"})

    def request(self, path, data=None):
        """One page; redirects are followed and the game's notices end up in the page that is returned."""
        self.clicks += 1
        for _ in range(8):
            c = http.client.HTTPConnection(self.host, timeout=120)
            head = {"Cookie": self.cookie, "Accept-Language": "pl", "User-Agent": "orodlin-bot", "X-Forwarded-For": f"10.1.0.{self.id}"}
            body = None
            if data is not None:
                body, head["Content-Type"] = urllib.parse.urlencode(data), "application/x-www-form-urlencoded"
            c.request("GET" if data is None else "POST", f"/{path}", body, head)
            r = c.getresponse()
            for k, v in r.getheaders():
                if k.lower() == "set-cookie" and v.startswith("PHPSESSID="):
                    self.cookie = v.split(";")[0]
            page = r.read().decode("utf-8", "replace")
            c.close()
            if r.status not in (301, 302, 303):
                return page
            path, data = re.sub(r"^https?://[^/]*/", "", r.getheader("Location")).lstrip("/"), None
        raise RuntimeError(f"too many redirects: {path}")

    def do(self, path, **data):
        page = self.request(path, data or None)
        if "logout.php" not in page:
            if "quest-container" in page:                             # an adventure interrupts everything until it is played or given up
                self.request("quest.php?action=end")
                self.game.count("adventures given up")
            else:
                if self.game.verbose:
                    print("  logged out:", self.id, path, message(page)[:300], flush=True)
                self.login()
            page = self.request(path, data or None)
        if self.game.verbose:
            print(f"  {self.id} {path} {data or ''} -> {message(page)[-200:]}", flush=True)
        self.page = page
        self.sync()
        return page

    def sync(self):
        row = self.db.rows("select " + ",".join(COLUMNS) + f" from players where id={self.id}")[0]
        for k, v in zip(COLUMNS, row):
            setattr(self, k, v if k in TEXT else float(v))

    # -- basics
    def purse(self, gold):
        """Have this much gold in hand: from the own account, then from whoever has most."""
        gold = math.ceil(gold)
        if self.credits >= gold:
            return
        total = self.game.gold
        want = max(gold, min(PURSE, int(total / 30)))
        for o in sorted((a for a in self.game.p if a is not self), key=lambda a: -a.bank - a.credits):
            lack = want - int(self.credits) - int(self.bank)
            if lack <= 0:
                break
            if o.bank < lack and o.credits > 0:
                o.do("bank.php?action=deposit", gold=int(o.credits))
            send = int(min(o.bank, max(lack, 6e5 if o.bank > 1e8 else 0)))
            if send > 0:
                o.do("bank.php?action=donation", pid=self.id, **{"with": send}, postscript="")
                self.sync()
        take = int(min(self.bank, want))
        if take > 0:
            self.do("bank.php?action=withdraw", gold=take)
        if self.credits < gold:
            raise RuntimeError(f"player {self.id} lacks {gold} gold: {self.credits} in hand, {self.bank} in the bank, {total} together")

    def revive(self):
        if self.hp > 0:
            return
        page = {"cave": "piratecave", "beach": "beach", "Las": "las", MOUNTAINS: "gory"}.get(self.miejsce)
        if page:
            self.do(page + ".php?action=back")
        self.purse(75 * self.level)
        self.do("hospital.php?action=ressurect")
        self.game.paid += 1
        if self.hp <= 0:
            raise RuntimeError(f"player {self.id} is still dead")

    def go(self, place):
        """Teleports cost 5,000 to 6,000 gold and no energy; caravans, for the poor, 1 energy and sometimes a fight with a bandit."""
        for _ in range(12):
            if self.miejsce == place:
                return
            if self.hp <= 0:
                self.revive()
            if self.miejsce in ("cave", "beach"):
                self.do(f"{'beach' if self.miejsce == 'beach' else 'piratecave'}.php?action2=city")
            elif place in ("cave", "beach") and self.miejsce == PIRATES:
                self.do(f"city.php?step={'beach' if place == 'beach' else 'cave'}")
            elif (self.miejsce, place) in ((ELVES, MOUNTAINS), (MOUNTAINS, ELVES)):   # next door
                self.do("city.php?step=gory" if place == MOUNTAINS else "gory.php?action2=city")
            elif self.miejsce == "Podróż":
                self.do(f"travel.php?akcja={self.trip}&step={self.how}", action="escape")
            else:
                self.trip = {HOME: "powrot", "Las": "las", ELVES: "city2", MOUNTAINS: "gory"}.get(place, "city3")
                if place == "Las" and self.miejsce == PIRATES:
                    self.trip = "powrot"
                stranded = self.miejsce in ("Las", MOUNTAINS) and self.credits < 6000
                self.how = "teleport" if self.game.gold > 200000 and not stranded else "caravan"
                0 if stranded else self.purse(20000 if place in ("Las", MOUNTAINS) else 6000 if self.how == "teleport" else 1200)   # there is no bank out there
                self.do(f"travel.php?akcja={self.trip}&step={self.how}")
        raise RuntimeError(f"player {self.id} cannot get from {self.miejsce} to {place}")

    def heal(self):
        if 0 < self.hp < self.max_hp:
            back = self.miejsce
            if back in ("cave", "beach"):
                self.go(PIRATES)
            self.purse(3 * (self.max_hp - self.hp))
            self.do("hospital.php?action=heal")

    # -- equipment
    def worn(self, kind):
        r = self.db.rows(f"select id,minlev,wt from equipment where owner={self.id} and type='{kind}' and status='E'")
        return [int(x) for x in r[0]] if r else None

    def takeoff(self, kind):
        w = self.worn(kind)
        if w:
            self.do(f"equip.php?schowaj={w[0]}")

    def bow(self, bow):
        """Wear this bow and the best arrows. The pirate town has no shop for them, so a trip home brings a supply.
        One duel in twenty takes more than 16 shots, one in 300 more than 24. A bow that breaks on the way wastes the energy."""
        rich = self.game.gold > 1e7
        enough = 24 if rich else 6
        shop, best, cost = self.db.rows(f"select id,minlev,cost from bows where type='R' and lang='pl' and minlev<={min(self.level, 60)} order by minlev desc limit 1")[0]
        q = f"select id from equipment where owner={self.id} and type='%s' and status='U' and minlev=%s and wt+(type='R')*35*(amount-1)>={enough + 2} order by wt limit 1"
        w, r = self.worn("B"), self.worn("R")
        for _ in range(3):
            bow_ok, quiver_ok = w and w[1] == bow and w[2] >= enough, r and r[1] == int(best) and r[2] >= max(12, enough)
            if bow_ok and quiver_ok:
                return
            spare_bow, spare_arrows = self.db.one(q % ("B", bow)), self.db.one(q % ("R", best))
            if not bow_ok and not spare_bow or not quiver_ok and not spare_arrows:
                self.go(HOME)
                b = self.db.rows(f"select id,cost from bows where type='B' and lang='pl' and minlev={bow}")[0]
                for _ in range(0 if spare_bow else 8 if rich else 1):
                    self.purse(int(b[1]))
                    self.do(f"bows.php?buy={b[0]}")
                if not spare_arrows:
                    n = 8 if rich else 1
                    self.purse(int(cost) * n)
                    self.do(f"bows.php?arrows={shop}&step=buy", arrows1=n, arrows2="")
                self.go(PIRATES)
                spare_bow, spare_arrows = self.db.one(q % ("B", bow)), self.db.one(q % ("R", best))
            if not bow_ok and spare_bow:
                self.do(f"equip.php?equip={spare_bow}")
            if not quiver_ok and spare_arrows:
                self.do(f"equip.php?fill={r[0]}" if r and r[1] == int(best) else f"equip.php?equip={spare_arrows}")
            w, r = self.worn("B"), self.worn("R")
        raise RuntimeError(f"player {self.id} has no bow: {w} {r}")

    def spells(self, level):
        """Use the spells of this level and the best staff; level 0 = put the attack spell and the staff away."""
        on = self.db.rows(f"select id,poziom,typ from czary where gracz={self.id} and status='E'")
        if not level:
            for s in on:
                if s[2] == "B":
                    self.do(f"czary.php?deakt={s[0]}")
            self.takeoff("T")
            return
        for typ in "BO":
            if not any(s[2] == typ and int(s[1]) == level for s in on):
                self.do(f"czary.php?naucz={self.db.one(f'select id from czary where gracz={self.id} and poziom={level} and typ={chr(39)}{typ}{chr(39)}')}")
        best, w = self.db.rows(f"select id,minlev from equipment where owner={self.id} and type='T' and status='U' order by minlev desc limit 1"), self.worn("T")
        if best and (not w or w[1] < int(best[0][1])):
            self.do(f"equip.php?equip={best[0][0]}")

    def owned(self, what):
        return self.platinum if what == "mithril" else float(self.db.one(f"select {what} from minerals where id={self.id}", 0))

    def stock(self, what, amount):
        """Have this much wood, mithril or ore: from the other players, then from the warehouse; returns whether there was enough."""
        for o in self.game.p:
            n = min(math.ceil(amount - self.owned(what)), int(o.owned(what)))
            if o is not self and n > 0:
                o.revive()
                if o.miejsce not in (HOME, ELVES):
                    o.go(HOME)
                o.do("bank.php?action=resources", pid=self.id, resource=what, amount=n, postscript="")
                self.sync()
        n = math.ceil(amount - self.owned(what))
        if n <= 0:
            return True
        if self.miejsce not in (HOME, ELVES):
            self.go(HOME)
        r = self.db.rows(f"select cost,amount from warehouse where reset=1 and mineral='{what}'")
        if not r or float(r[0][1]) < n:
            return False
        self.purse(2 * round(float(r[0][0])) * n + n)
        self.do(f"warehouse.php?action=buy&item={ITEMS[what]}", amount=n)
        return True

    def pray(self, blessing):
        """Until the blessing is there: 80% success, 10% death."""
        while self.bless in ("", "NULL"):
            self.revive()
            self.go(HOME)
            if self.pw < 15:
                self.do("temple.php?view=service", rep=15)
            if self.energy < 6:
                return False
            self.do("temple.php?view=prayer", pray=blessing, praytype=6)
        return True


class Game:
    def __init__(self, args):
        self.verbose, self.db, self.args = args.verbose, DB(), args
        self.counts = {}
        text = open(args.file).read()
        team = re.search(r"players\s*=\s*([^#\n]*)", text)[1].split(",")
        self.p = [Account(self, i) for i in (2, 3, 4)]
        last = json.load(open(args.log + ".now")) if args.resume else dict(day=1, reset=0, hands=0, deaths=0, paid=0, minutes=0, clicks=[0, 0, 0])
        for a, who in [] if args.resume else zip(self.p, team):
            race, cls = who.split()
            a.do("quest.php?action=end")
            a.do("card.php?action=gender", gender="M")
            for action, choice in (("race", RACES[race]), ("class", CLASSES[cls]), ("deity", "dintel"), ("place", "meredith")):
                a.do(f"card.php?action={action}&step=mark&select={choice}")
            if not a.klasa or a.energy < 1:
                raise RuntimeError(f"player {a.id} was not created: {a.klasa} {a.energy}")
        self.banker = self.p[2]
        for a in () if args.resume else (self.p[0], self.p[2]):       # building points only start once there is land
            a.do("house.php?action=land&step=buy")
        if args.gift:                                                 # only to try out the later stages quickly
            self.db.rows(f"update players set bank={args.gift} where id=4")
        self.day, self.today, self.hands, self.deaths, self.paid = last["day"], last["reset"], last["hands"], last["deaths"], last["paid"]
        for a, n in zip(self.p, last["clicks"]):
            a.clicks += n
        self.t0, self.log = time.time() - 60 * last["minutes"], open(args.log, "a" if args.resume else "w") if args.log else None
        q = "select poziom,id,cena from czary where gracz=0 and typ='{}'"
        self.spellshop = {k: {int(r[0]): (int(r[1]), int(r[2])) for r in self.db.rows(q.format(k))} for k in "BO"}
        self.staffshop = {int(r[0]): (int(r[1]), int(r[2])) for r in self.db.rows("select minlev,id,cost from mage_items where type='T'")}
        lines = subprocess.run([CASINO, "policy"], capture_output=True, text=True, check=True).stdout.split("\n")
        self.policy = {tuple(int(x) for x in l.split()[:4]): l.split()[4] for l in lines if l}

    @property
    def gold(self):
        return sum(a.credits + a.bank for a in self.p)

    def pot(self):
        return float(self.db.one("select npc_gold from blackjack_cash", 0))

    def state(self, result="ok"):
        out = []
        for i, a in enumerate(self.p):
            a.sync()
            out += [int(a.level), a.exp, a.ap, a.energy, a.max_energy, a.hp, a.max_hp, a.pm, int(a.age)] + [getattr(a, s) for s in STATS]
            out += [a.magia, a.atak if i == 0 else a.shoot, a.unik, int(a.maps)]
        m = self.p[0].id
        out += [self.gold, self.pot(), int(self.db.one(f"select ifnull(max(poziom),0) from czary where gracz={m} and typ='O'")), int(self.db.one(f"select ifnull(max(minlev),0) from equipment where owner={m} and type='T'"))]
        for a in (self.p[0], self.p[2]):
            r = self.db.rows(f"select build,points,bedroom from houses where owner={a.id} and location='{HOME}'")
            out += [int(r[0][0]), int(r[0][1]), int(r[0][2] == "Y")] if r else [0, 2 * (11 * (self.day - 1) + self.today) + 10, 0]
        for k in ("mithril", "pine", "adamantium", "crystal", "meteor"):
            out.append(sum(a.owned(k) for a in self.p) + float(self.db.one(f"select amount from warehouse where reset=1 and mineral='{k}'", 0)))
        out.append(int(self.db.one(f"select ifnull(sum(amount),0) from equipment where owner={self.p[2].id} and type='I' and status='U' and name='pierścień'")))
        out += [self.p[1].mining, self.p[1].lumberjack, self.p[2].mining, self.p[2].lumberjack, self.p[2].jeweller]
        rings = self.rings()
        out += [len(rings)] + [r[1] + .5 * r[2] for r in rings]
        out += [self.hands, self.deaths, self.paid, result]
        return " ".join(f"{v:.10g}" if isinstance(v, float) else str(v) for v in out)

    # -- the actions of osim play
    def reset(self, kind):
        subprocess.run(["php5.6", "-d", "date.timezone=UTC", "-d", "short_open_tag=1", "reset.php", "reset" if kind == "main" else "revive"], cwd=os.path.join(DIR, "game/bin"),
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
        self.today += 1
        for a in self.p:
            a.sync()
        if kind == "main":
            self.report()
            self.day, self.today = self.day + 1, 0
        if self.log:                                                  # where --resume goes on
            with open(self.args.log + ".now", "w") as f:
                json.dump(dict(day=self.day, reset=self.today, hands=self.hands, deaths=self.deaths, paid=self.paid, minutes=(time.time() - self.t0) / 60, clicks=[a.clicks for a in self.p]), f)

    def report(self):
        a = self.p
        row = dict(day=self.day, minutes=round((time.time() - self.t0) / 60, 1), clicks=[x.clicks for x in a], level=[int(x.level) for x in a], gold=self.gold, energy=[round(x.energy) for x in a],
                   hands=self.hands, deaths=self.deaths, paid=self.paid, stats=[round(getattr(a[0], s)) for s in STATS], magic=round(a[0].magia), maps=[int(x.maps) for x in a], counts=self.counts)
        if self.log:
            self.log.write(json.dumps(row) + "\n")
            self.log.flush()
        self.counts = {}

    def ap(self, i, *v):
        a = self.p[i]
        before = a.ap
        a.do("ap.php?step=add", **dict(zip(STATS, v)))
        if a.ap >= before:
            raise RuntimeError(f"points not spent: {v}")

    def revive(self, i):
        self.p[i].revive()

    def heal(self, i):
        self.p[i].heal()

    def sleep(self, i):
        a = self.p[i]
        if a.houserest == "N" and a.hp > 0:
            a.go(HOME)
            e = a.energy
            a.do("house.php?action=my&step=bedroom&step2=rest")
            self.count("rest", a.energy - e)

    def count(self, what, n=1):
        self.counts[what] = round(self.counts.get(what, 0) + n, 2)

    def casino(self, n, least, bet, share, rich):
        a, least, bet, share, rich = self.banker, float(least), float(bet), float(share), float(rich)
        a.revive()
        a.go(PIRATES)
        for o in self.p[:2]:                                          # everything goes to the gambler
            if o.bank > 0:
                o.do("bank.php?action=donation", pid=a.id, **{"with": int(o.bank)}, postscript="")
            if o.credits > (1000 if self.gold < 3e5 else 2 * PURSE) and o.miejsce in (HOME, PIRATES):
                o.do("bank.php?action=deposit", gold=int(o.credits))
                o.do("bank.php?action=donation", pid=a.id, **{"with": int(o.bank)}, postscript="")
        a.sync()
        if a.bank >= 1:
            a.do("bank.php?action=withdraw", gold=int(a.bank))
        a.do("casino.php?game=blackjack")
        page = "casino.php?game=blackjack&step=play"
        for _ in range(int(n)):
            bank, pot = a.credits, self.pot()
            b = math.floor(max(least, min(bet * bank, pot * share, 1e8)))
            if self.gold >= rich or b > bank / 3 or b > pot:
                break
            a.request(page, dict(MoneyBet=b))
            a.request(page + "&step2=draw")
            html = a.request(page + "&step2=draw")
            while True:
                cards = re.findall(r"images/cards/([a-z_]+)\.png", html)
                if "back_card" not in cards or len(cards) < 4:
                    break                                             # the hand is over
                up, mine = CARDS[cards[1].split("_")[0]], [CARDS[c.split("_")[0]] for c in cards[2:]]
                total, aces = sum(mine), mine.count(11)
                while total > 21 and aces:
                    total, aces = total - 10, aces - 1
                act = self.policy.get((min(len(mine), 6), total, int(aces > 0), up)) or ("s" if total > 16 else "d")
                html = a.request(page + "&step2=draw", {"s": dict(TableStand=1), "D": dict(DoubleBet=1), "d": None}[act])
                if act != "d":
                    break
            a.sync()
            self.hands += 1
        a.do("bank.php?action=deposit", gold=max(1, int(a.credits - (PURSE if a.credits > 1e6 else 1000))))
        if self.gold > 1e8:
            for o in self.p[:2]:
                if o.bank < 5e6:
                    a.do("bank.php?action=donation", pid=o.id, **{"with": 20000000}, postscript="")

    def buy_spells(self, level):
        a = self.p[0]
        a.revive()
        a.go(HOME)
        for typ in "BO":
            pid, cost = self.spellshop[typ][int(level)]
            a.purse(cost)
            a.do(f"wieza.php?buy={pid}&type=S")

    def staff(self, level):
        a = self.p[0]
        a.revive()
        a.go(HOME)
        pid, cost = self.staffshop[int(level)]
        a.purse(cost)
        a.do(f"wieza.php?buy={pid}&type=I")

    def house(self, h, what, n=1):
        a = self.p[2 if h == "1" else 0]
        a.revive()
        a.go(HOME)
        have = lambda: self.db.rows(f"select build,size,id,locator from houses where owner={a.id} and location='{HOME}'")
        if what == "new":
            if not a.stock("mithril", 50) or not a.stock("pine", 200):
                return
            a.purse(12000)
            a.do("house.php?action=build&step=new&step2=make", name="dom")
        elif what == "bedroom":
            if not a.stock("mithril", 50) or not a.stock("pine", 100):
                return
            a.purse(25000)
            a.do("house.php?action=build&step=bedroom")
        else:
            b, size = int(have()[0][0]), int(have()[0][1])
            n = int(n)
            up, land = sum(b + k for k in range(n)), sum(size + k for k in range(max(0, b + n - size)))
            if not a.stock("mithril", 10 * (up + land)) or not a.stock("pine", 20 * up):
                self.count("no wood")
                return
            a.purse(10000 * up + 5000 * land)
            if b + n > size:
                a.do("house.php?action=land&step=buy", amount=b + n - size - 1)
            a.do("house.php?action=build&step=add", amount2=n - 1)
        r = have()
        if not r:
            raise RuntimeError("no land for a house")
        if h == "0" and int(r[0][0]) >= 4 and not int(r[0][3]):
            a.do("house.php?action=my&step=locator&step2=change", lid=self.p[1].id, loc="add")

    def duel(self, i, j, bow, fed):
        a, v = self.p[int(i)], self.p[int(j)]
        for x, fights in ((a, fed == "0"), (v, fed == "1")):
            x.go(PIRATES)
            if x.klasa == "Mag":
                x.spells(1 if fights and self.db.one(f"select id from czary where gracz={x.id} and poziom=1") else 0)
            elif fights:
                x.bow(int(bow))
            else:
                x.takeoff("B")
        e = a.energy
        page = a.do(f"battle.php?battle={v.id}")
        while "czasu od ostatniego resetu" in page:                   # no duels in the first five minutes of an hour with a reset
            time.sleep(10)
            page = a.do(f"battle.php?battle={v.id}")
        v.sync()
        if a.energy >= e:
            raise RuntimeError(f"no duel between {a.id} and {v.id}: {message(page)[-300:]}")
        self.deaths += a.hp <= 0 or v.hp <= 0
        self.count("duels " + ("fed" if fed == "1" else "won" if v.hp <= 0 else "lost" if a.hp <= 0 else "drawn"))

    def hunt(self, place, mana, *ids):
        a = self.p[0]
        a.revive()
        a.go({"cave": "cave", "beach": "beach", "forest": "Las"}[place])
        a.spells(int(self.db.one(f"select max(poziom) from czary where gracz={a.id} and typ='O'")))
        if a.pm < float(mana):
            self.rest()
        if a.energy < 1:
            return
        if a.fight:
            return self.brawl("explore.php?step=battle")
        page = a.do(f"explore.php?action={place}", amount=max(1, int(min(a.energy, 40))))
        if a.fight:
            name = f"level {int(self.db.one(f'select level from monsters where id={int(a.fight)}', 0))}" if a.fight != 131 else "pirates"
            if str(int(a.fight)) in ids:
                a.do("explore.php?step=battle&type=N")
                self.count(name + (" won" if a.hp > 0 else " lost"))
                self.deaths += a.hp <= 0
            else:
                a.do("explore.php?step=run")
                self.count("ran away" if not a.fight else "caught")
                if a.fight:
                    self.brawl("explore.php?step=battle")
        elif a.energy < 1:
            return

    def brawl(self, url):
        """A fight by turns that cannot be avoided."""
        a = self.p[0]
        spell = self.db.one(f"select id from czary where gracz={a.id} and typ='B' and status='E'")
        for _ in range(60):
            if not a.fight or a.hp <= 0:
                break
            a.do(url, **(dict(action="cast", castspell=spell, monster=0) if spell and a.pm > 0 else dict(action="escape")))
        self.deaths += a.hp <= 0

    def rest(self):
        a = self.p[0]
        n = min(math.ceil((a.inteli + a.wisdom - a.pm) / (5 * a.level)), int(a.energy * 10))
        if n > 0:
            a.do("rest.php?akcja=all", amount=n)

    def landfill(self, i, e):
        a = self.p[int(i)]
        if a.miejsce in (HOME, PIRATES):
            a.do("landfill.php?action=work", amount=int(e))

    def arena(self, e):
        a = self.p[0]
        a.revive()
        a.go(HOME)
        a.spells(max(self.spells_owned(a), default=0))
        level = {1: 1, 2: 2, 3: 2, 4: 4, 5: 4, 6: 4, 7: 4}.get(int(a.level), 7 if a.level < 14 else 14)
        foe = self.db.one(f"select id from monsters where location='{HOME}' and level<={level} order by level desc limit 1")
        end = a.energy - float(e)
        while a.energy > max(end, 1 + level / 5) and a.hp > 0:
            if a.pm < 12 and a.inteli + a.wisdom > 13:
                a.do("rest.php?akcja=all", amount=max(1, math.ceil((a.inteli + a.wisdom - a.pm) / (5 * a.level))))
            before = a.energy
            a.do(f"battle.php?action=monster&fight={foe}", razy=1, times=1)
            self.count("arena")
            if a.energy >= before:
                raise RuntimeError("no fight in the arena")
            if a.hp < a.max_hp * .6:
                a.heal()
        self.deaths += a.hp <= 0

    def spells_owned(self, a):
        return [int(r[0]) for r in self.db.rows(f"select poziom from czary where gracz={a.id} and typ='B'")]

    # -- mithril and pine for the house, rings of intelligence for the mage
    def mine(self, i, e):
        a = self.p[int(i)]
        a.revive()
        a.go(MOUNTAINS)
        a.do("kopalnia.php", amount=int(e))
        self.count("mined", int(e))

    def chop(self, i, e):
        a = self.p[int(i)]
        a.revive()
        if not self.db.rows(f"select level from lumberjack where owner={a.id}"):
            a.go(HOME)
            a.purse(1000)
            a.do("lumbermill.php?mill=licenses&step=buy")
        a.go("Las")
        before = a.energy
        a.do("lumberjack.php?action=chop", amount=int(e), kind=0)
        self.count("cut wood", before - a.energy)

    def plan(self, a, level):
        q = f"select id from jeweller where owner={{}} and level={level} and name{'=' if level == 1 else '!='}'pierścień'"
        if not self.db.one(q.format(a.id)):
            shop = self.db.one(q.format(0))
            a.purse(float(self.db.one(f"select cost from jeweller where id={shop}")))
            a.do(f"jeweller.php?step=plans&buy={shop}")
        return self.db.one(q.format(a.id))

    def blanks(self, n):
        a, n = self.p[2], int(n)
        a.revive()
        a.stock("adamantium", n)
        a.go(ELVES)
        self.plan(a, 1)
        a.do("jeweller.php?step=make&make=Y", amount=n)
        self.count("blank rings", n)

    def ring(self, level):
        a, l = self.p[2], int(level)
        a.revive()
        for what, n in (("adamantium", l), ("crystal", math.ceil(l / 2)), ("meteor", math.ceil(l / 4))):
            a.stock(what, n)
        a.go(ELVES)
        a.do("jeweller.php?step=make2&action=create", make=self.plan(a, l), amount=2 * l, bonus="inteligencji")
        self.wear()
        print(f"day {self.day}: rings {[r[1:] for r in self.rings()]}", flush=True)

    def ennoble(self, level):
        a, l = self.p[2], int(level)
        a.revive()
        a.stock("meteor", math.ceil(l / 2))
        a.go(ELVES)
        a.do("jeweller.php?step=make3&action=create", rings=next(r[0] for r in self.rings()[2:] if not r[2]), amount=1.5 * l)
        self.wear()
        print(f"day {self.day}: tried to ennoble, rings {[r[1:] for r in self.rings()]}", flush=True)

    def rings(self):
        """All rings of intelligence, best first: [(id, power, noble, owner, status)]."""
        r = self.db.rows("select id,power,name like '%i pierścień%',owner,status,amount from equipment where type='I' and power>1 and name like '%inteligencji' and owner>0 order by power desc")
        return [tuple(int(v) if k < 4 else v for k, v in enumerate(x[:5])) for x in r for _ in range(max(1, int(x[5])))]

    def wear(self):
        """The best two for the mage, the rest back to the maker."""
        m, a = self.p[0], self.p[2]
        best, on = [r[1] for r in self.rings()[:2]], [r for r in self.rings() if r[3] == m.id]
        if sorted(best) == sorted(r[1] for r in on if r[4] == "E"):
            return
        m.revive()
        if m.miejsce not in (HOME, ELVES):
            m.go(HOME)
        for r in on:
            if r[4] == "E":
                m.do(f"equip.php?schowaj={r[0]}")
        for power in best:
            while not any(r[1] == power and r[4] == "U" and r[3] == m.id for r in self.rings()):
                a.do("bank.php?action=items", pid=m.id, item=next(r[0] for r in self.rings() if r[1] == power and r[3] == a.id), amount=1)
            m.do(f"equip.php?equip={next(r[0] for r in self.rings() if r[1] == power and r[3] == m.id and r[4] == 'U')}")
        for r in self.rings():
            if r[3] == m.id and r[4] == "U":
                m.do("bank.php?action=items", pid=a.id, item=r[0], amount=1)

    def maps(self, i, e):
        a = self.p[int(i)]
        a.revive()
        a.go(HOME)
        for _ in range(int(float(e) / .3)):
            if a.energy < .3:
                break
            a.do("grid.php?action=explore")

    def give(self, i, n):
        self.p[int(i)].do("bank.php?action=resources", pid=self.p[0].id, resource="map", amount=int(n), postscript="")

    def drinks(self, kind, amount):
        """Buy the strongest potions the shop has; returns [(id, power)] of what the mage carries."""
        m, q = self.p[0], "select id,power,amount from potions where owner={} and type='{}' and amount>0 order by power desc"
        have = sum(int(r[2]) for r in self.db.rows(q.format(m.id, kind)))
        for pid, power, n in self.db.rows("select id,power,amount from potions where owner=0 and status='S' and type='%s' and amount>0 order by power desc" % kind):
            n = min(int(n), int(amount) - have)
            if n > 0:
                m.purse(12 * float(power) * n + 1e5)
                m.do(f"msklep.php?buy={pid}&step=buy", amount=n)
                have += n
        return self.db.rows(q.format(m.id, kind))

    def guardian(self, heals, manas):
        m = self.p[0]
        m.revive()
        m.go(HOME)
        m.spells(100)
        if m.energy < 14 or not m.pray(3):
            return "lost0"
        m.revive()
        m.heal()
        self.rest()
        heal, mana = self.drinks("H", 1.4 * float(heals) + 100), self.drinks("M", 1.4 * float(manas) + 100)
        spell = self.db.one(f"select id from czary where gracz={m.id} and typ='B' order by poziom desc limit 1")
        m.do("travel.php?akcja=tak")
        if m.miejsce != "Portal":
            raise RuntimeError(f"the mage is in {m.miejsce}, not at the portal")
        return self.last_fight(m, spell, heal, mana)

    def last_fight(self, m, spell, heal, mana):
        url, n, t, start = "portal.php?action1=fight", 0, dict(cast=0, drink=0, rest=0), time.time()
        heal, mana = [[int(x) for x in r] for r in heal], [[int(x) for x in r] for r in mana]
        page = m.request(url)
        taken, dealt, trace = 0, [], collections.deque(maxlen=12)
        while n < 400000:
            text = message(page)
            s = re.search(r"Punkty Życia: (\d+) Zmęczenie: ([\d.]+) / ([\d.]+)", text)
            pm = re.search(r"Punkty Magii: (-?\d+)", text)
            taken += sum(int(x) for x in re.findall(r"atakuje \w+ i zadaje (\d+)", text) or [0])
            dealt += [int(x) for x in re.findall(r"atakuje Strażnik Skarbu i zadaje (\d+)", text)]
            if not s:
                break
            hp, tired, cap, m.pm = int(s[1]), float(s[2]), float(s[3]), float(pm[1])
            low = hp < m.max_hp - 50                              # single hits reach 125, a potion restores 50
            if tired > 0 and tired + 5 >= 1.5 * cap:                  # beyond 1.5 times the endurance the armour is gone; a dodge costs 1
                act = dict(action="rest")
            elif low and heal:
                act = dict(action="drink", potion2=heal[0][0])
                heal[0][2] -= 1
                if heal[0][2] < 1:
                    heal.pop(0)
            elif m.pm < 1200 and mana:                                # a spell costs 150, a round of blows 5
                act = dict(action="drink", potion2=mana[0][0])
                mana[0][2] -= 1
                if mana[0][2] < 1:
                    mana.pop(0)
            else:
                act = dict(action="cast", castspell=spell, monster=0)
            t[act["action"]] += 1
            trace.append((n, hp, tired, round(m.pm), act["action"], text[-1500:]))
            page = m.request(url, act)
            n += 1
            if n % 2000 == 0:
                print(f"   round {n}: health {hp}, tired {tired}/{cap}, mana {m.pm:.0f}, damage taken {taken}, done {sum(dealt)} in {len(dealt)} hits, {t}, {(time.time() - start) / n * 1000:.0f} ms a round", flush=True)
        m.sync()
        won = m.hp > 0 and not m.fight
        print(f"last fight: {'won' if won else 'lost'} after {n} rounds {t}, damage taken {taken}; {message(page)[-400:]}", flush=True)
        if not won:
            for line in trace:
                print("  ", *line[:5], line[5][-1200:-700], flush=True)
        self.fight_hits = dealt
        if won:
            print(message(m.request("portal.php?action1=fight&step=staff"))[-300:], flush=True)
            print("hero of the land:", self.db.rows("select setting,value from settings where setting in ('player','item')"), flush=True)
        return ("won" if won else "lost") + str(n)

    def play(self):
        brain = subprocess.Popen([OSIM, "play", self.args.file, "--hands", str(self.args.hands), "--max-days", str(self.args.days), "--first-day", str(self.day), "--first-reset", str(self.today)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        names = {"spells": self.buy_spells}
        for line in brain.stdout:
            cmd, *args = line.split()
            if cmd == "end":
                break
            result = None
            if cmd != "state":
                if cmd in ("ap", "revive", "heal", "sleep"):
                    args = [int(x) for x in args]
                try:
                    result = (names.get(cmd) or getattr(self, cmd))(*args)
                except Exception:
                    print("failed at:", line.strip(), "on day", self.day, flush=True)
                    for a in self.p:
                        print(f"  last page of {a.id}:", message(a.page)[-1500:], flush=True)
                    raise
            brain.stdin.write(self.state(result or "ok") + "\n")
            brain.stdin.flush()
        self.report()
        print("clicks:", [a.clicks for a in self.p], f"{(time.time() - self.t0) / 60:.0f} minutes", flush=True)


if __name__ == "__main__":
    q = argparse.ArgumentParser()
    q.add_argument("file")
    q.add_argument("--hands", type=int, default=20000)
    q.add_argument("--days", type=int, default=200)
    q.add_argument("--gift", type=int, default=0, help="start with this much gold (for tests)")
    q.add_argument("--log")
    q.add_argument("--resume", action="store_true", help="go on where the log of an interrupted game ends")
    q.add_argument("--verbose", action="store_true")
    Game(q.parse_args()).play()
