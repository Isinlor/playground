"""Compares the simulator with the real game: duels, hunting, walking and the crafts.
Run on a scratch server (setup.sh start): players 2, 3 and 4 are given whatever each test needs."""
import math
import os
import subprocess
import sys

from game import *

SIM = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "bin", "osim")
STATS = ("strength", "agility", "szyb", "wytrz", "inteli", "wisdom")
CLASSES = {"Wojownik": 0, "Barbarzyńca": 1, "Mag": 2, "Złodziej": 3, "Rzemieślnik": 4}


def sim(cmd, *args):
    out = subprocess.run([SIM, cmd] + [str(a) for a in args], capture_output=True, text=True, check=True)
    return [float(x) for x in out.stdout.split()]


def setup(p, level, stats, hp, mana, magic=0, bow=0, arrows=0, spell=0, staff=0, town="Town3"):
    cls = p.read("klasa")
    sql(f"delete from equipment where owner={p.id}; delete from czary where gracz={p.id}")
    if bow:
        sql(f"insert into equipment (owner,name,power,status,type,cost,zr,wt,minlev,maxwt,amount,szyb) select {p.id},name,power,'E','B',1,0,30000,minlev,30000,1,szyb from bows where type='B' and minlev={bow};"
            f"insert into equipment (owner,name,power,status,type,cost,zr,wt,minlev,maxwt,amount,szyb) select {p.id},name,power,'E','R',1,0,30000,minlev,30000,1,0 from bows where type='R' and minlev={arrows}")
    if spell:
        sql(f"insert into czary (gracz,nazwa,cena,poziom,typ,obr,status) select {p.id},nazwa,cena,poziom,typ,obr,'E' from czary where gracz=0 and poziom={spell} and typ in ('B','O')")
    if staff:
        sql(f"insert into equipment (owner,name,power,status,type,cost,minlev,amount) select {p.id},name,power,'E','T',1,minlev,1 from mage_items where type='T' and minlev={staff}")
    p.base = dict(zip(STATS, stats), level=level, max_hp=hp, max_energy=70, miejsce=town, age=5, atak=0, shoot=0, unik=0, magia=magic, bless="", immu="N", antidote_d="", antidote_n="", antidote_i="")
    p.full = dict(p.base, hp=hp, pm=mana, energy=1000, exp=0, ap=0, fight=0, credits=0)
    return [CLASSES[cls], level, *stats, hp, mana, 0, 0, magic]


def compare(name, n, got, want):
    """got and want: [(label, value)] with a standard error for measured shares."""
    out = []
    for (label, g, se), w in zip(got, want):
        flag = " <--" if abs(g - w) > 3 * se + 1e-9 else ""
        out.append(f"{label} {g:.4g} (sim {w:.4g}){flag}")
    print(f"{name:34s} n={n:4d}  " + "   ".join(out), flush=True)


def share(k, n):
    return k / n, max(1, math.sqrt(k * (n - k) / n)) / n


def mean(v):
    m = sum(v) / len(v)
    return m, math.sqrt(sum((x - m) ** 2 for x in v) / max(1, len(v) - 1) / len(v)) + 1e-9


def duel(name, a, v, sa, sv, n, bow=1, fed=False):
    A, V = setup(a, **sa), setup(v, **sv)
    want = sim("duel", *A, *V, "--bow", bow, *(["--fed"] if fed else []))
    win = lose = 0
    left = []
    for _ in range(n):
        a.set(**a.full)
        v.set(**v.full)
        page = a.get(f"battle.php?battle={v.id}")
        x, y = a.read("hp"), v.read("hp")
        if a.read("energy") > 999.5:
            raise RuntimeError(message(page)[-300:])
        win += x > 0 and y <= 0
        lose += y > 0 and x <= 0
        left.append(x + y)
    compare(name, n, [("wins", *share(win, n)), ("loses", *share(lose, n)), ("health left", *mean(left))], want)


def series(name, a, v, sa, sv, duels, times, bow=1):
    """Many duels in a row, each in full health, but what both learn stays: dodging makes the next duels longer."""
    want = sim("duel", *setup(a, **sa), *setup(v, **sv), "--bow", bow, "--series", duels)
    got, draws = [], 0
    for _ in range(times):
        a.set(**a.full)
        v.set(**v.full)
        fa, fv = ({k: x for k, x in p.full.items() if k not in ("atak", "shoot", "unik")} for p in (a, v))
        for _ in range(duels):
            a.set(**fa)
            v.set(**fv)
            page = a.get(f"battle.php?battle={v.id}")
            if a.read("energy") > 999.5:
                raise RuntimeError(message(page)[-300:])
            draws += a.read("hp") > 0 and v.read("hp") > 0
        got.append((a.read("shoot"), a.read("unik"), v.read("unik")))
    compare(name, times * duels, [(x, *mean([g[i] for g in got])) for i, x in enumerate(("shooting", "dodging", "victim's dodging"))] + [("draws", *share(draws, times * duels))], want)


def hunt(name, p, s, monster, n):
    A = setup(p, **s)
    want = sim("hunt", *A, "--spell", s.get("spell", 1), "--staff", s.get("staff", 0), "--monster", monster)
    win, hp, mana, exp, magic = 0, [], [], [], []
    place = "cave" if monster == 131 else "beach"
    for _ in range(n):
        p.set(**dict(p.full, miejsce=place, fight=monster))
        page = p.get("explore.php?step=battle&type=N")
        h, m, e, lv, mg = p.read("hp", "pm", "exp", "level", "magia")
        if e == 0 and h == p.full["hp"] and m == p.full["pm"]:
            raise RuntimeError(message(page)[-300:])
        win += e > 0
        hp.append(h)
        mana.append(p.full["pm"] - m)
        exp.append(e)
        magic.append(mg - p.full["magia"])
    compare(name, n, [("wins", *share(win, n)), ("health left", *mean(hp)), ("mana", *mean(mana)), ("exp", *mean(exp)), ("skill", *mean(magic))], [want[0], *want[2:6]])


def walk(p, place, steps, weak):
    """Energy spent per meeting."""
    energy = met = 0
    while energy < steps:
        p.set(**dict(p.full, miejsce=place))
        p.post(f"explore.php?action={ {'cave': 'cave', 'beach': 'beach', 'Las': 'forest'}[place] }", amount=20)
        e, f = p.read("energy", "fight")
        energy += 1000 - e
        met += f > 0
    print(f"walking: {place}  {energy:.0f} energy, {met} meetings, {energy / max(1, met):.2f} energy each", flush=True)


def cycle(name, p, agi, spd, end, int_, wis, magic, level, hp, n):
    """The whole hunting loop at the beach: walk, run from the weak ones, fight, rest. The level and the attributes never change."""
    out = subprocess.run([SIM, "cycle"] + [str(x) for x in (level, agi, spd, end, int_, wis, magic, hp)], capture_output=True, text=True, check=True).stdout.split()
    prey, bar = set(out[4:]), 50
    setup(p, level, (1, agi, spd, end, int_, wis), hp, int_ + wis, magic, spell=100, staff=100, town="beach")
    spell = sql(f"select id from czary where gracz={p.id} and typ='B' and status='E'")[0][0]
    p.set(**dict(p.full, energy=bar))
    used, exp, won, lost, fights, have = 0, [], 0, 0, 0, bar
    while fights < 2 * n:
        mana, health = p.read("pm", "hp")
        if mana < min(int_ + wis, 5200):
            p.post("rest.php?akcja=all", amount=math.ceil((int_ + wis - mana) / (5 * level)))
        p.post("explore.php?action=beach", amount=int(min(p.read("energy"), 40)))
        met = int(p.read("fight"))
        if met:
            p.get("explore.php?step=battle&type=N" if str(met) in prey else "explore.php?step=run")
            while p.read("fight") and p.read("hp") > 0:
                p.post("explore.php?step=battle", action="cast", castspell=spell, monster=0)
        energy, e, lv, health = p.read("energy", "exp", "level", "hp")
        e += sum(round(k * k * math.log(math.e + (k - 1) / 100) * 50) for k in range(level, int(lv)))
        used, fights, won, lost = used + bar - energy, fights + (str(met) in prey), won + (e > 100), lost + (health <= 0)
        exp.append(e)
        p.set(**{k: v for k, v in p.base.items() if k != "miejsce"}, energy=bar, exp=0, ap=0, fight=0, hp=hp if health < hp * .75 else health)
    m, se = mean(exp)
    k = 100 / used
    compare(name, fights, [("exp per energy", m * len(exp) / used, se * len(exp) / used), ("won per 100", won * k, math.sqrt(won) * k), ("lost per 100", lost * k, math.sqrt(lost + 1) * k)], [float(x) for x in out[1:4]])


def craft(name, p, what, level, skill, energy, n, labels, run):
    """Mining, logging and jewellery by the gnome; run(p) does it once and returns the yields."""
    want = sim("craft", what, level, skill, energy)
    got = []
    for _ in range(n):
        sql(f"delete from equipment where owner={p.id}; delete from jeweller where owner={p.id}; delete from lumberjack where owner={p.id}; delete from minerals where id={p.id}; insert into lumberjack (owner,level) values ({p.id},0);"
            f"insert into jeweller (owner,name,type,cost,level,bonus,lang) select {p.id},name,type,cost,level,bonus,lang from jeweller where owner=0; insert into minerals (id,adamantium,crystal,meteor) values ({p.id},5000,5000,5000)")
        p.set(level=level, hp=100000, max_hp=100000, energy=energy + 200, exp=0, platinum=0, credits=0, fight=0, bless="", mining=skill, lumberjack=skill, jeweller=skill, miejsce={"mine": "Góry", "chop": "Las"}.get(what, "Ardulith"))
        got.append(run(p))
    compare(name, n, [(l, *mean(v)) for l, v in zip(labels, zip(*got))], want)


def mined(e, skill):
    def run(p):
        p.post("kopalnia.php", amount=e)
        a, c = (float(x) for x in sql(f"select adamantium,crystal from minerals where id={p.id}")[0])
        return p.read("platinum"), a - 5000, c - 5000, p.read("mining") - skill
    return run


def chopped(e, skill):
    def run(p):
        p.post("lumberjack.php?action=chop", amount=e, kind=0)
        return float(sql(f"select pine from minerals where id={p.id}")[0][0]), p.read("lumberjack") - skill
    return run


def blanks(e, skill):
    def run(p):
        p.post("jeweller.php?step=make&make=Y", amount=e)
        return float(sql(f"select ifnull(sum(amount),0) from equipment where owner={p.id} and type='I'")[0][0]), p.read("jeweller") - skill
    return run


def ring(level, skill):
    def run(p):
        sql(f"insert into equipment (owner,name,power,status,type,cost,minlev,amount) values ({p.id},'pierścień',0,'U','I',1,1,1)")
        plan = sql(f"select id from jeweller where owner={p.id} and level={level} and name!='pierścień'")[0][0]
        p.post("jeweller.php?step=make2&action=create", make=plan, amount=2 * level, bonus="inteligencji")
        r = sql(f"select power from equipment where owner={p.id} and type='I' and name like '%inteligencji'")
        return len(r), sum(float(x[0]) for x in r), p.read("jeweller") - skill
    return run


if __name__ == "__main__":
    mage, h1, h2 = Player(2), Player(3), Player(4)
    sql("update players set klasa='Mag', rasa='Hobbit' where id=2; update players set klasa='Rzemieślnik' where id in (3,4)")
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    what = sys.argv[2:] or ["duel", "series", "hunt", "walk", "cycle", "craft"]
    H20 = dict(level=20, stats=(150, 60, 3, 45, 3, 3), hp=135, mana=6)
    H40 = dict(level=40, stats=(400, 120, 3, 90, 3, 3), hp=260, mana=6)
    M20 = dict(level=20, stats=(3, 40, 5, 30, 300, 250), hp=140, mana=550, magic=20)
    M40 = dict(level=40, stats=(3, 60, 5, 60, 800, 600), hp=290, mana=1400, magic=90)
    if "duel" in what:
        duel("L20 bow 10 against bare L20", h1, h2, dict(H20, bow=10, arrows=20), H20, n, bow=10)
        duel("L20 bow 1 against bare L20", h1, h2, dict(H20, bow=1, arrows=20), H20, n)
        duel("L20 bow 10 against bare mage", h1, mage, dict(H20, bow=10, arrows=20), M20, n, bow=10)
        duel("L20 mage against bare helper", mage, h1, dict(M20, spell=1), H20, n)
        duel("L40 helper fed to mage", h1, mage, H40, dict(M40, spell=1), n, fed=True)
    if "series" in what:
        H14 = dict(level=14, stats=(100, 1, 3, 97, 0, 3), hp=110, mana=6)
        series("150 duels in a row, L14", h1, h2, dict(H14, bow=1, arrows=10), H14, 150, max(4, n // 15))
    if "hunt" in what:
        hunt("pirate, L60 mage", mage, dict(level=60, stats=(3, 150, 5, 57, 1500, 1220), hp=430, mana=2720, magic=260, spell=60, staff=60, town="cave"), 131, n)
        hunt("L130 at the beach, L85 mage", mage, dict(level=85, stats=(3, 230, 1, 56, 2800, 2300), hp=605, mana=5100, magic=600, spell=85, staff=80, town="beach"), 31, n)
        hunt("L180 at the beach, L100 mage", mage, dict(level=100, stats=(3, 230, 1, 56, 3700, 3200), hp=710, mana=6900, magic=900, spell=100, staff=100, town="beach"), 41, n)
        hunt("L230 at the beach, L125 mage", mage, dict(level=125, stats=(3, 200, 1, 36, 4300, 6000), hp=880, mana=10300, magic=2200, spell=100, staff=100, town="beach"), 51, n)
    if "walk" in what:
        setup(mage, 40, (3, 60, 5, 60, 800, 600), 290, 1400)
        for place in ("cave", "beach"):
            walk(mage, place, 1500, 0)
    if "cycle" in what:
        cycle("hunting loop, L109 mage", mage, 420, 73, 87, 3905, 4153, 1219, 109, 560, n)
        cycle("hunting loop, L128 mage", mage, 416, 69, 84, 5312, 5450, 1950, 128, 680, n)
        cycle("hunting loop, L146 mage", mage, 416, 68, 83, 6836, 6818, 2750, 146, 800, n)
    if "craft" in what:
        sql("update players set rasa='Gnom' where id=4")
        craft("L50 gnome mines 200 energy", h2, "mine", 50, 100, 200, n, ("mithril", "adamantium", "crystal", "skill"), mined(200, 100))
        craft("the same with skill 400", h2, "mine", 50, 400, 200, n, ("mithril", "adamantium", "crystal", "skill"), mined(200, 400))
        craft("L50 gnome cuts wood, 100 energy", h2, "chop", 50, 60, 100, n, ("pine", "skill"), chopped(100, 60))
        craft("L20 gnome makes 100 blank rings", h2, "blanks", 20, .5, 100, n, ("rings", "skill"), blanks(100, .5))
        craft("ring, skill 122", h2, "ring", 50, 122, 0, n * 2, ("made", "power", "skill"), ring(30, 122))
        craft("ring, skill 245", h2, "ring", 50, 245, 0, n * 2, ("made", "power", "skill"), ring(60, 245))
