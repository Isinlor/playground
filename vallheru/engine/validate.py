"""Play the same situations in the real PHP game and in the simulator and compare the averages.

usage: validate.py [arena guardian bless spar duel train steal rings jobs prices rest]   (default: all)
Needs the server started by setup.sh; see VALLHERU_URL / VALLHERU_SOCKET in game.py.
"""
import math
import os
import re
import statistics as st
import subprocess
import sys

from game import Player, in_parallel, message, sql

VSIM = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../bin/vsim")
SCALE = float(os.environ.get("SAMPLES", 1))
bad = 0


def vsim(cmd, **opt):
    args = [VSIM, cmd, "--quiet"]
    for k, v in opt.items():
        args += ["--" + k.replace("_", "-"), str(v)]
    return subprocess.run(args, capture_output=True, text=True, check=True).stdout


def compare(name, values, expected, slack=0.0):
    """slack: relative model error that is acceptable on top of sampling noise."""
    global bad
    mean = st.fmean(values)
    err = (st.stdev(values) if len(values) > 1 else 0) / math.sqrt(len(values))
    if set(values) <= {0.0, 1.0} and 0 < expected < 1:  # yes/no data: 38 of 40 says little about its own spread
        err = max(err, math.sqrt(expected * (1 - expected) / len(values)))
    off = abs(mean - expected) - slack * abs(expected) - 1e-6
    ok = off <= 3.5 * err or off <= 0
    bad += not ok
    print(f"  {'ok ' if ok else 'BAD'} {name:<34} engine {mean:10.4f} +- {err:.4f}   simulator {expected:10.4f}   n={len(values)}", flush=True)


BASE = dict(exp=0, energy=2000, fight=0, miejsce="Altara", rasa="Hobbit", klasa="Mag", immu="N", tribe=0, newbie=0,
            bless="", blessval=0, antidote="", atak=0.01, strength=3, wisdom=3, credits=10**8, freeze=0, rest="N")


def stage(p, spell=0, staff=0, guard=0, **cols):
    """Reset a character and hand it a battle spell, a staff and a defensive spell."""
    q = f"delete from czary where gracz={p.id}; delete from equipment where owner={p.id};"
    for kind, level in (("B", spell), ("O", guard)):
        if level:
            q += (f"insert into czary (nazwa,gracz,cena,poziom,typ,obr,status,element) select nazwa,{p.id},cena,poziom,typ,obr,'E',element "
                  f"from czary where gracz=0 and typ='{kind}' and poziom={level} limit 1;")
    if staff:
        q += f"insert into equipment (owner,name,power,status,type,minlev) values ({p.id},'staff',{staff},'E','T',{staff});"
    sql(q)
    p.cols = {**BASE, **cols}
    p.set(**p.cols)


def arena():
    builds = [
        (dict(level=20, agility=300, inteli=250, magia=22, unik=10, wytrz=25, szyb=25, max_hp=110), 20, 0, 22, 1, 1200),
        (dict(level=60, agility=1000, inteli=1400, magia=50, unik=20, wytrz=70, szyb=40, max_hp=300), 60, 40, 35, 3, 1200),
        (dict(level=60, agility=1500, inteli=1400, magia=50, unik=60, wytrz=70, szyb=40, max_hp=300), 60, 40, 60, 1, 1200),
        (dict(level=95, agility=3600, inteli=2300, magia=120, unik=300, wytrz=100, szyb=60, max_hp=400), 95, 80, 100, 1, 1200),
        (dict(level=90, agility=2700, inteli=2300, wisdom=900, magia=120, unik=20, wytrz=100, szyb=60, max_hp=400, guard=90), 90, 80, 140, 1, 1200),
    ]
    monsters = {}
    for r in sql("select id,level,exp1,exp2,credits1,credits2,name from monsters order by level"):
        monsters[int(r[0])] = [float(x) for x in r[1:6]] + [r[6]]
    for cols, spell, staff, want, razy, n in builds:
        guard, wis = cols.pop("guard", 0), cols.get("wisdom", 3)
        mid = min(monsters, key=lambda k: abs(monsters[k][0] - want))
        lvl, e1, e2, g1, g2, name = monsters[mid]
        players = [Player(i) for i in (1, 2, 3, 4)]
        for p in players:
            stage(p, spell, staff, guard, hp=cols["max_hp"], pm=cols["inteli"] + wis, **cols)

        def job(p, _):
            p.post("battle.php?action=monster", fight="Walcz", mid=mid, razy=razy, times=1)
            hp, credits, magic, miss, mana = p.read("hp", "credits", "magia", "unik", "pm")
            p.set(**p.cols)
            f = math.floor(1 + lvl / 20)
            return credits > 10**8, hp <= 0, (magic - cols["magia"]) / .01 / f, cols["inteli"] + wis - mana, (miss - cols["unik"]) / .01 / f, credits - 10**8

        res = in_parallel(players, int(n * SCALE), job)
        row = vsim("arena", level=cols["level"], agi=cols["agility"], int=cols["inteli"], wis=wis, guard=guard, spell=spell, staff=staff, skill=cols["magia"],
                   miss=cols["unik"], con=cols["wytrz"], spd=cols["szyb"], hp=cols["max_hp"], monster=mid, razy=razy, n=200000).split("|")
        exact, formula = [float(x) for x in row[1].split()], [float(x) for x in row[2].split()]
        print(f" level {cols['level']} mage{' with a defensive spell' if guard else ''} against {razy} x {name} (level {lvl:.0f}); fast mode expects win {formula[0]:.3f}, dead {formula[1]:.3f}")
        for i, label in enumerate(["win", "dead", "magic skill gain x0.01", "mana used", "dodge skill gain x0.01"]):
            compare(label, [float(r[i]) for r in res], exact[i], .04 if i > 1 else .01)
        gold = [r[5] for r in res if r[0]]
        span = min(2, lvl / cols["level"])
        if gold:
            compare("gold per win", gold, (g1 + g2) / 2 * razy * span * math.floor(1 + lvl / 20), .01)


def guardian(cases=None):
    for cols, spell, staff, n in cases or [
        (dict(level=100, agility=5200, inteli=5000, magia=110, unik=400, wytrz=120, szyb=60, max_hp=500), 100, 100, 400),
        (dict(level=100, agility=5000, inteli=2700, magia=98, unik=600, wytrz=110, szyb=60, max_hp=500), 100, 100, 700),
        (dict(level=100, agility=4750, inteli=2100, wisdom=1200, magia=200, unik=450, wytrz=170, szyb=20, max_hp=500, guard=100), 100, 100, 150),
        (dict(level=100, agility=4700, inteli=2200, wisdom=690, magia=200, unik=370, wytrz=150, szyb=20, max_hp=500, bless="wisdom", blessval=600, guard=100), 100, 100, 100),
    ]:
        cols = dict(cols)
        guard, wis = cols.pop("guard", 0), cols.get("wisdom", 3)
        boost = {k: cols.get(k, 3) + (cols.get("blessval", 0) if cols.get("bless") == k else 0) for k in ("agility", "wisdom")}
        players = [Player(i) for i in (1, 2, 3, 4)]
        for p in players:
            stage(p, spell, staff, guard, hp=cols["max_hp"], pm=cols["inteli"] + wis, maps=20, **cols)
            p.spell = sql(f"select id from czary where gracz={p.id} and typ='B'")[0][0]

        def job(p, _):
            p.set(**{**p.cols, "miejsce": "Portal"})
            p.get("portal.php?action1=fight")
            for casts in range(60):
                fight, hp, credits = p.read("fight", "hp", "credits")
                if fight != 999:
                    break
                p.post("portal.php?action1=fight", action="cast", monster=1, castspell=p.spell)
            return credits > 10**8 and hp > 0, casts

        res = in_parallel(players, int(n * SCALE), job)
        out = vsim("guardian", level=100, agi=boost["agility"], wis=boost["wisdom"], int=cols["inteli"], mana=cols["inteli"] + wis, guard=guard, spell=spell, staff=staff,
                   skill=cols["magia"], miss=cols["unik"], con=cols["wytrz"], spd=cols["szyb"], hp=cols["max_hp"], n=400000).replace("%", "").replace(",", "").split()
        print(f" Guardian, {', '.join(k + ' ' + str(cols[k]) for k in ('agility', 'inteli', 'wisdom') if k in cols)}{', 600 blessing on ' + cols['bless'] if 'bless' in cols else ''}; fast mode expects {out[5]}%")
        compare("win %", [100.0 * r[0] for r in res], float(out[3]), .05)


def spar():
    for ratio, hc, mc in ((3, 76, 110), (2, 52, 60)):
        pairs = [(Player(3), Player(2)), (Player(4), Player(1))]
        for h, m in pairs:
            stage(m, 0, 0, level=40, agility=1500, inteli=1200, magia=40, unik=50, wytrz=mc, szyb=20, max_hp=200, hp=200, pm=1200)
            stage(h, 0, 0, klasa="Barbarzyńca", level=1, agility=3, inteli=3, magia=.01, unik=.01, wytrz=hc, szyb=20 * ratio - 1, max_hp=90, hp=90, pm=6)
            sql(f"insert into equipment (owner,name,power,status,type,minlev,wt,maxwt) values ({h.id},'sword',1,'E','W',1,30000,30000)")
            h.rival = m

        def job(h, _):
            h.get(f"battle.php?battle={h.rival.id}")
            miss, hp = h.rival.read("unik", "hp")
            energy, hhp = h.read("energy", "hp")
            h.rival.set(**h.rival.cols)
            h.set(**h.cols)
            return (miss - 50) / .01, 2000 - energy, hp

        res = in_parallel([h for h, _ in pairs], int(160 * SCALE), job)
        expected = float(vsim("spar", speed=20 * ratio - 1, cond=hc, main_speed=20, main_cond=mc))
        print(f" sparring: helper {ratio}x as fast, condition {hc} against {mc}")
        compare("dodge skill gain x0.01", [r[0] for r in res], expected, .04)
        compare("helper energy", [r[1] for r in res], 1)
        compare("main hit points left (of 200)", [r[2] for r in res], 200, .05)


def duel():
    pairs = [(Player(3), Player(2)), (Player(4), Player(1))]
    for h, m in pairs:
        stage(m, 10, 0, level=20, agility=300, inteli=250, magia=22, unik=10, wytrz=25, szyb=25, max_hp=110, hp=110, pm=253, maps=0)
        stage(h, 0, 0, klasa="Rzemieślnik", level=15, agility=20, inteli=3, magia=.01, unik=.01, wytrz=3, szyb=3, max_hp=57, hp=57, pm=6, maps=10, credits=0)
        sql(f"insert into equipment (owner,name,power,status,type,minlev,wt,maxwt) values ({h.id},'sword',1,'E','W',1,30000,30000)")
        h.rival = m

    def job(h, _):
        h.get(f"battle.php?battle={h.rival.id}")
        xp, level, maps, magic, hp = h.rival.read("exp", "level", "maps", "magia", "hp")
        hhp, *stats = h.read("hp", "agility", "strength", "inteli", "wisdom", "szyb", "wytrz")
        h.rival.set(**h.rival.cols)
        h.set(**h.cols)
        return xp, maps, (magic - 22) / .01, float(hhp <= 0), sum(stats), hp

    res = in_parallel([h for h, _ in pairs], int(500 * SCALE), job)
    print(" duel: a level 15 craftsman attacks the level 20 main character and loses")
    compare("XP for the main character", [r[0] for r in res], 7.5 * 15)
    compare("maps handed over", [r[1] for r in res], .05)
    compare("magic skill gain x0.01 (at least 1)", [min(1, r[2]) for r in res], 1, .02)
    compare("craftsman beaten", [r[3] for r in res], 1, .01)
    compare("craftsman's stats afterwards", [r[4] for r in res], 35, .002)
    compare("main hit points left (of 110)", [r[5] for r in res], 110, .1)


def train():
    p = Player(2)
    print(" training 50 repetitions of agility from 500 at level 20, hobbit")
    stage(p, level=20, agility=500, inteli=250, magia=22, unik=10, wytrz=25, szyb=25, max_hp=110, hp=110, pm=253)
    p.post("train.php?action=train", rep=50, train="agility")
    energy, gold, agi = p.read("energy", "credits", "agility")
    cost = sum(round((500 + .06 * i) / (math.log10(20) + 1)) for i in range(50))
    compare("energy", [2000 - energy], 10)
    compare("agility", [agi], 503)
    compare("gold", [1e8 - gold], cost, .005)


def steal():
    item = sql("select id,cost,name from equipment where owner=0 and type='A' and minlev=30 and status='S' limit 1")
    iid, cost, name = int(item[0][0]), float(item[0][1]), item[0][2]
    players = [Player(i) for i in (1, 2, 3, 4)]
    for p in players:
        stage(p, klasa="Złodziej", level=1, agility=900, inteli=600, magia=.01, unik=.01, wytrz=3, szyb=3, max_hp=15, hp=15, pm=6, thievery=10, crime=5)

    def job(p, _):
        p.get(f"armor.php?steal={iid}")
        place = p.read("miejsce")[0]
        p.set(**p.cols)
        return float(place != "Lochy")

    res = in_parallel(players, int(400 * SCALE), job)
    print(f" stealing '{name}' (level 30) with agility + intelligence + thievery = 1510")
    compare("success", res, 1509 / 3000)
    # a weak thief after the best armour, with lock picks from the thieves' den (they add 10%, a caught thief loses them)
    best = int(sql("select id from equipment where owner=0 and type='A' and minlev=100 and status='S' limit 1")[0][0])
    for p in players:
        p.set(miejsce="Altara", credits=1000)
        while not sql(f"select id from equipment where owner={p.id} and type='E'"):  # now and then a random encounter gets in the way
            p.post("thieves.php?step=shop&buy=1", amount=1)
    picks = sql(f"select name,power,type from equipment where owner={players[0].id} and type='E' limit 1")
    print(f" stealing a level 100 armour with agility + intelligence + thievery = 300 and lock picks: {picks}")
    kit = {p.id: sql(f"select id from equipment where owner={p.id} and type='E' limit 1")[0][0] for p in players}

    def weak(p, _):
        p.set(**{**p.cols, "agility": 200, "inteli": 99, "thievery": 1, "miejsce": "Altara"})
        sql(f"replace into equipment (id,owner,name,power,status,type) values ({kit[p.id]},{p.id},'{picks[0][0]}',{picks[0][1]},'E','E')")
        p.get(f"armor.php?steal={best}")
        return float(p.read("miejsce")[0] != "Lochy")

    compare("success", in_parallel(players, int(2000 * SCALE), weak), 329 / 10000)
    sql("delete from equipment where owner in (%s) and type='E'" % ",".join(str(p.id) for p in players))
    for p in players:
        p.set(**{**p.cols, "miejsce": "Altara"})
    # a caught thief sits in jail until a partner pays 1000 gold per level of the thief
    thief, partner = players[2], players[3]
    sql("delete from jail")  # records left by the sampling above
    thief.set(level=3, agility=1, inteli=1, thievery=0, crime=5)
    while thief.read("miejsce")[0] != "Lochy":
        thief.set(crime=5)
        thief.get(f"armor.php?steal={iid}")
    partner.set(credits=2999)
    cell = sql(f"select id from jail where prisoner={thief.id}")[0][0]
    partner.get(f"jail.php?prisoner={cell}&step=confirm")
    stuck = thief.read("miejsce")[0] == "Lochy"
    partner.set(credits=5000)
    partner.get(f"jail.php?prisoner={cell}&step=confirm")
    compare("bail refused when the purse is 1 gold short", [float(stuck)], 1)
    compare("bail for a level 3 thief", [5000 - partner.read("credits")[0]], 3000)
    compare("thief free again", [float(thief.read("miejsce")[0] == "Altara")], 1)
    sql("delete from jail")
    print(" a level 2 thief with agility + intelligence + thievery = 300 escapes from jail")

    def escape(p, _):
        p.set(**{**p.cols, "level": 2, "agility": 200, "inteli": 100, "thievery": 0})
        sql(f"delete from jail where prisoner={p.id}; update players set miejsce='Lochy' where id={p.id};"
            f"insert into jail (prisoner,verdict,duration,cost,data) values ({p.id},'theft',7,2000,now())")
        p.get("jail.php?escape")
        place, crime, xp, skill = p.read("miejsce", "crime", "exp", "thievery")
        return float(place != "Lochy"), 5 - crime, xp, skill

    res = in_parallel(players, int(800 * SCALE), escape)
    compare("escaped", [r[0] for r in res], 1 - 1 / 40)
    compare("crime points", [r[1] for r in res], 1)
    compare("experience", [r[2] for r in res], (38 * 20 + 40 + 1) / 40)
    compare("thievery", [r[3] for r in res], (38 * .02 + .04 + .01) / 40)
    sql("delete from jail")
    p = players[1]
    p.set(energy=10, credits=0, crime=5)
    sql(f"delete from equipment where owner={p.id}; insert into equipment (owner,name,power,status,type,cost,minlev,amount) values ({p.id},'{name}',10,'U','A',1,30,4);"
        f"update settings set value='I;{iid};4;0' where setting='hunteraltara'")
    page = p.get("hunters.php?step=quest")
    energy, gold = p.read("energy", "credits")
    compare("guild pays for 4 pieces", [gold], 4 * cost)
    compare("energy", [10 - energy], 1)


def rings():
    p = Player(3)
    stage(p, klasa="Rzemieślnik", level=1, agility=3, inteli=3, magia=.01, unik=.01, wytrz=3, szyb=3, max_hp=15, hp=15, pm=6, jeweller=2, miejsce="Ardulith", energy=1000)
    sql(f"delete from jeweller where owner={p.id}; delete from jeweller_work where owner={p.id}; delete from minerals where owner={p.id};"
        f"insert into jeweller (owner,name,type,cost,level,bonus) select {p.id},name,type,cost,level,bonus from jeweller where owner=0 and id=2;"
        f"insert into minerals (owner,adamantium,crystal,meteor) values ({p.id},1000,1000,1000);"
        f"insert into equipment (owner,name,power,type,cost,minlev,amount) values ({p.id},'pierścień',0,'I',3,1,1000)")
    plan = sql(f"select id from jeweller where owner={p.id}")[0][0]
    page = p.post("jeweller.php?step=make2&action=create", make=plan, amount=1000)
    level, xp, energy, skill = p.read("level", "exp", "energy", "jeweller")
    total = sum(50 * i * i for i in range(1, int(level))) + xp
    print(" craftsman makes 500 level 1 rings with jeweller skill 2")
    if energy != 0:
        print("  page:", message(page)[-300:])
    compare("XP per energy", [total / 1000], 95, .04)
    compare("skill per energy", [(skill - 2) / 1000], .02 * .95, .04)
    compare("level reached (from 95000 XP)", [level], 18, .06)


def rest():
    p = Player(2)
    stage(p, level=30, agility=1000, inteli=900, magia=30, unik=30, wytrz=60, szyb=30, max_hp=200, hp=50, pm=0, max_energy=130.9, energy=5, houserest="N")
    sql(f"delete from houses where owner={p.id}; insert into houses (owner,size,value,bedroom,name,location) values ({p.id},5,75,'Y','home','Altara')")
    got = []
    for _ in range(60):
        p.set(houserest="N", energy=5, hp=50)
        page = p.get("house.php?action=my&step=bedroom&step2=rest")
        got.append(p.read("energy")[0] - 5)
    print(" resting in a house of value 75 with 130.9 maximum energy")
    compare("energy", got, .95 * .75 * 130.9, .02)


def jobs():
    players = [Player(i) for i in (1, 2, 3, 4)]
    for p in players:
        stage(p, klasa="Rzemieślnik", level=10, agility=3, inteli=3, magia=.01, unik=.01, wytrz=3, szyb=3, max_hp=42, hp=42, pm=6, craftskill="mining", craftmission=7)
        sql(f"delete from minerals where owner={p.id}; insert into minerals (owner) values ({p.id})")

    def job(p, _):
        page = p.get("crafts.php?step=first")
        offers = re.findall(r"Potrzebujemy [^<(]*", page)
        k = next((i for i, o in enumerate(offers) if "meteorytu" in o), None)
        if k is None:
            p.set(craftmission=7)
            return 0, None
        p.get(f"crafts.php?step={k}")
        credits, energy, xp, level = p.read("credits", "energy", "exp", "level")
        ore = float(sql(f"select meteor from minerals where owner={p.id}")[0][0])
        sql(f"update minerals set meteor=0 where owner={p.id}")
        p.set(**p.cols)
        return 1, (ore, credits - 1e8, 2000 - energy, xp)

    res = in_parallel(players, int(1600 * SCALE), job)
    done = [r[1] for r in res if r[1]]
    print(" job lists of a level 10 craftsman who registered as a miner")
    compare("lists with a meteorite job", [r[0] for r in res], .14)
    compare("meteorites per job", [d[0] for d in done], .89 * 50.5)
    compare("wage", [d[1] for d in done], .89 * 280 * 10)
    compare("energy", [d[2] for d in done], 28)
    compare("XP", [d[3] for d in done], .89 * 480)


def prices():
    game = os.path.join(os.path.dirname(os.environ["VALLHERU_SOCKET"]), "game")
    code = """chdir($argv[1]); error_reporting(0); require 'includes/config.php'; require 'includes/resets.php';
        for ($run = 0; $run < $argv[2]; $run++) { $db->Execute('DELETE FROM warehouse');
            for ($d = 1; $d <= 46; $d++) { mainreset();
                if (rand(1, 100) <= 63) { $n = rand(1, 100); $db->Execute("UPDATE warehouse SET sell=sell+$n, amount=amount+6*$n WHERE reset=1 AND mineral='meteor'"); }
                $r = $db->Execute("SELECT value FROM settings WHERE setting='meteor'"); echo $r->fields['value'], ' '; }
            echo "\\n"; }"""
    out = subprocess.run(["php5.6", "-r", code, "--", game, str(max(3, int(12 * SCALE)))], capture_output=True, text=True, check=True).stdout
    runs = [[float(v) for v in line.split()] for line in out.splitlines() if line.strip()]
    print(" meteorite price with a mining job (1-100 for the miner, five times as many for the warehouse) on 63% of the days")
    for day in (5, 15, 30, 45):
        compare(f"day {day}", [r[day - 1] for r in runs], float(vsim("price", day=day)), .05)


def bless():
    p = Player(2)
    stage(p, level=100, agility=4600, inteli=5000, magia=110, unik=400, wytrz=120, szyb=60, max_hp=500, hp=500, pm=5003, deity="Karserth", pw=10**6)
    res = []
    for _ in range(int(400 * SCALE)):
        p.set(bless="", blessval=0, hp=500, energy=2000, pw=1000)
        p.post("temple.php?temp=modlitwa&modl=tak", pray=0, praytype=6)
        b, v, e, pw = p.read("bless", "blessval", "energy", "pw")
        res.append((b == "agility" and v == 600, 2000 - e, 1000 - pw))
    print(" hobbit of level 100 prays for agility with 6 energy")
    compare("600 agility granted", [float(r[0]) for r in res], .8)
    compare("energy", [r[1] for r in res], 6)
    compare("faith points", [r[2] for r in res], 7)
    guardian([(dict(level=100, agility=4600, inteli=5000, magia=110, unik=400, wytrz=120, szyb=60, max_hp=500, bless="agility", blessval=600), 100, 100, 400)])


TESTS = dict(jobs=jobs, prices=prices, bless=bless, train=train, rest=rest, rings=rings, steal=steal, duel=duel, spar=spar, arena=arena, guardian=guardian)
if __name__ == "__main__":
    for t in sys.argv[1:] or TESTS:
        print(t)
        TESTS[t]()
    print("all checks agree" if not bad else f"{bad} checks disagree")
    sys.exit(bool(bad))
