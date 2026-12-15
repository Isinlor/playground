#!/usr/bin/env python3
"""v2 (k100, first part): k87c's lemmas over the final context of v2's
nested step ( kn4cw 's ` UF ` , k99g-k99i's hypotheses: ` KTw ` with the
formers with Step 4b containers ` K ` , the witness map ` S" ` , ` Q ` 's
value).  The members that are not Step 4c's facts as they stand are proved
by kplan's planner as in k87c; a lemma whose statement is one of k87c's
keeps k87c's name and is not proved again, the others are ` knp<i>w ` (member
` i ` of v2's final context) and ` knpren1w ` , ` knpren2w ` .  Writes
k100a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from k44m import grp
from kn4cw import UF, recipe
import kplan
import k87c
del kh.L[:]

RECS = {i: recipe(l) for i, l in enumerate(UF)}
LEFT = [i for i in RECS if RECS[i] is None]


def planned(ix):
    pl = kplan.Planner([])
    for i in ix:
        pl.run(None, None, UF[i], dry=True)
    return pl.needs, pl.g4c


IDENT, REN, COMP = [], [], []
for _i in LEFT:
    _n, _g = planned([_i])
    if _n == [UF[_i]] and not _g:
        IDENT.append(_i)
    elif len(_n) == 1 and not _g:
        REN.append(_i)
    else:
        COMP.append(_i)
assert len(IDENT) + len(REN) + len(COMP) == len(LEFT)


def statement(pl, uf, ix):
    needs, g4c = pl(ix)
    return tstr(grp(g4c + needs)), tstr(grp([uf[i] for i in ix]))


V1 = {}
for _nm, _ix, _d in k87c.LEMMAS:
    V1[statement(k87c.planned, k87c.UF, _ix)] = _nm


def gen_knp(name, ix, desc):
    needs, g4c = planned(ix)
    H = grp(g4c + needs)
    p = P(name, desc)
    c = Ctx(p, H)
    pl = kplan.Planner(needs)
    facts = {}
    for i in ix:
        facts[UF[i]] = pl.run(p, c, UF[i], dry=False)
    kasm.build(p, c, grp([UF[i] for i in ix]), facts)
    p.done()


def lemmas():
    """( name , members , description , new ) : new when the statement is not one of k87c's"""
    half = len(REN) // 2
    raw = [("knp%dw" % i, [i], "v2: member %d of the nested step's final context, from Step 4c's facts at the auxiliary model and the facts it is built of." % i) for i in COMP]
    raw.append(("knpren1w", REN[:half], "v2: the members of the nested step's final context that are needed facts written with other bound variables (first part)."))
    raw.append(("knpren2w", REN[half:], "v2: the members of the nested step's final context that are needed facts written with other bound variables (second part)."))
    out = []
    for nm, ix, desc in raw:
        old = V1.get(statement(planned, UF, ix))
        out.append((old, ix, None, False) if old else (nm, ix, desc, True))
    return out


LEMMAS = lemmas()


if __name__ == "__main__":
    for nm, ix, desc, new in LEMMAS:
        if new:
            gen_knp(nm, ix, desc)
    open("k100a.msrc", "w").write("\n".join(kh.L) + "\n")
