#!/usr/bin/env python3
"""Step 4d (k87, third part): the members of the nested step's final context
that are not Step 4c's facts as they stand, from the facts they are built of
( kplan's planner: quantifiers, guards and conjunctions introduced down to
atoms; an atom is one of Step 4c's facts at the auxiliary model, kn4g's
general facts, or a needed fact written with canonical bound variables ).
knp<i> proves the composite member i of the final context ( the minor
premises' facts ` PCF ` , the per-constructor syntactic facts ` PJWALL ` ,
the facts particular to auxiliary and original owners, the rule's per-former
facts ` ALLEp ` , ... ); knpren proves the members that are a needed fact with
other bound variables.  Writes k87c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k44m import grp
import kn4c
from kn4c import UF, recipe
import kplan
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
    return needs, g4c


def lemmas():
    out = [("knp%d" % i, [i], "v1: member %d of the nested step's final context, from Step 4c's facts at the auxiliary model and the facts it is built of." % i) for i in COMP]
    half = len(REN) // 2
    out.append(("knpren1", REN[:half], "The members of the nested step's final context that are needed facts written with other bound variables (first part)."))
    out.append(("knpren2", REN[half:], "The members of the nested step's final context that are needed facts written with other bound variables (second part)."))
    return out


LEMMAS = lemmas()


if __name__ == "__main__":
    for nm, ix, desc in LEMMAS:
        gen_knp(nm, ix, desc)
    open("k87c.msrc", "w").write("\n".join(kh.L) + "\n")
