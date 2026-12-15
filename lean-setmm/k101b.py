#!/usr/bin/env python3
"""v2 (k101, second part): the facts of a recorded Step 4b block for the
nested step.  krec4bk: from the record's body for a block ` W ` with the
witness ` S ` at the model ` T ` (k91a's ` BODY4b ` : the block's names
among ` Y ` , its admissibility in a scoped environment ` e1 ` whose names
are the old ones and of which ` S ` is a model, ` S ` agreeing with ` T `
there, the former's and constructors' values at ` T ` ): the former's and
constructors' values, the parameter valuations at ` T ` and at ` S ` the
same, and k100h's general forms of ` SNR ` , ` SRC ` and ` SR1 ` ( kgensw
at ` e1 ` , with the admissibility's levels and recursor name from
` KAdmR ` , kadmreq ).  Writes k101b.msrc."""
import kh
from kh import P, D3
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k19a import PM
from k30o import grp
from k30y import pick
from k33a import split_tree
import k37a
from k91a import Id, ADM4, ADMRf, KADMREQ, IVB, CVBA, AGX, BODY4bt
import k101a
del kh.L[:]

WI = Id("W")
KR4K_H = (BODY4bt("Y", "W", "S", "T", "y"), ("Y e. %s" % PM, "W e. _V", "T e. %s" % D3))
_tk = set(tstr(KR4K_H).split()) | set(k101a.KGSW_C.split()) | set(tstr(k101a.KGSW_H).split()) | set(KADMREQ.split())
A2, B2, EV = pick(_tk, 3)
KMA = {"E": EV, "D": "W", "L": A2, "R": B2}
KM = dict(KMA, T="S", G="T")
ADMRT = tinst(k37a.ADMR_t, KMA)
assert ADMRT == tinst(k37a.ADMR_t, KM) and tstr(ADMRT) == ADMRf(EV, "W", A2, B2)
for _v in ("S", "W", "y", EV, A2, B2):
    assert _v not in k101a.KGSW_C.split() and _v not in tstr(k101a.KGSW_H).split(), _v
assert "E" not in k101a.KGSW_C.split()
GKT = tinst(grp([k101a.XEQ] + k101a.GBS), KM)
GK = tstr(GKT)
assert GK == tsub(k101a.KGSW_C, KM)
KR4K_L = [IVB("W", "S", "T"), CVBA("W", "S", "T")] + leaves(GKT)
KR4K_C = tstr(grp(KR4K_L))
YI = "( y \\ { %s } )" % WI
# the environment of the block's admissibility , renamed apart from the bound e1 of the hypotheses
B3f = lambda e: ("dom ( 1st ` %s ) = %s" % (e, YI), "S KMod %s" % e, "%s e. KScp" % e)
MEMf = lambda e: "<. %s , W >. e. KAdmR" % e
A4f = lambda e: "( %s /\\ %s )" % (tstr(B3f(e)), MEMf(e))
assert ADM4("W", "S", "y") == "E. e1 %s" % A4f("e1")
DE1, B3t, MEM = "dom ( 1st ` %s )" % EV, B3f(EV), MEMf(EV)


def gen_krec4bk():
    p = P("krec4bk", "From the record of a block with recursive fields with its witness at a model: the values of the type former and the constructors, the parameter valuations at the model and at the witness the same, and at every level valuation, constructor, parameter valuation at the witness and assignment that agrees with the model on its names, the blanking leaves of the non-recursive fields, and the recursive fields' domains at the constant values of the type former contain the empty set and are subsets of ` 1o ` .")
    c = Ctx(p, KR4K_H)
    g = c.get
    a4 = c.st("sylib", [g(ADM4("W", "S", "y")), p.st("cbvexvw", [p.st("!cong", [], "( e1 = %s -> ( %s <-> %s ) )" % (EV, A4f("e1"), A4f(EV)))],
                                                    "( %s <-> E. %s %s )" % (ADM4("W", "S", "y"), EV, A4f(EV)))], "E. %s %s" % (EV, A4f(EV)))
    c1 = Ctx(p, (c.t, (B3t, MEM)))
    ev = c1.st("a1i", [p.st("vex", [], "%s e. _V" % EV)], "%s e. _V" % EV)
    KQ = tinst(KADMREQ, {"E": EV, "D": "W"})
    EX = "E. l1 E. r1 %s" % ADMRf(EV, "W", "l1", "r1")
    assert KQ == "( ( %s e. _V /\\ W e. _V ) -> ( %s <-> %s ) )" % (EV, MEM, EX)
    ex = c1.st("mpbid", [c1.get(MEM), c1.st("syl2anc", [ev, c1.get("W e. _V"), p.st("kadmreq", [], KQ)], "( %s <-> %s )" % (MEM, EX))], EX)
    EXR = lambda a: "E. r1 %s" % ADMRf(EV, "W", a, "r1")
    EXB = lambda b: ADMRf(EV, "W", A2, b)
    EX2 = "E. %s E. %s %s" % (A2, B2, EXB(B2))
    e1q = p.st("cbvexvw", [p.st("!cong", [], "( l1 = %s -> ( %s <-> %s ) )" % (A2, EXR("l1"), EXR(A2)))], "( %s <-> E. %s %s )" % (EX, A2, EXR(A2)))
    e2q = p.st("exbii", [p.st("cbvexvw", [p.st("!cong", [], "( r1 = %s -> ( %s <-> %s ) )" % (B2, EXB("r1"), EXB(B2)))], "( %s <-> E. %s %s )" % (EXR(A2), B2, EXB(B2)))],
               "( E. %s %s <-> %s )" % (A2, EXR(A2), EX2))
    ex2 = c1.st("sylib", [c1.st("sylib", [ex, e1q], "E. %s %s" % (A2, EXR(A2))), e2q], EX2)
    c2 = Ctx(p, (c1.t, ADMRT))
    deq = c2.get("%s = %s" % (DE1, YI))
    # the old names
    YW = "%s C_ y" % YI
    ys = c2.st("sstrd", [c2.st("a1i", [p.st("difss", [], YW)], YW), c2.get("y C_ Y")], "%s C_ Y" % YI)
    dY = c2.st("eqsstrd", [deq, ys], "%s C_ Y" % DE1)
    Yo = c2.st("elpwid", [c2.get("Y e. %s" % PM)], "Y C_ _om")
    dO = c2.st("sstrd", [dY, Yo], "%s C_ _om" % DE1)
    dV = p.st("dmex", [p.st("fvex", [], "( 1st ` %s ) e. _V" % EV)], "%s e. _V" % DE1)
    yp = c2.st("sylibr", [dO, p.st("elpw", [dV], "( %s e. %s <-> %s C_ _om )" % (DE1, PM, DE1))], "%s e. %s" % (DE1, PM))
    # the witness agrees with the model on the names of e1
    AGW = tinst(k101a.AGXT, KM)
    AGY = AGX("W", "S", "T", "y")
    assert AGW == "A. o e. %s ( S ` o ) = ( T ` o )" % DE1 and AGY == "A. o e. %s ( S ` o ) = ( T ` o )" % YI
    rq = c2.st("syl", [deq, p.st("raleq", [], "( %s = %s -> ( %s <-> %s ) )" % (DE1, YI, AGW, AGY))], "( %s <-> %s )" % (AGW, AGY))
    agw = c2.st("mpbird", [c2.get(AGY), rq], AGW)
    facts = {"%s e. %s" % (DE1, PM): yp, AGW: agw, "%s C_ Y" % DE1: dY}
    assert tinst(k101a.IVG, KM) == IVB("W", "S", "T")
    kg = kasm.apply(p, c2, "kgensw", tinst(k101a.KGSW_H, KM), GK, facts)
    k1 = p.st("ex", [kg], "( %s -> ( %s -> %s ) )" % (c1.H, tstr(ADMRT), GK))
    k2 = p.st("exlimdvv", [k1], "( %s -> ( %s -> %s ) )" % (c1.H, EX2, GK))
    k3 = c1.st("mpd", [ex2, k2], GK)
    k4 = p.st("ex", [k3], "( %s -> ( ( %s /\\ %s ) -> %s ) )" % (c.H, tstr(B3t), MEM, GK))
    k5 = p.st("exlimdv", [k4], "( %s -> ( E. %s %s -> %s ) )" % (c.H, EV, A4f(EV), GK))
    gk = c.st("mpd", [a4, k5], GK)
    out = split_tree(p, c, gk, GKT)
    out[IVB("W", "S", "T")] = g(IVB("W", "S", "T"))
    out[CVBA("W", "S", "T")] = g(CVBA("W", "S", "T"))
    kasm.build(p, c, grp(KR4K_L), out)
    p.done()


if __name__ == "__main__":
    gen_krec4bk()
    open("k101b.msrc", "w").write("\n".join(kh.L) + "\n")
