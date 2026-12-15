#!/usr/bin/env python3
"""v2 (k100, fifth part): kqmapw, the members of v2's final context about
` Q ` 's value (knamesw's ` QM ` , the map ` KTw ` at a level list): at every
level valuation ` s0 ` , at the level list ` s0 ` and at its block's levels
` SGN ` , the map's value at a tree is the tree's conversion ( ` fvmpt ` ),
which lies in ` LW ` ( ` ktwlw ` ), from the sethood of ` KTw ` 's other
arguments.  Writes k100e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3
from k13c import ral_intro
from k15b import R0
from k44m import grp
from k97h import SGN
import k92b
from knamesw import QM
from kn4cw import UF
del kh.L[:]

SGNz = lambda z: tsub(SGN, {"s": z})
MS = lambda S: {"S": S, "Z": R0}
QMS = lambda S: tinst(QM, MS(S))
TRS = lambda S: tinst(k92b.TREES, MS(S))
KTWS = lambda S, w: tinst(k92b.KTW(w), MS(S))
QTW = lambda S: "A. w e. %s ( %s ` w ) = %s" % (TRS(S), QMS(S), KTWS(S, "w"))
QLW = lambda S: "A. w e. %s ( %s ` w ) e. LW" % (TRS(S), QMS(S))
assert "w" not in TRS("s").split() and "w" not in QMS("s").split()
KINDS = (SGNz, lambda z: z)
KQMAP_OUT = ["A. s0 e. %s %s" % (D1, f(k("s0"))) for k in KINDS for f in (QTW, QLW)]
for _x in KQMAP_OUT:
    assert _x in UF, _x[:200]
SETS = ("D e. _V", "T e. %s" % D3, "N e. _V", "M e. _V", "K e. _V")
KQMAP_H = grp(list(SETS))
KQMAP_T = grp(KQMAP_OUT)
KQMAP_C = tstr(KQMAP_T)
# ktwlw: ( CTX_V /\ W e. TREES ) -> KTw ( W ) e. LW
KTWLW_H = (k92b.CTX_V, "W e. %s" % k92b.TREES)
KTWLW_C = "%s e. LW" % k92b.KTW("W")


def gen_kqmapw():
    p = P("kqmapw", "v2: at every level valuation, at the level list and at its block's levels, the map ` KTw ` takes a tree to its conversion, which lies in ` LW ` .")
    c = Ctx(p, KQMAP_H)
    assert "s" not in c.H.split() and "w" not in c.H.split()
    facts = {}
    r0v = p.st("elexi", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. _V" % R0)
    for kind in KINDS:
        S = kind("s")

        def eqw(w, S=S):
            """|- ( QM ` w ) = KTw ( w ) at the level list S"""
            cong = p.st("!cong", [], "( j' = %s -> %s = %s )" % (w, KTWS(S, "j'"), KTWS(S, w)))
            fv = p.st("fvmpt", [cong, p.st("eqid", [], "%s = %s" % (QMS(S), QMS(S))), p.st("fvex", [], "%s e. _V" % KTWS(S, w))],
                      "( %s e. _V -> ( %s ` %s ) = %s )" % (w, QMS(S), w, KTWS(S, w)))
            return p.st("ax-mp", [p.st("vex", [], "%s e. _V" % w), fv], "( %s ` %s ) = %s" % (QMS(S), w, KTWS(S, w)))

        def ps_tw(c2, S=S, eqw=eqw):
            return ral_intro(p, c2, "w", "w", TRS(S), lambda w: "( %s ` %s ) = %s" % (QMS(S), w, KTWS(S, w)),
                             lambda c3: c3.st("a1i", [eqw("w")], "( %s ` w ) = %s" % (QMS(S), KTWS(S, "w"))))

        def ps_lw(c2, S=S, kind=kind, eqw=eqw):
            def pw(c3):
                sD = c3.get("s e. %s" % D1)
                if S == "s":
                    sv = c3.st("syl", [sD, p.st("elex", [], "( s e. %s -> s e. _V )" % D1)], "s e. _V")
                else:
                    sv = c3.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % S)], "%s e. _V" % S)
                tv = c3.st("syl", [c3.get("T e. %s" % D3), p.st("elex", [], "( T e. %s -> T e. _V )" % D3)], "T e. _V")
                m = dict(MS(S), W="w")
                lw = kasm.apply(p, c3, "ktwlw", tinst(KTWLW_H, m), tinst(KTWLW_C, m),
                                {"%s e. _V" % S: sv, "T e. _V": tv, "%s e. _V" % R0: c3.st("a1i", [r0v], "%s e. _V" % R0)})
                ew = c3.st("a1i", [eqw("w")], "( %s ` w ) = %s" % (QMS(S), KTWS(S, "w")))
                return c3.st("eqeltrd", [ew, lw], "( %s ` w ) e. LW" % QMS(S))
            return ral_intro(p, c2, "w", "w", TRS(S), lambda w: "( %s ` %s ) e. LW" % (QMS(S), w), pw)
        for f, pf in ((QTW, ps_tw), (QLW, ps_lw)):
            tgt = "A. s0 e. %s %s" % (D1, f(kind("s0")))
            facts[tgt] = ral_intro(p, c, "s0", "s", D1, lambda z, f=f, kind=kind: f(kind(z)), pf)
    kasm.build(p, c, KQMAP_T, facts)
    p.done()


if __name__ == "__main__":
    gen_kqmapw()
    open("k100e.msrc", "w").write("\n".join(kh.L) + "\n")
