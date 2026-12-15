#!/usr/bin/env python3
"""Step 4d (k81, second part): abbreviations for the nested step's
statements.  ` KMtl ` : the telescope of rule ` j ` of a mutual block ` d `
(the recursor type of ` j ` 's owner with the fields of ` j ` and ` B0 ` after
the minor premises, k44's ` T0 ` ), ` KMmn ` : the map of a mutual block's
minor premises ( ` MNRF ` ), with their value lemmas; krtelc: ` krtel ` with
the telescope written ` ( KMtl ` <. D , J >. ) ` .  Writes k81b.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from k13b import rw
from k15b import TupleDef
from k42a import BV
from k41h import Mm
from k41g import MNRF
from k79v import T0
from k81a import KRTEL_H, KRTEL_C
del kh.L[:]

TLB = lambda d, j: tinst(T0, {"D": d, "J": j})
MNB = lambda d: tinst(MNRF, {"D": d})
KMTL = "( KMtl ` <. D , J >. )"
KMMN = "( KMmn ` D )"
assert {"D", "J"} <= set(T0.split()) and "D" in MNRF.split() and "J" not in MNRF.split()
assert KRTEL_C.count(T0) == 7
KRTELC_H = KRTEL_H
KRTELC_C = KRTEL_C.replace(T0, KMTL)


def gen_defs():
    tl = TupleDef("KMtl", "the telescope of rule ` j ` of the mutual block ` d ` : the recursor type of ` j ` 's owner with the fields of ` j ` (lifted over the motives and the minor premises) and ` <. (/) , (/) >. ` after the minor premises, for ` x = <. d , j >. ` .",
                  ["D", "J"], TLB, BV(TLB("d", "j")))
    tl.exf = lambda p, b: p.st("fvex", [], "%s e. _V" % b)
    tl.emit()
    bx = MNB("x")
    kh.L.extend(("""$c KMmn $.
$( Extend class notation with ` KMmn ` . $)
ckmmn $a class KMmn $.
${
  $d %s $.
  $( Define ` KMmn ` , the minor premises of the mutual block ` x ` , as a function of the constructor. $)
  df-kmmn $a |- KMmn = ( x e. _V |-> %s ) $.
$}
""" % (" ".join(sorted(set(BV(MNB("d")) + ["x"]))), bx)).split("\n"))
    p = P("kmmnval", "The value of ` KMmn ` .")
    c = Ctx(p, "D e. _V")
    bD = MNB("D")
    cg = p.st("!cong", [], "( x = D -> %s = %s )" % (bx, bD))
    df = p.st("df-kmmn", [], "KMmn = ( x e. _V |-> %s )" % bx)
    ex = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % bD)
    e = p.st("fvmpt", [cg, df, ex], "( D e. _V -> %s = %s )" % (KMMN, bD))
    c.st("syl", [c.get("D e. _V"), e], "%s = %s" % (KMMN, bD))
    p.done()


def gen_krtelc():
    p = P("krtelc", "` krtel ` with the rule telescope written ` ( KMtl ` <. D , J >. ) ` .")
    c = Ctx(p, KRTELC_H)
    kr = kasm.apply(p, c, "krtel", KRTEL_H, KRTEL_C, {})
    jV = c.st("elexd", [c.get("J e. %s" % Mm)], "J e. _V")
    tv = c.st("syl2anc", [c.get("D e. _V"), jV, p.st("kmtlval", [], "( ( D e. _V /\\ J e. _V ) -> %s = %s )" % (KMTL, T0))], "%s = %s" % (KMTL, T0))
    e = c.st("eqcomd", [tv], "%s = %s" % (T0, KMTL))
    lab, st = rw(p, c, kr, KRTEL_C, e, T0, KMTL)
    assert st == KRTELC_C
    p.done()


if __name__ == "__main__":
    gen_defs()
    gen_krtelc()
    open("k81b.msrc", "w").write("\n".join(kh.L) + "\n")
