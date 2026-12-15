#!/usr/bin/env python3
"""Step 4e, admissibility on a real structure (k59): the prelude extended by
Lean's structure-like type PUnit, with its eta entry, lies in KEnvF.

` kadmpunit ` proves the admissibility clause ` ADMS ` of ` df-kenvf ` (k58)
for the encoding of

    inductive PUnit : Sort u | unit : PUnit

at the prelude ` KPrl ` , with names 16 (PUnit), 17 (PUnit.unit) and 18
(PUnit.rec) and no projection names ( ` N = (/) ` , PUnit has no fields);
` kenvfpunit ` : the extension, which adds the eta entry
` fun x : PUnit => x == fun x : PUnit => PUnit.unit ` (Lean's unit-like
rule), is in KEnvF (by ` kenvfadd ` , ` kenvef ` , ` kenvde ` , ` kenvcd ` ,
` kenvbc ` , ` kenvbpre ` ); ` kconspunit ` : no closed term of the
extension has type ` forall A : Prop , A ` .  The declaration is Lean's
export of PUnit ( classical_em.ndjson , read by k26a's ` decl ` and encoded
by ksmoke's ` enc_decl ` ) with the two changes of notation of k38: the
level list of PUnit in the constructor's type is written
( z e. _om |-> <. 4o , z >. ) (PUnit has one level parameter, so this and
the export's list denote the same Lean term), and the constructor map binds
` y ` .  The proofs evaluate the printed clause with k38's evaluator,
extended by the inequality of pairs (the sort is not ` Prop ` ) and the
singleton elimination criterion (one constructor, no fields), which is
what allows PUnit's large elimination.  Writes k59.msrc."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

import kh
from kh import P
from kpre import NUM
import ksmoke as S
import kasm
from kind import tstr
import k29
import k38
import k58
import recgen as R
import k26a
del kh.L[:]

EXPORT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "classical_em.ndjson")
I_P, I_U, R_P = 16, 17, 18
SIG = {"PUnit": I_P, "PUnit.unit": I_U, "PUnit.rec": R_P}
ZLIST = k29.ZLIST
AS = "<. 1o , <. 4o , (/) >. >."
CT = "<. 2o , <. %s , %s >. >." % (NUM(I_P), ZLIST)
CS = "( y e. 1o |-> if ( y = (/) , <. %s , <. %s , (/) >. >. , (/) ) )" % (NUM(I_U), CT)
DC = "<. <. %s , %s >. , <. <. (/) , (/) >. , <. 1o , %s >. >. >." % (NUM(I_P), AS, CS)


def check_export():
    """DC is the export's PUnit up to the two changes of notation"""
    ex = R.Export(EXPORT)
    D, sig, order, nlev, ty, rhs, rname = k26a.decl(ex, "PUnit")
    assert order == ["PUnit", "PUnit.unit", "PUnit.rec"], order
    DC0 = S.enc_decl(D, SIG)
    L1 = "( i e. _om |-> if ( i = (/) , <. 4o , (/) >. , <. (/) , (/) >. ) )"
    d = DC0.replace(L1, ZLIST).replace("( x e. 1o |-> if ( x = (/) ,", "( y e. 1o |-> if ( y = (/) ,")
    assert d == DC, (DC0, DC)


SUBST = {"D": DC, "E": "KPrl", "R": NUM(R_P), "L": "1o", "M": "2o", "N": "(/)"}
ADMT = kasm.tinst(k58.ADMS_t, SUBST)


class AdP(k38.AdN):
    """k38's evaluator with the inequality of pairs and inclusions of a numeral in itself"""

    def _prove(self, st):
        tk = st.split()
        ps = S.split0(tk, "C_")
        if len(ps) == 2 and ps[0] == ps[1]:
            return self.st("ssid", [], st)
        return k38.AdN._prove(self, st)

    def _refute(self, st):
        tk = st.split()
        ps = S.split0(tk, "=")
        if len(ps) == 2:
            A_, B_ = " ".join(ps[0]), " ".join(ps[1])
            pa, pb = S.pair(A_), S.pair(B_)
            if pa is not None and pb is not None:
                n1 = self.refute("%s = %s" % (pa[0], pb[0]))
                e = self.st("opth", [self.isset(pa[0]), self.isset(pa[1])], "( %s = %s <-> ( %s = %s /\\ %s = %s ) )" % (A_, B_, pa[0], pb[0], pa[1], pb[1]))
                n2 = self.st("intnanr", [n1], "-. ( %s = %s /\\ %s = %s )" % (pa[0], pb[0], pa[1], pb[1]))
                return self.st("mtbir", [n2, e], "-. %s" % st)
        return k38.AdN._refute(self, st)


def gen_kadmpunit():
    p = P("kadmpunit", "The structure-like type PUnit (names 16, 17 and its recursor 18, no projection names) passes the admissibility clause of ` df-kenvf ` at the prelude.")
    ev = AdP(p)
    labs = {}
    for leaf in kasm.leaves(ADMT):
        labs[leaf] = ev.prove(leaf)

    def build(t):
        if isinstance(t, str):
            return labs[t]
        ls = [build(x) for x in t]
        return p.st("pm3.2i" if len(t) == 2 else "3pm3.2i", ls, tstr(t))
    build(ADMT)
    p.done()


def gen_kenvfpunit():
    p = P("kenvfpunit", "The prelude extended by the structure-like type PUnit (type former 16, constructor 17, recursor 18), with its eta entry, is an environment of ` KEnvF ` .")
    ev = AdP(p)
    H = kasm.tinst(("E e. KEnvF", k58.ADMS_t, ("L e. _om", "M e. _om", "N e. _V")), SUBST)
    EXTS = kasm.tsub(k58.EXTS, SUBST)
    x0 = p.st("kenvbpre", [], "KPrl e. KEnvB")
    x1 = p.st("sselii", [p.st("kenvbc", [], "KEnvB C_ KEnvC"), x0], "KPrl e. KEnvC")
    x2 = p.st("sselii", [p.st("kenvcd", [], "KEnvC C_ KEnvD"), x1], "KPrl e. KEnvD")
    x3 = p.st("sselii", [p.st("kenvde", [], "KEnvD C_ KEnvE"), x2], "KPrl e. KEnvE")
    x4 = p.st("sselii", [p.st("kenvef", [], "KEnvE C_ KEnvF"), x3], "KPrl e. KEnvF")
    adm = p.st("kadmpunit", [], tstr(ADMT))
    lm = p.st("3pm3.2i", [ev.nn(1), ev.nn(2), p.st("0ex", [], "(/) e. _V")], "( 1o e. _om /\\ 2o e. _om /\\ (/) e. _V )")
    h = p.st("3pm3.2i", [x4, adm, lm], tstr(H))
    k = p.st("kenvfadd", [], "( %s -> %s e. KEnvF )" % (tstr(H), EXTS))
    p.st("ax-mp", [h, k], "%s e. KEnvF" % EXTS)
    p.done()
    p = P("kconspunit", "Consistency of the prelude extended by the structure-like type PUnit and its eta entry: no closed term has type ` forall A : Prop , A ` .")
    FJ = "<. 1o , <. <. (/) , (/) >. , <. x , <. x , <. 5o , <. <. 1o , <. (/) , (/) >. >. , <. (/) , (/) >. >. >. >. >. >. >."
    a = p.st("kenvfpunit", [], "%s e. KEnvF" % EXTS)
    b = p.st("kenvfcons", [], "( %s e. KEnvF -> -. %s e. ( KDer ` %s ) )" % (EXTS, FJ, EXTS))
    p.st("ax-mp", [a, b], "-. %s e. ( KDer ` %s )" % (FJ, EXTS))
    p.done()


if __name__ == "__main__":
    check_export()
    out = sys.argv[1] if len(sys.argv) > 1 else "k59.msrc"
    gen_kadmpunit()
    gen_kenvfpunit()
    open(out, "w").write("\n".join(kh.L) + "\n")
