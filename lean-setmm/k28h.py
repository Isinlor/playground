#!/usr/bin/env python3
"""Step 4b (k28, eighth part): reading the valuation of an induction
hypothesis's binders back as a valuation of the field's domain.  The
domain of field ` e ` among the minor premise's binders is the field's
domain at the type's levels, instantiated at the recursor's levels
( KInsL ), lifted over the minor premises and the motive above the earlier
fields (cut ` e ` ), and lifted again over the later fields and induction
hypotheses ( ` kxtbk ` , from ` kxtliftf ` , ` kxtliftc ` , ` kxtinsl ` ).
Writes k28h.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, up
from k16a import BD, DM, LIFT, INSL
from k16c import MAP
from k24a import KXT

OMM = "( ( KLv ` _om ) ^m _om )"
INS = INSL("E", "G")
LA = LIFT(INS, "A", "K")
LB = LIFT(LA, "L", "(/)")
MAPL = lambda q, n: "( v e. _om |-> ( %s ` if ( v e. %s , v , ( L +o v ) ) ) )" % (q, n)
MAPLu = lambda q, n: "( l e. _om |-> ( %s ` if ( l e. %s , l , ( L +o l ) ) ) )" % (q, n)
YL = "( w e. _om |-> ( Y ` ( L +o w ) ) )"
MAPA = lambda q, n: "( v e. _om |-> ( %s ` if ( v e. %s , v , ( A +o v ) ) ) )" % (q, n)
SGG = "( j e. _om |-> ( ( KEv ` ( G ` j ) ) ` S ) )"
XV0 = MAPA(MAPLu("X", "N"), "( K +o N )")
MAPAm = lambda q, n: "( m e. _om |-> ( %s ` if ( m e. %s , m , ( A +o m ) ) ) )" % (q, n)
XV = MAPAm(MAPLu("X", "N"), "( K +o N )")
Y2 = MAPA(YL, "K")
KXTBK_H = ((("S e. %s" % D1, "Y e. %s" % D2, "T e. %s" % D3), (("E e. KEx", "N e. _om", KPS("E", "N")), "G e. %s" % OMM)),
           ("A e. _om", "K e. _om", "L e. _om"), "X e. %s" % KXT(LB, "N", "S", "Y", "T"))
KXTBK_C = "%s e. %s" % (XV, KXT("E", "N", SGG, Y2, "T"))


def gen_kxtbk():
    p = P("kxtbk", "A valuation reached through the binders of an expression instantiated at levels ` G ` , lifted by ` A ` above a cut ` K ` and then by ` L ` , reindexed twice, is reached through the binders of the expression at the instantiated levels from the reindexed base.")
    c = Ctx(p, KXTBK_H)
    g = c.get
    sS, sY, sT = g("S e. %s" % D1), g("Y e. %s" % D2), g("T e. %s" % D3)
    sE, sN, kp, sG = g("E e. KEx"), g("N e. _om"), g(KPS("E", "N")), g("G e. %s" % OMM)
    sA, sK, sL = g("A e. _om"), g("K e. _om"), g("L e. _om")
    sX = g("X e. %s" % KXT(LB, "N", "S", "Y", "T"))
    # the instantiated expression and its lift
    KI_ = "( %s e. KEx /\\ %s /\\ ( A. k e. N ( 1st ` ( 2nd ` ( ( KBd ` %s ) ` k ) ) ) = %s /\\ ( ( KBd ` %s ) ` N ) = %s ) )" % (
        INS, KPS(INS, "N"), INS, INSL("( 1st ` ( 2nd ` ( ( KBd ` E ) ` k ) ) )", "G"), INS, INSL("( ( KBd ` E ) ` N )", "G"))
    ki = c.st("syl2anc", [c.st("3jca", [sE, sN, kp], "( E e. KEx /\\ N e. _om /\\ %s )" % KPS("E", "N")), sG,
                          p.st("kdminsl", [], "( ( ( E e. KEx /\\ N e. _om /\\ %s ) /\\ G e. %s ) -> %s )" % (KPS("E", "N"), OMM, KI_))], KI_)
    iK, kpI = c.st("simp1d", [ki], "%s e. KEx" % INS), c.st("simp2d", [ki], KPS(INS, "N"))
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. N %s = %s /\\ %s = %s ) )" % (LA, KPS(LA, "N"), DM(LA, "k"), LIFT(DM(INS, "k"), "A", "( K +o k )"), BD(LA, "N"), LIFT(BD(INS, "N"), "A", "( K +o N )"))
    kl = c.st("syl2anc", [c.st("3jca", [iK, sN, kpI], "( %s e. KEx /\\ N e. _om /\\ %s )" % (INS, KPS(INS, "N"))), c.st("jca", [sA, sK], "( A e. _om /\\ K e. _om )"),
                          p.st("kdmlift", [], "( ( ( %s e. KEx /\\ N e. _om /\\ %s ) /\\ ( A e. _om /\\ K e. _om ) ) -> %s )" % (INS, KPS(INS, "N"), KL))], KL)
    aK, kpA = c.st("simp1d", [kl], "%s e. KEx" % LA), c.st("simp2d", [kl], KPS(LA, "N"))
    # the outer lift (kxtliftf)
    XA = KXT(LA, "N", "S", YL, "T")
    H1 = "( ( ( ( S e. %s /\\ Y e. %s /\\ T e. %s ) /\\ %s e. KEx /\\ L e. _om ) /\\ ( N e. _om /\\ %s ) ) /\\ X e. %s )" % (D1, D2, D3, LA, KPS(LA, "N"), KXT(LB, "N", "S", "Y", "T"))
    h1 = c.st("jca", [c.st("jca", [c.st("3jca", [c.st("3jca", [sS, sY, sT], "( S e. %s /\\ Y e. %s /\\ T e. %s )" % (D1, D2, D3)), aK, sL],
                                            "( ( S e. %s /\\ Y e. %s /\\ T e. %s ) /\\ %s e. KEx /\\ L e. _om )" % (D1, D2, D3, LA)),
                                    c.st("jca", [sN, kpA], "( N e. _om /\\ %s )" % KPS(LA, "N"))],
                           "( ( ( S e. %s /\\ Y e. %s /\\ T e. %s ) /\\ %s e. KEx /\\ L e. _om ) /\\ ( N e. _om /\\ %s ) )" % (D1, D2, D3, LA, KPS(LA, "N"))), sX], H1)
    m1 = c.st("syl", [h1, p.st("kxtliftf", [], "( %s -> %s e. %s )" % (H1, MAPL("X", "N"), XA))], "%s e. %s" % (MAPL("X", "N"), XA))
    cb = p.st("cbvmptv", [p.st("!cong", [], "( v = l -> ( X ` if ( v e. N , v , ( L +o v ) ) ) = ( X ` if ( l e. N , l , ( L +o l ) ) ) )")], "%s = %s" % (MAPL("X", "N"), MAPLu("X", "N")))
    m1u = c.st("eqeltrrid", [cb, m1], "%s e. %s" % (MAPLu("X", "N"), XA))
    # the inner lift above the cut (kxtliftc)
    yl = c.st("syl2anc", [sY, sL, p.st("kshncl", [], "( ( Y e. %s /\\ L e. _om ) -> %s e. %s )" % (D2, YL, D2))], "%s e. %s" % (YL, D2))
    XI = KXT(INS, "N", "S", Y2, "T")
    H2 = "( ( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ %s e. KEx /\\ ( A e. _om /\\ K e. _om ) ) /\\ ( N e. _om /\\ %s ) ) /\\ %s e. %s )" % (D1, YL, D2, D3, INS, KPS(INS, "N"), MAPLu("X", "N"), XA)
    h2 = c.st("jca", [c.st("jca", [c.st("3jca", [c.st("3jca", [sS, yl, sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, YL, D2, D3)), iK, c.st("jca", [sA, sK], "( A e. _om /\\ K e. _om )")],
                                            "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ %s e. KEx /\\ ( A e. _om /\\ K e. _om ) )" % (D1, YL, D2, D3, INS)),
                                    c.st("jca", [sN, kpI], "( N e. _om /\\ %s )" % KPS(INS, "N"))],
                           "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ %s e. KEx /\\ ( A e. _om /\\ K e. _om ) ) /\\ ( N e. _om /\\ %s ) )" % (D1, YL, D2, D3, INS, KPS(INS, "N"))), m1u], H2)
    m20 = c.st("syl", [h2, p.st("kxtliftc", [], "( %s -> %s e. %s )" % (H2, XV0, XI))], "%s e. %s" % (XV0, XI))
    IFm = lambda v: "if ( %s e. ( K +o N ) , %s , ( A +o %s ) )" % (v, v, v)
    cbm = p.st("cbvmptv", [p.st("!cong", [], "( v = m -> ( %s ` %s ) = ( %s ` %s ) )" % (MAPLu("X", "N"), IFm("v"), MAPLu("X", "N"), IFm("m")))], "%s = %s" % (XV0, XV))
    m2 = c.st("eqeltrrid", [cbm, m20], "%s e. %s" % (XV, XI))
    # instantiation of the levels (kxtinsl)
    y2 = c.st("syl3anc", [yl, sA, sK, p.st("kmapcl", [], "( ( %s e. %s /\\ A e. _om /\\ K e. _om ) -> %s e. %s )" % (YL, D2, Y2, D2))], "%s e. %s" % (Y2, D2))
    H3 = "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( E e. KEx /\\ N e. _om /\\ %s ) /\\ G e. %s )" % (D1, Y2, D2, D3, KPS("E", "N"), OMM)
    h3 = c.st("3jca", [c.st("3jca", [sS, y2, sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, Y2, D2, D3)), c.st("3jca", [sE, sN, kp], "( E e. KEx /\\ N e. _om /\\ %s )" % KPS("E", "N")), sG], H3)
    m3 = c.st("syl", [h3, p.st("kxtinsl", [], "( %s -> %s = %s )" % (H3, XI, KXT("E", "N", SGG, Y2, "T")))], "%s = %s" % (XI, KXT("E", "N", SGG, Y2, "T")))
    c.st("eleqtrd", [m2, m3], KXTBK_C)
    p.done()


if __name__ == "__main__":
    gen_kxtbk()
    open("k28h.msrc", "w").write("\n".join(kh.L) + "\n")
