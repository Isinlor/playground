#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), thirteenth part:
` kiagll ` : an application spine instantiated at levels ` G ` and lifted
twice is a spine of as many arguments, and the value of each argument at
a valuation ` R ` is the value of the spine's argument at the levels'
valuation and the valuation read back through the two lifts ( ` kspis ` ,
` kspls ` , ` kspex ` , ` kilift ` , ` kiinsl ` ).  Used for the index
arguments of the recursor call in an induction hypothesis's body.
Writes k30m.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, up
from k13c import ral_intro, rsp_at
from k16a import LIFT, INSL, SPA
from k16b import KLO
from k16c import KIl
from k16d import elnn_l
from k30e import rsp_self


def rsp_o(p, c, body_fn, lab_all, lab_in):
    return rsp_self(p, c, "o", "O", body_fn("o"), lab_all, lab_in)


def ral_o(p, c, body_fn, prove):
    """( c.H -> A. o e. O body(o) ) when c.H mentions the bound variable o: proved over d , then renamed"""
    a = ral_intro(p, c, "d", "d", "O", body_fn, prove)
    cb = p.st("cbvralvw", [p.st("!cong", [], "( d = o -> ( %s <-> %s ) )" % (body_fn("d"), body_fn("o")))], "( A. d e. O %s <-> A. o e. O %s )" % (body_fn("d"), body_fn("o")))
    return c.st("sylib", [a, cb], "A. o e. O %s" % body_fn("o"))

SGg = "( j e. _om |-> ( ( KEv ` ( G ` j ) ) ` S ) )"
IX = INSL("X", "G")
L1 = LIFT(IX, "A", "C")
EE = LIFT(L1, "L", "N")
M1v = "( v e. _om |-> ( R ` if ( v e. N , v , ( L +o v ) ) ) )"
M1l = "( l e. _om |-> ( R ` if ( l e. N , l , ( L +o l ) ) ) )"
M2v = "( v e. _om |-> ( %s ` if ( v e. C , v , ( A +o v ) ) ) )" % M1l
M2m = "( m e. _om |-> ( %s ` if ( m e. C , m , ( A +o m ) ) ) )" % M1l
KIAGLL_H = (("S e. %s" % D1, "T e. %s" % D3, "R e. %s" % D2), ("X e. KEx", "O e. _om", SPA("X", "O")), ("G e. %s" % KLO, ("A e. _om", "C e. _om"), ("L e. _om", "N e. _om")))
AGB = lambda o: "( ( %s KAg %s ) e. KEx /\\ %s = %s )" % (EE, o, KIl("( %s KAg %s )" % (EE, o), "R", "S", "T"), KIl("( X KAg %s )" % o, M2m, SGg, "T"))
KIAGLL_C = "( ( %s e. KEx /\\ %s ) /\\ A. o e. O %s )" % (EE, SPA(EE, "O"), AGB("o"))


def gen_kiagll():
    p = P("kiagll", "The arguments of a spine instantiated at levels and lifted twice: their values are the spine's arguments' values at the read-back valuation.")
    c = Ctx(p, KIAGLL_H)
    g = c.get
    sS, sT, qD, sX, sO, spX, sG, sA, sC, sL, sN = [g(x) for x in ("S e. %s" % D1, "T e. %s" % D3, "R e. %s" % D2, "X e. KEx", "O e. _om", SPA("X", "O"), "G e. %s" % KLO,
                                                               "A e. _om", "C e. _om", "L e. _om", "N e. _om")]
    # the spine through the level instance and the lifts
    SI = "( A. o e. O ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s ) /\\ ( %s KSp O ) = %s )" % (IX, IX, INSL("( X KAg o )", "G"), IX, INSL("( X KSp O )", "G"))
    si = c.st("syl2anc", [sG, c.st("3jca", [sX, sO, spX], "( X e. KEx /\\ O e. _om /\\ %s )" % SPA("X", "O")),
                          p.st("kspis", [], "( ( G e. %s /\\ ( X e. KEx /\\ O e. _om /\\ %s ) ) -> %s )" % (KLO, SPA("X", "O"), SI))], SI)
    siA = c.st("simpld", [si], "A. o e. O ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s )" % (IX, IX, INSL("( X KAg o )", "G")))
    spIX = ral_intro(p, c, "o", "d", "O", lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (IX, o),
                 lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", "d", "O", lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (IX, o, IX, o, INSL("( X KAg %s )" % o, "G")),
                                                    up(p, siA, "A. o e. O ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s )" % (IX, IX, INSL("( X KAg o )", "G")), [c.H, c2.H]), c2.get("d e. O"))],
                                      "( 1st ` ( %s KSp d ) ) = 3o" % IX))
    KX = "( ( %s KSp O ) e. KEx /\\ A. o e. O ( X KAg o ) e. KEx )" % "X"
    kx = c.st("syl3anc", [sX, sO, spX, p.st("kspex", [], "( ( X e. KEx /\\ O e. _om /\\ %s ) -> %s )" % (SPA("X", "O"), KX))], KX)
    agK = c.st("simprd", [kx], "A. o e. O ( X KAg o ) e. KEx")
    ixK = c.st("syl2anc", [sX, sG, p.st("kinslex", [], "( ( X e. KEx /\\ G e. %s ) -> %s e. KEx )" % (KLO, IX))], "%s e. KEx" % IX)

    def lift_sp(Y, Yl, spY, Lv, Lvl, Cv, Cvl):
        LY = LIFT(Y, Lv, Cv)
        SL = "( A. o e. O ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s ) /\\ ( %s KSp O ) = %s )" % (LY, LY, LIFT("( %s KAg o )" % Y, Lv, Cv), LY, LIFT("( %s KSp O )" % Y, Lv, Cv))
        sl = c.st("syl2anc", [c.st("jca", [Lvl, Cvl], "( %s e. _om /\\ %s e. _om )" % (Lv, Cv)), c.st("3jca", [Yl, sO, spY], "( %s e. KEx /\\ O e. _om /\\ %s )" % (Y, SPA(Y, "O"))),
                              p.st("kspls", [], "( ( ( %s e. _om /\\ %s e. _om ) /\\ ( %s e. KEx /\\ O e. _om /\\ %s ) ) -> %s )" % (Lv, Cv, Y, SPA(Y, "O"), SL))], SL)
        slA = c.st("simpld", [sl], "A. o e. O ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s )" % (LY, LY, LIFT("( %s KAg o )" % Y, Lv, Cv)))
        spL = ral_intro(p, c, "o", "d", "O", lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (LY, o),
                    lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", "d", "O", lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (LY, o, LY, o, LIFT("( %s KAg %s )" % (Y, o), Lv, Cv)),
                                                       up(p, slA, "A. o e. O ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s )" % (LY, LY, LIFT("( %s KAg o )" % Y, Lv, Cv)), [c.H, c2.H]), c2.get("d e. O"))],
                                         "( 1st ` ( %s KSp d ) ) = 3o" % LY))
        lK = c.st("syl3anc", [Yl, Lvl, Cvl, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (Y, Lv, Cv, LY))], "%s e. KEx" % LY)
        return lK, spL, slA
    l1K, spL1, slA1 = lift_sp(IX, ixK, spIX, "A", sA, "C", sC)
    eK, spE, slA2 = lift_sp(L1, l1K, spL1, "L", sL, "N", sN)

    def pag(c2):
        ch = [c.H, c2.H]
        L = lambda lab, s_: up(p, lab, s_, ch)
        oO = c2.get("d e. O")
        a2 = c2.st("simprd", [rsp_at(p, c2, "o", "d", "O", lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (EE, o, EE, o, LIFT("( %s KAg %s )" % (L1, o), "L", "N")),
                                     L(slA2, "A. o e. O ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s )" % (EE, EE, LIFT("( %s KAg o )" % L1, "L", "N"))), oO)],
                    "( %s KAg d ) = %s" % (EE, LIFT("( %s KAg d )" % L1, "L", "N")))
        a1 = c2.st("simprd", [rsp_at(p, c2, "o", "d", "O", lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (L1, o, L1, o, LIFT("( %s KAg %s )" % (IX, o), "A", "C")),
                                     L(slA1, "A. o e. O ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s )" % (L1, L1, LIFT("( %s KAg o )" % IX, "A", "C"))), oO)],
                    "( %s KAg d ) = %s" % (L1, LIFT("( %s KAg d )" % IX, "A", "C")))
        a0 = c2.st("simprd", [rsp_at(p, c2, "o", "d", "O", lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (IX, o, IX, o, INSL("( X KAg %s )" % o, "G")),
                                     L(siA, "A. o e. O ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s )" % (IX, IX, INSL("( X KAg o )", "G"))), oO)],
                    "( %s KAg d ) = %s" % (IX, INSL("( X KAg d )", "G")))
        Z = "( X KAg d )"
        IZ = INSL(Z, "G")
        LZ1 = LIFT(IZ, "A", "C")
        LZ2 = LIFT(LZ1, "L", "N")
        b1 = c2.st("syl", [a1, p.st("!cong", [], "( ( %s KAg d ) = %s -> %s = %s )" % (L1, LIFT("( %s KAg d )" % IX, "A", "C"), LIFT("( %s KAg d )" % L1, "L", "N"), LIFT(LIFT("( %s KAg d )" % IX, "A", "C"), "L", "N")))],
                   "%s = %s" % (LIFT("( %s KAg d )" % L1, "L", "N"), LIFT(LIFT("( %s KAg d )" % IX, "A", "C"), "L", "N")))
        b0 = c2.st("syl", [a0, p.st("!cong", [], "( ( %s KAg d ) = %s -> %s = %s )" % (IX, IZ, LIFT(LIFT("( %s KAg d )" % IX, "A", "C"), "L", "N"), LZ2))], "%s = %s" % (LIFT(LIFT("( %s KAg d )" % IX, "A", "C"), "L", "N"), LZ2))
        ag = c2.st("eqtrd", [c2.st("eqtrd", [a2, b1], "( %s KAg d ) = %s" % (EE, LIFT(LIFT("( %s KAg d )" % IX, "A", "C"), "L", "N"))), b0], "( %s KAg d ) = %s" % (EE, LZ2))
        zK = rsp_at(p, c2, "o", "d", "O", lambda o: "( X KAg %s ) e. KEx" % o, L(agK, "A. o e. O ( X KAg o ) e. KEx"), oO)
        izK = c2.st("syl2anc", [zK, L(sG, "G e. %s" % KLO), p.st("kinslex", [], "( ( %s e. KEx /\\ G e. %s ) -> %s e. KEx )" % (Z, KLO, IZ))], "%s e. KEx" % IZ)
        lz1K = c2.st("syl3anc", [izK, L(sA, "A e. _om"), L(sC, "C e. _om"), p.st("kliftex", [], "( ( %s e. KEx /\\ A e. _om /\\ C e. _om ) -> %s e. KEx )" % (IZ, LZ1))], "%s e. KEx" % LZ1)
        lz2K = c2.st("syl3anc", [lz1K, L(sL, "L e. _om"), L(sN, "N e. _om"), p.st("kliftex", [], "( ( %s e. KEx /\\ L e. _om /\\ N e. _om ) -> %s e. KEx )" % (LZ1, LZ2))], "%s e. KEx" % LZ2)
        agK2 = c2.st("eqeltrd", [ag, lz2K], "( %s KAg d ) e. KEx" % EE)
        SQT = "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)
        sqt = c2.st("3jca", [L(sS, "S e. %s" % D1), L(qD, "R e. %s" % D2), L(sT, "T e. %s" % D3)], SQT)
        v1 = c2.st("syl3anc", [lz1K, c2.st("jca", [L(sL, "L e. _om"), L(sN, "N e. _om")], "( L e. _om /\\ N e. _om )"), sqt,
                               p.st("kilift", [], "( ( %s e. KEx /\\ ( L e. _om /\\ N e. _om ) /\\ %s ) -> %s = %s )" % (LZ1, SQT, KIl(LZ2, "R", "S", "T"), KIl(LZ1, M1v, "S", "T")))],
                   "%s = %s" % (KIl(LZ2, "R", "S", "T"), KIl(LZ1, M1v, "S", "T")))
        cb1 = c2.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = l -> ( R ` if ( v e. N , v , ( L +o v ) ) ) = ( R ` if ( l e. N , l , ( L +o l ) ) ) )")], "%s = %s" % (M1v, M1l))], "%s = %s" % (M1v, M1l))
        v1b = c2.st("eqtrd", [v1, c2.st("syl", [cb1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (M1v, M1l, KIl(LZ1, M1v, "S", "T"), KIl(LZ1, M1l, "S", "T")))], "%s = %s" % (KIl(LZ1, M1v, "S", "T"), KIl(LZ1, M1l, "S", "T")))],
                      "%s = %s" % (KIl(LZ2, "R", "S", "T"), KIl(LZ1, M1l, "S", "T")))
        m1D = c2.st("syl3anc", [L(qD, "R e. %s" % D2), L(sL, "L e. _om"), L(sN, "N e. _om"), p.st("kmapcl", [], "( ( R e. %s /\\ L e. _om /\\ N e. _om ) -> %s e. %s )" % (D2, M1v, D2))], "%s e. %s" % (M1v, D2))
        m1lD = c2.st("eqeltrrd", [cb1, m1D], "%s e. %s" % (M1l, D2))
        SMT = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, M1l, D2, D3)
        smt = c2.st("3jca", [L(sS, "S e. %s" % D1), m1lD, L(sT, "T e. %s" % D3)], SMT)
        v2 = c2.st("syl3anc", [izK, c2.st("jca", [L(sA, "A e. _om"), L(sC, "C e. _om")], "( A e. _om /\\ C e. _om )"), smt,
                               p.st("kilift", [], "( ( %s e. KEx /\\ ( A e. _om /\\ C e. _om ) /\\ %s ) -> %s = %s )" % (IZ, SMT, KIl(LZ1, M1l, "S", "T"), KIl(IZ, M2v, "S", "T")))],
                   "%s = %s" % (KIl(LZ1, M1l, "S", "T"), KIl(IZ, M2v, "S", "T")))
        m2D = c2.st("syl3anc", [m1lD, L(sA, "A e. _om"), L(sC, "C e. _om"), p.st("kmapcl", [], "( ( %s e. %s /\\ A e. _om /\\ C e. _om ) -> %s e. %s )" % (M1l, D2, M2v, D2))], "%s e. %s" % (M2v, D2))
        SM2 = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, M2v, D2, D3)
        v3 = c2.st("syl3anc", [zK, L(sG, "G e. %s" % KLO), c2.st("3jca", [L(sS, "S e. %s" % D1), m2D, L(sT, "T e. %s" % D3)], SM2),
                               p.st("kiinsl", [], "( ( %s e. KEx /\\ G e. %s /\\ %s ) -> %s = %s )" % (Z, KLO, SM2, KIl(IZ, M2v, "S", "T"), KIl(Z, M2v, SGg, "T")))],
                   "%s = %s" % (KIl(IZ, M2v, "S", "T"), KIl(Z, M2v, SGg, "T")))
        cb2 = c2.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = m -> ( %s ` if ( v e. C , v , ( A +o v ) ) ) = ( %s ` if ( m e. C , m , ( A +o m ) ) ) )" % (M1l, M1l))], "%s = %s" % (M2v, M2m))], "%s = %s" % (M2v, M2m))
        v4 = c2.st("syl", [cb2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (M2v, M2m, KIl(Z, M2v, SGg, "T"), KIl(Z, M2m, SGg, "T")))], "%s = %s" % (KIl(Z, M2v, SGg, "T"), KIl(Z, M2m, SGg, "T")))
        e0 = c2.st("fveq1d", [c2.st("fveq2d", [ag], "( KI ` ( %s KAg d ) ) = ( KI ` %s )" % (EE, LZ2))], "%s = %s" % (KIl("( %s KAg d )" % EE, "R", "S", "T"), KIl(LZ2, "R", "S", "T")))
        val = c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [e0, v1b], "%s = %s" % (KIl("( %s KAg d )" % EE, "R", "S", "T"), KIl(LZ1, M1l, "S", "T"))), v2],
                                                              "%s = %s" % (KIl("( %s KAg d )" % EE, "R", "S", "T"), KIl(IZ, M2v, "S", "T"))), v3],
                                             "%s = %s" % (KIl("( %s KAg d )" % EE, "R", "S", "T"), KIl(Z, M2v, SGg, "T"))), v4], "%s = %s" % (KIl("( %s KAg d )" % EE, "R", "S", "T"), KIl(Z, M2m, SGg, "T")))
        return c2.st("jca", [agK2, val], AGB("d"))
    al = ral_intro(p, c, "o", "d", "O", AGB, pag)
    c.st("jca", [c.st("jca", [eK, spE], "( %s e. KEx /\\ %s )" % (EE, SPA(EE, "O"))), al], KIAGLL_C)
    p.done()


if __name__ == "__main__":
    gen_kiagll()
    open("k30m.msrc", "w").write("\n".join(kh.L) + "\n")
