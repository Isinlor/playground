#!/usr/bin/env python3
"""Step 4e (k57, second part): telescopes with a replaced codomain.
krcdm: replacing the body after the first ` N ` binders of an expression
keeps those binder types and gives the new body after them.  kxtrcpi: the
valuations reached through the first ` P ` binders of ` E ` and then one
binder of type ` Y ` (the telescope ` forall ( first P binders of E )
( x : Y ) , X ` ) are those reached through ` E ` 's first ` P ` binders
extended by a value of ` Y ` .  Writes k57b.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import KI, W, KPS, up, rw
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC
from k16c import XTl
from k16d import kps_le_n
from kasm import apply
del kh.L[:]

RCX = RC("E", "N", "X")
KRCDM_H = (("E e. KEx", "N e. _om"), (KPS("E", "N"), "X e. KEx"))
KRCDM = "( ( %s e. KEx /\\ %s ) /\\ ( A. k e. N %s = %s /\\ %s = X ) )" % (RCX, KPS(RCX, "N"), DM(RCX, "k"), DM("E", "k"), BD(RCX, "N"))


def gen_krcdm():
    p = P("krcdm", "Replacing the body after the first ` N ` binder types of an expression keeps those binder types and gives the new body after them.")
    c = Ctx(p, KRCDM_H)
    g = c.get
    sE, sN, kpE, sX = g("E e. KEx"), g("N e. _om"), g(KPS("E", "N")), g("X e. KEx")
    xL = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), sX], "X e. LW")
    rcK = c.st("syl2anc", [c.st("3jca", [sE, sN, kpE], "( E e. KEx /\\ N e. _om /\\ %s )" % KPS("E", "N")), sX,
                           p.st("krcex", [], "( ( ( E e. KEx /\\ N e. _om /\\ %s ) /\\ X e. KEx ) -> %s e. KEx )" % (KPS("E", "N"), RCX))], "%s e. KEx" % RCX)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    n0 = c.st("syl", [sN, p.st("nna0", [], "( N e. _om -> ( N +o (/) ) = N )")], "( N +o (/) ) = N")
    kpE0, _ = rw(p, c, kpE, KPS("E", "N"), c.st("eqcomd", [n0], "N = ( N +o (/) )"), "N", "( N +o (/) )")
    HB = "( ( E e. KEx /\\ N e. _om /\\ ( %s /\\ %s ) ) /\\ ( (/) e. _om /\\ X e. KEx ) )" % (KPS("E", "N"), KPS("E", "( N +o (/) )"))
    hb = c.st("jca", [c.st("3jca", [sE, sN, c.st("jca", [kpE, kpE0], "( %s /\\ %s )" % (KPS("E", "N"), KPS("E", "( N +o (/) )")))], "( E e. KEx /\\ N e. _om /\\ ( %s /\\ %s ) )" % (KPS("E", "N"), KPS("E", "( N +o (/) )"))),
                      c.st("jca", [z0, sX], "( (/) e. _om /\\ X e. KEx )")], HB)
    RC0 = RC("E", "( N +o (/) )", "X")
    b1 = c.st("syl", [hb, p.st("kbdrc", [], "( %s -> %s = %s )" % (HB, BD(RC0, "N"), RC(BD("E", "N"), "(/)", "X")))], "%s = %s" % (BD(RC0, "N"), RC(BD("E", "N"), "(/)", "X")))
    bE = c.st("syl3anc", [sE, sN, kpE, p.st("kbdex", [], "( ( E e. KEx /\\ N e. _om /\\ %s ) -> %s e. KEx )" % (KPS("E", "N"), BD("E", "N")))], "%s e. KEx" % BD("E", "N"))
    b2 = c.st("syl2anc", [xL, bE, p.st("krc0", [], "( ( X e. LW /\\ %s e. KEx ) -> %s = X )" % (BD("E", "N"), RC(BD("E", "N"), "(/)", "X")))], "%s = X" % RC(BD("E", "N"), "(/)", "X"))
    b3, b3t = rw(p, c, c.st("eqtrd", [b1, b2], "%s = X" % BD(RC0, "N")), "%s = X" % BD(RC0, "N"), n0, "( N +o (/) )", "N")
    assert b3t == "%s = X" % BD(RCX, "N")

    # the binder types below N
    def pk(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        kN = c2.get("w e. N")
        sN2 = L(sN, "N e. _om")
        M = "( KSb ` <. N , suc w >. )"
        rg = c2.st("syl2anc", [sN2, kN, p.st("ksbreg", [], "( ( N e. _om /\\ w e. N ) -> ( %s e. N /\\ ( KSb ` <. N , suc %s >. ) = w ) )" % (M, M))], "( %s e. N /\\ ( KSb ` <. N , suc %s >. ) = w )" % (M, M))
        mo = c2.st("syl2anc", [c2.st("simpld", [rg], "%s e. N" % M), sN2, p.st("elnn", [], "( ( %s e. N /\\ N e. _om ) -> %s e. _om )" % (M, M))], "%s e. _om" % M)
        wo = c2.st("syl2anc", [kN, sN2, p.st("elnn", [], "( ( w e. N /\\ N e. _om ) -> w e. _om )")], "w e. _om")
        iv = c2.st("syl2anc", [sN2, kN, p.st("ksbinvg", [], "( ( N e. _om /\\ w e. N ) -> ( suc w +o %s ) = N )" % M)], "( suc w +o %s ) = N" % M)
        s1 = c2.st("syl2anc", [wo, mo, p.st("nnsucadd2", [], "( ( w e. _om /\\ %s e. _om ) -> ( suc w +o %s ) = suc ( w +o %s ) )" % (M, M, M))], "( suc w +o %s ) = suc ( w +o %s )" % (M, M))
        s2 = c2.st("syl2anc", [wo, mo, p.st("nnasuc", [], "( ( w e. _om /\\ %s e. _om ) -> ( w +o suc %s ) = suc ( w +o %s ) )" % (M, M, M))], "( w +o suc %s ) = suc ( w +o %s )" % (M, M))
        nq = c2.st("eqtr3d", [c2.st("eqtr4d", [s1, s2], "( suc w +o %s ) = ( w +o suc %s )" % (M, M)), iv], "( w +o suc %s ) = N" % M)
        WN = "( w +o suc %s )" % M
        on = c2.st("syl", [sN2, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
        wss = c2.st("syl2anc", [on, kN, p.st("ordelss", [], "( ( Ord N /\\ w e. N ) -> w C_ N )")], "w C_ N")
        kpN = L(kpE, KPS("E", "N"))
        kpw = kps_le_n(p, c2, "E", "w", "N", None, None, wss, kpN)
        kpWN, _ = rw(p, c2, kpN, KPS("E", "N"), c2.st("eqcomd", [nq], "N = %s" % WN), "N", WN)
        sm = c2.st("syl", [mo, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (M, M))], "suc %s e. _om" % M)
        sE2, sX2 = L(sE, "E e. KEx"), L(sX, "X e. KEx")
        HW = "( ( E e. KEx /\\ w e. _om /\\ ( %s /\\ %s ) ) /\\ ( suc %s e. _om /\\ X e. KEx ) )" % (KPS("E", "w"), KPS("E", WN), M)
        hw = c2.st("jca", [c2.st("3jca", [sE2, wo, c2.st("jca", [kpw, kpWN], "( %s /\\ %s )" % (KPS("E", "w"), KPS("E", WN)))], "( E e. KEx /\\ w e. _om /\\ ( %s /\\ %s ) )" % (KPS("E", "w"), KPS("E", WN))),
                           c2.st("jca", [sm, sX2], "( suc %s e. _om /\\ X e. KEx )" % M)], HW)
        RCW = RC("E", WN, "X")
        d1 = c2.st("syl", [hw, p.st("kbdrc", [], "( %s -> %s = %s )" % (HW, BD(RCW, "w"), RC(BD("E", "w"), "suc %s" % M, "X")))], "%s = %s" % (BD(RCW, "w"), RC(BD("E", "w"), "suc %s" % M, "X")))
        d2, d2t = rw(p, c2, d1, "%s = %s" % (BD(RCW, "w"), RC(BD("E", "w"), "suc %s" % M, "X")), nq, WN, "N")
        BW = BD("E", "w")
        A_, B_ = "( 1st ` ( 2nd ` %s ) )" % BW, "( 2nd ` ( 2nd ` %s ) )" % BW
        bwK = c2.st("syl3anc", [sE2, wo, kpw, p.st("kbdex", [], "( ( E e. KEx /\\ w e. _om /\\ %s ) -> %s e. KEx )" % (KPS("E", "w"), BW))], "%s e. KEx" % BW)
        t5 = rsp_at(p, c2, "k", "w", "N", lambda k: "( 1st ` %s ) = 5o" % BD("E", k), kpN, kN)
        PIW = "<. 5o , <. %s , %s >. >." % (A_, B_)
        k5 = c2.st("mpd", [t5, c2.st("syl", [bwK, p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (BW, BW, BW, PIW, A_, B_))],
                                     "( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) )" % (BW, BW, PIW, A_, B_))], "( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (BW, PIW, A_, B_))
        dec = c2.st("simpld", [k5], "%s = %s" % (BW, PIW))
        d3 = c2.st("fveq1d", [c2.st("fveq2d", [dec], "( KRc ` %s ) = ( KRc ` %s )" % (BW, PIW))], "%s = %s" % (RC(BW, "suc %s" % M, "X"), RC(PIW, "suc %s" % M, "X")))
        xL2 = L(xL, "X e. LW")
        RCI = "<. 5o , <. %s , %s >. >." % (A_, RC(B_, M, "X"))
        d4 = c2.st("syl2anc", [mo, xL2, p.st("krcsuc", [p.st("fvex", [], "%s e. _V" % A_), p.st("fvex", [], "%s e. _V" % B_)],
                                             "( ( %s e. _om /\\ X e. LW ) -> %s = %s )" % (M, RC(PIW, "suc %s" % M, "X"), RCI))], "%s = %s" % (RC(PIW, "suc %s" % M, "X"), RCI))
        dd = c2.st("eqtrd", [c2.st("eqtrd", [d2, d3], "%s = %s" % (BD(RCX, "w"), RC(PIW, "suc %s" % M, "X"))), d4], "%s = %s" % (BD(RCX, "w"), RCI))
        inner = "<. %s , %s >." % (A_, RC(B_, M, "X"))
        v5 = p.st("elexi", [p.st("5on", [], "5o e. On")], "5o e. _V")
        iV = p.st("opex", [], "%s e. _V" % inner)
        f1 = c2.st("eqtrd", [c2.st("fveq2d", [dd], "( 1st ` %s ) = ( 1st ` %s )" % (BD(RCX, "w"), RCI)),
                             c2.st("a1i", [p.st("op1st", [v5, iV], "( 1st ` %s ) = 5o" % RCI)], "( 1st ` %s ) = 5o" % RCI)], "( 1st ` %s ) = 5o" % BD(RCX, "w"))
        o2 = c2.st("a1i", [p.st("op2nd", [v5, iV], "( 2nd ` %s ) = %s" % (RCI, inner))], "( 2nd ` %s ) = %s" % (RCI, inner))
        o3 = c2.st("a1i", [p.st("op1st", [p.st("fvex", [], "%s e. _V" % A_), p.st("fvex", [], "%s e. _V" % RC(B_, M, "X"))], "( 1st ` %s ) = %s" % (inner, A_))], "( 1st ` %s ) = %s" % (inner, A_))
        f2 = c2.st("eqtrd", [c2.st("eqtrd", [c2.st("fveq2d", [c2.st("fveq2d", [dd], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(RCX, "w"), RCI))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(RCX, "w"), RCI)),
                                             c2.st("fveq2d", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` %s )" % (RCI, inner))], "%s = ( 1st ` %s )" % (DM(RCX, "w"), inner)), o3],
                  "%s = %s" % (DM(RCX, "w"), DM("E", "w")))
        return c2.st("jca", [f1, f2], "( ( 1st ` %s ) = 5o /\\ %s = %s )" % (BD(RCX, "w"), DM(RCX, "w"), DM("E", "w")))
    al = ral_intro(p, c, "k", "w", "N", lambda k: "( ( 1st ` %s ) = 5o /\\ %s = %s )" % (BD(RCX, k), DM(RCX, k), DM("E", k)), pk)
    sp = c.st("sylib", [al, p.st("r19.26", [], "( A. k e. N ( ( 1st ` %s ) = 5o /\\ %s = %s ) <-> ( %s /\\ A. k e. N %s = %s ) )" % (BD(RCX, "k"), DM(RCX, "k"), DM("E", "k"), KPS(RCX, "N"), DM(RCX, "k"), DM("E", "k")))],
              "( %s /\\ A. k e. N %s = %s )" % (KPS(RCX, "N"), DM(RCX, "k"), DM("E", "k")))
    c.st("jca", [c.st("jca", [rcK, c.st("simpld", [sp], KPS(RCX, "N"))], "( %s e. KEx /\\ %s )" % (RCX, KPS(RCX, "N"))),
                 c.st("jca", [c.st("simprd", [sp], "A. k e. N %s = %s" % (DM(RCX, "k"), DM("E", "k"))), b3], "( A. k e. N %s = %s /\\ %s = X )" % (DM(RCX, "k"), DM("E", "k"), BD(RCX, "N")))], KRCDM)
    p.done()


KXTRCPI_H = (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "N e. _om", KPS("E", "N")), ("Y e. KEx", "X e. KEx"))
ZP = "<. 5o , <. Y , X >. >."
TL = RC("E", "N", ZP)
XTR = lambda e, n: XTl(e, n, "R", "S", "T")
UNIB = lambda A: "U_ g e. %s U_ y e. ( %s i^i LW ) { ( g KCons y ) }" % (XTR(A, "N"), KI("Y", W("S", "g", "T")))
UNI = UNIB("E")
KXTRCPI = "( ( %s e. KEx /\\ %s /\\ %s = X ) /\\ %s = %s )" % (TL, KPS(TL, "suc N"), BD(TL, "suc N"), XTR(TL, "suc N"), UNI)


def gen_kxtrcpi():
    p = P("kxtrcpi", "The valuations reached through the first ` N ` binders of ` E ` and then a binder of type ` Y ` are those reached through the first ` N ` binders of ` E ` extended by a value of ` Y ` .")
    c = Ctx(p, KXTRCPI_H)
    g = c.get
    sS, sR, sT, sE, sN, kpE, sY, sX = [g(x) for x in ("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3, "E e. KEx", "N e. _om", KPS("E", "N"), "Y e. KEx", "X e. KEx")]
    BIN = "( <. 3o , <. Y , X >. >. e. KEx /\\ <. 4o , <. Y , X >. >. e. KEx /\\ %s e. KEx )" % ZP
    zK = c.st("simp3d", [c.st("syl2anc", [sY, sX, p.st("kexbin", [], "( ( Y e. KEx /\\ X e. KEx ) -> %s )" % BIN)], BIN)], "%s e. KEx" % ZP)
    H1 = (("E e. KEx", "N e. _om"), (KPS("E", "N"), "%s e. KEx" % ZP))
    RCD = "( ( %s e. KEx /\\ %s ) /\\ ( A. k e. N %s = %s /\\ %s = %s ) )" % (TL, KPS(TL, "N"), DM(TL, "k"), DM("E", "k"), BD(TL, "N"), ZP)
    rd = apply(p, c, "krcdm", H1, RCD, {"%s e. KEx" % ZP: zK})
    r1 = c.st("simpld", [rd], "( %s e. KEx /\\ %s )" % (TL, KPS(TL, "N")))
    r2 = c.st("simprd", [rd], "( A. k e. N %s = %s /\\ %s = %s )" % (DM(TL, "k"), DM("E", "k"), BD(TL, "N"), ZP))
    tK, kpT = c.st("simpld", [r1], "%s e. KEx" % TL), c.st("simprd", [r1], KPS(TL, "N"))
    dmeq, bdN = c.st("simpld", [r2], "A. k e. N %s = %s" % (DM(TL, "k"), DM("E", "k"))), c.st("simprd", [r2], "%s = %s" % (BD(TL, "N"), ZP))
    v5 = p.st("elexi", [p.st("5on", [], "5o e. On")], "5o e. _V")
    YX = "<. Y , X >."
    yxV = p.st("opex", [], "%s e. _V" % YX)
    o1 = c.st("a1i", [p.st("op1st", [v5, yxV], "( 1st ` %s ) = 5o" % ZP)], "( 1st ` %s ) = 5o" % ZP)
    top = c.st("eqtrd", [c.st("fveq2d", [bdN], "( 1st ` %s ) = ( 1st ` %s )" % (BD(TL, "N"), ZP)), o1], "( 1st ` %s ) = 5o" % BD(TL, "N"))
    body = "( 1st ` %s ) = 5o" % BD(TL, "k")
    a = p.st("raleqi", [p.st("df-suc", [], "suc N = ( N u. { N } )")], "( A. k e. suc N %s <-> A. k e. ( N u. { N } ) %s )" % (body, body))
    b = p.st("ralunb", [], "( A. k e. ( N u. { N } ) %s <-> ( A. k e. N %s /\\ A. k e. { N } %s ) )" % (body, body, body))
    ab = p.st("bitri", [a, b], "( A. k e. suc N %s <-> ( A. k e. N %s /\\ A. k e. { N } %s ) )" % (body, body, body))
    sn = p.st("ralsng", [p.st("!cong", [], "( k = N -> ( %s <-> ( 1st ` %s ) = 5o ) )" % (body, BD(TL, "N")))], "( N e. _V -> ( A. k e. { N } %s <-> ( 1st ` %s ) = 5o ) )" % (body, BD(TL, "N")))
    snb = c.st("syl", [c.st("elexd", [sN], "N e. _V"), sn], "( A. k e. { N } %s <-> ( 1st ` %s ) = 5o )" % (body, BD(TL, "N")))
    u = c.st("mpbird", [top, snb], "A. k e. { N } %s" % body)
    kps2 = c.st("mpbird", [c.st("jca", [kpT, u], "( %s /\\ A. k e. { N } %s )" % (KPS(TL, "N"), body)), c.st("a1i", [ab], "( A. k e. suc N %s <-> ( A. k e. N %s /\\ A. k e. { N } %s ) )" % (body, body, body))],
                KPS(TL, "suc N"))
    # the body after suc N binders
    c1 = c.st("syl22anc", [tK, kpT, sN, c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"),
                           p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( N e. _om /\\ 1o e. _om ) ) -> %s = %s )" % (TL, KPS(TL, "N"), BD(BD(TL, "N"), "1o"), BD(TL, "( N +o 1o )")))],
              "%s = %s" % (BD(BD(TL, "N"), "1o"), BD(TL, "( N +o 1o )")))
    no = c.st("syl", [sN, p.st("nnon", [], "( N e. _om -> N e. On )")], "N e. On")
    s1 = c.st("syl", [no, p.st("oa1suc", [], "( N e. On -> ( N +o 1o ) = suc N )")], "( N +o 1o ) = suc N")
    c2 = c.st("eqtrd", [c1, c.st("fveq2d", [s1], "%s = %s" % (BD(TL, "( N +o 1o )"), BD(TL, "suc N")))], "%s = %s" % (BD(BD(TL, "N"), "1o"), BD(TL, "suc N")))
    d1 = c.st("fveq1d", [c.st("fveq2d", [bdN], "( KBd ` %s ) = ( KBd ` %s )" % (BD(TL, "N"), ZP))], "%s = %s" % (BD(BD(TL, "N"), "1o"), BD(ZP, "1o")))
    d2 = c.st("a1i", [p.st("fveq2i", [p.st("df-1o", [], "1o = suc (/)")], "%s = %s" % (BD(ZP, "1o"), BD(ZP, "suc (/)")))], "%s = %s" % (BD(ZP, "1o"), BD(ZP, "suc (/)")))
    A1, B1 = "( 1st ` %s )" % YX, "( 2nd ` %s )" % YX
    ZQ = "<. 5o , <. %s , %s >. >." % (A1, B1)
    d3 = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kbdsuc", [p.st("fvex", [], "%s e. _V" % A1), p.st("fvex", [], "%s e. _V" % B1)], "( (/) e. _om -> %s = %s )" % (BD(ZQ, "suc (/)"), BD(B1, "(/)")))],
                                    "%s = %s" % (BD(ZQ, "suc (/)"), BD(B1, "(/)")))], "%s = %s" % (BD(ZQ, "suc (/)"), BD(B1, "(/)")))
    yV, xV = c.st("elexd", [sY], "Y e. _V"), c.st("elexd", [sX], "X e. _V")
    e1 = c.st("syl2anc", [yV, xV, p.st("op1stg", [], "( ( Y e. _V /\\ X e. _V ) -> %s = Y )" % A1)], "%s = Y" % A1)
    e2 = c.st("syl2anc", [yV, xV, p.st("op2ndg", [], "( ( Y e. _V /\\ X e. _V ) -> %s = X )" % B1)], "%s = X" % B1)
    d3a, d3at = rw(p, c, d3, "%s = %s" % (BD(ZQ, "suc (/)"), BD(B1, "(/)")), e1, A1, "Y")
    d3c, d3ct = rw(p, c, d3a, d3at, e2, B1, "X")
    assert d3ct == "%s = %s" % (BD(ZP, "suc (/)"), BD("X", "(/)")), d3ct
    d4 = c.st("syl", [sX, p.st("kbd0", [], "( X e. KEx -> %s = X )" % BD("X", "(/)"))], "%s = X" % BD("X", "(/)"))
    dd = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [d1, d2], "%s = %s" % (BD(BD(TL, "N"), "1o"), BD(ZP, "suc (/)"))), d3c], "%s = %s" % (BD(BD(TL, "N"), "1o"), BD("X", "(/)"))), d4],
              "%s = X" % BD(BD(TL, "N"), "1o"))
    bsn = c.st("eqtr3d", [c2, dd], "%s = X" % BD(TL, "suc N"))
    # the reached valuations
    SRT = "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)
    srt = c.st("3jca", [sS, sR, sT], SRT)
    XS = "U_ g e. %s U_ y e. ( %s i^i LW ) { ( g KCons y ) }" % (XTR(TL, "N"), KI(DM(TL, "N"), W("S", "g", "T")))
    xs = c.st("syl2anc", [srt, c.st("3jca", [tK, sN, kps2], "( %s e. KEx /\\ N e. _om /\\ %s )" % (TL, KPS(TL, "suc N"))),
                          p.st("kxtsnoc", [], "( ( %s /\\ ( %s e. KEx /\\ N e. _om /\\ %s ) ) -> %s = %s )" % (SRT, TL, KPS(TL, "suc N"), XTR(TL, "suc N"), XS))], "%s = %s" % (XTR(TL, "suc N"), XS))
    HD = "( %s /\\ ( %s e. KEx /\\ E e. KEx /\\ N e. _om ) /\\ ( %s /\\ %s /\\ A. k e. N %s = %s ) )" % (SRT, TL, KPS(TL, "N"), KPS("E", "N"), DM(TL, "k"), DM("E", "k"))
    xd = c.st("syl3anc", [srt, c.st("3jca", [tK, sE, sN], "( %s e. KEx /\\ E e. KEx /\\ N e. _om )" % TL), c.st("3jca", [kpT, kpE, dmeq], "( %s /\\ %s /\\ A. k e. N %s = %s )" % (KPS(TL, "N"), KPS("E", "N"), DM(TL, "k"), DM("E", "k"))),
                          p.st("kxtdm", [], "( %s -> %s = %s )" % (HD, XTR(TL, "N"), XTR("E", "N")))], "%s = %s" % (XTR(TL, "N"), XTR("E", "N")))
    XS2 = "U_ g e. %s U_ y e. ( %s i^i LW ) { ( g KCons y ) }" % (XTR("E", "N"), KI(DM(TL, "N"), W("S", "g", "T")))
    u1 = c.st("syl", [xd, p.st("iuneq1", [], "( %s = %s -> %s = %s )" % (XTR(TL, "N"), XTR("E", "N"), XS, XS2))], "%s = %s" % (XS, XS2))
    dmY = c.st("eqtrd", [c.st("fveq2d", [c.st("fveq2d", [bdN], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(TL, "N"), ZP))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(TL, "N"), ZP)),
                         c.st("eqtrd", [c.st("fveq2d", [c.st("a1i", [p.st("op2nd", [v5, yxV], "( 2nd ` %s ) = %s" % (ZP, YX))], "( 2nd ` %s ) = %s" % (ZP, YX))], "( 1st ` ( 2nd ` %s ) ) = %s" % (ZP, A1)), e1],
                                "( 1st ` ( 2nd ` %s ) ) = Y" % ZP)], "%s = Y" % DM(TL, "N"))
    u2 = c.st("syl", [dmY, p.st("!cong", [], "( %s = Y -> %s = %s )" % (DM(TL, "N"), XS2, UNI))], "%s = %s" % (XS2, UNI))
    xall = c.st("eqtrd", [c.st("eqtrd", [xs, u1], "%s = %s" % (XTR(TL, "suc N"), XS2)), u2], "%s = %s" % (XTR(TL, "suc N"), UNI))
    c.st("jca", [c.st("3jca", [tK, kps2, bsn], "( %s e. KEx /\\ %s /\\ %s = X )" % (TL, KPS(TL, "suc N"), BD(TL, "suc N"))), xall], KXTRCPI)
    p.done()


if __name__ == "__main__":
    gen_krcdm()
    gen_kxtrcpi()
    open("k57b.msrc", "w").write("\n".join(kh.L) + "\n")
