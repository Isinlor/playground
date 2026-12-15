#!/usr/bin/env python3
"""Step 4e (k57, eleventh part): the spine of the constructor applied to
the parameters and the projections, used by the eta entry of a structure.
kvapp2: a constant with the identity level list applied to ` P ` bound
variables and then to ` M ` further values, when its value is an iterated
lambda over ` P + M ` binders, is the body at the valuation of all the
arguments.  kmkex: the spine ` A ( p_0 x ) ... ( p_{M-1} x ) ` is an
expression.  kmksp: its value is ` A ` 's value applied to the values
` ( q ` ( M - 1 ) ) , ... , ( q ` 0 ) ` when projection ` j ` has the value
` ( q ` ( M - ( j + 1 ) ) ) ` .  Writes k57k.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import FD, W, KI, KPS, up, rw
from k13c import AW, ral_intro, rsp_at
from k15b import R0
from k16b import Pp, US1
from k16c import XTl
import k16d as V
import k57a
from k57g import PJs, pj_ex
from kasm import build
del kh.L[:]

KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
IMG = lambda a, b: '( %s " { %s } )' % (a, b)
FF = "( j' e. _om , y' e. _V |-> <. 3o , <. y' , %s >. >. )" % PJs("j'")
FG = "( a e. _om , b e. _V |-> <. 3o , <. b , %s >. >. )" % PJs("a")
SQ = lambda A, m: "( seqom ( %s , %s ) ` %s )" % (FF, A, m)
SEQ = lambda A: "seqom ( %s , %s )" % (FF, A)
APP = lambda x, y: "<. 3o , <. %s , %s >. >." % (x, y)


def sq0(p, c, A, Av):
    """( H -> SQ(A, (/)) = A ) from ( H -> A e. _V )"""
    return c.st("syl", [Av, p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQ(A), SEQ(A)))], "( %s e. _V -> %s = %s )" % (A, SQ(A, "(/)"), A))], "%s = %s" % (SQ(A, "(/)"), A))


def sq_suc(p, c, A, n, nl):
    """( H -> SQ(A, suc n) = <. 3o , <. SQ(A, n) , PJs(n) >. >. ) from ( H -> n e. _om )"""
    X = SQ(A, n)
    a = c.st("syl", [nl, p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (SEQ(A), SEQ(A)))], "( %s e. _om -> %s = ( %s %s %s ) )" % (n, SQ(A, "suc %s" % n), n, FF, X))],
             "%s = ( %s %s %s )" % (SQ(A, "suc %s" % n), n, FF, X))
    cb = p.st("cbvmpov", [p.st("!cong", [], "( j' = a -> %s = %s )" % (APP("y'", PJs("j'")), APP("y'", PJs("a")))), p.st("!cong", [], "( y' = b -> %s = %s )" % (APP("y'", PJs("a")), APP("b", PJs("a"))))],
              "%s = %s" % (FF, FG))
    ov1 = c.st("a1i", [p.st("oveqi", [cb], "( %s %s %s ) = ( %s %s %s )" % (n, FF, X, n, FG, X))], "( %s %s %s ) = ( %s %s %s )" % (n, FF, X, n, FG, X))
    ov2 = c.st("syl2anc", [nl, c.st("a1i", [p.st("fvex", [], "%s e. _V" % X)], "%s e. _V" % X),
                           p.st("ovmpo", [p.st("!cong", [], "( a = %s -> %s = %s )" % (n, APP("b", PJs("a")), APP("b", PJs(n)))), p.st("!cong", [], "( b = %s -> %s = %s )" % (X, APP("b", PJs(n)), APP(X, PJs(n)))),
                                          p.st("eqid", [], "%s = %s" % (FG, FG)), p.st("opex", [], "%s e. _V" % APP(X, PJs(n)))],
                                "( ( %s e. _om /\\ %s e. _V ) -> ( %s %s %s ) = %s )" % (n, X, n, FG, X, APP(X, PJs(n))))],
               "( %s %s %s ) = %s" % (n, FG, X, APP(X, PJs(n))))
    return c.st("eqtrd", [c.st("eqtrd", [a, ov1], "%s = ( %s %s %s )" % (SQ(A, "suc %s" % n), n, FG, X)), ov2], "%s = %s" % (SQ(A, "suc %s" % n), APP(X, PJs(n))))


def ind_step_ctx(p, PH, BH, M):
    """contexts of an induction step: c1 = ( n e. _om /\\ PH(n) ), c2 = c1 + BH, c3 = c2 + suc n C_ M;
    returns (c1, c2, c3, n e. _om, n e. M, n C_ M, IH) at c3, IH being the consequent of PH(n) after BH and n C_ M"""
    c1 = Ctx(p, ("n e. _om", PH("n")))
    c2 = Ctx(p, (c1.t, BH))
    c3 = Ctx(p, (c2.t, "suc n C_ %s" % M))
    ch3 = [c1.H, c2.H, c3.H]
    sn = up(p, c1.get("n e. _om"), "n e. _om", ch3)
    ss = c3.get("suc n C_ %s" % M)
    nN = c3.st("syl", [ss, p.st("ax-mp", [p.st("vex", [], "n e. _V"), p.st("sucssel", [], "( n e. _V -> ( suc n C_ %s -> n e. %s ) )" % (M, M))], "( suc n C_ %s -> n e. %s )" % (M, M))], "n e. %s" % M)
    nsN = c3.st("sstrd", [c3.st("a1i", [p.st("sssucid", [], "n C_ suc n")], "n C_ suc n"), ss], "n C_ %s" % M)
    PHn = PH("n")
    pre = "( %s -> ( n C_ %s -> " % (tstr(BH), M)
    assert PHn.startswith(pre) and PHn.endswith(" ) )")
    CONn = PHn[len(pre):-4]
    i1 = c3.st("mpd", [up(p, c2.get(tstr(BH)), tstr(BH), [c2.H, c3.H]), up(p, c1.get(PHn), PHn, ch3)], "( n C_ %s -> %s )" % (M, CONn))
    ih = c3.st("mpd", [nsN, i1], CONn)
    return c1, c2, c3, sn, nN, nsN, ih


def finish_ind(p, PH, BH, M, base_lab, c1, c2, c3, step_lab, H_t):
    """from the step's conclusion at c3 and the base ( BH -> CON((/)) ), prove ( H_t -> CON(M) ) by finds"""
    PHs = PH("suc n")
    pre = "( %s -> ( suc n C_ %s -> " % (tstr(BH), M)
    CONs = PHs[len(pre):-4]
    s1 = p.st("ex", [step_lab], "( %s -> ( suc n C_ %s -> %s ) )" % (c2.H, M, CONs))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PHs))
    s3 = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PHs))
    b = p.st("a1d", [base_lab], PH("(/)"))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", M)]
    fn = p.st("finds", f + [b, s3], "( %s e. _om -> %s )" % (M, PH(M)))
    cf = Ctx(p, H_t)
    PHM = PH(M)
    pre = "( %s -> ( %s C_ %s -> " % (tstr(BH), M, M)
    CONM = PHM[len(pre):-4]
    bh = build(p, cf, BH, {})
    r = cf.st("mpd", [bh, cf.st("syl", [cf.get("%s e. _om" % M), fn], PHM)], "( %s C_ %s -> %s )" % (M, M, CONM))
    return cf, cf.st("mpd", [cf.st("a1i", [p.st("ssid", [], "%s C_ %s" % (M, M))], "%s C_ %s" % (M, M)), r], CONM)


KMKEX_H = (("A e. KEx", "%s e. _om" % Pp), ("M e. _om", "A. j e. M ( N ` j ) e. _om"))
KMKEX = "%s e. KEx" % SQ("A", "M")


def gen_kmkex():
    p = P("kmkex", "Applying an expression to the projections ` p_0 , ... , p_{M-1} ` applied to the parameters and a bound variable gives an expression.")
    BH = KMKEX_H
    PH = lambda m: "( %s -> ( %s C_ M -> %s e. KEx ) )" % (tstr(BH), m, SQ("A", m))
    c = Ctx(p, BH)
    aK = c.get("A e. KEx")
    b0 = c.st("eqeltrd", [sq0(p, c, "A", c.st("elexd", [aK], "A e. _V")), aK], "%s e. KEx" % SQ("A", "(/)"))
    c1, c2, c3, sn, nN, nsN, ih = ind_step_ctx(p, PH, BH, "M")
    nm = rsp_at(p, c3, "j", "n", "M", lambda j: "( N ` %s ) e. _om" % j, c3.get("A. j e. M ( N ` j ) e. _om"), nN)
    pk = pj_ex(p, c3, "n", nm)
    X, Y = SQ("A", "n"), PJs("n")
    BIN = "( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (APP(X, Y), X, Y, X, Y)
    ak = c3.st("simp1d", [c3.st("syl2anc", [ih, pk, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (X, Y, BIN))], BIN)], "%s e. KEx" % APP(X, Y))
    st = c3.st("eqeltrd", [sq_suc(p, c3, "A", "n", sn), ak], "%s e. KEx" % SQ("A", "suc n"))
    finish_ind(p, PH, BH, "M", b0, c1, c2, c3, st, KMKEX_H)
    p.done()


PJH = "A. j e. M %s = ( q ` %s )" % (KI(PJs("j"), W("S", "Z", "U")), KSB("M", "suc j"))
KMKSP_H = (("S e. %s" % D1, "U e. %s" % D3), ("A e. _V", "Z e. %s" % D2, "q e. %s" % D2), ("M e. _om", PJH))
WZ = W("S", "Z", "U")
V0 = KI("A", WZ)
SHM = lambda m: "( w e. _om |-> ( q ` ( %s +o w ) ) )" % KSB("M", m)
KMKSP = "%s = %s" % (KI(SQ("A", "M"), WZ), AW(V0, "M", "q"))


def ki_eq(p, c, eqlab, A1, A2, w):
    """( H -> KI(A1)(w) = KI(A2)(w) ) from ( H -> A1 = A2 )"""
    return c.st("fveq1d", [c.st("fveq2d", [eqlab], "( KI ` %s ) = ( KI ` %s )" % (A1, A2))], "%s = %s" % (KI(A1, w), KI(A2, w)))


def gen_kmksp():
    p = P("kmksp", "The value of an expression applied to the projections, when projection ` j ` has the value ` ( q ` ( M - ( j + 1 ) ) ) ` , is the expression's value applied to the first ` M ` values of ` q ` .")
    BH = KMKSP_H
    CON = lambda m: "%s = %s" % (KI(SQ("A", m), WZ), AW(V0, m, SHM(m)))
    PH = lambda m: "( %s -> ( %s C_ M -> %s ) )" % (tstr(BH), m, CON(m))
    c = Ctx(p, BH)
    g = c.get
    sS, sU, aV, zD, qD, sM, pjh = [g(x) for x in k57a.leaves_of(BH)]
    v0V = c.st("a1i", [p.st("fvex", [], "%s e. _V" % V0)], "%s e. _V" % V0)
    s0 = ki_eq(p, c, sq0(p, c, "A", aV), SQ("A", "(/)"), "A", WZ)
    m0 = c.st("eqeltrd", [c.st("syl", [sM, p.st("ksb0", [], "( M e. _om -> %s = M )" % KSB("M", "(/)"))], "%s = M" % KSB("M", "(/)")), sM], "%s e. _om" % KSB("M", "(/)"))
    h0 = c.st("syl2anc", [qD, m0, p.st("kshncl", [], "( ( q e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, KSB("M", "(/)"), SHM("(/)"), D2))], "%s e. %s" % (SHM("(/)"), D2))
    a0 = c.st("syl2anc", [v0V, h0, p.st("kaw0", [], "( ( %s e. _V /\\ %s e. %s ) -> %s = %s )" % (V0, SHM("(/)"), D2, AW(V0, "(/)", SHM("(/)")), V0))], "%s = %s" % (AW(V0, "(/)", SHM("(/)")), V0))
    b0 = c.st("eqtr4d", [s0, a0], CON("(/)"))
    c1, c2, c3, sn, nN, nsN, ih = ind_step_ctx(p, PH, BH, "M")
    g3 = c3.get
    sS3, sU3, zD3, qD3, sM3 = g3("S e. %s" % D1), g3("U e. %s" % D3), g3("Z e. %s" % D2), g3("q e. %s" % D2), g3("M e. _om")
    X, Y = SQ("A", "n"), PJs("n")
    e1 = ki_eq(p, c3, sq_suc(p, c3, "A", "n", sn), SQ("A", "suc n"), APP(X, Y), WZ)
    SZU = "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)
    e2 = c3.st("syl", [c3.st("3jca", [sS3, zD3, sU3], SZU), p.st("kiat", [p.st("fvex", [], "%s e. _V" % X), p.st("fvex", [], "%s e. _V" % Y)], "( %s -> %s = %s )" % (SZU, KI(APP(X, Y), WZ), IMG(KI(X, WZ), KI(Y, WZ))))], "%s = %s" % (KI(APP(X, Y), WZ), IMG(KI(X, WZ), KI(Y, WZ))))
    AWn = AW(V0, "n", SHM("n"))
    e3 = c3.st("syl", [ih, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI(X, WZ), AWn, IMG(KI(X, WZ), KI(Y, WZ)), IMG(AWn, KI(Y, WZ))))], "%s = %s" % (IMG(KI(X, WZ), KI(Y, WZ)), IMG(AWn, KI(Y, WZ))))
    M1 = KSB("M", "suc n")
    YQ = "( q ` %s )" % M1
    e4 = rsp_at(p, c3, "j", "n", "M", lambda j: "%s = ( q ` %s )" % (KI(PJs(j), WZ), KSB("M", "suc %s" % j)), g3(PJH), nN)
    e5 = c3.st("syl", [e4, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI(Y, WZ), YQ, IMG(AWn, KI(Y, WZ)), IMG(AWn, YQ)))], "%s = %s" % (IMG(AWn, KI(Y, WZ)), IMG(AWn, YQ)))
    L1 = c3.st("eqtrd", [c3.st("eqtrd", [c3.st("eqtrd", [e1, e2], "%s = %s" % (KI(SQ("A", "suc n"), WZ), IMG(KI(X, WZ), KI(Y, WZ)))), e3], "%s = %s" % (KI(SQ("A", "suc n"), WZ), IMG(AWn, KI(Y, WZ)))), e5],
                "%s = %s" % (KI(SQ("A", "suc n"), WZ), IMG(AWn, YQ)))
    # the right side: kawsnoc
    m1o = k57a.ksb_om(p, c3, "M", sM3, "n", nN)
    hs = c3.st("syl2anc", [qD3, m1o, p.st("kshncl", [], "( ( q e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, M1, SHM("suc n"), D2))], "%s e. %s" % (SHM("suc n"), D2))
    DR = "( v e. _om |-> ( %s ` suc v ) )" % SHM("suc n")
    v0V3 = c3.st("a1i", [p.st("fvex", [], "%s e. _V" % V0)], "%s e. _V" % V0)
    sn_ = c3.st("syl3anc", [v0V3, sn, hs, p.st("kawsnoc", [], "( ( %s e. _V /\\ n e. _om /\\ %s e. %s ) -> %s = %s )" % (V0, SHM("suc n"), D2, AW(V0, "suc n", SHM("suc n")), IMG(AW(V0, "n", DR), "( %s ` (/) )" % SHM("suc n"))))],
                "%s = %s" % (AW(V0, "suc n", SHM("suc n")), IMG(AW(V0, "n", DR), "( %s ` (/) )" % SHM("suc n"))))
    Mn = KSB("M", "n")
    kn = c3.st("syl2anc", [sM3, nN, p.st("ksbsucg", [], "( ( M e. _om /\\ n e. M ) -> %s = suc %s )" % (Mn, M1))], "%s = suc %s" % (Mn, M1))
    c4 = Ctx(p, (c3.t, "v e. _om"))
    L4 = lambda lab, st: up(p, lab, st, [c3.H, c4.H])
    vo = c4.get("v e. _om")
    sv = c4.st("syl", [vo, p.st("peano2", [], "( v e. _om -> suc v e. _om )")], "suc v e. _om")
    y3 = c4.st("syl", [sv, p.st("fvmpt", [p.st("!cong", [], "( w = suc v -> ( q ` ( %s +o w ) ) = ( q ` ( %s +o suc v ) ) )" % (M1, M1)), p.st("eqid", [], "%s = %s" % (SHM("suc n"), SHM("suc n"))),
                                          p.st("fvex", [], "( q ` ( %s +o suc v ) ) e. _V" % M1)], "( suc v e. _om -> ( %s ` suc v ) = ( q ` ( %s +o suc v ) ) )" % (SHM("suc n"), M1))],
               "( %s ` suc v ) = ( q ` ( %s +o suc v ) )" % (SHM("suc n"), M1))
    m1o4 = L4(m1o, "%s e. _om" % M1)
    a1 = c4.st("oveq1d", [L4(kn, "%s = suc %s" % (Mn, M1))], "( %s +o v ) = ( suc %s +o v )" % (Mn, M1))
    a2 = c4.st("syl2anc", [m1o4, vo, p.st("nnsucadd2", [], "( ( %s e. _om /\\ v e. _om ) -> ( suc %s +o v ) = suc ( %s +o v ) )" % (M1, M1, M1))], "( suc %s +o v ) = suc ( %s +o v )" % (M1, M1))
    a3 = c4.st("syl2anc", [m1o4, vo, p.st("nnasuc", [], "( ( %s e. _om /\\ v e. _om ) -> ( %s +o suc v ) = suc ( %s +o v ) )" % (M1, M1, M1))], "( %s +o suc v ) = suc ( %s +o v )" % (M1, M1))
    a4 = c4.st("eqtr4d", [c4.st("eqtrd", [a1, a2], "( %s +o v ) = suc ( %s +o v )" % (Mn, M1)), a3], "( %s +o v ) = ( %s +o suc v )" % (Mn, M1))
    y4 = c4.st("eqtr4d", [y3, c4.st("fveq2d", [a4], "( q ` ( %s +o v ) ) = ( q ` ( %s +o suc v ) )" % (Mn, M1))], "( %s ` suc v ) = ( q ` ( %s +o v ) )" % (SHM("suc n"), Mn))
    QV = "( v e. _om |-> ( q ` ( %s +o v ) ) )" % Mn
    d1 = p.st("mpteq2dva", [y4], "( %s -> %s = %s )" % (c3.H, DR, QV))
    d2 = c3.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = w -> ( q ` ( %s +o v ) ) = ( q ` ( %s +o w ) ) )" % (Mn, Mn))], "%s = %s" % (QV, SHM("n")))], "%s = %s" % (QV, SHM("n")))
    dr = c3.st("eqtrd", [d1, d2], "%s = %s" % (DR, SHM("n")))
    z1 = c3.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("fvmpt", [p.st("!cong", [], "( w = (/) -> ( q ` ( %s +o w ) ) = ( q ` ( %s +o (/) ) ) )" % (M1, M1)), p.st("eqid", [], "%s = %s" % (SHM("suc n"), SHM("suc n"))),
                                                                                    p.st("fvex", [], "( q ` ( %s +o (/) ) ) e. _V" % M1)], "( (/) e. _om -> ( %s ` (/) ) = ( q ` ( %s +o (/) ) ) )" % (SHM("suc n"), M1))],
                                   "( %s ` (/) ) = ( q ` ( %s +o (/) ) )" % (SHM("suc n"), M1))], "( %s ` (/) ) = ( q ` ( %s +o (/) ) )" % (SHM("suc n"), M1))
    z2 = c3.st("fveq2d", [c3.st("syl", [m1o, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (M1, M1, M1))], "( %s +o (/) ) = %s" % (M1, M1))], "( q ` ( %s +o (/) ) ) = %s" % (M1, YQ))
    z3 = c3.st("eqtrd", [z1, z2], "( %s ` (/) ) = %s" % (SHM("suc n"), YQ))
    r1, r1t = rw(p, c3, sn_, "%s = %s" % (AW(V0, "suc n", SHM("suc n")), IMG(AW(V0, "n", DR), "( %s ` (/) )" % SHM("suc n"))), dr, DR, SHM("n"))
    r2, r2t = rw(p, c3, r1, r1t, z3, "( %s ` (/) )" % SHM("suc n"), YQ)
    assert r2t == "%s = %s" % (AW(V0, "suc n", SHM("suc n")), IMG(AWn, YQ)), r2t
    st = c3.st("eqtr4d", [L1, r2], CON("suc n"))
    cf, fin = finish_ind(p, PH, BH, "M", b0, c1, c2, c3, st, KMKSP_H)
    # SHM(M) = q
    gf = cf.get
    sMf, qDf = gf("M e. _om"), gf("q e. %s" % D2)
    ad = cf.st("syl2anc", [sMf, cf.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("ksbadd", [], "( ( M e. _om /\\ (/) e. _om ) -> %s = (/) )" % KSB("( M +o (/) )", "M"))], "%s = (/)" % KSB("( M +o (/) )", "M"))
    m0f = cf.st("syl", [sMf, p.st("nna0", [], "( M e. _om -> ( M +o (/) ) = M )")], "( M +o (/) ) = M")
    mm, mmt = rw(p, cf, ad, "%s = (/)" % KSB("( M +o (/) )", "M"), m0f, "( M +o (/) )", "M")
    assert mmt == "%s = (/)" % KSB("M", "M"), mmt
    Q0 = "( w e. _om |-> ( q ` ( (/) +o w ) ) )"
    QW = "( w e. _om |-> ( q ` w ) )"
    h1 = cf.st("syl", [mm, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (KSB("M", "M"), SHM("M"), Q0))], "%s = %s" % (SHM("M"), Q0))
    h2 = cf.st("a1i", [p.st("mpteq2ia", [p.st("fveq2d", [p.st("nna0r", [], "( w e. _om -> ( (/) +o w ) = w )")], "( w e. _om -> ( q ` ( (/) +o w ) ) = ( q ` w ) )")], "%s = %s" % (Q0, QW))], "%s = %s" % (Q0, QW))
    qf = cf.st("syl", [qDf, p.st("elmapi", [], "( q e. %s -> q : _om --> LW )" % D2)], "q : _om --> LW")
    qfn = cf.st("syl", [qf, p.st("ffn", [], "( q : _om --> LW -> q Fn _om )")], "q Fn _om")
    h3 = cf.st("sylib", [qfn, p.st("dffn5", [], "( q Fn _om <-> q = %s )" % QW)], "q = %s" % QW)
    hq = cf.st("eqtr4d", [cf.st("eqtrd", [h1, h2], "%s = %s" % (SHM("M"), QW)), h3], "%s = q" % SHM("M"))
    fr, frt = rw(p, cf, fin, CON("M"), hq, SHM("M"), "q")
    assert frt == KMKSP, frt
    p.done()


H1c = "<. 2o , <. H , %s >. >." % US1
OUTP = "( ( KBa ` <. %s , P >. ) ` K )" % H1c
NPM = "( P +o M )"
U1o = "( i e. _om |-> <. 4o , i >. )"
LVn = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) )" % US1
LVo = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) )" % U1o
KVAPP2_H = (("S e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3),
            ("( ( U ` H ) ` S ) = %s" % V.CUl("E", NPM, "F", R0, "S", "V"), ("P e. _om", "M e. _om"), ("E e. KEx", KPS("E", NPM))),
            (("F e. %s" % FD, "Z e. %s" % XTl("E", NPM, R0, "S", "V")), ("R e. %s" % D2, "K e. _om"), "A. o e. P ( R ` ( K +o o ) ) = ( Z ` ( M +o o ) )"))
KVAPP2 = "%s = ( F ` Z )" % AW(KI(OUTP, W("S", "R", "U")), "M", "Z")


def gen_kvapp2():
    p = P("kvapp2", "The value of a constant with the identity level list applied to ` P ` bound variables and then to ` M ` further values, when the constant's value is an iterated lambda over ` P + M ` binders, is its body at the valuation of all the arguments.",
          ["kvapp2.1 |- H e. _V"])
    c = Ctx(p, KVAPP2_H)
    g = c.get
    sS, sU, sV, hv, sP, sM, sE, kpE, sF, zX, sR, sK, ag = [g(x) for x in k57a.leaves_of(KVAPP2_H)]
    WR = W("S", "R", "U")
    np_ = c.st("syl2anc", [sP, sM, p.st("nnacl", [], "( ( P e. _om /\\ M e. _om ) -> %s e. _om )" % NPM)], "%s e. _om" % NPM)
    us1V = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % US1)
    e1 = V.kiba_inst(p, c, H1c, p.st("opex", [], "%s e. _V" % H1c), "P", sP, "K", sK, "R", sR)
    SRU = "( S e. %s /\\ R e. %s /\\ U e. %s )" % (D1, D2, D3)
    sru = c.st("3jca", [sS, sR, sU], SRU)
    k0 = c.st("syl", [sru, p.st("kict", ["kvapp2.1", us1V], "( %s -> %s = ( ( U ` H ) ` %s ) )" % (SRU, KI(H1c, WR), LVn))], "%s = ( ( U ` H ) ` %s )" % (KI(H1c, WR), LVn))
    cb = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , i >. = <. 4o , i' >. )")], "%s = %s" % (U1o, US1))
    lv0 = c.st("syl", [sS, p.st("klvid", [], "( S e. %s -> %s = S )" % (D1, LVo))], "%s = S" % LVo)
    m1 = p.st("fveq1i", [cb], "( %s ` n ) = ( %s ` n )" % (U1o, US1))
    m2 = p.st("fveq2i", [m1], "( KEv ` ( %s ` n ) ) = ( KEv ` ( %s ` n ) )" % (U1o, US1))
    m3 = p.st("fveq1i", [m2], "( ( KEv ` ( %s ` n ) ) ` S ) = ( ( KEv ` ( %s ` n ) ) ` S )" % (U1o, US1))
    m4 = p.st("mpteq2i", [m3], "%s = %s" % (LVo, LVn))
    lv = c.st("eqtr3d", [c.st("a1i", [m4], "%s = %s" % (LVo, LVn)), lv0], "%s = S" % LVn)
    k1 = c.st("eqtrd", [k0, c.st("fveq2d", [lv], "( ( U ` H ) ` %s ) = ( ( U ` H ) ` S )" % LVn)], "%s = ( ( U ` H ) ` S )" % KI(H1c, WR))
    CUV = V.CUl("E", NPM, "F", R0, "S", "V")
    k2 = c.st("eqtrd", [k1, hv], "%s = %s" % (KI(H1c, WR), CUV))
    RKw = "( w e. _om |-> ( R ` ( K +o w ) ) )"
    ZM = "( w e. _om |-> ( Z ` ( M +o w ) ) )"
    e2 = c.st("eqtrd", [e1, c.st("syl", [k2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI(H1c, WR), CUV, AW(KI(H1c, WR), "P", RKw), AW(CUV, "P", RKw)))],
                                 "%s = %s" % (AW(KI(H1c, WR), "P", RKw), AW(CUV, "P", RKw)))], "%s = %s" % (KI(OUTP, WR), AW(CUV, "P", RKw)))
    rkd = c.st("syl2anc", [sR, sK, p.st("kshncl", [], "( ( R e. %s /\\ K e. _om ) -> %s e. %s )" % (D2, RKw, D2))], "%s e. %s" % (RKw, D2))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    SRV = "( ( S e. %s /\\ %s e. %s /\\ V e. %s ) /\\ ( E e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, NPM, KPS("E", NPM))
    srv = c.st("jca", [c.st("3jca", [sS, r0, sV], "( S e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [sE, np_, kpE], "( E e. KEx /\\ %s e. _om /\\ %s )" % (NPM, KPS("E", NPM)))], SRV)
    zsh = c.st("syl2anc", [srv, zX, p.st("kxtshr", [], "( ( %s /\\ Z e. %s ) -> ( Z e. %s /\\ A. v e. _om ( Z ` ( %s +o v ) ) = ( %s ` v ) ) )" % (SRV, XTl("E", NPM, R0, "S", "V"), D2, NPM, R0))],
               "( Z e. %s /\\ A. v e. _om ( Z ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NPM, R0))
    zD = c.st("simpld", [zsh], "Z e. %s" % D2)
    zmd = c.st("syl2anc", [zD, sM, p.st("kshncl", [], "( ( Z e. %s /\\ M e. _om ) -> %s e. %s )" % (D2, ZM, D2))], "%s e. %s" % (ZM, D2))

    def q1(c2):
        ch = [c.H, c2.H]
        bP = c2.get("b e. P")
        bo = c2.st("syl2anc", [bP, up(p, sP, "P e. _om", ch), p.st("elnn", [], "( ( b e. P /\\ P e. _om ) -> b e. _om )")], "b e. _om")
        f1 = V.fvmpt_at(p, c2, "w", RKw, lambda w: "( R ` ( K +o %s ) )" % w, "b", bo, p.st("fvex", [], "( R ` ( K +o b ) ) e. _V"))
        f2 = rsp_at(p, c2, "o", "b", "P", lambda o: "( R ` ( K +o %s ) ) = ( Z ` ( M +o %s ) )" % (o, o), up(p, ag, KVAPP2_H[2][2], ch), bP)
        f3 = V.fvmpt_at(p, c2, "w", ZM, lambda w: "( Z ` ( M +o %s ) )" % w, "b", bo, p.st("fvex", [], "( Z ` ( M +o b ) ) e. _V"))
        return c2.st("eqtr4d", [c2.st("eqtrd", [f1, f2], "( %s ` b ) = ( Z ` ( M +o b ) )" % RKw), f3], "( %s ` b ) = ( %s ` b )" % (RKw, ZM))
    pr = ral_intro(p, c, "o", "b", "P", lambda o: "( %s ` %s ) = ( %s ` %s )" % (RKw, o, ZM, o), q1)
    cuvV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % CUV)], "%s e. _V" % CUV)
    x1 = V.kawext_inst(p, c, "P", sP, ZM, zmd, CUV, cuvV, RKw, rkd, pr)
    e3 = c.st("eqtrd", [e2, x1], "%s = %s" % (KI(OUTP, WR), AW(CUV, "P", ZM)))
    e4 = c.st("syl", [e3, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI(OUTP, WR), AW(CUV, "P", ZM), AW(KI(OUTP, WR), "M", "Z"), AW(AW(CUV, "P", ZM), "M", "Z")))],
              "%s = %s" % (AW(KI(OUTP, WR), "M", "Z"), AW(AW(CUV, "P", ZM), "M", "Z")))
    HC = "( ( %s e. _V /\\ P e. _om /\\ M e. _om ) /\\ Z e. %s )" % (CUV, D2)
    e5 = c.st("syl", [c.st("jca", [c.st("3jca", [cuvV, sP, sM], "( %s e. _V /\\ P e. _om /\\ M e. _om )" % CUV), zD], HC),
                      p.st("kawcmp", [], "( %s -> %s = %s )" % (HC, AW(AW(CUV, "P", ZM), "M", "Z"), AW(CUV, NPM, "Z")))], "%s = %s" % (AW(AW(CUV, "P", ZM), "M", "Z"), AW(CUV, NPM, "Z")))
    ka = V.kcuapp_inst(p, c, "E", sE, NPM, np_, "F", sF, R0, r0, kpE, "Z", zX, "S", sS, "V", sV)
    c.st("eqtrd", [c.st("eqtrd", [e4, e5], "%s = %s" % (AW(KI(OUTP, WR), "M", "Z"), AW(CUV, NPM, "Z"))), ka], KVAPP2)
    p.done()


if __name__ == "__main__":
    gen_kvapp2()
    gen_kmkex()
    gen_kmksp()
    open("k57k.msrc", "w").write("\n".join(kh.L) + "\n")
