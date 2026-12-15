#!/usr/bin/env python3
"""Step 4a (k20, the environment step, first part): an iterated lambda over
the binders of an expression depends only on the values of the constants
its binder domains mention ( kcunm ); hence the values of the constructors
and of the recursor depend only on the constants of their types ( kvcnm ,
kvrnm ).  Writes k20a.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import KPS, trep, rw, up, FD, CD, WD, W, KI
from k13c import TInd, Pi, ral_intro, rsp_at, rewrite, opg
from k16a import BD, DM
from k16c import KIl
from k16d import CUl
from k19a import NM

NMS = lambda e, N, Y="Y": "A. k e. %s %s" % (N, NM(DM(e, "k"), Y))
AGR = lambda T, U, Y="Y": "A. o e. %s ( %s ` o ) = ( %s ` o )" % (Y, T, U)


def cu0t(p, c, e, El, F, Fl, S, Sl, r, rl, t, tl):
    """( H -> KCu(e)(<. (/) , <. F , <. S , <. r , t >. >. >. >.) = ( F ` r ) )"""
    RT_ = "<. %s , %s >." % (r, t)
    WW = "<. %s , %s >." % (S, RT_)
    X = "<. %s , %s >." % (F, WW)
    m1 = c.st("opelxpd", [rl, tl], "%s e. ( %s X. %s )" % (RT_, D2, D3))
    m2 = c.st("opelxpd", [Sl, m1], "%s e. %s" % (WW, WD))
    m3 = c.st("opelxpd", [Fl, m2], "%s e. %s" % (X, CD))
    k0 = p.st("kcu0", [], "( ( %s e. %s /\\ %s e. KEx ) -> ( ( KCu ` %s ) ` <. (/) , %s >. ) = ( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) ) )" % (X, CD, e, e, X, X, X))
    lhs = CUl(e, "(/)", F, r, S, t)
    cur = c.st("syl2anc", [m3, El, k0], "%s = ( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (lhs, X, X))
    rules = [("( 1st ` %s )" % X, F, opg(p, c, 1, F, WW, Fl, m2, FD, WD)), ("( 2nd ` %s )" % X, WW, opg(p, c, 2, F, WW, Fl, m2, FD, WD)),
             ("( 2nd ` %s )" % WW, RT_, opg(p, c, 2, S, RT_, Sl, m1, D1, "( %s X. %s )" % (D2, D3))), ("( 1st ` %s )" % RT_, r, opg(p, c, 1, r, t, rl, tl, D2, D3))]
    cur, curt = rewrite(p, c, cur, lhs, "( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (X, X), rules)
    assert curt == "( %s ` %s )" % (F, r), curt
    return cur


# ------------------------------------------------------------------ kcunm
KCUNM_CTX = (("S e. %s" % D1, "F e. %s" % FD), ("T e. %s" % D3, "U e. %s" % D3), ("Y e. ~P _om", AGR("T", "U")))
KCUNM_H = (KCUNM_CTX, (("E e. KEx", "N e. _om", KPS("E", "N")), "R e. %s" % D2, NMS("E", "N")))
KCUNM = "%s = %s" % (CUl("E", "N", "F", "R", "S", "T"), CUl("E", "N", "F", "R", "S", "U"))


def gen_kcunm():
    p = P("kcunm", "An iterated lambda over the first ` N ` binders of an expression depends only on the values of the constants that the binder domains mention.")
    concl = lambda e, r, N: "%s = %s" % (CUl(e, N, "F", r, "S", "T"), CUl(e, N, "F", r, "S", "U"))
    ti = TInd(p, KCUNM_CTX, lambda e, r, N: (KPS(e, N), NMS(e, N)), concl)
    c = ti.base_ctx()
    g = c.get
    sE, sR, sS, sF, sT, sU = g("e e. KEx"), g("r e. %s" % D2), g("S e. %s" % D1), g("F e. %s" % FD), g("T e. %s" % D3), g("U e. %s" % D3)
    b0 = c.st("eqtr4d", [cu0t(p, c, "e", sE, "F", sF, "S", sS, "r", sR, "T", sT), cu0t(p, c, "e", sE, "F", sF, "S", sS, "r", sR, "U", sU)], concl("e", "r", "(/)"))
    b2 = ti.base_close(b0)
    c = ti.step_ctx()
    g = c.get
    pi = Pi(ti, c)
    sR, sS, sF, sT, sU, sY, ag = g("r e. %s" % D2), g("S e. %s" % D1), g("F e. %s" % FD), g("T e. %s" % D3), g("U e. %s" % D3), g("Y e. ~P _om"), g(AGR("T", "U"))
    nms1 = g(NMS("e", "suc n"))
    A1, B1 = pi.A1, pi.B1
    DOMt = lambda t: "( %s i^i LW )" % KIl(A1, "r", "S", t)
    RK = "( r KCons y )"

    def suc_eq(t, tl):
        e0, cuX = pi.eqX(CUl("e", "suc n", "F", "r", "S", t), "KCu")
        LAM = "LamL y e. %s %s" % (DOMt(t), CUl(B1, "n", "F", RK, "S", t))
        SRT = "( S e. %s /\\ r e. %s /\\ %s e. %s )" % (D1, D2, t, D3)
        a = c.st("jca", [pi.sN, c.st("jca", [c.st("3jca", [sS, sR, tl], SRT), sF], "( %s /\\ F e. %s )" % (SRT, FD))], "( n e. _om /\\ ( %s /\\ F e. %s ) )" % (SRT, FD))
        k = p.st("kcusuc", [pi.vA, pi.vB], "( ( n e. _om /\\ ( %s /\\ F e. %s ) ) -> %s = %s )" % (SRT, FD, cuX, LAM))
        return c.st("eqtrd", [e0, c.st("syl", [a, k], "%s = %s" % (cuX, LAM))], "%s = %s" % (CUl("e", "suc n", "F", "r", "S", t), LAM)), LAM
    eT, LT_ = suc_eq("T", sT)
    eU, LU_ = suc_eq("U", sU)
    # the first domain has the same value
    on = c.st("syl", [pi.sN, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
    z = c.st("syl", [on, p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
    n0 = rsp_at(p, c, "k", "(/)", "suc n", lambda k: NM(DM("e", k), "Y"), nms1, z)
    kb0 = c.st("syl", [pi.sE, p.st("kbd0", [], "( e e. KEx -> %s = e )" % BD("e", "(/)"))], "%s = e" % BD("e", "(/)"))
    d0 = c.st("fveq2d", [c.st("fveq2d", [kb0], "( 2nd ` %s ) = ( 2nd ` e )" % BD("e", "(/)"))], "%s = %s" % (DM("e", "(/)"), A1))
    nA, _ = rw(p, c, n0, NM(DM("e", "(/)"), "Y"), d0, DM("e", "(/)"), A1)
    km = p.st("kinmo", [], "( ( ( %s e. KEx /\\ Y e. ~P _om /\\ %s ) /\\ ( S e. %s /\\ r e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) ) -> %s = %s )" % (
        A1, NM(A1, "Y"), D1, D2, D3, D3, AGR("T", "U"), KIl(A1, "r", "S", "T"), KIl(A1, "r", "S", "U")))
    kq = c.st("syl3anc", [c.st("3jca", [pi.aK, sY, nA], "( %s e. KEx /\\ Y e. ~P _om /\\ %s )" % (A1, NM(A1, "Y"))), c.st("jca", [sS, sR], "( S e. %s /\\ r e. %s )" % (D1, D2)),
                          c.st("jca", [c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3)), ag], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGR("T", "U"))), km],
              "%s = %s" % (KIl(A1, "r", "S", "T"), KIl(A1, "r", "S", "U")))
    dq = c.st("ineq1d", [kq], "%s = %s" % (DOMt("T"), DOMt("U")))

    # the names of the later domains
    def nms_tail(c3):
        ch3 = [c.H, c3.H]
        an = c3.get("a e. n")
        ao = c3.st("syl2anc", [an, up(p, pi.sN, "n e. _om", ch3), p.st("elnn", [], "( ( a e. n /\\ n e. _om ) -> a e. _om )")], "a e. _om")
        sa = c3.st("mpbid", [an, c3.st("syl", [up(p, on, "Ord n", ch3), p.st("ordsucelsuc", [], "( Ord n -> ( a e. n <-> suc a e. suc n ) )")], "( a e. n <-> suc a e. suc n )")], "suc a e. suc n")
        g0 = rsp_at(p, c3, "k", "suc a", "suc n", lambda k: NM(DM("e", k), "Y"), up(p, nms1, NMS("e", "suc n"), ch3), sa)
        e1 = c3.st("fveq1d", [c3.st("fveq2d", [up(p, pi.eX, "e = %s" % pi.X5, ch3)], "( KBd ` e ) = ( KBd ` %s )" % pi.X5)], "%s = %s" % (BD("e", "suc a"), BD(pi.X5, "suc a")))
        e2 = c3.st("syl", [ao, p.st("kbdsuc", [pi.vA, pi.vB], "( a e. _om -> %s = %s )" % (BD(pi.X5, "suc a"), BD(B1, "a")))], "%s = %s" % (BD(pi.X5, "suc a"), BD(B1, "a")))
        e3 = c3.st("eqtrd", [e1, e2], "%s = %s" % (BD("e", "suc a"), BD(B1, "a")))
        e4 = c3.st("fveq2d", [c3.st("fveq2d", [e3], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD("e", "suc a"), BD(B1, "a")))], "%s = %s" % (DM("e", "suc a"), DM(B1, "a")))
        g1, _ = rw(p, c3, g0, NM(DM("e", "suc a"), "Y"), e4, DM("e", "suc a"), DM(B1, "a"))
        return g1
    nmB = ral_intro(p, c, "k", "a", "n", lambda k: NM(DM(B1, k), "Y"), nms_tail)
    # the bodies agree
    c2 = Ctx(p, (c.t, "y e. %s" % DOMt("T")))
    ch2 = [c.H, c2.H]
    rk, _ = pi.rkcons(c2, ch2, "r", up(p, sR, "r e. %s" % D2, ch2), c2.get("y e. %s" % DOMt("T")))
    ihl = pi.ih(c2, ch2, RK, rk, [up(p, nmB, NMS(B1, "n"), ch2)])
    lb = p.st("lameq2dva", [ihl], "( %s -> %s = LamL y e. %s %s )" % (c.H, LT_, DOMt("T"), CUl(B1, "n", "F", RK, "S", "U")))
    ld = c.st("lameq12d", [dq, c.st("eqidd", [], "%s = %s" % (CUl(B1, "n", "F", RK, "S", "U"), CUl(B1, "n", "F", RK, "S", "U")))],
              "LamL y e. %s %s = %s" % (DOMt("T"), CUl(B1, "n", "F", RK, "S", "U"), LU_))
    st = c.st("eqtr4d", [c.st("eqtrd", [c.st("eqtrd", [eT, lb], "%s = LamL y e. %s %s" % (CUl("e", "suc n", "F", "r", "S", "T"), DOMt("T"), CUl(B1, "n", "F", RK, "S", "U"))), ld],
                                         "%s = %s" % (CUl("e", "suc n", "F", "r", "S", "T"), LU_)), eU], concl("e", "r", "suc n"))
    fin = ti.finish(b2, ti.step_close(st), "N")
    c = Ctx(p, KCUNM_H)
    al = c.st("mpd", [c.get(tstr(KCUNM_CTX)), c.st("syl", [c.get("N e. _om"), fin], ti.PH("N"))], ti.ALL("N", "e", "r"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (ti.body("e", "r", "N"), ti.body("E", "r", "N"))),
                          p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (ti.body("E", "r", "N"), ti.body("E", "R", "N")))],
               "( ( E e. KEx /\\ R e. %s ) -> ( %s -> %s ) )" % (D2, ti.ALL("N", "e", "r"), ti.body("E", "R", "N")))
    b = c.st("sylc", [c.st("jca", [c.get("E e. KEx"), c.get("R e. %s" % D2)], "( E e. KEx /\\ R e. %s )" % D2), al, r2s], ti.body("E", "R", "N"))
    c.st("mpd", [c.st("jca", [c.get(KPS("E", "N")), c.get(NMS("E", "N"))], "( %s /\\ %s )" % (KPS("E", "N"), NMS("E", "N"))), b], KCUNM)
    p.done()


# ------------------------------------------------------------------ kvcnm, kvrnm
from k15b import FCfun, VCbody, VC, dpr
from k15d import fd_of
from k16b import Cs, Fs, Pp, Mm, KLO
from k16d import VRbody, VR, vr_terms
from k15b import R0

KCUNMx = lambda E, N, F, R, S, T, U, Y: "( ( ( ( %s e. %s /\\ %s e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( %s e. ~P _om /\\ %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s /\\ %s ) ) -> %s = %s )" % (
    S, D1, F, FD, T, D3, U, D3, Y, AGR(T, U, Y), E, N, KPS(E, N), R, D2, NMS(E, N, Y), CUl(E, N, F, R, S, T), CUl(E, N, F, R, S, U))


def kcunm_at(p, c, E, El, N, Nl, kpl, nml, F, Fl, R, Rl, S, Sl, T, Tl, U, Ul, Y, Yl, agl):
    h1 = c.st("3jca", [c.st("jca", [Sl, Fl], "( %s e. %s /\\ %s e. %s )" % (S, D1, F, FD)), c.st("jca", [Tl, Ul], "( %s e. %s /\\ %s e. %s )" % (T, D3, U, D3)),
                       c.st("jca", [Yl, agl], "( %s e. ~P _om /\\ %s )" % (Y, AGR(T, U, Y)))], "( ( %s e. %s /\\ %s e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( %s e. ~P _om /\\ %s ) )" % (S, D1, F, FD, T, D3, U, D3, Y, AGR(T, U, Y)))
    h2 = c.st("3jca", [c.st("3jca", [El, Nl, kpl], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))), Rl, nml], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s /\\ %s )" % (E, N, KPS(E, N), R, D2, NMS(E, N, Y)))
    return c.st("syl2anc", [h1, h2, p.st("kcunm", [], KCUNMx(E, N, F, R, S, T, U, Y))], "%s = %s" % (CUl(E, N, F, R, S, T), CUl(E, N, F, R, S, U)))


NJ_ = "( %s +o %s )" % (Pp, Fs("J"))
KVCNM_H = ((("D e. _V", "J e. _om", "%s e. _om" % Fs("J")), ("T e. %s" % D3, "U e. %s" % D3)),
           (("Y e. ~P _om", AGR("T", "U")), ("%s e. KEx" % Cs("J"), "%s e. _om" % NJ_, KPS(Cs("J"), NJ_)), NMS(Cs("J"), NJ_)))
KVCNM = "%s = %s" % (VC("D", "J", "T"), VC("D", "J", "U"))


def gen_kvcnm():
    p = P("kvcnm", "The value of a constructor depends only on the values of the constants its binder domains mention.")
    c = Ctx(p, KVCNM_H)
    g = c.get
    sD, sJ, sF, sT, sU = g("D e. _V"), g("J e. _om"), g("%s e. _om" % Fs("J")), g("T e. %s" % D3), g("U e. %s" % D3)
    jV = c.st("elexd", [sJ], "J e. _V")
    vb = lambda t, tl: c.st("syl3anc", [sD, jV, c.st("elexd", [tl], "%s e. _V" % t), p.st("kvcval", [], "( ( D e. _V /\\ J e. _V /\\ %s e. _V ) -> %s = %s )" % (t, VC("D", "J", t), VCbody("D", "J", t)))],
                         "%s = %s" % (VC("D", "J", t), VCbody("D", "J", t)))
    c2 = Ctx(p, (c.t, "s e. %s" % D1))
    FC = FCfun("D", "J", "s")
    q = dpr("D")
    EVs = "( ( KEv ` %s ) ` s ) = (/)" % q["u"]
    TUz = "<. J , ( z KTu %s ) >." % Fs("J")
    IFz = "if ( %s , (/) , %s )" % (EVs, TUz)
    cz = Ctx(p, (c2.t, "z e. %s" % D2))
    jl = cz.st("syl", [cz.get("J e. _om"), p.st("kuomlw", [], "( J e. _om -> J e. LW )")], "J e. LW")
    tl = cz.st("syl2anc", [cz.get("z e. %s" % D2), cz.get("%s e. _om" % Fs("J")), p.st("ktulw", [], "( ( z e. %s /\\ %s e. _om ) -> ( z KTu %s ) e. LW )" % (D2, Fs("J"), Fs("J")))], "( z KTu %s ) e. LW" % Fs("J"))
    opl = cz.st("syl3anc", [cz.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ"), jl, tl, p.st("gruop", [], "( ( LW e. Univ /\\ J e. LW /\\ ( z KTu %s ) e. LW ) -> %s e. LW )" % (Fs("J"), TUz))], "%s e. LW" % TUz)
    ifl = cz.st("ifcld", [cz.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), opl], "%s e. LW" % IFz)
    assert FC == "( z e. %s |-> %s )" % (D2, IFz)
    fcD = fd_of(p, c2, FC, "z", IFz, ifl)
    r0 = c2.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    e = kcunm_at(p, c2, Cs("J"), c2.get("%s e. KEx" % Cs("J")), NJ_, c2.get("%s e. _om" % NJ_), c2.get(KPS(Cs("J"), NJ_)), c2.get(NMS(Cs("J"), NJ_)), FC, fcD, R0, r0,
                 "s", c2.get("s e. %s" % D1), "T", c2.get("T e. %s" % D3), "U", c2.get("U e. %s" % D3), "Y", c2.get("Y e. ~P _om"), c2.get(AGR("T", "U")))
    bodyt = lambda t: "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , %s >. >. >. >. )" % (Cs("J"), NJ_, FC, R0, t)
    assert VCbody("D", "J", "T") == "( s e. %s |-> %s )" % (D1, bodyt("T"))
    m = p.st("mpteq2dva", [e], "( %s -> %s = %s )" % (c.H, VCbody("D", "J", "T"), VCbody("D", "J", "U")))
    c.st("eqtr4d", [c.st("eqtrd", [vb("T", sT), m], "%s = %s" % (VC("D", "J", "T"), VCbody("D", "J", "U"))), vb("U", sU)], KVCNM)
    p.done()


RTD = "( KRt ` D )"
NRD = vr_terms("D", "s", "T", "U")["NR"]
KVRNM_H = ((("D e. _V", "T e. _V"), ("U e. %s" % D3, "V e. %s" % D3)), (("Y e. ~P _om", AGR("U", "V")), ("%s e. KEx" % RTD, "%s e. _om" % NRD, KPS(RTD, NRD)), NMS(RTD, NRD)))
KVRNM = "%s = %s" % (VR("D", "T", "U"), VR("D", "T", "V"))


def gen_kvrnm():
    p = P("kvrnm", "The value of the recursor depends only on the values of the constants its type's binder domains mention.")
    c = Ctx(p, KVRNM_H)
    g = c.get
    sD, sT, sU, sV = g("D e. _V"), g("T e. _V"), g("U e. %s" % D3), g("V e. %s" % D3)
    vb = lambda u, ul: c.st("syl3anc", [sD, sT, c.st("elexd", [ul], "%s e. _V" % u), p.st("kvrval", [], "( ( D e. _V /\\ T e. _V /\\ %s e. _V ) -> %s = %s )" % (u, VR("D", "T", u), VRbody("D", "T", u)))],
                         "%s = %s" % (VR("D", "T", u), VRbody("D", "T", u)))
    c2 = Ctx(p, (c.t, "s e. %s" % D1))
    v = vr_terms("D", "s", "T", "U")
    GG = v["GG"]
    IFG = "if ( %s e. LW , %s , (/) )" % (GG, GG)
    cx = Ctx(p, (c2.t, "x' e. %s" % D2))
    cy = Ctx(p, (cx.t, "%s e. LW" % GG))
    cn = Ctx(p, (cx.t, "-. %s e. LW" % GG))
    ifl = p.st("ifclda", [cy.get("%s e. LW" % GG), cn.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( %s -> %s e. LW )" % (cx.H, IFG))
    assert v["FR"] == "( x' e. %s |-> %s )" % (D2, IFG)
    frD = fd_of(p, c2, v["FR"], "x'", IFG, ifl)
    r0 = c2.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    e = kcunm_at(p, c2, RTD, c2.get("%s e. KEx" % RTD), NRD, c2.get("%s e. _om" % NRD), c2.get(KPS(RTD, NRD)), c2.get(NMS(RTD, NRD)), v["FR"], frD, R0, r0,
                 "s", c2.get("s e. %s" % D1), "U", c2.get("U e. %s" % D3), "V", c2.get("V e. %s" % D3), "Y", c2.get("Y e. ~P _om"), c2.get(AGR("U", "V")))
    m = p.st("mpteq2dva", [e], "( %s -> %s = %s )" % (c.H, VRbody("D", "T", "U"), VRbody("D", "T", "V")))
    c.st("eqtr4d", [c.st("eqtrd", [vb("U", sU), m], "%s = %s" % (VR("D", "T", "U"), VRbody("D", "T", "V"))), vb("V", sV)], KVRNM)
    p.done()


if __name__ == "__main__":
    gen_kcunm()
    gen_kvcnm()
    gen_kvrnm()
    open("k20a.msrc", "w").write("\n".join(kh.L) + "\n")
