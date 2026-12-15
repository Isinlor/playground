#!/usr/bin/env python3
"""Step 4b, recursor (k25, second part): the iterated lambda over ` N `
binders depends only on the body's values at the valuations reached
( kcuext ).  Writes k25b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, KPS, up, proj_rules, proj_rewrite, CD, WD, W
from k13c import ral_intro, rsp_at

CU = lambda e, n, F, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (e, n, F, r)
XT = lambda e, n, r: "( ( KXt ` %s ) ` <. %s , <. S , <. %s , T >. >. >. )" % (e, n, r)
AG = lambda e, r, n: "A. q e. %s ( F ` q ) = ( G ` q )" % XT(e, n, r)
BODY = lambda e, r, n: "( ( %s /\\ %s ) -> %s = %s )" % (KPS(e, n), AG(e, r, n), CU(e, n, "F", r), CU(e, n, "G", r))
CTX_t = (("S e. %s" % D1, "T e. %s" % D3), ("F e. %s" % FD, "G e. %s" % FD))
CTX = tstr(CTX_t)
PH = lambda n: "( %s -> A. e e. KEx A. r e. %s %s )" % (CTX, D2, BODY("e", "r", n))
KCUEXT_C = "( N e. _om -> %s )" % PH("N")


def cu0(p, c, Fv, Flab, rl):
    """( H -> CU(e, (/), Fv, r) = ( Fv ` r ) ) with e e. KEx in c"""
    sS, sT = c.get("S e. %s" % D1), c.get("T e. %s" % D3)
    WW = W("S", "r", "T")
    rt = c.st("opelxpd", [rl, sT], "<. r , T >. e. ( %s X. %s )" % (D2, D3))
    w1 = c.st("opelxpd", [sS, rt], "%s e. %s" % (WW, WD))
    X = "<. %s , %s >." % (Fv, WW)
    xin = c.st("opelxpd", [Flab, w1], "%s e. %s" % (X, CD))
    k0 = p.st("kcu0", [], "( ( %s e. %s /\\ e e. KEx ) -> ( ( KCu ` e ) ` <. (/) , %s >. ) = ( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) ) )" % (X, CD, X, X, X))
    cur = c.st("syl2anc", [xin, c.get("e e. KEx"), k0], "%s = ( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (CU("e", "(/)", Fv, "r"), X, X))
    e1 = c.st("syl2anc", [Flab, w1, p.st("op1stg", [], "( ( %s e. %s /\\ %s e. %s ) -> ( 1st ` %s ) = %s )" % (Fv, FD, WW, WD, X, Fv))], "( 1st ` %s ) = %s" % (X, Fv))
    e2 = c.st("syl2anc", [Flab, w1, p.st("op2ndg", [], "( ( %s e. %s /\\ %s e. %s ) -> ( 2nd ` %s ) = %s )" % (Fv, FD, WW, WD, X, WW))], "( 2nd ` %s ) = %s" % (X, WW))
    e3 = c.st("syl2anc", [sS, rt, p.st("op2ndg", [], "( ( S e. %s /\\ <. r , T >. e. ( %s X. %s ) ) -> ( 2nd ` %s ) = <. r , T >. )" % (D1, D2, D3, WW))], "( 2nd ` %s ) = <. r , T >." % WW)
    e4 = c.st("syl2anc", [rl, sT, p.st("op1stg", [], "( ( r e. %s /\\ T e. %s ) -> ( 1st ` <. r , T >. ) = r )" % (D2, D3))], "( 1st ` <. r , T >. ) = r")
    t0 = "( ( 1st ` %s ) ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (X, X)
    t1 = "( %s ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) )" % (Fv, X)
    t2 = "( %s ` ( 1st ` ( 2nd ` %s ) ) )" % (Fv, WW)
    t3 = "( %s ` ( 1st ` <. r , T >. ) )" % Fv
    t4 = "( %s ` r )" % Fv
    a1 = c.st("syl", [e1, p.st("!cong", [], "( ( 1st ` %s ) = %s -> %s = %s )" % (X, Fv, t0, t1))], "%s = %s" % (t0, t1))
    a2 = c.st("syl", [e2, p.st("!cong", [], "( ( 2nd ` %s ) = %s -> %s = %s )" % (X, WW, t1, t2))], "%s = %s" % (t1, t2))
    a3 = c.st("syl", [e3, p.st("!cong", [], "( ( 2nd ` %s ) = <. r , T >. -> %s = %s )" % (WW, t2, t3))], "%s = %s" % (t2, t3))
    a4 = c.st("syl", [e4, p.st("!cong", [], "( ( 1st ` <. r , T >. ) = r -> %s = %s )" % (t3, t4))], "%s = %s" % (t3, t4))
    out = cur
    for lab, rhs in [(a1, t1), (a2, t2), (a3, t3), (a4, t4)]:
        out = c.st("eqtrd", [out, lab], "%s = %s" % (CU("e", "(/)", Fv, "r"), rhs))
    return out, w1


def gen_kcuext():
    p = P("kcuext", "The iterated lambda of the model over ` N ` binders depends only on its body's values at the valuations reached.")
    # base
    cb = Ctx(p, (CTX_t, ("e e. KEx", "r e. %s" % D2), (KPS("e", "(/)"), AG("e", "r", "(/)"))))
    rl = cb.get("r e. %s" % D2)
    f0, w1 = cu0(p, cb, "F", cb.get("F e. %s" % FD), rl)
    g0, _ = cu0(p, cb, "G", cb.get("G e. %s" % FD), rl)
    x0 = p.st("kxt0", [], "( ( %s e. %s /\\ e e. KEx ) -> ( ( KXt ` e ) ` <. (/) , %s >. ) = { ( 1st ` ( 2nd ` %s ) ) } )" % (W("S", "r", "T"), WD, W("S", "r", "T"), W("S", "r", "T")))
    xc = cb.st("syl2anc", [w1, cb.get("e e. KEx"), x0], "%s = { ( 1st ` ( 2nd ` %s ) ) }" % (XT("e", "(/)", "r"), W("S", "r", "T")))
    WW = W("S", "r", "T")
    e2 = cb.st("syl2anc", [cb.get("S e. %s" % D1), cb.st("opelxpd", [rl, cb.get("T e. %s" % D3)], "<. r , T >. e. ( %s X. %s )" % (D2, D3)),
                           p.st("op2ndg", [], "( ( S e. %s /\\ <. r , T >. e. ( %s X. %s ) ) -> ( 2nd ` %s ) = <. r , T >. )" % (D1, D2, D3, WW))], "( 2nd ` %s ) = <. r , T >." % WW)
    e4 = cb.st("syl2anc", [rl, cb.get("T e. %s" % D3), p.st("op1stg", [], "( ( r e. %s /\\ T e. %s ) -> ( 1st ` <. r , T >. ) = r )" % (D2, D3))], "( 1st ` <. r , T >. ) = r")
    s1 = cb.st("syl", [e2, p.st("!cong", [], "( ( 2nd ` %s ) = <. r , T >. -> { ( 1st ` ( 2nd ` %s ) ) } = { ( 1st ` <. r , T >. ) } )" % (WW, WW))], "{ ( 1st ` ( 2nd ` %s ) ) } = { ( 1st ` <. r , T >. ) }" % WW)
    s2 = cb.st("syl", [e4, p.st("!cong", [], "( ( 1st ` <. r , T >. ) = r -> { ( 1st ` <. r , T >. ) } = { r } )")], "{ ( 1st ` <. r , T >. ) } = { r }")
    xr = cb.st("eqtrd", [cb.st("eqtrd", [xc, s1], "%s = { ( 1st ` <. r , T >. ) }" % XT("e", "(/)", "r")), s2], "%s = { r }" % XT("e", "(/)", "r"))
    rin = cb.st("eleqtrrd", [cb.st("a1i", [p.st("snid", [p.st("vex", [], "r e. _V")], "r e. { r }")], "r e. { r }"), xr], "r e. %s" % XT("e", "(/)", "r"))
    fr = rsp_at(p, cb, "q", "r", XT("e", "(/)", "r"), lambda q: "( F ` %s ) = ( G ` %s )" % (q, q), cb.get(AG("e", "r", "(/)")), rin)
    base = cb.st("eqtr4d", [cb.st("eqtrd", [f0, fr], "%s = ( G ` r )" % CU("e", "(/)", "F", "r")), g0], "%s = %s" % (CU("e", "(/)", "F", "r"), CU("e", "(/)", "G", "r")))
    H0 = tstr((CTX_t, ("e e. KEx", "r e. %s" % D2)))
    b1 = p.st("3expia", [base], "( %s -> %s )" % (H0, BODY("e", "r", "(/)")))
    b2 = p.st("ralrimivva", [b1], "( %s -> A. e e. KEx A. r e. %s %s )" % (CTX, D2, BODY("e", "r", "(/)")))
    # step
    cs = Ctx(p, (("n e. _om", PH("n")), CTX_t))
    ch = [cs.H]
    nO, ih0 = cs.get("n e. _om"), cs.get(PH("n"))
    ih = cs.st("mpd", [cs.get(CTX), ih0], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r", "n")))
    A1, B1 = "( 1st ` ( 2nd ` a ) )", "( 2nd ` ( 2nd ` a ) )"
    X5 = "<. 5o , <. %s , %s >. >." % (A1, B1)

    def pa(c2):
        c3 = Ctx(p, (c2.t, "b e. %s" % D2))
        c4 = Ctx(p, (c3.t, (KPS("a", "suc n"), AG("a", "b", "suc n"))))
        ch4 = [cs.H, c2.H, c3.H, c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        aK, bD = up(p, c2.get("a e. KEx"), "a e. KEx", [c2.H, c3.H, c4.H]), up(p, c3.get("b e. %s" % D2), "b e. %s" % D2, [c3.H, c4.H])
        kp, ag = c4.get(KPS("a", "suc n")), c4.get(AG("a", "b", "suc n"))
        n4 = L4(nO, "n e. _om")
        sS4, sT4, sF4, sG4 = L4(cs.get("S e. %s" % D1), "S e. %s" % D1), L4(cs.get("T e. %s" % D3), "T e. %s" % D3), L4(cs.get("F e. %s" % FD), "F e. %s" % FD), L4(cs.get("G e. %s" % FD), "G e. %s" % FD)
        z0 = c4.st("syl", [c4.st("syl", [n4, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n"), p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
        t0 = rsp_at(p, c4, "k", "(/)", "suc n", lambda k: "( 1st ` ( ( KBd ` a ) ` %s ) ) = 5o" % k, kp, z0)
        b0 = c4.st("syl", [aK, p.st("kbd0", [], "( a e. KEx -> ( ( KBd ` a ) ` (/) ) = a )")], "( ( KBd ` a ) ` (/) ) = a")
        tg = c4.st("eqtr3d", [c4.st("fveq2d", [b0], "( 1st ` ( ( KBd ` a ) ` (/) ) ) = ( 1st ` a )"), t0], "( 1st ` a ) = 5o")
        k5 = c4.st("sylc", [aK, tg, p.st("kex5", [], "( a e. KEx -> ( ( 1st ` a ) = 5o -> ( a = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (X5, A1, B1))],
                   "( a = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (X5, A1, B1))
        ae = c4.st("simpld", [k5], "a = %s" % X5)
        bK = c4.st("simprrd", [k5], "%s e. KEx" % B1)
        fva, fvb = p.st("fvex", [], "%s e. _V" % A1), p.st("fvex", [], "%s e. _V" % B1)
        # KPS ( B1 , n )
        def pw(c5):
            ch5 = ch4 + [c5.H]
            wn = c5.get("w e. n")
            on = c5.st("syl", [up(p, n4, "n e. _om", [c4.H, c5.H]), p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
            sw = c5.st("mpbid", [wn, c5.st("syl", [on, p.st("ordsucelsuc", [], "( Ord n -> ( w e. n <-> suc w e. suc n ) )")], "( w e. n <-> suc w e. suc n )")], "suc w e. suc n")
            tw = rsp_at(p, c5, "k", "suc w", "suc n", lambda k: "( 1st ` ( ( KBd ` a ) ` %s ) ) = 5o" % k, up(p, kp, KPS("a", "suc n"), [c4.H, c5.H]), sw)
            wo = c5.st("syl2anc", [wn, up(p, n4, "n e. _om", [c4.H, c5.H]), p.st("elnn", [], "( ( w e. n /\\ n e. _om ) -> w e. _om )")], "w e. _om")
            bs = c5.st("syl", [wo, p.st("kbdsuc", [fva, fvb], "( w e. _om -> ( ( KBd ` %s ) ` suc w ) = ( ( KBd ` %s ) ` w ) )" % (X5, B1))], "( ( KBd ` %s ) ` suc w ) = ( ( KBd ` %s ) ` w )" % (X5, B1))
            ba = c5.st("syl", [up(p, ae, "a = %s" % X5, [c4.H, c5.H]), p.st("!cong", [], "( a = %s -> ( ( KBd ` a ) ` suc w ) = ( ( KBd ` %s ) ` suc w ) )" % (X5, X5))],
                       "( ( KBd ` a ) ` suc w ) = ( ( KBd ` %s ) ` suc w )" % X5)
            be = c5.st("eqtrd", [ba, bs], "( ( KBd ` a ) ` suc w ) = ( ( KBd ` %s ) ` w )" % B1)
            return c5.st("eqtr3d", [c5.st("fveq2d", [be], "( 1st ` ( ( KBd ` a ) ` suc w ) ) = ( 1st ` ( ( KBd ` %s ) ` w ) )" % B1), tw], "( 1st ` ( ( KBd ` %s ) ` w ) ) = 5o" % B1)
        kpb = ral_intro(p, c4, "k", "w", "n", lambda k: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (B1, k), pw)
        # the iterated lambdas and reached valuations at a = X5
        SRT = "( S e. %s /\\ b e. %s /\\ T e. %s )" % (D1, D2, D3)
        srt = c4.st("3jca", [sS4, bD, sT4], SRT)
        DOM = "( ( ( KI ` %s ) ` <. S , <. b , T >. >. ) i^i LW )" % A1
        RK = "( b KCons y )"

        def cuX(Fv, Fl):
            LAM = "LamL y e. %s %s" % (DOM, CU(B1, "n", Fv, RK))
            k = c4.st("syl", [c4.st("jca", [n4, c4.st("jca", [srt, Fl], "( %s /\\ %s e. %s )" % (SRT, Fv, FD))], "( n e. _om /\\ ( %s /\\ %s e. %s ) )" % (SRT, Fv, FD)),
                              p.st("kcusuc", [fva, fvb], "( ( n e. _om /\\ ( %s /\\ %s e. %s ) ) -> %s = %s )" % (SRT, Fv, FD, CU(X5, "suc n", Fv, "b"), LAM))], "%s = %s" % (CU(X5, "suc n", Fv, "b"), LAM))
            e0 = c4.st("syl", [ae, p.st("!cong", [], "( a = %s -> %s = %s )" % (X5, CU("a", "suc n", Fv, "b"), CU(X5, "suc n", Fv, "b")))], "%s = %s" % (CU("a", "suc n", Fv, "b"), CU(X5, "suc n", Fv, "b")))
            return c4.st("eqtrd", [e0, k], "%s = %s" % (CU("a", "suc n", Fv, "b"), LAM)), LAM
        cf, LF = cuX("F", sF4)
        cg, LG = cuX("G", sG4)
        IU = "U_ y e. %s %s" % (DOM, XT(B1, "n", RK))
        xk = c4.st("syl", [c4.st("jca", [n4, srt], "( n e. _om /\\ %s )" % SRT),
                           p.st("kxtsuc", [fva, fvb], "( ( n e. _om /\\ %s ) -> %s = %s )" % (SRT, XT(X5, "suc n", "b"), IU))], "%s = %s" % (XT(X5, "suc n", "b"), IU))
        x0_ = c4.st("syl", [ae, p.st("!cong", [], "( a = %s -> %s = %s )" % (X5, XT("a", "suc n", "b"), XT(X5, "suc n", "b")))], "%s = %s" % (XT("a", "suc n", "b"), XT(X5, "suc n", "b")))
        xe = c4.st("eqtrd", [x0_, xk], "%s = %s" % (XT("a", "suc n", "b"), IU))

        def py(c6):
            ch6 = ch4 + [c6.H]
            yD = c6.get("y e. %s" % DOM)
            yL = c6.st("syl", [yD, p.st("elinel2", [], "( y e. %s -> y e. LW )" % DOM)], "y e. LW")
            rk = c6.st("syl2anc", [up(p, bD, "b e. %s" % D2, [c4.H, c6.H]), yL, p.st("kconscl", [], "( ( b e. %s /\\ y e. LW ) -> %s e. %s )" % (D2, RK, D2))], "%s e. %s" % (RK, D2))

            def pq(c7):
                qX = c7.get("x e. %s" % XT(B1, "n", RK))
                ss = c7.st("syl", [up(p, yD, "y e. %s" % DOM, [c6.H, c7.H]), p.st("ssiun2", [], "( y e. %s -> %s C_ %s )" % (DOM, XT(B1, "n", RK), IU))], "%s C_ %s" % (XT(B1, "n", RK), IU))
                q1 = c7.st("eleqtrrd", [c7.st("sseldd", [ss, qX], "x e. %s" % IU), up(p, xe, "%s = %s" % (XT("a", "suc n", "b"), IU), [c4.H, c6.H, c7.H])], "x e. %s" % XT("a", "suc n", "b"))
                return rsp_at(p, c7, "q", "x", XT("a", "suc n", "b"), lambda q: "( F ` %s ) = ( G ` %s )" % (q, q), up(p, ag, AG("a", "b", "suc n"), [c4.H, c6.H, c7.H]), q1)
            agB = ral_intro(p, c6, "q", "x", XT(B1, "n", RK), lambda q: "( F ` %s ) = ( G ` %s )" % (q, q), pq)
            ih6 = up(p, ih, "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r", "n")), [cs.H, c2.H, c3.H, c4.H, c6.H])
            r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (B1, BODY("e", "r", "n"), BODY(B1, "r", "n"))),
                                 p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (RK, BODY(B1, "r", "n"), BODY(B1, RK, "n")))],
                       "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (B1, RK, D2, D2, BODY("e", "r", "n"), BODY(B1, RK, "n")))
            bd = c6.st("sylc", [c6.st("jca", [up(p, bK, "%s e. KEx" % B1, [c4.H, c6.H]), rk], "( %s e. KEx /\\ %s e. %s )" % (B1, RK, D2)), ih6, r2], BODY(B1, RK, "n"))
            return c6.st("mpd", [c6.st("jca", [up(p, kpb, KPS(B1, "n"), [c4.H, c6.H]), agB], "( %s /\\ %s )" % (KPS(B1, "n"), AG(B1, RK, "n"))), bd],
                         "%s = %s" % (CU(B1, "n", "F", RK), CU(B1, "n", "G", RK)))
        aly = ral_intro(p, c4, "y", "y", DOM, lambda y: "%s = %s" % (CU(B1, "n", "F", "( b KCons %s )" % y), CU(B1, "n", "G", "( b KCons %s )" % y)), py)
        le = c4.st("syl", [aly, p.st("lamleq", [], "( A. y e. %s %s = %s -> %s = %s )" % (DOM, CU(B1, "n", "F", RK), CU(B1, "n", "G", RK), LF, LG))], "%s = %s" % (LF, LG))
        fin = c4.st("eqtr4d", [c4.st("eqtrd", [cf, le], "%s = %s" % (CU("a", "suc n", "F", "b"), LG)), cg], "%s = %s" % (CU("a", "suc n", "F", "b"), CU("a", "suc n", "G", "b")))
        return p.st("ex", [fin], "( %s -> %s )" % (c3.H, BODY("a", "b", "suc n")))

    c2 = Ctx(p, (cs.t, "a e. KEx"))
    i1 = pa(c2)
    i2 = p.st("ralrimiva", [i1], "( %s -> A. b e. %s %s )" % (c2.H, D2, BODY("a", "b", "suc n")))
    al = p.st("ralrimiva", [i2], "( %s -> A. a e. KEx A. b e. %s %s )" % (cs.H, D2, BODY("a", "b", "suc n")))
    cv = p.st("cbvral2vw", [p.st("!cong", [], "( a = e -> ( %s <-> %s ) )" % (BODY("a", "b", "suc n"), BODY("e", "b", "suc n"))),
                            p.st("!cong", [], "( b = r -> ( %s <-> %s ) )" % (BODY("e", "b", "suc n"), BODY("e", "r", "suc n")))],
               "( A. a e. KEx A. b e. %s %s <-> A. e e. KEx A. r e. %s %s )" % (D2, BODY("a", "b", "suc n"), D2, BODY("e", "r", "suc n")))
    st = cs.st("sylib", [al, cv], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r", "suc n")))
    s1 = p.st("ex", [st], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s2 = p.st("ex", [s1], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    cg = lambda v: p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v)))
    p.st("finds", [cg("(/)"), cg("n"), cg("suc n"), cg("N"), b2, s2], KCUEXT_C)
    p.done()


if __name__ == "__main__":
    gen_kcuext()
    open("k25b.msrc", "w").write("\n".join(kh.L) + "\n")
    print("wrote k25b.msrc")
