#!/usr/bin/env python3
"""Step 4b, recursor (k25, third part): eta for the iterated lambdas of the
model ( kcueta ): a value of a product over ` N ` binders is the iterated
lambda of its applications ( ` KAw ` ) to the valuations reached.
Helpers: ` kimalw ` (images stay in ` LW ` ), ` kfalw ` (the body is a
function into ` LW ` ).  Writes k25c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, KPS, up, W
from k13c import ral_intro, rsp_at
from k15d import KIg
from k25b import CU, XT, cu0, AG, KCUEXT_C, BODY as XBODY, CTX as XCTX
from k24n import xtsh2 as _xtsh2_unused


def xtsh2(p, c, E, El, R, Rl, N, Nl, kpsl, T, Tl, u, ul, kv="k"):
    """( H -> ( u e. D2 /\\ A. t e. _om ( u ` ( N +o t ) ) = ( R ` t ) ) ) from kxtsh (bound names e, r, q, t)"""
    from k24a import KXT
    CTXs = "( S e. %s /\\ %s e. %s )" % (D1, T, D3)
    concl = lambda e, r: "A. q e. %s ( q e. %s /\\ A. t e. _om ( q ` ( %s +o t ) ) = ( %s ` t ) )" % (KXT(e, N, "S", r, T), D2, N, r)
    body = lambda e, r: "( %s -> %s )" % (KPS(e, N, kv), concl(e, r))
    k = p.st("kxtsh", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (N, CTXs, D2, body("e", "r")))
    ctx = c.st("jca", [c.get("S e. %s" % D1), Tl], CTXs)
    allr = c.st("sylc", [Nl, ctx, k], "A. e e. KEx A. r e. %s %s" % (D2, body("e", "r")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (E, body("e", "r"), body(E, "r"))),
                          p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R, body(E, "r"), body(E, R)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (E, R, D2, D2, body("e", "r"), body(E, R)))
    b = c.st("sylc", [c.st("jca", [El, Rl], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2)), allr, r2s], body(E, R))
    cc = c.st("mpd", [kpsl, b], concl(E, R))
    return rsp_at(p, c, "q", u, KXT(E, N, "S", R, T), lambda q: "( %s e. %s /\\ A. t e. _om ( %s ` ( %s +o t ) ) = ( %s ` t ) )" % (q, D2, q, N, R), cc, ul)

FA = lambda x, n: "( h e. %s |-> ( KAw ` <. %s , <. %s , h >. >. ) )" % (D2, x, n)
KI_ = lambda e, r: KIg(e, r, "T")
EBODY = lambda e, r, n: "( %s -> A. t e. ( %s i^i LW ) %s = t )" % (KPS(e, n), KI_(e, r), CU(e, n, FA("t", n), r))
CTXe_t = ("S e. %s" % D1, "T e. %s" % D3)
CTXe = tstr(CTXe_t)
PHe = lambda n: "( %s -> A. e e. KEx A. r e. %s %s )" % (CTXe, D2, EBODY("e", "r", n))
KCUETA_C = "( N e. _om -> %s )" % PHe("N")


def gen_kimalw():
    p = P("kimalw", "An image of a set in ` LW ` is in ` LW ` .")
    c = Ctx(p, "X e. LW")
    xL = c.get("X e. LW")
    uL = c.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ")
    u1 = c.st("syl2anc", [uL, xL, p.st("gruuni", [], "( ( LW e. Univ /\\ X e. LW ) -> U. X e. LW )")], "U. X e. LW")
    u2 = c.st("syl2anc", [uL, u1, p.st("gruuni", [], "( ( LW e. Univ /\\ U. X e. LW ) -> U. U. X e. LW )")], "U. U. X e. LW")
    ss = p.st("sstri", [p.st("sstri", [p.st("imassrn", [], "( X \" A ) C_ ran X"), p.st("ssun2", [], "ran X C_ ( dom X u. ran X )")], "( X \" A ) C_ ( dom X u. ran X )"),
                        p.st("dmrnssfld", [], "( dom X u. ran X ) C_ U. U. X")], "( X \" A ) C_ U. U. X")
    c.st("syl3anc", [uL, u2, c.st("a1i", [ss], "( X \" A ) C_ U. U. X"), p.st("gruss", [], "( ( LW e. Univ /\\ U. U. X e. LW /\\ ( X \" A ) C_ U. U. X ) -> ( X \" A ) e. LW )")], "( X \" A ) e. LW")
    p.done()


def gen_kfalw():
    p = P("kfalw", "Applying a set in ` LW ` to the first ` N ` values of valuations is a function into ` LW ` .")
    c = Ctx(p, ("X e. LW", "N e. _om"))
    c2 = Ctx(p, (c.t, "h e. %s" % D2))
    v = c2.st("syl3anc", [up(p, c.get("N e. _om"), "N e. _om", [c.H, c2.H]), c2.get("h e. %s" % D2), up(p, c.get("X e. LW"), "X e. LW", [c.H, c2.H]),
                          p.st("kawlw", [], "( ( N e. _om /\\ h e. %s /\\ X e. LW ) -> ( KAw ` <. X , <. N , h >. >. ) e. LW )" % D2)], "( KAw ` <. X , <. N , h >. >. ) e. LW")
    F = FA("X", "N")
    ff = p.st("fmptd", [v, p.st("eqid", [], "%s = %s" % (F, F))], "( %s -> %s : %s --> LW )" % (c.H, F, D2))
    m = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2), p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, F, FD, F, D2))],
             "( %s e. %s <-> %s : %s --> LW )" % (F, FD, F, D2))
    c.st("sylibr", [ff, m], "%s e. %s" % (F, FD))
    p.done()


def gen_kcueta():
    p = P("kcueta", "A value of a product over ` N ` binders is the iterated lambda of its applications to the valuations reached.")
    # base
    cb1 = Ctx(p, ((CTXe_t, ("e e. KEx", "r e. %s" % D2)), KPS("e", "(/)")))

    def pb(cb):
        rl = up(p, cb1.get("r e. %s" % D2), "r e. %s" % D2, [cb1.H, cb.H])
        gL = cb.st("elin2d", [cb.get("g e. ( %s i^i LW )" % KI_("e", "r"))], "g e. LW")
        f0D = cb.st("syl2anc", [gL, cb.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("kfalw", [], "( ( g e. LW /\\ (/) e. _om ) -> %s e. %s )" % (FA("g", "(/)"), FD))], "%s e. %s" % (FA("g", "(/)"), FD))
        f0, _ = cu0(p, cb, FA("g", "(/)"), f0D, rl)
        KA0 = "( KAw ` <. g , <. (/) , r >. >. )"
        fv = cb.st("syl", [rl, p.st("fvmpt", [p.st("!cong", [], "( h = r -> ( KAw ` <. g , <. (/) , h >. >. ) = %s )" % KA0), p.st("eqid", [], "%s = %s" % (FA("g", "(/)"), FA("g", "(/)"))), p.st("fvex", [], "%s e. _V" % KA0)],
                                       "( r e. %s -> ( %s ` r ) = %s )" % (D2, FA("g", "(/)"), KA0))], "( %s ` r ) = %s" % (FA("g", "(/)"), KA0))
        k0 = cb.st("syl2anc", [cb.st("elexd", [gL], "g e. _V"), rl, p.st("kaw0", [], "( ( g e. _V /\\ r e. %s ) -> %s = g )" % (D2, KA0))], "%s = g" % KA0)
        return cb.st("eqtrd", [cb.st("eqtrd", [f0, fv], "%s = %s" % (CU("e", "(/)", FA("g", "(/)"), "r"), KA0)), k0], "%s = g" % CU("e", "(/)", FA("g", "(/)"), "r"))
    bal = ral_intro(p, cb1, "t", "g", "( %s i^i LW )" % KI_("e", "r"), lambda t: "%s = %s" % (CU("e", "(/)", FA(t, "(/)"), "r"), t), pb)
    b1 = p.st("ex", [bal], "( %s -> %s )" % (tstr((CTXe_t, ("e e. KEx", "r e. %s" % D2))), EBODY("e", "r", "(/)")))
    b2 = p.st("ralrimivva", [b1], "( %s -> A. e e. KEx A. r e. %s %s )" % (CTXe, D2, EBODY("e", "r", "(/)")))
    # step
    cs = Ctx(p, (("d e. _om", PHe("d")), CTXe_t))
    nO = cs.get("d e. _om")
    ih = cs.st("mpd", [cs.get(CTXe), cs.get(PHe("d"))], "A. e e. KEx A. r e. %s %s" % (D2, EBODY("e", "r", "d")))
    A1, B1 = "( 1st ` ( 2nd ` a ) )", "( 2nd ` ( 2nd ` a ) )"
    X5 = "<. 5o , <. %s , %s >. >." % (A1, B1)
    fva, fvb = p.st("fvex", [], "%s e. _V" % A1), p.st("fvex", [], "%s e. _V" % B1)
    c2 = Ctx(p, (cs.t, "a e. KEx"))
    c3 = Ctx(p, (c2.t, "b e. %s" % D2))
    c4 = Ctx(p, (c3.t, KPS("a", "suc d")))
    ch4 = [cs.H, c2.H, c3.H, c4.H]
    L4 = lambda lab, st: up(p, lab, st, ch4)
    aK, bD, kp = up(p, c2.get("a e. KEx"), "a e. KEx", [c2.H, c3.H, c4.H]), up(p, c3.get("b e. %s" % D2), "b e. %s" % D2, [c3.H, c4.H]), c4.get(KPS("a", "suc d"))
    n4 = L4(nO, "d e. _om")
    sS4, sT4 = L4(cs.get("S e. %s" % D1), "S e. %s" % D1), L4(cs.get("T e. %s" % D3), "T e. %s" % D3)
    z0 = c4.st("syl", [c4.st("syl", [n4, p.st("nnord", [], "( d e. _om -> Ord d )")], "Ord d"), p.st("0elsuc", [], "( Ord d -> (/) e. suc d )")], "(/) e. suc d")
    t0 = rsp_at(p, c4, "k", "(/)", "suc d", lambda k: "( 1st ` ( ( KBd ` a ) ` %s ) ) = 5o" % k, kp, z0)
    b0 = c4.st("syl", [aK, p.st("kbd0", [], "( a e. KEx -> ( ( KBd ` a ) ` (/) ) = a )")], "( ( KBd ` a ) ` (/) ) = a")
    tg = c4.st("eqtr3d", [c4.st("fveq2d", [b0], "( 1st ` ( ( KBd ` a ) ` (/) ) ) = ( 1st ` a )"), t0], "( 1st ` a ) = 5o")
    k5 = c4.st("sylc", [aK, tg, p.st("kex5", [], "( a e. KEx -> ( ( 1st ` a ) = 5o -> ( a = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (X5, A1, B1))],
               "( a = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (X5, A1, B1))
    ae = c4.st("simpld", [k5], "a = %s" % X5)
    bK = c4.st("simprrd", [k5], "%s e. KEx" % B1)

    def pw(c5):
        wn = c5.get("w e. d")
        nd = up(p, n4, "d e. _om", [c4.H, c5.H])
        on = c5.st("syl", [nd, p.st("nnord", [], "( d e. _om -> Ord d )")], "Ord d")
        sw = c5.st("mpbid", [wn, c5.st("syl", [on, p.st("ordsucelsuc", [], "( Ord d -> ( w e. d <-> suc w e. suc d ) )")], "( w e. d <-> suc w e. suc d )")], "suc w e. suc d")
        tw = rsp_at(p, c5, "k", "suc w", "suc d", lambda k: "( 1st ` ( ( KBd ` a ) ` %s ) ) = 5o" % k, up(p, kp, KPS("a", "suc d"), [c4.H, c5.H]), sw)
        wo = c5.st("syl2anc", [wn, nd, p.st("elnn", [], "( ( w e. d /\\ d e. _om ) -> w e. _om )")], "w e. _om")
        bs = c5.st("syl", [wo, p.st("kbdsuc", [fva, fvb], "( w e. _om -> ( ( KBd ` %s ) ` suc w ) = ( ( KBd ` %s ) ` w ) )" % (X5, B1))], "( ( KBd ` %s ) ` suc w ) = ( ( KBd ` %s ) ` w )" % (X5, B1))
        ba = c5.st("syl", [up(p, ae, "a = %s" % X5, [c4.H, c5.H]), p.st("!cong", [], "( a = %s -> ( ( KBd ` a ) ` suc w ) = ( ( KBd ` %s ) ` suc w ) )" % (X5, X5))], "( ( KBd ` a ) ` suc w ) = ( ( KBd ` %s ) ` suc w )" % X5)
        be = c5.st("eqtrd", [ba, bs], "( ( KBd ` a ) ` suc w ) = ( ( KBd ` %s ) ` w )" % B1)
        return c5.st("eqtr3d", [c5.st("fveq2d", [be], "( 1st ` ( ( KBd ` a ) ` suc w ) ) = ( 1st ` ( ( KBd ` %s ) ` w ) )" % B1), tw], "( 1st ` ( ( KBd ` %s ) ` w ) ) = 5o" % B1)
    kpb = ral_intro(p, c4, "k", "w", "d", lambda k: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (B1, k), pw)
    SRT = "( S e. %s /\\ b e. %s /\\ T e. %s )" % (D1, D2, D3)
    srt = c4.st("3jca", [sS4, bD, sT4], SRT)
    DOM = "( %s i^i LW )" % KI_(A1, "b")
    KIB = lambda r: KI_(B1, r)
    PI = "PiL y e. %s %s" % (DOM, KIB("( b KCons y )"))
    ki1 = c4.st("syl", [srt, p.st("kift", [fva, fvb], "( %s -> %s = %s )" % (SRT, KI_(X5, "b"), PI))], "%s = %s" % (KI_(X5, "b"), PI))
    ki0 = c4.st("syl", [ae, p.st("!cong", [], "( a = %s -> %s = %s )" % (X5, KI_("a", "b"), KI_(X5, "b")))], "%s = %s" % (KI_("a", "b"), KI_(X5, "b")))
    kie = c4.st("eqtrd", [ki0, ki1], "%s = %s" % (KI_("a", "b"), PI))
    sd = c4.st("syl", [n4, p.st("peano2", [], "( d e. _om -> suc d e. _om )")], "suc d e. _om")

    def pg(c5):
        ch5 = ch4 + [c5.H]
        L5 = lambda lab, st: up(p, lab, st, [c4.H, c5.H])
        gI = c5.get("g e. ( %s i^i LW )" % KI_("a", "b"))
        gL = c5.st("elin2d", [gI], "g e. LW")
        gP = c5.st("eleqtrd", [c5.st("elin1d", [gI], "g e. %s" % KI_("a", "b")), L5(kie, "%s = %s" % (KI_("a", "b"), PI))], "g e. %s" % PI)
        FG = FA("g", "suc d")
        fgD = c5.st("syl2anc", [gL, L5(sd, "suc d e. _om"), p.st("kfalw", [], "( ( g e. LW /\\ suc d e. _om ) -> %s e. %s )" % (FG, FD))], "%s e. %s" % (FG, FD))
        LAM = "LamL y e. %s %s" % (DOM, CU(B1, "d", FG, "( b KCons y )"))
        srt5 = L5(srt, SRT)
        k = c5.st("syl", [c5.st("jca", [L5(n4, "d e. _om"), c5.st("jca", [srt5, fgD], "( %s /\\ %s e. %s )" % (SRT, FG, FD))], "( d e. _om /\\ ( %s /\\ %s e. %s ) )" % (SRT, FG, FD)),
                          p.st("kcusuc", [fva, fvb], "( ( d e. _om /\\ ( %s /\\ %s e. %s ) ) -> %s = %s )" % (SRT, FG, FD, CU(X5, "suc d", FG, "b"), LAM))], "%s = %s" % (CU(X5, "suc d", FG, "b"), LAM))
        e0 = c5.st("syl", [L5(ae, "a = %s" % X5), p.st("!cong", [], "( a = %s -> %s = %s )" % (X5, CU("a", "suc d", FG, "b"), CU(X5, "suc d", FG, "b")))], "%s = %s" % (CU("a", "suc d", FG, "b"), CU(X5, "suc d", FG, "b")))
        cue = c5.st("eqtrd", [e0, k], "%s = %s" % (CU("a", "suc d", FG, "b"), LAM))

        def pc(c6):
            ch6 = ch5 + [c6.H]
            L6 = lambda lab, st: up(p, lab, st, [c4.H, c5.H, c6.H])
            cD = c6.get("c e. %s" % DOM)
            cL = c6.st("elin2d", [cD], "c e. LW")
            RK = "( b KCons c )"
            rk = c6.st("syl2anc", [L6(bD, "b e. %s" % D2), cL, p.st("kconscl", [], "( ( b e. %s /\\ c e. LW ) -> %s e. %s )" % (D2, RK, D2))], "%s e. %s" % (RK, D2))
            GC = "( g \" { c } )"
            gc = c6.st("syl2anc", [up(p, gP, "g e. %s" % PI, [c5.H, c6.H]), cD, p.st("pilapp", [p.st("!cong", [], "( y = c -> %s = %s )" % (KIB("( b KCons y )"), KIB(RK)))],
                                                                                          "( ( g e. %s /\\ c e. %s ) -> %s e. %s )" % (PI, DOM, GC, KIB(RK)))], "%s e. %s" % (GC, KIB(RK)))
            gcL = c6.st("syl", [up(p, gL, "g e. LW", [c5.H, c6.H]), p.st("kimalw", [], "( g e. LW -> %s e. LW )" % GC)], "%s e. LW" % GC)
            gcI = c6.st("elind", [gc, gcL], "%s e. ( %s i^i LW )" % (GC, KIB(RK)))
            FC_ = FA(GC, "d")
            fcD = c6.st("syl2anc", [gcL, L6(n4, "d e. _om"), p.st("kfalw", [], "( ( %s e. LW /\\ d e. _om ) -> %s e. %s )" % (GC, FC_, FD))], "%s e. %s" % (FC_, FD))
            # agreement on the valuations reached
            def px(c7):
                xX = c7.get("x e. %s" % XT(B1, "d", RK))
                sh = xtsh2(p, c7, B1, up(p, bK, "%s e. KEx" % B1, [c4.H, c5.H, c6.H, c7.H]), RK, up(p, rk, "%s e. %s" % (RK, D2), [c6.H, c7.H]), "d", up(p, n4, "d e. _om", [c4.H, c5.H, c6.H, c7.H]),
                           up(p, kpb, KPS(B1, "d"), [c4.H, c5.H, c6.H, c7.H]), "T", up(p, sT4, "T e. %s" % D3, [c4.H, c5.H, c6.H, c7.H]), "x", xX)
                xD = c7.st("simpld", [sh], "x e. %s" % D2)
                x0 = rsp_at(p, c7, "t", "(/)", "_om", lambda t: "( x ` ( d +o %s ) ) = ( %s ` %s )" % (t, RK, t), c7.st("simprd", [sh], "A. t e. _om ( x ` ( d +o t ) ) = ( %s ` t )" % RK),
                            c7.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"))
                d0 = c7.st("syl", [up(p, n4, "d e. _om", [c4.H, c5.H, c6.H, c7.H]), p.st("nna0", [], "( d e. _om -> ( d +o (/) ) = d )")], "( d +o (/) ) = d")
                cv0 = c7.st("syl2anc", [up(p, bD, "b e. %s" % D2, [c4.H, c5.H, c6.H, c7.H]), up(p, cL, "c e. LW", [c6.H, c7.H]), p.st("kconsv0", [], "( ( b e. %s /\\ c e. LW ) -> ( %s ` (/) ) = c )" % (D2, RK))], "( %s ` (/) ) = c" % RK)
                xd = c7.st("eqtrd", [c7.st("eqtr3d", [c7.st("fveq2d", [d0], "( x ` ( d +o (/) ) ) = ( x ` d )"), x0], "( x ` d ) = ( %s ` (/) )" % RK), cv0], "( x ` d ) = c")
                KAS = "( KAw ` <. g , <. suc d , x >. >. )"
                KAD = "( KAw ` <. %s , <. d , x >. >. )" % GC
                f1 = c7.st("syl", [xD, p.st("fvmpt", [p.st("!cong", [], "( h = x -> ( KAw ` <. g , <. suc d , h >. >. ) = %s )" % KAS), p.st("eqid", [], "%s = %s" % (FG, FG)), p.st("fvex", [], "%s e. _V" % KAS)],
                                                "( x e. %s -> ( %s ` x ) = %s )" % (D2, FG, KAS))], "( %s ` x ) = %s" % (FG, KAS))
                f2 = c7.st("syl", [xD, p.st("fvmpt", [p.st("!cong", [], "( h = x -> ( KAw ` <. %s , <. d , h >. >. ) = %s )" % (GC, KAD)), p.st("eqid", [], "%s = %s" % (FC_, FC_)), p.st("fvex", [], "%s e. _V" % KAD)],
                                                "( x e. %s -> ( %s ` x ) = %s )" % (D2, FC_, KAD))], "( %s ` x ) = %s" % (FC_, KAD))
                ks = c7.st("syl3anc", [c7.st("elexd", [up(p, gL, "g e. LW", [c5.H, c6.H, c7.H])], "g e. _V"), up(p, n4, "d e. _om", [c4.H, c5.H, c6.H, c7.H]), xD,
                                       p.st("kawsuc", [], "( ( g e. _V /\\ d e. _om /\\ x e. %s ) -> %s = ( KAw ` <. ( g \" { ( x ` d ) } ) , <. d , x >. >. ) )" % (D2, KAS))],
                           "%s = ( KAw ` <. ( g \" { ( x ` d ) } ) , <. d , x >. >. )" % KAS)
                kd = c7.st("syl", [xd, p.st("!cong", [], "( ( x ` d ) = c -> ( KAw ` <. ( g \" { ( x ` d ) } ) , <. d , x >. >. ) = %s )" % KAD)], "( KAw ` <. ( g \" { ( x ` d ) } ) , <. d , x >. >. ) = %s" % KAD)
                return c7.st("eqtr4d", [c7.st("eqtrd", [c7.st("eqtrd", [f1, ks], "( %s ` x ) = ( KAw ` <. ( g \" { ( x ` d ) } ) , <. d , x >. >. )" % FG), kd], "( %s ` x ) = %s" % (FG, KAD)), f2],
                               "( %s ` x ) = ( %s ` x )" % (FG, FC_))
            agl = ral_intro(p, c6, "q", "x", XT(B1, "d", RK), lambda q: "( %s ` %s ) = ( %s ` %s )" % (FG, q, FC_, q), px)
            # kcuext at B1 , b KCons c
            m = {"F": FG, "G": FC_}
            from kasm import tsub
            XB = lambda e, r: tsub(XBODY(e, r, "d"), m)
            ke = p.st("kcuext", [], "( d e. _om -> ( ( ( S e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) ) -> A. e e. KEx A. r e. %s %s ) )" % (D1, D3, FG, FD, FC_, FD, D2, XB("e", "r")))
            ke1 = c6.st("sylc", [L6(n4, "d e. _om"), c6.st("jca", [c6.st("jca", [L6(sS4, "S e. %s" % D1), L6(sT4, "T e. %s" % D3)], "( S e. %s /\\ T e. %s )" % (D1, D3)),
                                                                     c6.st("jca", [up(p, fgD, "%s e. %s" % (FG, FD), [c5.H, c6.H]), fcD], "( %s e. %s /\\ %s e. %s )" % (FG, FD, FC_, FD))],
                                                         "( ( S e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) )" % (D1, D3, FG, FD, FC_, FD)), ke], "A. e e. KEx A. r e. %s %s" % (D2, XB("e", "r")))
            ke2 = c6.st("sylc", [c6.st("jca", [L6(bK, "%s e. KEx" % B1), rk], "( %s e. KEx /\\ %s e. %s )" % (B1, RK, D2)), ke1,
                                 p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (B1, XB("e", "r"), XB(B1, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (RK, XB(B1, "r"), XB(B1, RK)))],
                                      "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (B1, RK, D2, D2, XB("e", "r"), XB(B1, RK)))], XB(B1, RK))
            eq1 = c6.st("mpd", [c6.st("jca", [L6(kpb, KPS(B1, "d")), agl], "( %s /\\ %s )" % (KPS(B1, "d"), tsub(AG(B1, RK, "d"), m))), ke2], "%s = %s" % (CU(B1, "d", FG, RK), CU(B1, "d", FC_, RK)))
            # induction hypothesis at B1 , b KCons c
            ih6 = up(p, ih, "A. e e. KEx A. r e. %s %s" % (D2, EBODY("e", "r", "d")), [cs.H, c2.H, c3.H, c4.H, c5.H, c6.H])
            r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (B1, EBODY("e", "r", "d"), EBODY(B1, "r", "d"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (RK, EBODY(B1, "r", "d"), EBODY(B1, RK, "d")))],
                       "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (B1, RK, D2, D2, EBODY("e", "r", "d"), EBODY(B1, RK, "d")))
            ib = c6.st("sylc", [c6.st("jca", [L6(bK, "%s e. KEx" % B1), rk], "( %s e. KEx /\\ %s e. %s )" % (B1, RK, D2)), ih6, r2], EBODY(B1, RK, "d"))
            ia = c6.st("mpd", [L6(kpb, KPS(B1, "d")), ib], "A. t e. ( %s i^i LW ) %s = t" % (KIB(RK), CU(B1, "d", FA("t", "d"), RK)))
            it = rsp_at(p, c6, "t", GC, "( %s i^i LW )" % KIB(RK), lambda t: "%s = %s" % (CU(B1, "d", FA(t, "d"), RK), t), ia, gcI)
            return c6.st("eqtrd", [eq1, it], "%s = %s" % (CU(B1, "d", FG, RK), GC))
        aly = ral_intro(p, c5, "y", "c", DOM, lambda y: "%s = ( g \" { %s } )" % (CU(B1, "d", FG, "( b KCons %s )" % y), y), pc)
        le = c5.st("syl", [aly, p.st("lamleq", [], "( A. y e. %s %s = ( g \" { y } ) -> %s = LamL y e. %s ( g \" { y } ) )" % (DOM, CU(B1, "d", FG, "( b KCons y )"), LAM, DOM))],
                   "%s = LamL y e. %s ( g \" { y } )" % (LAM, DOM))
        et0 = c5.st("syl", [gP, p.st("pileta", [], "( g e. %s -> LamL c e. %s ( g \" { c } ) = g )" % (PI, DOM))], "LamL c e. %s ( g \" { c } ) = g" % DOM)
        lcb = p.st("lamlcbv", [p.st("!cong", [], "( y = c -> ( g \" { y } ) = ( g \" { c } ) )")], "LamL y e. %s ( g \" { y } ) = LamL c e. %s ( g \" { c } )" % (DOM, DOM))
        et = c5.st("eqtrd", [c5.st("a1i", [lcb], "LamL y e. %s ( g \" { y } ) = LamL c e. %s ( g \" { c } )" % (DOM, DOM)), et0], "LamL y e. %s ( g \" { y } ) = g" % DOM)
        return c5.st("eqtrd", [c5.st("eqtrd", [cue, le], "%s = LamL y e. %s ( g \" { y } )" % (CU("a", "suc d", FG, "b"), DOM)), et], "%s = g" % CU("a", "suc d", FG, "b"))
    alt = ral_intro(p, c4, "t", "g", "( %s i^i LW )" % KI_("a", "b"), lambda t: "%s = %s" % (CU("a", "suc d", FA(t, "suc d"), "b"), t), pg)
    i1 = p.st("ex", [alt], "( %s -> %s )" % (c3.H, EBODY("a", "b", "suc d")))
    i2 = p.st("ralrimiva", [i1], "( %s -> A. b e. %s %s )" % (c2.H, D2, EBODY("a", "b", "suc d")))
    al = p.st("ralrimiva", [i2], "( %s -> A. a e. KEx A. b e. %s %s )" % (cs.H, D2, EBODY("a", "b", "suc d")))
    cv = p.st("cbvral2vw", [p.st("!cong", [], "( a = e -> ( %s <-> %s ) )" % (EBODY("a", "b", "suc d"), EBODY("e", "b", "suc d"))),
                            p.st("!cong", [], "( b = r -> ( %s <-> %s ) )" % (EBODY("e", "b", "suc d"), EBODY("e", "r", "suc d")))],
               "( A. a e. KEx A. b e. %s %s <-> A. e e. KEx A. r e. %s %s )" % (D2, EBODY("a", "b", "suc d"), D2, EBODY("e", "r", "suc d")))
    st = cs.st("sylib", [al, cv], "A. e e. KEx A. r e. %s %s" % (D2, EBODY("e", "r", "suc d")))
    s1 = p.st("ex", [st], "( ( d e. _om /\\ %s ) -> %s )" % (PHe("d"), PHe("suc d")))
    s2 = p.st("ex", [s1], "( d e. _om -> ( %s -> %s ) )" % (PHe("d"), PHe("suc d")))
    cg = lambda v: p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PHe("m"), PHe(v)))
    p.st("finds", [cg("(/)"), cg("d"), cg("suc d"), cg("N"), b2, s2], KCUETA_C)
    p.done()


if __name__ == "__main__":
    gen_kimalw()
    gen_kfalw()
    gen_kcueta()
    open("k25c.msrc", "w").write("\n".join(kh.L) + "\n")
    print("wrote k25c.msrc")
