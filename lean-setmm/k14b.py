#!/usr/bin/env python3
"""Step 4a (k14, telescope facts): applications as expressions ( kex3 ),
the reached valuations through ` k + 1 ` binders as those through ` k `
extended by a value of the last domain ( kxtsnoc ), satisfaction of the
binder context by reached valuations ( kxtsat ), and the value of an
application spine as the iterated application of its head ( kisp ).
Writes k14b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import (D1, D2, D3, WD, FD, W, KI, KPS, trep, rw, eq_sub, up, cases, tag_of, SUFT, TAGN, vexl)
from k13c import (XT, AW, SHv, TInd, xt0, wmem, opg, rewrite, ral_intro, rsp_at, ralsn_base, kxtsh_inst)


def gen_kex3():
    INV = lambda w: "( %s = <. 3o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >. /\\ ( ( 1st ` ( 2nd ` %s ) ) e. KEx /\\ ( 2nd ` ( 2nd ` %s ) ) e. KEx ) )" % (w, w, w, w, w)
    PH = lambda w: "( ( 1st ` %s ) = 3o -> %s )" % (w, INV(w))

    def case(p, c, w, hs):
        t = tag_of(w)
        inner = " ".join(w.split()[3:-1])

        def texl(t=t):
            if t in ("(/)", "1o", "2o"):
                return p.st({"(/)": "0ex", "1o": "1oex", "2o": "2oex"}[t], [], "%s e. _V" % t)
            return p.st("elexi", [p.st("%sonn" % t[0], [], "%s e. _om" % t)], "%s e. _V" % t)
        cex = hs[0] if len(hs) == 1 else p.st("opex", [], "%s e. _V" % inner)
        o1 = p.st("op1st", [texl(), cex], "( 1st ` %s ) = %s" % (w, t))
        if t != "3o":
            tn = TAGN[t]
            if tn < 3:
                ne2 = p.st("kutag3%d" % tn, [], "3o =/= %s" % t)
                ne2 = p.st("necomi", [ne2], "%s =/= 3o" % t)
            else:
                ne2 = p.st("kutag%d3" % tn, [], "%s =/= 3o" % t)
            q = p.st("eqeq1i", [o1], "( ( 1st ` %s ) = 3o <-> %s = 3o )" % (w, t))
            n2 = p.st("mtbir", [p.st("neii", [ne2], "-. %s = 3o" % t), q], "-. ( 1st ` %s ) = 3o" % w)
            return c.st("a1i", [p.st("pm2.21i", [n2], PH(w))], PH(w))
        o2 = p.st("op2nd", [texl(), cex], "( 2nd ` %s ) = <. a , b >." % w)
        f3 = p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. a , b >. )" % w), p.st("op1st", [vexl(p, "a"), vexl(p, "b")], "( 1st ` <. a , b >. ) = a")],
                  "( 1st ` ( 2nd ` %s ) ) = a" % w)
        g3 = p.st("eqtri", [p.st("fveq2i", [o2], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. a , b >. )" % w), p.st("op2nd", [vexl(p, "a"), vexl(p, "b")], "( 2nd ` <. a , b >. ) = b")],
                  "( 2nd ` ( 2nd ` %s ) ) = b" % w)
        h1 = p.st("opeq12i", [f3, g3], "<. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. = <. a , b >." % (w, w))
        h2 = p.st("opeq2i", [h1], "<. 3o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >. = %s" % (w, w, w))
        h3 = p.st("eqcomi", [h2], "%s = <. 3o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >." % (w, w, w))
        ka_ = c.st("a1i", [h3], "%s = <. 3o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >." % (w, w, w))
        y1 = c.st("sylibr", [c.get("a e. KEx"), p.st("eleq1i", [f3], "( ( 1st ` ( 2nd ` %s ) ) e. KEx <-> a e. KEx )" % w)], "( 1st ` ( 2nd ` %s ) ) e. KEx" % w)
        y2 = c.st("sylibr", [c.get("b e. KEx"), p.st("eleq1i", [g3], "( ( 2nd ` ( 2nd ` %s ) ) e. KEx <-> b e. KEx )" % w)], "( 2nd ` ( 2nd ` %s ) ) e. KEx" % w)
        z = c.st("jca", [ka_, c.st("jca", [y1, y2], "( ( 1st ` ( 2nd ` %s ) ) e. KEx /\\ ( 2nd ` ( 2nd ` %s ) ) e. KEx )" % (w, w))], INV(w))
        return c.st("a1d", [z], PH(w))
    p, r = cases("kex3", "An expression whose tag is that of an application is one, with its parts expressions.", "T.", PH, case)
    p.st("mpan", [p.st("tru", [], "T."), r], "( A e. KEx -> %s )" % PH("A"))
    p.done()


def kps_sub(p, c, E, K, lab):
    """( H -> KPS(E, suc K) ) gives ( H -> KPS(E, K) )"""
    s = p.st("ssralv", [], "( %s C_ suc %s -> ( %s -> %s ) )" % (K, K, KPS(E, "suc %s" % K), KPS(E, K)))
    s2 = p.st("ax-mp", [p.st("sssucid", [], "%s C_ suc %s" % (K, K)), s], "( %s -> %s )" % (KPS(E, "suc %s" % K), KPS(E, K)))
    return c.st("syl", [lab, s2], KPS(E, K))


def bd_pi(p, c, E, Elab, K, Klab, kpslab):
    """from KPS(E, suc K): KBd(E,K) = <. 5o , <. A' , B' >. >. with A', B' e. KEx; returns labels and names"""
    BK = "( ( KBd ` %s ) ` %s )" % (E, K)
    kk = lambda k: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (E, k)
    ksk = c.st("syl", [Klab, p.st("sucidg", [], "( %s e. _om -> %s e. suc %s )" % (K, K, K))], "%s e. suc %s" % (K, K))
    t5 = rsp_at(p, c, "k", K, "suc %s" % K, kk, kpslab, ksk)
    kps = kps_sub(p, c, E, K, kpslab)
    bex = c.st("syl3anc", [Elab, Klab, kps, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (E, K, KPS(E, K), BK))], "%s e. KEx" % BK)
    A_, B_ = "( 1st ` ( 2nd ` %s ) )" % BK, "( 2nd ` ( 2nd ` %s ) )" % BK
    X5 = "<. 5o , <. %s , %s >. >." % (A_, B_)
    k5 = p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (BK, BK, BK, X5, A_, B_))
    cj = c.st("sylc", [bex, t5, k5], "( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (BK, X5, A_, B_))
    return dict(BK=BK, A=A_, B=B_, X5=X5, eq=c.st("simpld", [cj], "%s = %s" % (BK, X5)),
                aK=c.st("simprld", [cj], "%s e. KEx" % A_), bK=c.st("simprrd", [cj], "%s e. KEx" % B_), kps=kps, bex=bex)


def kxtcmp_inst(p, c, E, Elab, R, Rlab, N, Nlab, K, Klab, kpslab):
    """( H -> XT(E, ( N +o K ), R) = U_ g e. XT(E, N, R) XT(KBd(E,N), K, g) ) from kxtcmp (bound names a, b)"""
    Y = lambda e, g: "( ( KXt ` ( ( KBd ` %s ) ` %s ) ) ` <. %s , %s >. )" % (e, N, K, W("S", g, "T"))
    concl = lambda e, r: "%s = U_ g e. %s %s" % (XT(e, "( %s +o %s )" % (N, K), r), XT(e, N, r), Y(e, "g"))
    body = lambda e, r: "( %s -> %s )" % (KPS(e, N), concl(e, r))
    CT = "( ( S e. %s /\\ T e. %s ) /\\ %s e. _om )" % (D1, D3, K)
    full = "( %s e. _om -> ( %s -> A. a e. KEx A. b e. %s %s ) )" % (N, CT, D2, body("a", "b"))
    k = p.st("kxtcmp", [], full)
    ctx = c.st("jca", [c.st("jca", [c.get("S e. %s" % D1), c.get("T e. %s" % D3)], "( S e. %s /\\ T e. %s )" % (D1, D3)), Klab], CT)
    allr = c.st("sylc", [Nlab, ctx, k], "A. a e. KEx A. b e. %s %s" % (D2, body("a", "b")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (E, body("a", "b"), body(E, "b"))),
                          p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (R, body(E, "b"), body(E, R)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. a e. KEx A. b e. %s %s -> %s ) )" % (E, R, D2, D2, body("a", "b"), body(E, R)))
    b = c.st("sylc", [c.st("jca", [Elab, Rlab], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2)), allr, r2s], body(E, R))
    return c.st("mpd", [kpslab, b], concl(E, R))


SNOC_H = (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "K e. _om", KPS("E", "suc K")))


def SNOC(E, K, R):
    DM = lambda g: "( %s i^i LW )" % KI("( 1st ` ( 2nd ` ( ( KBd ` %s ) ` %s ) ) )" % (E, K), W("S", g, "T"))
    return "U_ g e. %s U_ y e. %s { ( g KCons y ) }" % (XT(E, K, R), DM("g"))


def gen_kxtsnoc():
    p = P("kxtsnoc", "The valuations reached through ` K + 1 ` binders are those reached through ` K ` binders, each extended by a value of the last domain.")
    c = Ctx(p, SNOC_H)
    sE, sK, sR, kps1 = c.get("E e. KEx"), c.get("K e. _om"), c.get("R e. %s" % D2), c.get(KPS("E", "suc K"))
    bp = bd_pi(p, c, "E", sE, "K", sK, kps1)
    one = c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
    cm = kxtcmp_inst(p, c, "E", sE, "R", sR, "K", sK, "1o", one, bp["kps"])
    ks = c.st("syl", [c.st("syl", [sK, p.st("nnon", [], "( K e. _om -> K e. On )")], "K e. On"), p.st("oa1suc", [], "( K e. On -> ( K +o 1o ) = suc K )")], "( K +o 1o ) = suc K")
    l1, _ = eq_sub(p, c, ks, "( K +o 1o )", "suc K", XT("E", "( K +o 1o )", "R"))
    BK = bp["BK"]
    Y1 = lambda g: "( ( KXt ` %s ) ` <. 1o , %s >. )" % (BK, W("S", g, "T"))
    IU1 = "U_ g e. %s %s" % (XT("E", "K", "R"), Y1("g"))
    DM = lambda g: "( %s i^i LW )" % KI(bp["A"], W("S", g, "T"))
    # inner: g e. XT(E, K, R)
    c2 = Ctx(p, (c.t, "g e. %s" % XT("E", "K", "R")))
    ch2 = [c.H, c2.H]
    sh = kxtsh_inst(p, c2, "E", up(p, sE, "E e. KEx", ch2), "R", up(p, sR, "R e. %s" % D2, ch2), "K", up(p, sK, "K e. _om", ch2),
                    up(p, bp["kps"], KPS("E", "K"), ch2), "g", c2.get("g e. %s" % XT("E", "K", "R")))
    gD = c2.st("simpld", [sh], "g e. %s" % D2)
    a1 = c2.st("fveq2d", [up(p, bp["eq"], "%s = %s" % (BK, bp["X5"]), ch2)], "( KXt ` %s ) = ( KXt ` %s )" % (BK, bp["X5"]))
    a2 = c2.st("fveq1d", [a1], "%s = ( ( KXt ` %s ) ` <. 1o , %s >. )" % (Y1("g"), bp["X5"], W("S", "g", "T")))
    o1 = c2.st("a1i", [p.st("df-1o", [], "1o = suc (/)")], "1o = suc (/)")
    a3, a3t = eq_sub(p, c2, o1, "1o", "suc (/)", "( ( KXt ` %s ) ` <. 1o , %s >. )" % (bp["X5"], W("S", "g", "T")))
    va = p.st("fvex", [], "%s e. _V" % bp["A"])
    vb = p.st("fvex", [], "%s e. _V" % bp["B"])
    srt = c2.st("3jca", [c2.get("S e. %s" % D1), gD, c2.get("T e. %s" % D3)], "( S e. %s /\\ g e. %s /\\ T e. %s )" % (D1, D2, D3))
    z = c2.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    IUy = "U_ y e. %s %s" % (DM("g"), XT(bp["B"], "(/)", "( g KCons y )"))
    a4 = c2.st("syl2anc", [z, srt, p.st("kxtsuc", [va, vb], "( ( (/) e. _om /\\ ( S e. %s /\\ g e. %s /\\ T e. %s ) ) -> %s = %s )" % (D1, D2, D3, a3t, IUy))], "%s = %s" % (a3t, IUy))
    c3 = Ctx(p, (c2.t, "y e. %s" % DM("g")))
    ch3 = ch2 + [c3.H]
    yL = c3.st("syl", [c3.get("y e. %s" % DM("g")), p.st("elinel2", [], "( y e. %s -> y e. LW )" % DM("g"))], "y e. LW")
    gk = c3.st("syl2anc", [up(p, gD, "g e. %s" % D2, [c2.H, c3.H]), yL, p.st("kconscl", [], "( ( g e. %s /\\ y e. LW ) -> ( g KCons y ) e. %s )" % (D2, D2))], "( g KCons y ) e. %s" % D2)
    x0 = xt0(p, c3, bp["B"], up(p, bp["bK"], "%s e. KEx" % bp["B"], ch3), "( g KCons y )", gk)
    a5 = p.st("iuneq2dv", [x0], "( %s -> %s = U_ y e. %s { ( g KCons y ) } )" % (c2.H, IUy, DM("g")))
    a6 = c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [a2, a3], "%s = %s" % (Y1("g"), a3t)), a4], "%s = %s" % (Y1("g"), IUy)), a5],
               "%s = U_ y e. %s { ( g KCons y ) }" % (Y1("g"), DM("g")))
    a7 = p.st("iuneq2dv", [a6], "( %s -> %s = U_ g e. %s U_ y e. %s { ( g KCons y ) } )" % (c.H, IU1, XT("E", "K", "R"), DM("g")))
    t = c.st("eqtrd", [c.st("eqtr3d", [l1, cm], "%s = %s" % (XT("E", "suc K", "R"), IU1)), a7], "%s = U_ g e. %s U_ y e. %s { ( g KCons y ) }" % (XT("E", "suc K", "R"), XT("E", "K", "R"), DM("g")))
    assert "%s = %s" % (XT("E", "suc K", "R"), SNOC("E", "K", "R")) == "%s = U_ g e. %s U_ y e. %s { ( g KCons y ) }" % (XT("E", "suc K", "R"), XT("E", "K", "R"), DM("g"))
    p.done()


def snoc_inst(p, c, E, Elab, K, Klab, R, Rlab, kpslab):
    st = "%s = %s" % (XT(E, "suc %s" % K, R), SNOC(E, K, R))
    hs = tstr(((("S e. %s" % D1, "%s e. %s" % (R, D2), "T e. %s" % D3), ("%s e. KEx" % E, "%s e. _om" % K, KPS(E, "suc %s" % K)))))
    lem = p.st("kxtsnoc", [], "( %s -> %s )" % (hs, st))
    a = c.st("3jca", [c.get("S e. %s" % D1), Rlab, c.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R, D2, D3))
    b = c.st("3jca", [Elab, Klab, kpslab], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, K, KPS(E, "suc %s" % K)))
    return c.st("syl2anc", [a, b, lem], st)


def gen_kxtsat():
    p = P("kxtsat", "A valuation reached through the first ` N ` binders satisfies the context of their domains.")
    H0_t = (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), "E e. KEx")
    H0 = tstr(H0_t)
    g = lambda q, m: "( ( KSat ` ( E KTl %s ) ) ` %s ) = 1o" % (m, W("S", q, "T"))
    PH = lambda m: "( %s -> ( %s -> A. q e. %s %s ) )" % (H0, KPS("E", m), XT("E", m, "R"), g("q", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    # base
    c = Ctx(p, (H0_t, KPS("E", "(/)")))
    sE, sR = c.get("E e. KEx"), c.get("R e. %s" % D2)
    xc = xt0(p, c, "E", sE, "R", sR)
    t0 = c.st("syl", [c.st("elexd", [sE], "E e. _V"), p.st("ktl0", [], "( E e. _V -> ( E KTl (/) ) = <. (/) , (/) >. )")], "( E KTl (/) ) = <. (/) , (/) >.")
    s0 = c.st("syl", [c.st("3jca", [c.get("S e. %s" % D1), sR, c.get("T e. %s" % D3)], "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)),
                      p.st("ksat0t", [], "( ( S e. %s /\\ R e. %s /\\ T e. %s ) -> ( ( KSat ` <. (/) , (/) >. ) ` %s ) = 1o )" % (D1, D2, D3, W("S", "R", "T")))],
              "( ( KSat ` <. (/) , (/) >. ) ` %s ) = 1o" % W("S", "R", "T"))
    s1, _ = rw(p, c, s0, "( ( KSat ` <. (/) , (/) >. ) ` %s ) = 1o" % W("S", "R", "T"), c.st("eqcomd", [t0], "<. (/) , (/) >. = ( E KTl (/) )"), "<. (/) , (/) >.", "( E KTl (/) )")
    rs = p.st("ralsng", [p.st("!cong", [], "( q = R -> ( %s <-> %s ) )" % (g("q", "(/)"), g("R", "(/)")))], "( R e. %s -> ( A. q e. { R } %s <-> %s ) )" % (D2, g("q", "(/)"), g("R", "(/)")))
    r1 = c.st("mpbird", [s1, c.st("syl", [sR, rs], "( A. q e. { R } %s <-> %s )" % (g("q", "(/)"), g("R", "(/)")))], "A. q e. { R } %s" % g("q", "(/)"))
    r2, _ = rw(p, c, r1, "A. q e. { R } %s" % g("q", "(/)"), c.st("eqcomd", [xc], "{ R } = %s" % XT("E", "(/)", "R")), "{ R }", XT("E", "(/)", "R"))
    base = p.st("ex", [r2], "( %s -> ( %s -> A. q e. %s %s ) )" % (H0, KPS("E", "(/)"), XT("E", "(/)", "R"), g("q", "(/)")))
    # step
    c = Ctx(p, ((("n e. _om", PH("n")), H0_t), KPS("E", "suc n")))
    sE, sR, sN, kps1 = c.get("E e. KEx"), c.get("R e. %s" % D2), c.get("n e. _om"), c.get(KPS("E", "suc n"))
    kps = kps_sub(p, c, "E", "n", kps1)
    ih = c.st("mpd", [kps, c.st("mpd", [c.get(H0), c.get(PH("n"))], "( %s -> A. q e. %s %s )" % (KPS("E", "n"), XT("E", "n", "R"), g("q", "n")))], "A. q e. %s %s" % (XT("E", "n", "R"), g("q", "n")))
    sn = snoc_inst(p, c, "E", sE, "n", sN, "R", sR, kps1)
    DOMn = "( 1st ` ( 2nd ` ( ( KBd ` E ) ` n ) ) )"
    DM = lambda gg: "( %s i^i LW )" % KI(DOMn, W("S", gg, "T"))
    IUg = lambda gg: "U_ y e. %s { ( %s KCons y ) }" % (DM(gg), gg)

    def pu(c4):
        u4 = c4.get("u e. %s" % XT("E", "suc n", "R"))
        ch4 = [c.H, c4.H]
        u1 = c4.st("eleqtrd", [u4, up(p, sn, "%s = %s" % (XT("E", "suc n", "R"), SNOC("E", "n", "R")), ch4)], "u e. %s" % SNOC("E", "n", "R"))
        u2 = c4.st("sylib", [u1, p.st("eliun", [], "( u e. %s <-> E. g e. %s u e. %s )" % (SNOC("E", "n", "R"), XT("E", "n", "R"), IUg("g")))], "E. g e. %s u e. %s" % (XT("E", "n", "R"), IUg("g")))
        c5 = Ctx(p, (c4.t, "g e. %s" % XT("E", "n", "R")))
        ch5 = ch4 + [c5.H]
        gX = c5.get("g e. %s" % XT("E", "n", "R"))
        sh = kxtsh_inst(p, c5, "E", up(p, sE, "E e. KEx", ch5), "R", up(p, sR, "R e. %s" % D2, ch5), "n", up(p, sN, "n e. _om", ch5), up(p, kps, KPS("E", "n"), ch5), "g", gX)
        gD = c5.st("simpld", [sh], "g e. %s" % D2)
        ihg = rsp_at(p, c5, "q", "g", XT("E", "n", "R"), lambda q: g(q, "n"), up(p, ih, "A. q e. %s %s" % (XT("E", "n", "R"), g("q", "n")), ch5), gX)
        c7 = Ctx(p, (c5.t, "y e. %s" % DM("g")))
        ch7 = ch5 + [c7.H]
        c8 = Ctx(p, (c7.t, "u e. { ( g KCons y ) }"))
        ch8 = ch7 + [c8.H]
        ue = c8.st("sylib", [c8.get("u e. { ( g KCons y ) }"), p.st("elsn", [vexl(p, "u")], "( u e. { ( g KCons y ) } <-> u = ( g KCons y ) )")], "u = ( g KCons y )")
        yD = c8.get("y e. %s" % DM("g"))
        yL = c8.st("syl", [yD, p.st("elinel2", [], "( y e. %s -> y e. LW )" % DM("g"))], "y e. LW")
        yI = c8.st("syl", [yD, p.st("elinel1", [], "( y e. %s -> y e. %s )" % (DM("g"), KI(DOMn, W("S", "g", "T"))))], "y e. %s" % KI(DOMn, W("S", "g", "T")))
        gD8 = up(p, gD, "g e. %s" % D2, [c5.H, c7.H, c8.H])
        ktl = c8.st("syl2anc", [c8.st("elexd", [up(p, sE, "E e. KEx", ch8)], "E e. _V"), up(p, sN, "n e. _om", ch8),
                                p.st("ktlsuc", [], "( ( E e. _V /\\ n e. _om ) -> ( E KTl suc n ) = <. 1o , <. %s , ( E KTl n ) >. >. )" % DOMn)],
                    "( E KTl suc n ) = <. 1o , <. %s , ( E KTl n ) >. >." % DOMn)
        CONS = "<. 1o , <. %s , ( E KTl n ) >. >." % DOMn
        sc = c8.st("syl3anc", [gD8, yL, c8.st("jca", [c8.get("S e. %s" % D1), c8.get("T e. %s" % D3)], "( S e. %s /\\ T e. %s )" % (D1, D3)),
                               p.st("ksatcons", [p.st("fvex", [], "%s e. _V" % DOMn), p.st("ovex", [], "( E KTl n ) e. _V")],
                                    "( ( g e. %s /\\ y e. LW /\\ ( S e. %s /\\ T e. %s ) ) -> ( ( ( KSat ` %s ) ` %s ) = 1o <-> ( y e. %s /\\ %s ) ) )" % (D2, D1, D3, CONS, W("S", "( g KCons y )", "T"), KI(DOMn, W("S", "g", "T")), g("g", "n")))],
                    "( ( ( KSat ` %s ) ` %s ) = 1o <-> ( y e. %s /\\ %s ) )" % (CONS, W("S", "( g KCons y )", "T"), KI(DOMn, W("S", "g", "T")), g("g", "n")))
        s1 = c8.st("mpbird", [c8.st("jca", [yI, up(p, ihg, g("g", "n"), [c5.H, c7.H, c8.H])], "( y e. %s /\\ %s )" % (KI(DOMn, W("S", "g", "T")), g("g", "n"))), sc],
                   "( ( KSat ` %s ) ` %s ) = 1o" % (CONS, W("S", "( g KCons y )", "T")))
        s2, s2t = rw(p, c8, s1, "( ( KSat ` %s ) ` %s ) = 1o" % (CONS, W("S", "( g KCons y )", "T")), c8.st("eqcomd", [ktl], "%s = ( E KTl suc n )" % CONS), CONS, "( E KTl suc n )")
        s3, s3t = rw(p, c8, s2, s2t, c8.st("eqcomd", [ue], "( g KCons y ) = u"), "( g KCons y )", "u")
        assert s3t == g("u", "suc n"), s3t
        i8 = p.st("ex", [s3], "( %s -> ( u e. { ( g KCons y ) } -> %s ) )" % (c7.H, s3t))
        r7 = p.st("rexlimdva", [i8], "( %s -> ( E. y e. %s u e. { ( g KCons y ) } -> %s ) )" % (c5.H, DM("g"), s3t))
        el = p.st("biimpi", [p.st("eliun", [], "( u e. %s <-> E. y e. %s u e. { ( g KCons y ) } )" % (IUg("g"), DM("g")))], "( u e. %s -> E. y e. %s u e. { ( g KCons y ) } )" % (IUg("g"), DM("g")))
        i6 = c5.st("syl5", [el, r7], "( u e. %s -> %s )" % (IUg("g"), s3t))
        r5 = p.st("rexlimdva", [i6], "( %s -> ( E. g e. %s u e. %s -> %s ) )" % (c4.H, XT("E", "n", "R"), IUg("g"), s3t))
        return c4.st("mpd", [u2, r5], s3t)
    res = ral_intro(p, c, "q", "u", XT("E", "suc n", "R"), lambda q: g(q, "suc n"), pu)
    st = p.st("ex", [res], "( %s -> ( %s -> A. q e. %s %s ) )" % (tstr((("n e. _om", PH("n")), H0_t)), KPS("E", "suc n"), XT("E", "suc n", "R"), g("q", "suc n")))
    st2 = p.st("ex", [p.st("ex", [st], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st2], "( N e. _om -> %s )" % PH("N"))
    c = Ctx(p, (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "N e. _om", KPS("E", "N"))))
    h0 = c.st("jca", [c.st("3jca", [c.get("S e. %s" % D1), c.get("R e. %s" % D2), c.get("T e. %s" % D3)], "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)), c.get("E e. KEx")], H0)
    c.st("mpd", [c.get(KPS("E", "N")), c.st("mpd", [h0, c.st("syl", [c.get("N e. _om"), fin], PH("N"))], "( %s -> A. q e. %s %s )" % (KPS("E", "N"), XT("E", "N", "R"), g("q", "N")))],
         "A. q e. %s %s" % (XT("E", "N", "R"), g("q", "N")))
    p.done()


ARGS = lambda b, r: "( o e. _om |-> if ( ( %s KAg o ) e. KEx , %s , (/) ) )" % (b, KI("( %s KAg o )" % b, W("S", r, "T")))


def args_d2(p, c, b, r, rlab):
    """( H -> ARGS(b, r) e. D2 ), through the fresh variable w"""
    ITw = lambda o: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (b, o, KI("( %s KAg %s )" % (b, o), W("S", r, "T")))
    AW_ = "( w e. _om |-> %s )" % ITw("w")
    c2 = Ctx(p, (c.t, "w e. _om"))
    c3 = Ctx(p, (c2.t, "( %s KAg w ) e. KEx" % b))
    v = c3.st("syl2anc", [c3.get("( %s KAg w ) e. KEx" % b), c3.st("3jca", [c3.get("S e. %s" % D1), up(p, rlab, "%s e. %s" % (r, D2), [c.H, c2.H, c3.H]), c3.get("T e. %s" % D3)],
                                                                    "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, r, D2, D3)),
                          p.st("kilw", [], "( ( ( %s KAg w ) e. KEx /\\ ( S e. %s /\\ %s e. %s /\\ T e. %s ) ) -> %s e. LW )" % (b, D1, r, D2, D3, KI("( %s KAg w )" % b, W("S", r, "T"))))],
              "%s e. LW" % KI("( %s KAg w )" % b, W("S", r, "T")))
    w = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. ( %s KAg w ) e. KEx ) -> (/) e. LW )" % (c2.H, b))
    ic = p.st("ifclda", [v, w], "( %s -> %s e. LW )" % (c2.H, ITw("w")))
    f = p.st("fmptd", [ic, p.st("eqid", [], "%s = %s" % (AW_, AW_))], "( %s -> %s : _om --> LW )" % (c.H, AW_))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (AW_, D2, AW_))],
             "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (AW_, D2, AW_))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> LW )" % (AW_, D2, AW_))
    mm = c.st("mpbird", [f, m2], "%s e. %s" % (AW_, D2))
    cb = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = o -> %s = %s )" % (ITw("w"), ITw("o")))], "%s = %s" % (AW_, ARGS(b, r)))], "%s = %s" % (AW_, ARGS(b, r)))
    return c.st("eqeltrrd", [cb, mm], "%s e. %s" % (ARGS(b, r), D2))


def gen_kisp():
    p = P("kisp", "The value of an application spine of length ` N ` is the iterated application of the value of its head to the values of its arguments.")
    ctx_t = ("S e. %s" % D1, "T e. %s" % D3)
    ante = lambda b, r, N: "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (N, b)
    concl = lambda b, r, N: "%s = %s" % (KI(b, W("S", r, "T")), AW(KI("( %s KSp %s )" % (b, N), W("S", r, "T")), N, ARGS(b, r)))
    ti = TInd(p, ctx_t, ante, concl, vs=("b", "r"), ivs=("c", "t"), doms=("KEx", D2))
    c = ti.base_ctx()
    sb, sR = c.get("b e. KEx"), c.get("r e. %s" % D2)
    k0 = c.st("a1i", [p.st("ksp0", [vexl(p, "b")], "( b KSp (/) ) = b")], "( b KSp (/) ) = b")
    a0 = c.st("syl2anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KI("( b KSp (/) )", W("S", "r", "T")))], "%s e. _V" % KI("( b KSp (/) )", W("S", "r", "T"))), args_d2(p, c, "b", "r", sR),
                          p.st("kaw0", [], "( ( %s e. _V /\\ %s e. %s ) -> %s = %s )" % (KI("( b KSp (/) )", W("S", "r", "T")), ARGS("b", "r"), D2, AW(KI("( b KSp (/) )", W("S", "r", "T")), "(/)", ARGS("b", "r")), KI("( b KSp (/) )", W("S", "r", "T"))))],
              "%s = %s" % (AW(KI("( b KSp (/) )", W("S", "r", "T")), "(/)", ARGS("b", "r")), KI("( b KSp (/) )", W("S", "r", "T"))))
    a1, a1t = eq_sub(p, c, k0, "( b KSp (/) )", "b", KI("( b KSp (/) )", W("S", "r", "T")))
    b2 = ti.base_close(c.st("eqcomd", [c.st("eqtrd", [a0, a1], "%s = %s" % (AW(KI("( b KSp (/) )", W("S", "r", "T")), "(/)", ARGS("b", "r")), a1t))], concl("b", "r", "(/)")))
    # step
    c = ti.step_ctx()
    sb, sR, sN = c.get("b e. KEx"), c.get("r e. %s" % D2), c.get("n e. _om")
    WW = W("S", "r", "T")
    an = c.get(ante("b", "r", "suc n"))
    z = c.st("syl", [c.st("syl", [sN, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n"), p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
    t0 = rsp_at(p, c, "o", "(/)", "suc n", lambda o: "( 1st ` ( b KSp %s ) ) = 3o" % o, an, z)
    k0 = c.st("a1i", [p.st("ksp0", [vexl(p, "b")], "( b KSp (/) ) = b")], "( b KSp (/) ) = b")
    t1, _ = rw(p, c, t0, "( 1st ` ( b KSp (/) ) ) = 3o", k0, "( b KSp (/) )", "b")
    F_, A_ = "( 1st ` ( 2nd ` b ) )", "( 2nd ` ( 2nd ` b ) )"
    B3 = "<. 3o , <. %s , %s >. >." % (F_, A_)
    k3 = p.st("kex3", [], "( b e. KEx -> ( ( 1st ` b ) = 3o -> ( b = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (B3, F_, A_))
    cj = c.st("sylc", [sb, t1, k3], "( b = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (B3, F_, A_))
    bq, fK, aK = c.st("simpld", [cj], "b = %s" % B3), c.st("simprld", [cj], "%s e. KEx" % F_), c.st("simprrd", [cj], "%s e. KEx" % A_)
    kss = p.st("kspsuc", [vexl(p, "b")], "( o e. _om -> ( b KSp suc o ) = ( %s KSp o ) )" % F_)
    # ante for F_
    def pj(c2):
        ch2 = [c.H, c2.H]
        jn = c2.get("j e. n")
        jo = c2.st("syl2anc", [jn, up(p, sN, "n e. _om", ch2), p.st("elnn", [], "( ( j e. n /\\ n e. _om ) -> j e. _om )")], "j e. _om")
        sj = c2.st("mpbid", [jn, c2.st("syl", [c2.st("syl", [up(p, sN, "n e. _om", ch2), p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n"),
                                                p.st("ordsucelsuc", [], "( Ord n -> ( j e. n <-> suc j e. suc n ) )")], "( j e. n <-> suc j e. suc n )")], "suc j e. suc n")
        e1 = rsp_at(p, c2, "o", "suc j", "suc n", lambda o: "( 1st ` ( b KSp %s ) ) = 3o" % o, up(p, an, ante("b", "r", "suc n"), ch2), sj)
        ksj = c2.st("syl", [jo, p.st("kspsuc", [vexl(p, "b")], "( j e. _om -> ( b KSp suc j ) = ( %s KSp j ) )" % F_)], "( b KSp suc j ) = ( %s KSp j )" % F_)
        return rw(p, c2, e1, "( 1st ` ( b KSp suc j ) ) = 3o", ksj, "( b KSp suc j )", "( %s KSp j )" % F_)[0]
    anF = ral_intro(p, c, "o", "j", "n", lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (F_, o), pj)
    # IH at ( F_ , r )
    ALLb = ti.ALL("n", "c", "t")
    allp = c.st("mpd", [c.get(ti.CTX), c.get(ti.PH("n", "c", "t"))], ALLb)
    r2s = p.st("rspc2v", [p.st("!cong", [], "( c = %s -> ( %s <-> %s ) )" % (F_, ti.body("c", "t", "n"), ti.body(F_, "t", "n"))),
                          p.st("!cong", [], "( t = r -> ( %s <-> %s ) )" % (ti.body(F_, "t", "n"), ti.body(F_, "r", "n")))],
               "( ( %s e. KEx /\\ r e. %s ) -> ( %s -> %s ) )" % (F_, D2, ALLb, ti.body(F_, "r", "n")))
    ih = c.st("mpd", [anF, c.st("sylc", [c.st("jca", [fK, sR], "( %s e. KEx /\\ r e. %s )" % (F_, D2)), allp, r2s], ti.body(F_, "r", "n"))], concl(F_, "r", "n"))
    # left side
    l1 = c.st("fveq1d", [c.st("fveq2d", [bq], "( KI ` b ) = ( KI ` %s )" % B3)], "%s = %s" % (KI("b", WW), KI(B3, WW)))
    srt = c.st("3jca", [c.get("S e. %s" % D1), sR, c.get("T e. %s" % D3)], "( S e. %s /\\ r e. %s /\\ T e. %s )" % (D1, D2, D3))
    l2 = c.st("syl", [srt, p.st("kiat", [p.st("fvex", [], "%s e. _V" % F_), p.st("fvex", [], "%s e. _V" % A_)],
                                "( ( S e. %s /\\ r e. %s /\\ T e. %s ) -> %s = ( %s \" { %s } ) )" % (D1, D2, D3, KI(B3, WW), KI(F_, WW), KI(A_, WW)))],
              "%s = ( %s \" { %s } )" % (KI(B3, WW), KI(F_, WW), KI(A_, WW)))
    l3 = c.st("imaeq1d", [ih], "( %s \" { %s } ) = ( %s \" { %s } )" % (KI(F_, WW), KI(A_, WW), AW(KI("( %s KSp n )" % F_, WW), "n", ARGS(F_, "r")), KI(A_, WW)))
    L = c.st("eqtrd", [c.st("eqtrd", [l1, l2], "%s = ( %s \" { %s } )" % (KI("b", WW), KI(F_, WW), KI(A_, WW))), l3],
             "%s = ( %s \" { %s } )" % (KI("b", WW), AW(KI("( %s KSp n )" % F_, WW), "n", ARGS(F_, "r")), KI(A_, WW)))
    # right side
    ad = args_d2(p, c, "b", "r", sR)
    KS = KI("( b KSp suc n )", WW)
    r1 = c.st("syl3anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KS)], "%s e. _V" % KS), sN, ad,
                          p.st("kawsnoc", [], "( ( %s e. _V /\\ n e. _om /\\ %s e. %s ) -> %s = ( %s \" { ( %s ` (/) ) } ) )" % (KS, ARGS("b", "r"), D2, AW(KS, "suc n", ARGS("b", "r")), AW(KS, "n", SHv(ARGS("b", "r"))), ARGS("b", "r")))],
              "%s = ( %s \" { ( %s ` (/) ) } )" % (AW(KS, "suc n", ARGS("b", "r")), AW(KS, "n", SHv(ARGS("b", "r"))), ARGS("b", "r")))
    ksn = c.st("syl", [sN, p.st("kspsuc", [vexl(p, "b")], "( n e. _om -> ( b KSp suc n ) = ( %s KSp n ) )" % F_)], "( b KSp suc n ) = ( %s KSp n )" % F_)
    # shifted arguments
    c7 = Ctx(p, (c.t, "v e. _om"))
    ch7 = [c.H, c7.H]
    vo = c7.get("v e. _om")
    svo = c7.st("syl", [vo, p.st("peano2", [], "( v e. _om -> suc v e. _om )")], "suc v e. _om")
    ITEM = lambda b, o: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (b, o, KI("( %s KAg %s )" % (b, o), WW))
    f1 = c7.st("syl", [svo, p.st("fvmpt", [p.st("!cong", [], "( o = suc v -> %s = %s )" % (ITEM("b", "o"), ITEM("b", "suc v"))), p.st("eqid", [], "%s = %s" % (ARGS("b", "r"), ARGS("b", "r"))),
                                         p.st("ifex", [p.st("fvex", [], "%s e. _V" % KI("( b KAg suc v )", WW)), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITEM("b", "suc v"))], "( suc v e. _om -> ( %s ` suc v ) = %s )" % (ARGS("b", "r"), ITEM("b", "suc v")))],
               "( %s ` suc v ) = %s" % (ARGS("b", "r"), ITEM("b", "suc v")))
    ag1 = c7.st("syl2anc", [c7.st("a1i", [vexl(p, "b")], "b e. _V"), svo, p.st("kagval", [], "( ( b e. _V /\\ suc v e. _om ) -> ( b KAg suc v ) = ( 2nd ` ( 2nd ` ( b KSp suc v ) ) ) )")],
                "( b KAg suc v ) = ( 2nd ` ( 2nd ` ( b KSp suc v ) ) )")
    ks7 = c7.st("syl", [vo, p.st("kspsuc", [vexl(p, "b")], "( v e. _om -> ( b KSp suc v ) = ( %s KSp v ) )" % F_)], "( b KSp suc v ) = ( %s KSp v )" % F_)
    ag2, ag2t = eq_sub(p, c7, ks7, "( b KSp suc v )", "( %s KSp v )" % F_, "( 2nd ` ( 2nd ` ( b KSp suc v ) ) )")
    ag3 = c7.st("syl2anc", [c7.st("a1i", [p.st("fvex", [], "%s e. _V" % F_)], "%s e. _V" % F_), vo, p.st("kagval", [], "( ( %s e. _V /\\ v e. _om ) -> ( %s KAg v ) = ( 2nd ` ( 2nd ` ( %s KSp v ) ) ) )" % (F_, F_, F_))],
                "( %s KAg v ) = ( 2nd ` ( 2nd ` ( %s KSp v ) ) )" % (F_, F_))
    ag = c7.st("eqtr4d", [c7.st("eqtrd", [ag1, ag2], "( b KAg suc v ) = %s" % ag2t), ag3], "( b KAg suc v ) = ( %s KAg v )" % F_)
    f2, f2t = eq_sub(p, c7, ag, "( b KAg suc v )", "( %s KAg v )" % F_, ITEM("b", "suc v"))
    f3 = c7.st("eqtrd", [f1, f2], "( %s ` suc v ) = %s" % (ARGS("b", "r"), f2t))
    m1 = p.st("mpteq2dva", [f3], "( %s -> %s = ( v e. _om |-> %s ) )" % (c.H, SHv(ARGS("b", "r")), ITEM(F_, "v")))
    m2 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = o -> %s = %s )" % (ITEM(F_, "v"), ITEM(F_, "o")))], "( v e. _om |-> %s ) = %s" % (ITEM(F_, "v"), ARGS(F_, "r")))],
              "( v e. _om |-> %s ) = %s" % (ITEM(F_, "v"), ARGS(F_, "r")))
    sha = c.st("eqtrd", [m1, m2], "%s = %s" % (SHv(ARGS("b", "r")), ARGS(F_, "r")))
    # first argument
    zo = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    g1 = c.st("syl", [zo, p.st("fvmpt", [p.st("!cong", [], "( o = (/) -> %s = %s )" % (ITEM("b", "o"), ITEM("b", "(/)"))), p.st("eqid", [], "%s = %s" % (ARGS("b", "r"), ARGS("b", "r"))),
                                         p.st("ifex", [p.st("fvex", [], "%s e. _V" % KI("( b KAg (/) )", WW)), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITEM("b", "(/)"))], "( (/) e. _om -> ( %s ` (/) ) = %s )" % (ARGS("b", "r"), ITEM("b", "(/)")))],
              "( %s ` (/) ) = %s" % (ARGS("b", "r"), ITEM("b", "(/)")))
    a0 = c.st("syl2anc", [c.st("a1i", [vexl(p, "b")], "b e. _V"), zo, p.st("kagval", [], "( ( b e. _V /\\ (/) e. _om ) -> ( b KAg (/) ) = ( 2nd ` ( 2nd ` ( b KSp (/) ) ) ) )")],
              "( b KAg (/) ) = ( 2nd ` ( 2nd ` ( b KSp (/) ) ) )")
    a0b, a0bt = eq_sub(p, c, k0, "( b KSp (/) )", "b", "( 2nd ` ( 2nd ` ( b KSp (/) ) ) )")
    a0c = c.st("eqtrd", [a0, a0b], "( b KAg (/) ) = %s" % A_)
    g2, g2t = eq_sub(p, c, a0c, "( b KAg (/) )", A_, ITEM("b", "(/)"))
    g3 = c.st("iftrued", [aK], "%s = %s" % (g2t, KI(A_, WW)))
    g4 = c.st("eqtrd", [c.st("eqtrd", [g1, g2], "( %s ` (/) ) = %s" % (ARGS("b", "r"), g2t)), g3], "( %s ` (/) ) = %s" % (ARGS("b", "r"), KI(A_, WW)))
    R1t = "( %s \" { ( %s ` (/) ) } )" % (AW(KS, "n", SHv(ARGS("b", "r"))), ARGS("b", "r"))
    q1, q1t = eq_sub(p, c, ksn, "( b KSp suc n )", "( %s KSp n )" % F_, R1t)
    q2, q2t = eq_sub(p, c, sha, SHv(ARGS("b", "r")), ARGS(F_, "r"), q1t)
    q3, q3t = eq_sub(p, c, g4, "( %s ` (/) )" % ARGS("b", "r"), KI(A_, WW), q2t)
    R = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [r1, q1], "%s = %s" % (AW(KS, "suc n", ARGS("b", "r")), q1t)), q2], "%s = %s" % (AW(KS, "suc n", ARGS("b", "r")), q2t)), q3],
             "%s = %s" % (AW(KS, "suc n", ARGS("b", "r")), q3t))
    st = c.st("eqtr4d", [L, R], concl("b", "r", "suc n"))
    ti.finish(b2, ti.step_close(st))
    p.done()


if __name__ == "__main__":
    gen_kex3()
    gen_kxtsnoc()
    gen_kxtsat()
    gen_kisp()
    open("k14b.msrc", "w").write("\n".join(kh.L) + "\n")
