#!/usr/bin/env python3
"""Step 4a (k15, universe bounds): the lambda of the model in a Grothendieck
universe ( lamlgru ), the iterated lambda in a universe when the domains
and the body at reached valuations are in it ( kcugru ), and iterated
application depends only on the first ` n ` values ( kawext ).
Writes k15a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up, vexl
from k13c import XT, CU, AW, TInd, Pi, opg, rewrite, ral_intro, rsp_at, xt0, cu0, ralsn_base, step_pick, at_n

BD = lambda e, k: "( ( KBd ` %s ) ` %s )" % (e, k)
DM = lambda e, k: "( 1st ` ( 2nd ` %s ) )" % BD(e, k)


def gen_lamlgru():
    p = P("lamlgru", "A lambda of the model with domain and values in a Grothendieck universe is in it.")
    c = Ctx(p, ("U e. Univ", "A e. U", "A. x e. A B e. U"))
    c0 = Ctx(p, ("U e. Univ", "A e. U"))
    c1 = Ctx(p, ((("U e. Univ", "A e. U")), "x e. A"))
    xu = c1.st("syl3anc", [c1.get("U e. Univ"), c1.get("A e. U"), c1.get("x e. A"), p.st("gruel", [], "( ( U e. Univ /\\ A e. U /\\ x e. A ) -> x e. U )")], "x e. U")
    sx = c1.st("syl2anc", [c1.get("U e. Univ"), xu, p.st("grusn", [], "( ( U e. Univ /\\ x e. U ) -> { x } e. U )")], "{ x } e. U")
    c2 = Ctx(p, (c1.t, "B e. U"))
    xp = c2.st("syl3anc", [c2.get("U e. Univ"), up(p, sx, "{ x } e. U", [c1.H, c2.H]), c2.get("B e. U"), p.st("gruxp", [], "( ( U e. Univ /\\ { x } e. U /\\ B e. U ) -> ( { x } X. B ) e. U )")], "( { x } X. B ) e. U")
    im = p.st("ex", [xp], "( %s -> ( B e. U -> ( { x } X. B ) e. U ) )" % c1.H)
    ra = p.st("ralrimiva", [im], "( %s -> A. x e. A ( B e. U -> ( { x } X. B ) e. U ) )" % c0.H)
    ri = p.st("ralim", [], "( A. x e. A ( B e. U -> ( { x } X. B ) e. U ) -> ( A. x e. A B e. U -> A. x e. A ( { x } X. B ) e. U ) )")
    a = c.st("mpd", [c.get("A. x e. A B e. U"), c.st("syl", [c.st("jca", [c.get("U e. Univ"), c.get("A e. U")], c0.H), p.st("syl", [ra, ri], "( %s -> ( A. x e. A B e. U -> A. x e. A ( { x } X. B ) e. U ) )" % c0.H)],
                                                                 "( A. x e. A B e. U -> A. x e. A ( { x } X. B ) e. U )")], "A. x e. A ( { x } X. B ) e. U")
    g = c.st("syl3anc", [c.get("U e. Univ"), c.get("A e. U"), a, p.st("gruiun", [], "( ( U e. Univ /\\ A e. U /\\ A. x e. A ( { x } X. B ) e. U ) -> U_ x e. A ( { x } X. B ) e. U )")], "U_ x e. A ( { x } X. B ) e. U")
    c.st("eqeltrd", [c.st("a1i", [p.st("df-laml", [], "LamL x e. A B = U_ x e. A ( { x } X. B )")], "LamL x e. A B = U_ x e. A ( { x } X. B )"), g], "LamL x e. A B e. U")
    p.done()


def gen_kawext():
    p = P("kawext", "Iterated application to ` N ` values depends only on the first ` N ` entries of the valuation.")
    ante = lambda a, b, N: "A. o e. %s ( %s ` o ) = ( Y ` o )" % (N, b)
    concl = lambda a, b, N: "%s = %s" % (AW(a, N, b), AW(a, N, "Y"))
    ti = TInd(p, "Y e. %s" % D2, ante, concl, vs=("a", "b"), ivs=("c", "d"), doms=("_V", D2))
    c = ti.base_ctx()
    sa, sb, sY = c.get("a e. _V"), c.get("b e. %s" % D2), c.get("Y e. %s" % D2)
    k0 = lambda R, Rl: c.st("syl2anc", [sa, Rl, p.st("kaw0", [], "( ( a e. _V /\\ %s e. %s ) -> %s = a )" % (R, D2, AW("a", "(/)", R)))], "%s = a" % AW("a", "(/)", R))
    b2 = ti.base_close(c.st("eqtr4d", [k0("b", sb), k0("Y", sY)], concl("a", "b", "(/)")))
    c = ti.step_ctx()
    sa, sb, sY, sN = c.get("a e. _V"), c.get("b e. %s" % D2), c.get("Y e. %s" % D2), c.get("n e. _om")
    an = c.get(ante("a", "b", "suc n"))
    ns = c.st("syl", [sN, p.st("sucidg", [], "( n e. _om -> n e. suc n )")], "n e. suc n")
    bn = rsp_at(p, c, "o", "n", "suc n", lambda o: "( b ` %s ) = ( Y ` %s )" % (o, o), an, ns)
    ann = c.st("mpd", [an, c.st("a1i", [p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (ante("a", "b", "suc n"), ante("a", "b", "n")))],
                                             "( %s -> %s )" % (ante("a", "b", "suc n"), ante("a", "b", "n")))], "( %s -> %s )" % (ante("a", "b", "suc n"), ante("a", "b", "n")))], ante("a", "b", "n"))
    ks = lambda R, Rl: c.st("syl3anc", [sa, sN, Rl, p.st("kawsuc", [], "( ( a e. _V /\\ n e. _om /\\ %s e. %s ) -> %s = %s )" % (R, D2, AW("a", "suc n", R), AW("( a \" { ( %s ` n ) } )" % R, "n", R)))],
                                "%s = %s" % (AW("a", "suc n", R), AW("( a \" { ( %s ` n ) } )" % R, "n", R)))
    l1 = ks("b", sb)
    l2, l2t = eq_sub(p, c, bn, "( b ` n )", "( Y ` n )", AW("( a \" { ( b ` n ) } )", "n", "b"))
    NA = "( a \" { ( Y ` n ) } )"
    # careful: eq_sub replaced both occurrences? only inside the image
    na = c.st("syl", [sa, p.st("imaexg", [], "( a e. _V -> %s e. _V )" % NA)], "%s e. _V" % NA)
    ALLb = ti.ALL("n", "c", "d")
    allp = c.st("mpd", [c.get(ti.CTX), c.get(ti.PH("n", "c", "d"))], ALLb)
    r2s = p.st("rspc2v", [p.st("!cong", [], "( c = %s -> ( %s <-> %s ) )" % (NA, ti.body("c", "d", "n"), ti.body(NA, "d", "n"))),
                          p.st("!cong", [], "( d = b -> ( %s <-> %s ) )" % (ti.body(NA, "d", "n"), ti.body(NA, "b", "n")))],
               "( ( %s e. _V /\\ b e. %s ) -> ( %s -> %s ) )" % (NA, D2, ALLb, ti.body(NA, "b", "n")))
    ih = c.st("mpd", [ann, c.st("sylc", [c.st("jca", [na, sb], "( %s e. _V /\\ b e. %s )" % (NA, D2)), allp, r2s], ti.body(NA, "b", "n"))], concl(NA, "b", "n"))
    t = c.st("eqtrd", [c.st("eqtrd", [l1, l2], "%s = %s" % (AW("a", "suc n", "b"), l2t)), ih], "%s = %s" % (AW("a", "suc n", "b"), AW(NA, "n", "Y")))
    st = c.st("eqtr4d", [t, ks("Y", sY)], concl("a", "b", "suc n"))
    ti.finish(b2, ti.step_close(st))
    p.done()


def gen_kcugru():
    p = P("kcugru", "The iterated lambda is in a Grothendieck universe when the binder domains and the body at the reached valuations are in it.")
    ctx_t = ((("S e. %s" % D1, "T e. %s" % D3), "F e. %s" % FD), "U e. Univ")
    DOMS = lambda e, r, N: "A. k e. %s A. q e. %s %s e. U" % (N, XT(e, "k", r), KI(DM(e, "k"), W("S", "q", "T")))
    FVU = lambda e, r, N: "A. q e. %s ( F ` q ) e. U" % XT(e, N, r)
    ante = lambda e, r, N: (KPS(e, N), DOMS(e, r, N), FVU(e, r, N))
    concl = lambda e, r, N: "%s e. U" % CU(e, N, "F", r)
    ti = TInd(p, ctx_t, ante, concl)
    c = ti.base_ctx()
    sE, sR = c.get("e e. KEx"), c.get("r e. %s" % D2)
    xc = xt0(p, c, "e", sE, "r", sR)
    cu = cu0(p, c, "e", sE, "F", "r", sR)
    rin = c.st("eleqtrrd", [c.st("a1i", [p.st("snid", [vexl(p, "r")], "r e. { r }")], "r e. { r }"), xc], "r e. %s" % XT("e", "(/)", "r"))
    fr = rsp_at(p, c, "q", "r", XT("e", "(/)", "r"), lambda q: "( F ` %s ) e. U" % q, c.get(FVU("e", "r", "(/)")), rin)
    b2 = ti.base_close(c.st("eqeltrd", [cu, fr], concl("e", "r", "(/)")))
    # step
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR, sU = c.get("r e. %s" % D2), c.get("U e. Univ")
    WW = W("S", "r", "T")
    cueq, LAM = pi.cueq("F", "r", sR)
    DOM = pi.DOM("r")
    RK = "( r KCons y )"
    doms = c.get(DOMS("e", "r", "suc n"))
    fvu = c.get(FVU("e", "r", "suc n"))
    # domain in U
    z = c.st("syl", [c.st("syl", [pi.sN, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n"), p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
    d0 = rsp_at(p, c, "k", "(/)", "suc n", lambda k: "A. q e. %s %s e. U" % (XT("e", k, "r"), KI(DM("e", k), W("S", "q", "T"))), doms, z)
    xc = xt0(p, c, "e", pi.sE, "r", sR)
    rin = c.st("eleqtrrd", [c.st("a1i", [p.st("snid", [vexl(p, "r")], "r e. { r }")], "r e. { r }"), xc], "r e. %s" % XT("e", "(/)", "r"))
    d1 = rsp_at(p, c, "q", "r", XT("e", "(/)", "r"), lambda q: "%s e. U" % KI(DM("e", "(/)"), W("S", q, "T")), d0, rin)
    kb0 = c.st("syl", [pi.sE, p.st("kbd0", [], "( e e. KEx -> %s = e )" % BD("e", "(/)"))], "%s = e" % BD("e", "(/)"))
    d2, d2t = rw(p, c, d1, "%s e. U" % KI(DM("e", "(/)"), WW), kb0, BD("e", "(/)"), "e")
    assert d2t == "%s e. U" % KI(pi.A1, WW), d2t
    dU = c.st("syl3anc", [sU, d2, c.st("a1i", [p.st("inss1", [], "%s C_ %s" % (DOM, KI(pi.A1, WW)))], "%s C_ %s" % (DOM, KI(pi.A1, WW))),
                          p.st("gruss", [], "( ( U e. Univ /\\ %s e. U /\\ %s C_ %s ) -> %s e. U )" % (KI(pi.A1, WW), DOM, KI(pi.A1, WW), DOM))], "%s e. U" % DOM)
    # per y: IH at ( B1 , r KCons y )
    c2 = Ctx(p, (c.t, "y e. %s" % DOM))
    ch2 = [c.H, c2.H]
    yD = c2.get("y e. %s" % DOM)
    rk, yL = pi.rkcons(c2, ch2, "r", up(p, sR, "r e. %s" % D2, ch2), yD)
    vA2, vB2 = pi.vA, pi.vB

    def xeq_at(cc, chain, N, Nlab):
        """( cc.H -> XT(e, suc N, r) = U_ y e. DOM XT(B1, N, r KCons y) )"""
        SRT = "( S e. %s /\\ r e. %s /\\ T e. %s )" % (D1, D2, D3)
        srt = cc.st("3jca", [cc.get("S e. %s" % D1), up(p, sR, "r e. %s" % D2, chain), cc.get("T e. %s" % D3)], SRT)
        a = cc.st("jca", [Nlab, srt], "( %s e. _om /\\ %s )" % (N, SRT))
        IU = "U_ y e. %s %s" % (DOM, XT(pi.B1, N, RK))
        e0 = cc.st("fveq1d", [cc.st("fveq2d", [up(p, pi.eX, "e = %s" % pi.X5, chain)], "( KXt ` e ) = ( KXt ` %s )" % pi.X5)], "%s = ( ( KXt ` %s ) ` <. suc %s , %s >. )" % (XT("e", "suc %s" % N, "r"), pi.X5, N, WW))
        i = p.st("kxtsuc", [vA2, vB2], "( ( %s e. _om /\\ %s ) -> ( ( KXt ` %s ) ` <. suc %s , %s >. ) = %s )" % (N, SRT, pi.X5, N, WW, IU))
        e1 = cc.st("syl", [a, i], "( ( KXt ` %s ) ` <. suc %s , %s >. ) = %s" % (pi.X5, N, WW, IU))
        return cc.st("eqtrd", [e0, e1], "%s = %s" % (XT("e", "suc %s" % N, "r"), IU)), IU

    def subset_xt(cc, chain, N, Nlab, ylab):
        xe, IU = xeq_at(cc, chain, N, Nlab)
        ss = cc.st("syl", [ylab, p.st("ssiun2", [], "( y e. %s -> %s C_ %s )" % (DOM, XT(pi.B1, N, RK), IU))], "%s C_ %s" % (XT(pi.B1, N, RK), IU))
        return cc.st("sseqtrrd", [ss, xe], "%s C_ %s" % (XT(pi.B1, N, RK), XT("e", "suc %s" % N, "r")))

    # DOMS ( B1 , RK , n )
    def pj(c3):
        def pu(c4):
            ch4 = ch2 + [c3.H, c4.H]
            jn = c4.get("j e. n")
            jo = c4.st("syl2anc", [jn, up(p, pi.sN, "n e. _om", ch4), p.st("elnn", [], "( ( j e. n /\\ n e. _om ) -> j e. _om )")], "j e. _om")
            ss = subset_xt(c4, ch4, "j", jo, up(p, yD, "y e. %s" % DOM, [c2.H, c3.H, c4.H]))
            ue = c4.st("sseldd", [ss, c4.get("u e. %s" % XT(pi.B1, "j", RK))], "u e. %s" % XT("e", "suc j", "r"))
            sj = c4.st("mpbid", [jn, c4.st("syl", [c4.st("syl", [up(p, pi.sN, "n e. _om", ch4), p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n"),
                                                    p.st("ordsucelsuc", [], "( Ord n -> ( j e. n <-> suc j e. suc n ) )")], "( j e. n <-> suc j e. suc n )")], "suc j e. suc n")
            dj = rsp_at(p, c4, "k", "suc j", "suc n", lambda k: "A. q e. %s %s e. U" % (XT("e", k, "r"), KI(DM("e", k), W("S", "q", "T"))), up(p, doms, DOMS("e", "r", "suc n"), ch4), sj)
            du = rsp_at(p, c4, "q", "u", XT("e", "suc j", "r"), lambda q: "%s e. U" % KI(DM("e", "suc j"), W("S", q, "T")), dj, ue)
            bj = c4.st("eqtrd", [c4.st("fveq1d", [c4.st("fveq2d", [up(p, pi.eX, "e = %s" % pi.X5, ch4)], "( KBd ` e ) = ( KBd ` %s )" % pi.X5)], "%s = %s" % (BD("e", "suc j"), BD(pi.X5, "suc j"))),
                                 c4.st("syl", [jo, p.st("kbdsuc", [vA2, vB2], "( j e. _om -> %s = %s )" % (BD(pi.X5, "suc j"), BD(pi.B1, "j")))], "%s = %s" % (BD(pi.X5, "suc j"), BD(pi.B1, "j")))],
                         "%s = %s" % (BD("e", "suc j"), BD(pi.B1, "j")))
            return rw(p, c4, du, "%s e. U" % KI(DM("e", "suc j"), W("S", "u", "T")), bj, BD("e", "suc j"), BD(pi.B1, "j"))[0]
        return ral_intro(p, c3, "q", "u", XT(pi.B1, "j", RK), lambda q: "%s e. U" % KI(DM(pi.B1, "j"), W("S", q, "T")), pu)
    dB = ral_intro(p, c2, "k", "j", "n", lambda k: "A. q e. %s %s e. U" % (XT(pi.B1, k, RK), KI(DM(pi.B1, k), W("S", "q", "T"))), pj)
    # FVU ( B1 , RK , n )
    def pf(c3):
        ch3 = ch2 + [c3.H]
        ss = subset_xt(c3, ch3, "n", up(p, pi.sN, "n e. _om", ch3), up(p, yD, "y e. %s" % DOM, [c2.H, c3.H]))
        ue = c3.st("sseldd", [ss, c3.get("u e. %s" % XT(pi.B1, "n", RK))], "u e. %s" % XT("e", "suc n", "r"))
        return rsp_at(p, c3, "q", "u", XT("e", "suc n", "r"), lambda q: "( F ` %s ) e. U" % q, up(p, fvu, FVU("e", "r", "suc n"), ch3), ue)
    fB = ral_intro(p, c2, "q", "u", XT(pi.B1, "n", RK), lambda q: "( F ` %s ) e. U" % q, pf)
    ihl = pi.ih(c2, ch2, RK, rk, [dB, fB])
    ral = p.st("ralrimiva", [ihl], "( %s -> A. y e. %s %s e. U )" % (c.H, DOM, CU(pi.B1, "n", "F", RK)))
    lu = c.st("syl3anc", [sU, dU, ral, p.st("lamlgru", [], "( ( U e. Univ /\\ %s e. U /\\ A. y e. %s %s e. U ) -> %s e. U )" % (DOM, DOM, CU(pi.B1, "n", "F", RK), LAM))], "%s e. U" % LAM)
    ti.finish(b2, ti.step_close(c.st("eqeltrd", [cueq, lu], concl("e", "r", "suc n"))))
    p.done()


if __name__ == "__main__":
    gen_lamlgru()
    gen_kawext()
    gen_kcugru()
    open("k15a.msrc", "w").write("\n".join(kh.L) + "\n")
