#!/usr/bin/env python3
"""Step 4b (k24, second part): basic facts on the definitions of k24a.
` kutd3 ` : ` KUt ` gives constant values; ` ktuinj ` : equal tuples of
values come from valuations agreeing below the length; ` kvqxt ` : the
valuation of a label is reached by its fields and has them as its tuple.
Writes k24b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, up
from k13c import XT, CU, ral_intro, rsp_at
from k15b import dpr, R0
from k15c import lw1o
from k24a import (ONE, KCU, KXT, SH, KSB, BDy, Bo, DM, TF, UT, LB, RP, NY, VQ, BR, VY, RX, CX, WT, CO,
                  TFbody, UTbody, LBbody, VQbody, BRbody)

Dq = dpr("D")
Aa, Pp, Qq, Mm, Co, fo, uu, I_ = Dq["A"], Dq["P"], Dq["Q"], Dq["M"], Dq["C"], Dq["f"], Dq["u"], Dq["I"]
NN = "( %s +o %s )" % (Pp, Qq)
LWD1 = "( LW ^m %s )" % D1


def one_fd(p, c):
    """( H -> ONE e. FD )"""
    c2 = Ctx(p, (c.t, "h e. %s" % D2))
    ic = c2.st("a1i", [lw1o(p)], "1o e. LW")
    f = p.st("fmptd", [ic, p.st("eqid", [], "%s = %s" % (ONE, ONE))], "( %s -> %s : %s --> LW )" % (c.H, ONE, D2))
    m = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                       p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, ONE, FD, ONE, D2))],
             "( %s e. %s <-> %s : %s --> LW )" % (ONE, FD, ONE, D2))
    return c.st("mpbird", [f, c.st("a1i", [m], "( %s e. %s <-> %s : %s --> LW )" % (ONE, FD, ONE, D2))], "%s e. %s" % (ONE, FD))


def kculw_at(p, c, E, El, N, Nl, F, Fl, S, Sl, R, Rl, T, Tl, kpsl, kv="k"):
    """( H -> KCU(E,N,F,S,R,T) e. LW ) from kculwc (its S, T renamed)"""
    st = "( ( %s e. _om /\\ ( ( ( %s e. %s /\\ %s e. %s ) /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. %s ) ) /\\ %s ) -> %s e. LW )" % (
        N, S, D1, T, D3, F, FD, E, R, D2, KPS(E, N, kv), KCU(E, N, F, S, R, T))
    lem = p.st("kculwc", [], st)
    a = c.st("jca", [c.st("jca", [c.st("jca", [Sl, Tl], "( %s e. %s /\\ %s e. %s )" % (S, D1, T, D3)), Fl], "( ( %s e. %s /\\ %s e. %s ) /\\ %s e. %s )" % (S, D1, T, D3, F, FD)),
                     c.st("jca", [El, Rl], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2))],
             "( ( ( %s e. %s /\\ %s e. %s ) /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. %s ) )" % (S, D1, T, D3, F, FD, E, R, D2))
    return c.st("syl3anc", [Nl, a, kpsl, lem], "%s e. LW" % KCU(E, N, F, S, R, T))


KUT_H = ("T e. %s" % D3, ("D e. _V", ("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq)), KPS(Aa, NN))


def gen_kutd3():
    p = P("kutd3", "The constant values ` T ` with the type former sent to its values as a true proposition are constant values.")
    c = Ctx(p, KUT_H)
    g = c.get
    sT, sD, sA, sP, sQ, kp = g("T e. %s" % D3), g("D e. _V"), g("%s e. KEx" % Aa), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g(KPS(Aa, NN))
    tV = c.st("elexd", [sT], "T e. _V")
    nN = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    ofd = one_fd(p, c)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    # TF e. ( LW ^m D1 )
    c2 = Ctx(p, (c.t, "s e. %s" % D1))
    ch2 = [c.H, c2.H]
    L = lambda lab, st: up(p, lab, st, ch2)
    cu = kculw_at(p, c2, Aa, L(sA, "%s e. KEx" % Aa), NN, L(nN, "%s e. _om" % NN), ONE, L(ofd, "%s e. %s" % (ONE, FD)), "s", c2.get("s e. %s" % D1),
                  R0, L(r0, "%s e. %s" % (R0, D2)), "T", L(sT, "T e. %s" % D3), L(kp, KPS(Aa, NN)))
    tfb = TFbody("D", "T")
    f = p.st("fmptd", [cu, p.st("eqid", [], "%s = %s" % (tfb, tfb))], "( %s -> %s : %s --> LW )" % (c.H, tfb, D1))
    m = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D1),
                       p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D1, tfb, LWD1, tfb, D1))],
             "( %s e. %s <-> %s : %s --> LW )" % (tfb, LWD1, tfb, D1))
    tbm = c.st("mpbird", [f, c.st("a1i", [m], "( %s e. %s <-> %s : %s --> LW )" % (tfb, LWD1, tfb, D1))], "%s e. %s" % (tfb, LWD1))
    tfv = c.st("syl2anc", [sD, tV, p.st("ktfval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (TF("D", "T"), tfb))], "%s = %s" % (TF("D", "T"), tfb))
    tfm = c.st("eqeltrd", [tfv, tbm], "%s e. %s" % (TF("D", "T"), LWD1))
    # KUt
    utb = UTbody("D", "T")
    tf_ = c.st("syl", [sT, p.st("elmapi", [], "( T e. %s -> T : _om --> %s )" % (D3, LWD1))], "T : _om --> %s" % LWD1)
    c3 = Ctx(p, (c.t, "n e. _om"))
    ch3 = [c.H, c3.H]
    tn = c3.st("ffvelcdmd", [up(p, tf_, "T : _om --> %s" % LWD1, ch3), c3.get("n e. _om")], "( T ` n ) e. %s" % LWD1)
    ic = c3.st("ifcld", [up(p, tfm, "%s e. %s" % (TF("D", "T"), LWD1), ch3), tn], "if ( n = %s , %s , ( T ` n ) ) e. %s" % (I_, TF("D", "T"), LWD1))
    f2 = p.st("fmptd", [ic, p.st("eqid", [], "%s = %s" % (utb, utb))], "( %s -> %s : _om --> %s )" % (c.H, utb, LWD1))
    m2 = p.st("mp2an", [p.st("ovex", [], "%s e. _V" % LWD1), p.st("omex", [], "_om e. _V"),
                        p.st("elmapg", [], "( ( %s e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> %s ) )" % (LWD1, utb, D3, utb, LWD1))],
              "( %s e. %s <-> %s : _om --> %s )" % (utb, D3, utb, LWD1))
    ubm = c.st("mpbird", [f2, c.st("a1i", [m2], "( %s e. %s <-> %s : _om --> %s )" % (utb, D3, utb, LWD1))], "%s e. %s" % (utb, D3))
    utv = c.st("syl2anc", [sD, tV, p.st("kutval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (UT("D", "T"), utb))], "%s = %s" % (UT("D", "T"), utb))
    c.st("eqeltrd", [utv, ubm], "%s e. %s" % (UT("D", "T"), D3))
    p.done()


def gen_ktuinj():
    p = P("ktuinj", "Equal tuples of the last ` N ` values come from valuations that agree below ` N ` .")
    RQ = "( R e. _V /\\ Q e. _V )"
    TE = lambda n: "( R KTu %s ) = ( Q KTu %s )" % (n, n)
    AG = lambda n: "A. k e. %s ( R ` k ) = ( Q ` k )" % n
    PH = lambda n: "( %s -> ( %s -> %s ) )" % (RQ, TE(n), AG(n))
    cg = lambda a, b: p.st("!cong", [], "( x = %s -> ( %s <-> %s ) )" % (b, PH("x"), PH(b)))
    base = p.st("a1i", [p.st("a1i", [p.st("ral0", [], AG("(/)"))], "( %s -> %s )" % (TE("(/)"), AG("(/)")))], PH("(/)"))
    # step
    c = Ctx(p, (("y e. _om", PH("y")), RQ))
    g = c.get
    sR = c.st("simpld", [g(RQ)], "R e. _V")
    sQ = c.st("simprd", [g(RQ)], "Q e. _V")
    c2 = Ctx(p, (c.t, TE("suc y")))
    ch2 = [c.H, c2.H]
    L = lambda lab, st: up(p, lab, st, ch2)
    k1 = c2.st("syl2anc", [L(sR, "R e. _V"), L(g("y e. _om"), "y e. _om"), p.st("ktusuc", [], "( ( R e. _V /\\ y e. _om ) -> ( R KTu suc y ) = <. ( R ` y ) , ( R KTu y ) >. )")],
               "( R KTu suc y ) = <. ( R ` y ) , ( R KTu y ) >.")
    k2 = c2.st("syl2anc", [L(sQ, "Q e. _V"), L(g("y e. _om"), "y e. _om"), p.st("ktusuc", [], "( ( Q e. _V /\\ y e. _om ) -> ( Q KTu suc y ) = <. ( Q ` y ) , ( Q KTu y ) >. )")],
               "( Q KTu suc y ) = <. ( Q ` y ) , ( Q KTu y ) >.")
    e = c2.st("3eqtr3d", [c2.get(TE("suc y")), k1, k2], "<. ( R ` y ) , ( R KTu y ) >. = <. ( Q ` y ) , ( Q KTu y ) >.")
    oth = p.st("opth", [p.st("fvex", [], "( R ` y ) e. _V"), p.st("ovex", [], "( R KTu y ) e. _V")],
               "( <. ( R ` y ) , ( R KTu y ) >. = <. ( Q ` y ) , ( Q KTu y ) >. <-> ( ( R ` y ) = ( Q ` y ) /\\ ( R KTu y ) = ( Q KTu y ) ) )")
    bo = c2.st("sylib", [e, oth], "( ( R ` y ) = ( Q ` y ) /\\ ( R KTu y ) = ( Q KTu y ) )")
    ih = c2.st("mpd", [L(g(RQ), RQ), L(g(PH("y")), PH("y"))], "( %s -> %s )" % (TE("y"), AG("y")))
    ay = c2.st("mpd", [c2.st("simprd", [bo], TE("y")), ih], AG("y"))
    ey = c2.st("simpld", [bo], "( R ` y ) = ( Q ` y )")
    sn = c2.st("syl", [ey, p.st("biimpri", [p.st("ralsn", [p.st("vex", [], "y e. _V"), p.st("!cong", [], "( k = y -> ( ( R ` k ) = ( Q ` k ) <-> ( R ` y ) = ( Q ` y ) ) )")],
                                                          "( A. k e. { y } ( R ` k ) = ( Q ` k ) <-> ( R ` y ) = ( Q ` y ) )")],
                                         "( ( R ` y ) = ( Q ` y ) -> A. k e. { y } ( R ` k ) = ( Q ` k ) )")], "A. k e. { y } ( R ` k ) = ( Q ` k )")
    un = c2.st("sylibr", [c2.st("jca", [ay, sn], "( %s /\\ A. k e. { y } ( R ` k ) = ( Q ` k ) )" % AG("y")),
                          p.st("ralunb", [], "( A. k e. ( y u. { y } ) ( R ` k ) = ( Q ` k ) <-> ( %s /\\ A. k e. { y } ( R ` k ) = ( Q ` k ) ) )" % AG("y"))],
               "A. k e. ( y u. { y } ) ( R ` k ) = ( Q ` k )")
    su = c2.st("sylibr", [un, p.st("raleqi", [p.st("df-suc", [], "suc y = ( y u. { y } )")], "( %s <-> A. k e. ( y u. { y } ) ( R ` k ) = ( Q ` k ) )" % AG("suc y"))], AG("suc y"))
    st1 = p.st("ex", [su], "( %s -> ( %s -> %s ) )" % (c.H, TE("suc y"), AG("suc y")))
    st2 = p.st("ex", [st1], "( ( y e. _om /\\ %s ) -> %s )" % (PH("y"), PH("suc y")))
    st3 = p.st("ex", [st2], "( y e. _om -> ( %s -> %s ) )" % (PH("y"), PH("suc y")))
    ind = p.st("finds", [cg("x", "(/)"), cg("x", "y"), cg("x", "suc y"), cg("x", "N"), base, st3], "( N e. _om -> %s )" % PH("N"))
    p.st("impcom", [ind], "( ( %s /\\ N e. _om ) -> ( %s -> %s ) )" % (RQ, TE("N"), AG("N")))
    p.done()


G3 = "A. o e. %s ( %s e. _om /\\ %s e. KEx /\\ %s )" % (Mm, fo("o"), Bo("D", "o"), KPS(Bo("D", "o"), fo("o")))
SCt = ("S e. %s" % D1, "T e. %s" % D3)
DFt = ("D e. _V", ("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq), KPS(Aa, NN))
LBX = lambda o: KCU(Bo("D", o), fo(o), ONE, "S", "Z", UT("D", "T"))
UTD3 = "%s e. %s" % (UT("D", "T"), D3)


def ut_d3(p, c):
    """( H -> KUt e. D3 ) from the context facts T e. D3 , D e. _V , A , P , Q , KPS"""
    g = c.get
    h = c.st("3jca", [g("T e. %s" % D3), c.st("jca", [g("D e. _V"), c.st("3jca", [g("%s e. KEx" % Aa), g("%s e. _om" % Pp), g("%s e. _om" % Qq)], tstr(DFt[1]))], "( D e. _V /\\ %s )" % tstr(DFt[1])),
                      g(KPS(Aa, NN))], tstr(KUT_H))
    return c.st("syl", [h, p.st("kutd3", [], "( %s -> %s )" % (tstr(KUT_H), UTD3))], UTD3)


def g3_at(p, c, a, alab, g3lab):
    body = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (fo(o), Bo("D", o), KPS(Bo("D", o), fo(o)))
    x = rsp_at(p, c, "o", a, Mm, body, g3lab, alab)
    return c.st("simp1d", [x], "%s e. _om" % fo(a)), c.st("simp2d", [x], "%s e. KEx" % Bo("D", a)), c.st("simp3d", [x], KPS(Bo("D", a), fo(a)))


KLBEL_H = (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), "Z e. %s" % D2, "X e. %s" % LB("D", "S", "T", "Z"))


def gen_klbel():
    p = P("klbel", "A label is X constructor tag paired with X tuple of field values.")
    c = Ctx(p, KLBEL_H)
    g = c.get
    sS, sT, sD, sZ, aL = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("Z e. %s" % D2), g("X e. %s" % LB("D", "S", "T", "Z"))
    lbb = LBbody("D", "S", "T", "Z")
    lv = c.st("syl22anc", [sD, c.st("elexd", [sS], "S e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sZ], "Z e. _V"),
                           p.st("klbval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V ) ) -> %s = %s )" % (LB("D", "S", "T", "Z"), lbb))],
              "%s = %s" % (LB("D", "S", "T", "Z"), lbb))
    IU = lambda v: "U_ %s e. %s ( { %s } X. %s )" % (v, Mm, v, LBX(v))
    dl = p.st("df-laml", [], "%s = %s" % (lbb, IU("o")))
    cb = p.st("cbviunv", [p.st("!cong", [], "( o = c -> ( { o } X. %s ) = ( { c } X. %s ) )" % (LBX("o"), LBX("c")))], "%s = %s" % (IU("o"), IU("c")))
    a1 = c.st("eleqtrd", [aL, lv], "X e. %s" % lbb)
    a2 = c.st("eleqtrd", [a1, c.st("a1i", [p.st("eqtri", [dl, cb], "%s = %s" % (lbb, IU("c")))], "%s = %s" % (lbb, IU("c")))], "X e. %s" % IU("c"))
    ex_ = c.st("sylib", [a2, p.st("eliun", [], "( X e. %s <-> E. c e. %s X e. ( { c } X. %s ) )" % (IU("c"), Mm, LBX("c")))], "E. c e. %s X e. ( { c } X. %s )" % (Mm, LBX("c")))
    GOAL = "( ( 1st ` X ) e. %s /\\ ( 2nd ` X ) e. %s )" % (Mm, LBX("( 1st ` X )"))
    c2 = Ctx(p, ((c.t, "c e. %s" % Mm), "X e. ( { c } X. %s )" % LBX("c")))
    x6 = c2.st("sylib", [c2.get("X e. ( { c } X. %s )" % LBX("c")), p.st("elxp6", [], "( X e. ( { c } X. %s ) <-> ( X = <. ( 1st ` X ) , ( 2nd ` X ) >. /\\ ( ( 1st ` X ) e. { c } /\\ ( 2nd ` X ) e. %s ) ) )" % (LBX("c"), LBX("c")))],
                "( X = <. ( 1st ` X ) , ( 2nd ` X ) >. /\\ ( ( 1st ` X ) e. { c } /\\ ( 2nd ` X ) e. %s ) )" % LBX("c"))
    x7 = c2.st("simprd", [x6], "( ( 1st ` X ) e. { c } /\\ ( 2nd ` X ) e. %s )" % LBX("c"))
    eq = c2.st("syl", [c2.st("simpld", [x7], "( 1st ` X ) e. { c }"), p.st("elsni", [], "( ( 1st ` X ) e. { c } -> ( 1st ` X ) = c )")], "( 1st ` X ) = c")
    m1 = c2.st("eqeltrd", [eq, c2.get("c e. %s" % Mm)], "( 1st ` X ) e. %s" % Mm)
    xe = c2.st("syl", [eq, p.st("!cong", [], "( ( 1st ` X ) = c -> %s = %s )" % (LBX("( 1st ` X )"), LBX("c")))], "%s = %s" % (LBX("( 1st ` X )"), LBX("c")))
    m2 = c2.st("eleqtrrd", [c2.st("simprd", [x7], "( 2nd ` X ) e. %s" % LBX("c")), xe], "( 2nd ` X ) e. %s" % LBX("( 1st ` X )"))
    gg = c2.st("jca", [m1, m2], GOAL)
    r = p.st("rexlimdva", [p.st("ex", [gg], "( ( %s /\\ c e. %s ) -> ( X e. ( { c } X. %s ) -> %s ) )" % (c.H, Mm, LBX("c"), GOAL))], "( %s -> ( E. c e. %s X e. ( { c } X. %s ) -> %s ) )" % (c.H, Mm, LBX("c"), GOAL))
    c.st("mpd", [ex_, r], GOAL)
    p.done()


KVQXT_H = (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), (("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq), KPS(Aa, NN)), (G3, "Z e. %s" % D2, "X e. %s" % LB("D", "S", "T", "Z")))


def gen_kvqxt():
    p = P("kvqxt", "The valuation of a label is reached through the fields of its constructor, and the label's tuple is its tuple of field values.")
    c = Ctx(p, KVQXT_H)
    g = c.get
    sS, sT, sD, sZ, xL, g3 = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("Z e. %s" % D2), g("X e. %s" % LB("D", "S", "T", "Z")), g(G3)
    ut = ut_d3(p, c)
    UTt = UT("D", "T")
    o1 = "( 1st ` X )"
    n_ = fo(o1)
    E1 = Bo("D", o1)
    kl = c.st("syl3anc", [c.st("3jca", [sS, sT, sD], "( S e. %s /\\ T e. %s /\\ D e. _V )" % (D1, D3)), sZ, xL,
                          p.st("klbel", [], "( ( ( S e. %s /\\ T e. %s /\\ D e. _V ) /\\ Z e. %s /\\ X e. %s ) -> ( %s e. %s /\\ ( 2nd ` X ) e. %s ) )" % (D1, D3, D2, LB("D", "S", "T", "Z"), o1, Mm, LBX(o1)))],
              "( %s e. %s /\\ ( 2nd ` X ) e. %s )" % (o1, Mm, LBX(o1)))
    oM = c.st("simpld", [kl], "%s e. %s" % (o1, Mm))
    tX = c.st("simprd", [kl], "( 2nd ` X ) e. %s" % LBX(o1))
    nO, eK, kp = g3_at(p, c, o1, oM, g3)
    ofd = one_fd(p, c)
    # ( ONE ` q ) C_ 1o
    c2 = Ctx(p, (c.t, "q e. %s" % D2))
    fv1 = c2.st("syl", [c2.get("q e. %s" % D2), p.st("fvmpt", [p.st("!cong", [], "( h = q -> 1o = 1o )"), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                                   "( q e. %s -> ( %s ` q ) = 1o )" % (D2, ONE))], "( %s ` q ) = 1o" % ONE)
    ss1 = c2.st("eqsstrd", [fv1, c2.st("a1i", [p.st("ssid", [], "1o C_ 1o")], "1o C_ 1o")], "( %s ` q ) C_ 1o" % ONE)
    al1 = p.st("ralrimiva", [ss1], "( %s -> A. q e. %s ( %s ` q ) C_ 1o )" % (c.H, D2, ONE))
    XTq = KXT(E1, n_, "S", "Z", UTt)
    BODY = lambda e, r: "( %s -> A. z e. %s E. q e. %s ( z = ( q KTu %s ) /\\ (/) e. ( %s ` q ) ) )" % (KPS(e, n_), KCU(e, n_, ONE, "S", r, UTt), KXT(e, n_, "S", r, UTt), n_, ONE)
    CT = "( ( S e. %s /\\ %s e. %s ) /\\ ( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o ) )" % (D1, UTt, D3, ONE, FD, D2, ONE)
    ki = p.st("kcuinv", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (n_, CT, D2, BODY("e", "r")))
    ct = c.st("jca", [c.st("jca", [sS, ut], "( S e. %s /\\ %s e. %s )" % (D1, UTt, D3)), c.st("jca", [ofd, al1], "( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o )" % (ONE, FD, D2, ONE))], CT)
    al = c.st("sylc", [nO, ct, ki], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (E1, BODY("e", "r"), BODY(E1, "r"))), p.st("!cong", [], "( r = Z -> ( %s <-> %s ) )" % (BODY(E1, "r"), BODY(E1, "Z")))],
               "( ( %s e. KEx /\\ Z e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (E1, D2, D2, BODY("e", "r"), BODY(E1, "Z")))
    b1 = c.st("sylc", [c.st("jca", [eK, sZ], "( %s e. KEx /\\ Z e. %s )" % (E1, D2)), al, r2], BODY(E1, "Z"))
    b2 = c.st("mpd", [kp, b1], "A. z e. %s E. q e. %s ( z = ( q KTu %s ) /\\ (/) e. ( %s ` q ) )" % (LBX(o1), XTq, n_, ONE))
    PHz = lambda z: "E. q e. %s ( %s = ( q KTu %s ) /\\ (/) e. ( %s ` q ) )" % (XTq, z, n_, ONE)
    ex1 = rsp_at(p, c, "z", "( 2nd ` X )", LBX(o1), PHz, b2, tX)
    PH = lambda q: "( 2nd ` X ) = ( %s KTu %s )" % (q, n_)
    ex2 = c.st("syl", [ex1, p.st("reximi", [p.st("simpl", [], "( ( %s /\\ (/) e. ( %s ` q ) ) -> %s )" % (PH("q"), ONE, PH("q")))], "( %s -> E. q e. %s %s )" % (PHz("( 2nd ` X )"), XTq, PH("q")))],
               "E. q e. %s %s" % (XTq, PH("q")))
    # uniqueness
    c3 = Ctx(p, (c.t, ("q e. %s" % XTq, "w e. %s" % XTq)))
    c4 = Ctx(p, (c3.t, (PH("q"), PH("w"))))
    ch4 = [c.H, c3.H, c4.H]
    L4 = lambda lab, st: up(p, lab, st, ch4)
    tq = c4.st("eqtr3d", [c4.get(PH("q")), c4.get(PH("w"))], "( q KTu %s ) = ( w KTu %s )" % (n_, n_))
    tj = c4.st("syl", [c4.st("jca", [c4.st("a1i", [p.st("pm3.2i", [p.st("vex", [], "q e. _V"), p.st("vex", [], "w e. _V")], "( q e. _V /\\ w e. _V )")], "( q e. _V /\\ w e. _V )"), L4(nO, "%s e. _om" % n_)],
                                     "( ( q e. _V /\\ w e. _V ) /\\ %s e. _om )" % n_),
                       p.st("ktuinj", [], "( ( ( q e. _V /\\ w e. _V ) /\\ %s e. _om ) -> ( ( q KTu %s ) = ( w KTu %s ) -> A. k e. %s ( q ` k ) = ( w ` k ) ) )" % (n_, n_, n_, n_))],
               "( ( q KTu %s ) = ( w KTu %s ) -> A. k e. %s ( q ` k ) = ( w ` k ) )" % (n_, n_, n_))
    ag = c4.st("mpd", [tq, tj], "A. k e. %s ( q ` k ) = ( w ` k )" % n_)
    cbv = p.st("cbvralvw", [p.st("!cong", [], "( k = j -> ( ( q ` k ) = ( w ` k ) <-> ( q ` j ) = ( w ` j ) ) )")],
               "( A. k e. %s ( q ` k ) = ( w ` k ) <-> A. j e. %s ( q ` j ) = ( w ` j ) )" % (n_, n_))
    ag2 = c4.st("sylib", [ag, cbv], "A. j e. %s ( q ` j ) = ( w ` j )" % n_)
    KX = "( ( ( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) ) /\\ ( q e. %s /\\ w e. %s /\\ A. j e. %s ( q ` j ) = ( w ` j ) ) ) -> q = w )" % (
        D1, D2, UTt, D3, E1, E1, n_, KPS(E1, n_), KPS(E1, n_), XTq, XTq, n_)
    kpl = L4(kp, KPS(E1, n_))
    kx = c4.st("syl2anc", [c4.st("3jca", [c4.st("3jca", [L4(sS, "S e. %s" % D1), L4(sZ, "Z e. %s" % D2), L4(ut, "%s e. %s" % (UTt, D3))], "( S e. %s /\\ Z e. %s /\\ %s e. %s )" % (D1, D2, UTt, D3)),
                                         c4.st("3jca", [L4(eK, "%s e. KEx" % E1), L4(eK, "%s e. KEx" % E1), L4(nO, "%s e. _om" % n_)], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (E1, E1, n_)),
                                         c4.st("jca", [kpl, kpl], "( %s /\\ %s )" % (KPS(E1, n_), KPS(E1, n_)))],
                                   "( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) )" % (D1, D2, UTt, D3, E1, E1, n_, KPS(E1, n_), KPS(E1, n_))),
                           c4.st("3jca", [up(p, c3.get("q e. %s" % XTq), "q e. %s" % XTq, [c3.H, c4.H]), up(p, c3.get("w e. %s" % XTq), "w e. %s" % XTq, [c3.H, c4.H]), ag2],
                                 "( q e. %s /\\ w e. %s /\\ A. j e. %s ( q ` j ) = ( w ` j ) )" % (XTq, XTq, n_)),
                           p.st("kxteq", [], KX)], "q = w")
    u1 = p.st("ex", [kx], "( %s -> ( ( %s /\\ %s ) -> q = w ) )" % (c3.H, PH("q"), PH("w")))
    u2 = p.st("ralrimivva", [u1], "( %s -> A. q e. %s A. w e. %s ( ( %s /\\ %s ) -> q = w ) )" % (c.H, XTq, XTq, PH("q"), PH("w")))
    eu = c.st("sylibr", [c.st("jca", [ex2, u2], "( E. q e. %s %s /\\ A. q e. %s A. w e. %s ( ( %s /\\ %s ) -> q = w ) )" % (XTq, PH("q"), XTq, XTq, PH("q"), PH("w"))),
                         p.st("reu4", [p.st("!cong", [], "( q = w -> ( %s <-> %s ) )" % (PH("q"), PH("w")))],
                              "( E! q e. %s %s <-> ( E. q e. %s %s /\\ A. q e. %s A. w e. %s ( ( %s /\\ %s ) -> q = w ) ) )" % (XTq, PH("q"), XTq, PH("q"), XTq, XTq, PH("q"), PH("w")))],
              "E! q e. %s %s" % (XTq, PH("q")))
    VB = "( iota_ q e. %s %s )" % (XTq, PH("q"))
    VQX = VQ("D", "S", "T", "Z", "X")
    assert VQbody("D", "S", "T", "Z", "X") == VB
    hv = c.st("jca", [c.st("jca", [sD, c.st("elexd", [sS], "S e. _V")], "( D e. _V /\\ S e. _V )"),
                      c.st("3jca", [c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sZ], "Z e. _V"), c.st("elexd", [xL], "X e. _V")], "( T e. _V /\\ Z e. _V /\\ X e. _V )")],
              "( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ X e. _V ) )")
    vv = c.st("syl", [hv, p.st("kvqval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ X e. _V ) ) -> %s = %s )" % (VQX, VB))], "%s = %s" % (VQX, VB))
    GL = lambda v: "( %s e. %s /\\ %s )" % (v, XTq, PH(v))
    ex3 = c.st("sylib", [ex2, p.st("cbvrexvw", [p.st("!cong", [], "( q = w -> ( %s <-> %s ) )" % (PH("q"), PH("w")))], "( E. q e. %s %s <-> E. w e. %s %s )" % (XTq, PH("q"), XTq, PH("w")))],
               "E. w e. %s %s" % (XTq, PH("w")))
    c5 = Ctx(p, ((c.t, "w e. %s" % XTq), PH("w")))
    ch5 = [c.H, tstr((c.t, "w e. %s" % XTq)), c5.H]
    L5 = lambda lab, st: up(p, lab, st, ch5)
    wX = c5.get("w e. %s" % XTq)
    r2a = p.st("riota2", [p.st("!cong", [], "( q = w -> ( %s <-> %s ) )" % (PH("q"), PH("w")))], "( ( w e. %s /\\ E! q e. %s %s ) -> ( %s <-> %s = w ) )" % (XTq, XTq, PH("q"), PH("w"), VB))
    bw = c5.st("syl2anc", [wX, L5(eu, "E! q e. %s %s" % (XTq, PH("q"))), r2a], "( %s <-> %s = w )" % (PH("w"), VB))
    vw = c5.st("mpbid", [c5.get(PH("w")), bw], "%s = w" % VB)
    qw = c5.st("eqtrd", [L5(vv, "%s = %s" % (VQX, VB)), vw], "%s = w" % VQX)
    bi = c5.st("syl", [qw, p.st("!cong", [], "( %s = w -> ( %s <-> %s ) )" % (VQX, GL(VQX), GL("w")))], "( %s <-> %s )" % (GL(VQX), GL("w")))
    gw = c5.st("mpbird", [c5.st("jca", [wX, c5.get(PH("w"))], GL("w")), bi], GL(VQX))
    rl = p.st("rexlimdva", [p.st("ex", [gw], "( ( %s /\\ w e. %s ) -> ( %s -> %s ) )" % (c.H, XTq, PH("w"), GL(VQX)))], "( %s -> ( E. w e. %s %s -> %s ) )" % (c.H, XTq, PH("w"), GL(VQX)))
    c.st("mpd", [ex3, rl], GL(VQX))
    p.done()


def kxtsh_q(p, c, E, El, R, Rl, N, Nl, kpsl, T, Tl, u, ul, kv="k"):
    """( H -> ( u e. D2 /\\ A. v e. _om ( u ` ( N +o v ) ) = ( R ` v ) ) ) from kxtsh at constant values T"""
    CTXs = "( S e. %s /\\ %s e. %s )" % (D1, T, D3)
    concl = lambda e, r: "A. x e. %s ( x e. %s /\\ A. y e. _om ( x ` ( %s +o y ) ) = ( %s ` y ) )" % (KXT(e, N, "S", r, T), D2, N, r)
    body = lambda e, r: "( %s -> %s )" % (KPS(e, N, kv), concl(e, r))
    k = p.st("kxtsh", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (N, CTXs, D2, body("e", "r")))
    ctx = c.st("jca", [c.get("S e. %s" % D1), Tl], CTXs)
    allr = c.st("sylc", [Nl, ctx, k], "A. e e. KEx A. r e. %s %s" % (D2, body("e", "r")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (E, body("e", "r"), body(E, "r"))),
                          p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R, body(E, "r"), body(E, R)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (E, R, D2, D2, body("e", "r"), body(E, R)))
    b = c.st("sylc", [c.st("jca", [El, Rl], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2)), allr, r2s], body(E, R))
    cc = c.st("mpd", [kpsl, b], concl(E, R))
    return rsp_at(p, c, "x", u, KXT(E, N, "S", R, T), lambda q: "( %s e. %s /\\ A. y e. _om ( %s ` ( %s +o y ) ) = ( %s ` y ) )" % (q, D2, q, N, R), cc, ul)


LBH = (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), (("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq), KPS(Aa, NN)), (G3, "Z e. %s" % D2, "%s e. _om" % Mm))
DOMSL = lambda U, Z="Z": "A. o e. %s A. k e. %s A. q e. %s %s e. %s" % (Mm, fo("o"), KXT(Bo("D", "o"), "k", "S", Z, UT("D", "T")), KI(DM("D", "o", "k"), W("S", "q", UT("D", "T"))), U)
LBHU = (LBH[0], LBH[1], (G3, "Z e. %s" % D2, ("U e. Univ", "%s e. U" % Mm, ("1o e. U", DOMSL("U")))))


def lb_val(p, c):
    g = c.get
    sS, sT, sD, sZ = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("Z e. %s" % D2)
    lbb = LBbody("D", "S", "T", "Z")
    return c.st("syl22anc", [sD, c.st("elexd", [sS], "S e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sZ], "Z e. _V"),
                             p.st("klbval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V ) ) -> %s = %s )" % (LB("D", "S", "T", "Z"), lbb))],
                "%s = %s" % (LB("D", "S", "T", "Z"), lbb))


def gen_klblw():
    p = P("klblw", "The labels of the trees of an inductive declaration form a set in ` LW ` .")
    c = Ctx(p, LBH)
    g = c.get
    sS, sZ, sM, g3 = g("S e. %s" % D1), g("Z e. %s" % D2), g("%s e. _om" % Mm), g(G3)
    ut = ut_d3(p, c)
    ofd = one_fd(p, c)
    lv = lb_val(p, c)
    lbb = LBbody("D", "S", "T", "Z")

    def pa(c2):
        ch2 = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch2)
        nO, eK, kp = g3_at(p, c2, "c", c2.get("c e. %s" % Mm), L(g3, G3))
        return kculw_at(p, c2, Bo("D", "c"), eK, fo("c"), nO, ONE, L(ofd, "%s e. %s" % (ONE, FD)), "S", L(sS, "S e. %s" % D1), "Z", L(sZ, "Z e. %s" % D2),
                        UT("D", "T"), L(ut, UTD3), kp)
    al = ral_intro(p, c, "o", "c", Mm, lambda o: "%s e. LW" % LBX(o), pa)
    ml = c.st("syl", [sM, p.st("kuomlw", [], "( %s e. _om -> %s e. LW )" % (Mm, Mm))], "%s e. LW" % Mm)
    ll = c.st("syl2anc", [ml, al, p.st("kulaml", [], "( ( %s e. LW /\\ A. o e. %s %s e. LW ) -> %s e. LW )" % (Mm, Mm, LBX("o"), lbb))], "%s e. LW" % lbb)
    c.st("eqeltrd", [lv, ll], "%s e. LW" % LB("D", "S", "T", "Z"))
    p.done()


def gen_klbu():
    p = P("klbu", "The labels of the trees of an inductive declaration form a set in a Grothendieck universe containing the field domains.")
    c = Ctx(p, LBHU)
    g = c.get
    sS, sZ, g3, sU, mU, oU, dl = g("S e. %s" % D1), g("Z e. %s" % D2), g(G3), g("U e. Univ"), g("%s e. U" % Mm), g("1o e. U"), g(DOMSL("U"))
    ut = ut_d3(p, c)
    ofd = one_fd(p, c)
    lv = lb_val(p, c)
    lbb = LBbody("D", "S", "T", "Z")
    UTt = UT("D", "T")

    def pa(c2):
        ch2 = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch2)
        cM = c2.get("c e. %s" % Mm)
        nO, eK, kp = g3_at(p, c2, "c", cM, L(g3, G3))
        Ec = Bo("D", "c")
        DOMSc = "A. k e. %s A. q e. %s %s e. U" % (fo("c"), KXT(Ec, "k", "S", "Z", UTt), KI(DM("D", "c", "k"), W("S", "q", UTt)))
        dc = rsp_at(p, c2, "o", "c", Mm, lambda o: "A. k e. %s A. q e. %s %s e. U" % (fo(o), KXT(Bo("D", o), "k", "S", "Z", UTt), KI(DM("D", o, "k"), W("S", "q", UTt))), L(dl, DOMSL("U")), cM)
        XTc = KXT(Ec, fo("c"), "S", "Z", UTt)

        # ( ONE ` q ) e. U for every valuation
        c3 = Ctx(p, (c2.t, "w e. %s" % XTc))
        ch3 = ch2 + [c3.H]
        fv = c3.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("!cong", [], "( h = w -> 1o = 1o )"),
                               c3.st("simpld", [kxtsh_q(p, c3, Ec, up(p, eK, "%s e. KEx" % Ec, [c2.H, c3.H]), "Z", up(p, sZ, "Z e. %s" % D2, ch3), fo("c"), up(p, nO, "%s e. _om" % fo("c"), [c2.H, c3.H]),
                                                         up(p, kp, KPS(Ec, fo("c")), [c2.H, c3.H]), UTt, up(p, ut, UTD3, ch3), "w", c3.get("w e. %s" % XTc))], "w e. %s" % D2),
                               c3.st("a1i", [p.st("1oex", [], "1o e. _V")], "1o e. _V")], "( %s ` w ) = 1o" % ONE)
        fvu = c3.st("eqeltrd", [fv, up(p, oU, "1o e. U", ch3)], "( %s ` w ) e. U" % ONE)
        fvw = p.st("ralrimiva", [fvu], "( %s -> A. w e. %s ( %s ` w ) e. U )" % (c2.H, XTc, ONE))
        fva = c2.st("sylib", [fvw, p.st("cbvralvw", [p.st("!cong", [], "( w = q -> ( ( %s ` w ) e. U <-> ( %s ` q ) e. U ) )" % (ONE, ONE))],
                                         "( A. w e. %s ( %s ` w ) e. U <-> A. q e. %s ( %s ` q ) e. U )" % (XTc, ONE, XTc, ONE))], "A. q e. %s ( %s ` q ) e. U" % (XTc, ONE))
        CT = "( ( ( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s ) /\\ U e. Univ ) /\\ ( %s e. KEx /\\ Z e. %s ) )" % (D1, UTt, D3, ONE, FD, Ec, D2)
        ct = c2.st("jca", [c2.st("jca", [c2.st("jca", [c2.st("jca", [L(sS, "S e. %s" % D1), L(ut, UTD3)], "( S e. %s /\\ %s e. %s )" % (D1, UTt, D3)), L(ofd, "%s e. %s" % (ONE, FD))],
                                                       "( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s )" % (D1, UTt, D3, ONE, FD)), L(sU, "U e. Univ")],
                                         "( ( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s ) /\\ U e. Univ )" % (D1, UTt, D3, ONE, FD)),
                           c2.st("jca", [eK, L(sZ, "Z e. %s" % D2)], "( %s e. KEx /\\ Z e. %s )" % (Ec, D2))], CT)
        an = c2.st("3jca", [kp, dc, fva], "( %s /\\ %s /\\ A. q e. %s ( %s ` q ) e. U )" % (KPS(Ec, fo("c")), DOMSc, XTc, ONE))
        lem = p.st("kcugruc", [], "( ( ( %s e. _om /\\ %s ) /\\ ( %s /\\ %s /\\ A. q e. %s ( %s ` q ) e. U ) ) -> %s e. U )" % (fo("c"), CT, KPS(Ec, fo("c")), DOMSc, XTc, ONE, LBX("c")))
        return c2.st("syl2anc", [c2.st("jca", [nO, ct], "( %s e. _om /\\ %s )" % (fo("c"), CT)), an, lem], "%s e. U" % LBX("c"))
    al = ral_intro(p, c, "o", "c", Mm, lambda o: "%s e. U" % LBX(o), pa)
    ll = c.st("syl3anc", [sU, mU, al, p.st("lamlgru", [], "( ( U e. Univ /\\ %s e. U /\\ A. o e. %s %s e. U ) -> %s e. U )" % (Mm, Mm, LBX("o"), lbb))], "%s e. U" % lbb)
    c.st("eqeltrd", [lv, ll], "%s e. U" % LB("D", "S", "T", "Z"))
    p.done()



def gen_ksbk():
    p = P("ksbk", "The number of positions from position ` o ` on in ` N ` .")
    c = Ctx(p, ("N e. _om", "o e. N"))
    nN, oN = c.get("N e. _om"), c.get("o e. N")
    oo = c.st("syl2anc", [oN, nN, p.st("elnn", [], "( ( o e. N /\\ N e. _om ) -> o e. _om )")], "o e. _om")
    ss = c.st("syl2anc", [c.st("syl", [nN, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), oN, p.st("ordelss", [], "( ( Ord N /\\ o e. N ) -> o C_ N )")], "o C_ N")
    ex = c.st("mpbid", [ss, c.st("syl2anc", [oo, nN, p.st("nnawordex", [], "( ( o e. _om /\\ N e. _om ) -> ( o C_ N <-> E. m e. _om ( o +o m ) = N ) )")],
                                  "( o C_ N <-> E. m e. _om ( o +o m ) = N )")], "E. m e. _om ( o +o m ) = N")
    cm = Ctx(p, (c.t, "m e. _om"))
    ce = Ctx(p, (cm.t, "( o +o m ) = N"))
    mm, e = ce.get("m e. _om"), ce.get("( o +o m ) = N")
    o3 = up(p, oo, "o e. _om", [c.H, cm.H, ce.H])
    k0 = ce.st("syl2anc", [o3, mm, p.st("ksbadd", [], "( ( o e. _om /\\ m e. _om ) -> ( KSb ` <. ( o +o m ) , o >. ) = m )")], "( KSb ` <. ( o +o m ) , o >. ) = m")
    k1 = ce.st("eqtr3d", [ce.st("syl", [e, p.st("!cong", [], "( ( o +o m ) = N -> ( KSb ` <. ( o +o m ) , o >. ) = ( KSb ` <. N , o >. ) )")], "( KSb ` <. ( o +o m ) , o >. ) = ( KSb ` <. N , o >. )"), k0],
                "( KSb ` <. N , o >. ) = m")
    G = lambda x: "( %s e. _om /\\ ( o +o %s ) = N )" % (x, x)
    g = ce.st("mpbird", [ce.st("jca", [mm, e], G("m")), ce.st("syl", [k1, p.st("!cong", [], "( ( KSb ` <. N , o >. ) = m -> ( %s <-> %s ) )" % (G("( KSb ` <. N , o >. )"), G("m")))],
                                                              "( %s <-> %s )" % (G("( KSb ` <. N , o >. )"), G("m")))], G("( KSb ` <. N , o >. )"))
    r = p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( ( o +o m ) = N -> %s ) )" % (cm.H, G("( KSb ` <. N , o >. )")))], "( %s -> ( E. m e. _om ( o +o m ) = N -> %s ) )" % (c.H, G("( KSb ` <. N , o >. )")))
    c.st("mpd", [ex, r], G("( KSb ` <. N , o >. )"))
    p.done()


def INNER(X):
    o = "( 1st ` %s )" % X
    dm = DM("D", o, "k")
    return "LamL k e. %s %s" % (RP("D", o), KCU(dm, NY(dm), ONE, "S", SH(VQ("D", "S", "T", "Z", X), KSB(fo(o), "k")), UT("D", "T")))


def gen_kbrim():
    p = P("kbrim", "The branching set of a label: its recursive positions with tuples of values of the binders of their domains.")
    c = Ctx(p, KLBEL_H)
    g = c.get
    sS, sT, sD, sZ, xL = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("Z e. %s" % D2), g("X e. %s" % LB("D", "S", "T", "Z"))
    brb = BRbody("D", "S", "T", "Z")
    assert brb == "LamL a e. %s %s" % (LB("D", "S", "T", "Z"), INNER("a")), (brb[:200], INNER("a")[:100])
    bv = c.st("syl22anc", [sD, c.st("elexd", [sS], "S e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sZ], "Z e. _V"),
                           p.st("kbrval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V ) ) -> %s = %s )" % (BR("D", "S", "T", "Z"), brb))],
              "%s = %s" % (BR("D", "S", "T", "Z"), brb))
    im = c.st("imaeq1d", [bv], "( %s \" { X } ) = ( %s \" { X } )" % (BR("D", "S", "T", "Z"), brb))
    lb = c.st("syl", [xL, p.st("lamlbeta", [p.st("!cong", [], "( a = X -> %s = %s )" % (INNER("a"), INNER("X")))],
                                "( X e. %s -> ( %s \" { X } ) = %s )" % (LB("D", "S", "T", "Z"), brb, INNER("X")))], "( %s \" { X } ) = %s" % (brb, INNER("X")))
    c.st("eqtrd", [im, lb], "( %s \" { X } ) = %s" % (BR("D", "S", "T", "Z"), INNER("X")))
    p.done()


G3R = "A. o e. %s A. k e. %s ( %s e. KEx /\\ %s e. _om /\\ %s )" % (Mm, RP("D", "o"), DM("D", "o", "k"), NY(DM("D", "o", "k")), KPS(DM("D", "o", "k"), NY(DM("D", "o", "k")), "j"))
KBR_H = (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), (("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq), KPS(Aa, NN)), ((G3, G3R), "Z e. %s" % D2, "X e. %s" % LB("D", "S", "T", "Z")))


def br_common(p, c):
    """facts used by kbrlw and kbru"""
    g = c.get
    sS, sT, sD, sZ, xL, g3, g3r = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("Z e. %s" % D2), g("X e. %s" % LB("D", "S", "T", "Z")), g(G3), g(G3R)
    o1 = "( 1st ` X )"
    kl = c.st("syl3anc", [c.st("3jca", [sS, sT, sD], "( S e. %s /\\ T e. %s /\\ D e. _V )" % (D1, D3)), sZ, xL,
                          p.st("klbel", [], "( ( ( S e. %s /\\ T e. %s /\\ D e. _V ) /\\ Z e. %s /\\ X e. %s ) -> ( %s e. %s /\\ ( 2nd ` X ) e. %s ) )" % (D1, D3, D2, LB("D", "S", "T", "Z"), o1, Mm, LBX(o1)))],
              "( %s e. %s /\\ ( 2nd ` X ) e. %s )" % (o1, Mm, LBX(o1)))
    oM = c.st("simpld", [kl], "%s e. %s" % (o1, Mm))
    nO, eK, kp = g3_at(p, c, o1, oM, g3)
    vq = c.st("syl", [c.st("3jca", [c.st("3jca", [sS, sT, sD], "( S e. %s /\\ T e. %s /\\ D e. _V )" % (D1, D3)),
                                    c.st("jca", [c.st("3jca", [g("%s e. KEx" % Aa), g("%s e. _om" % Pp), g("%s e. _om" % Qq)], tstr(DFt[1])), g(KPS(Aa, NN))], "( %s /\\ %s )" % (tstr(DFt[1]), KPS(Aa, NN))),
                                    c.st("3jca", [g3, sZ, xL], "( %s /\\ Z e. %s /\\ X e. %s )" % (G3, D2, LB("D", "S", "T", "Z")))], tstr(KVQXT_H)),
                      p.st("kvqxt", [], "( %s -> ( %s e. %s /\\ ( 2nd ` X ) = ( %s KTu %s ) ) )" % (tstr(KVQXT_H), VQ("D", "S", "T", "Z", "X"), KXT(Bo("D", o1), fo(o1), "S", "Z", UT("D", "T")), VQ("D", "S", "T", "Z", "X"), fo(o1)))],
              "( %s e. %s /\\ ( 2nd ` X ) = ( %s KTu %s ) )" % (VQ("D", "S", "T", "Z", "X"), KXT(Bo("D", o1), fo(o1), "S", "Z", UT("D", "T")), VQ("D", "S", "T", "Z", "X"), fo(o1)))
    vqx = c.st("simpld", [vq], "%s e. %s" % (VQ("D", "S", "T", "Z", "X"), KXT(Bo("D", o1), fo(o1), "S", "Z", UT("D", "T"))))
    ut = ut_d3(p, c)
    vd = c.st("simpld", [kxtsh_q(p, c, Bo("D", o1), eK, "Z", sZ, fo(o1), nO, kp, UT("D", "T"), ut, VQ("D", "S", "T", "Z", "X"), vqx)], "%s e. %s" % (VQ("D", "S", "T", "Z", "X"), D2))
    rpv = c.st("syl2anc", [sD, c.st("elexd", [oM], "%s e. _V" % o1), p.st("krpval", [], "( ( D e. _V /\\ %s e. _V ) -> %s = { k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ { %s } ) ) = 1o } )" % (o1, RP("D", o1), fo(o1), DM("D", o1, "k"), I_))],
               "%s = { k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ { %s } ) ) = 1o }" % (RP("D", o1), fo(o1), DM("D", o1, "k"), I_))
    rss = c.st("eqsstrd", [rpv, c.st("a1i", [p.st("ssrab2", [], "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ { %s } ) ) = 1o } C_ %s" % (fo(o1), DM("D", o1, "k"), I_, fo(o1)))],
                                                            "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ { %s } ) ) = 1o } C_ %s" % (fo(o1), DM("D", o1, "k"), I_, fo(o1)))], "%s C_ %s" % (RP("D", o1), fo(o1)))
    bim = c.st("syl3anc", [c.st("3jca", [sS, sT, sD], "( S e. %s /\\ T e. %s /\\ D e. _V )" % (D1, D3)), sZ, xL,
                           p.st("kbrim", [], "( ( ( S e. %s /\\ T e. %s /\\ D e. _V ) /\\ Z e. %s /\\ X e. %s ) -> ( %s \" { X } ) = %s )" % (D1, D3, D2, LB("D", "S", "T", "Z"), BR("D", "S", "T", "Z"), INNER("X")))],
               "( %s \" { X } ) = %s" % (BR("D", "S", "T", "Z"), INNER("X")))
    VQX = VQ("D", "S", "T", "Z", "X")
    return dict(oM=(oM, "%s e. %s" % (o1, Mm)), nO=(nO, "%s e. _om" % fo(o1)), eK=(eK, "%s e. KEx" % Bo("D", o1)), kp=(kp, KPS(Bo("D", o1), fo(o1))),
                vd=(vd, "%s e. %s" % (VQX, D2)), vqx=(vqx, "%s e. %s" % (VQX, KXT(Bo("D", o1), fo(o1), "S", "Z", UT("D", "T")))), ut=(ut, UTD3),
                rss=(rss, "%s C_ %s" % (RP("D", o1), fo(o1))), bim=(bim, "( %s \" { X } ) = %s" % (BR("D", "S", "T", "Z"), INNER("X"))), g3r=(g3r, G3R),
                sS=(sS, "S e. %s" % D1), sZ=(sZ, "Z e. %s" % D2))


def lift(p, com, ch):
    return {k: up(p, lab, st, ch) for k, (lab, st) in com.items()}


def labs(com):
    return {k: lab for k, (lab, st) in com.items()}



def br_at(p, c, com, b, bl, sbk="ksbk"):
    """facts at a recursive position b of the label X: DM e. KEx , NY e. _om , KPS , KSB e. _om , b + KSB = f , SH e. D2"""
    g = c.get
    o1 = "( 1st ` X )"
    f1 = fo(o1)
    dm = DM("D", o1, b)
    x1 = rsp_at(p, c, "o", o1, Mm, lambda o: "A. k e. %s ( %s e. KEx /\\ %s e. _om /\\ %s )" % (RP("D", o), DM("D", o, "k"), NY(DM("D", o, "k")), KPS(DM("D", o, "k"), NY(DM("D", o, "k")), "j")), com["g3r"], com["oM"])
    x2 = rsp_at(p, c, "k", b, RP("D", o1), lambda k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM("D", o1, k), NY(DM("D", o1, k)), KPS(DM("D", o1, k), NY(DM("D", o1, k)), "j")), x1, bl)
    dK, nY, kpd = c.st("simp1d", [x2], "%s e. KEx" % dm), c.st("simp2d", [x2], "%s e. _om" % NY(dm)), c.st("simp3d", [x2], KPS(dm, NY(dm), "j"))
    bf = c.st("sseldd", [com["rss"], bl], "%s e. %s" % (b, f1))
    kk = c.st("syl2anc", [com["nO"], bf, p.st(sbk, [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (f1, b, f1, KSB(f1, b), b, KSB(f1, b), f1))],
              "( %s e. _om /\\ ( %s +o %s ) = %s )" % (KSB(f1, b), b, KSB(f1, b), f1))
    ko, ke = c.st("simpld", [kk], "%s e. _om" % KSB(f1, b)), c.st("simprd", [kk], "( %s +o %s ) = %s" % (b, KSB(f1, b), f1))
    VQX = VQ("D", "S", "T", "Z", "X")
    shd = c.st("syl2anc", [com["vd"], ko, p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (VQX, D2, KSB(f1, b), SH(VQX, KSB(f1, b)), D2))], "%s e. %s" % (SH(VQX, KSB(f1, b)), D2))
    return dict(dK=dK, nY=nY, kpd=kpd, bf=bf, ko=ko, ke=ke, shd=shd)


def gen_kbrlw():
    p = P("kbrlw", "The branching set of a label is a set in ` LW ` .")
    c = Ctx(p, KBR_H)
    g = c.get
    com = br_common(p, c)
    cl = labs(com)
    o1 = "( 1st ` X )"
    f1 = fo(o1)
    fl = c.st("syl", [cl["nO"], p.st("kuomlw", [], "( %s e. _om -> %s e. LW )" % (f1, f1))], "%s e. LW" % f1)
    rl = c.st("syl3anc", [c.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ"), fl, cl["rss"], p.st("gruss", [], "( ( LW e. Univ /\\ %s e. LW /\\ %s C_ %s ) -> %s e. LW )" % (f1, RP("D", o1), f1, RP("D", o1)))],
              "%s e. LW" % RP("D", o1))
    VQX = VQ("D", "S", "T", "Z", "X")
    BODY = lambda k: KCU(DM("D", o1, k), NY(DM("D", o1, k)), ONE, "S", SH(VQX, KSB(f1, k)), UT("D", "T"))

    ofd = one_fd(p, c)

    def pb(c2):
        ch2 = [c.H, c2.H]
        cm = lift(p, com, ch2)
        ba = br_at(p, c2, cm, "b", c2.get("b e. %s" % RP("D", o1)))
        return kculw_at(p, c2, DM("D", o1, "b"), ba["dK"], NY(DM("D", o1, "b")), ba["nY"], ONE, up(p, ofd, "%s e. %s" % (ONE, FD), ch2), "S", cm["sS"],
                        SH(VQX, KSB(f1, "b")), ba["shd"], UT("D", "T"), cm["ut"], ba["kpd"], "j")
    al = ral_intro(p, c, "k", "b", RP("D", o1), lambda k: "%s e. LW" % BODY(k), pb)
    ll = c.st("syl2anc", [rl, al, p.st("kulaml", [], "( ( %s e. LW /\\ A. k e. %s %s e. LW ) -> %s e. LW )" % (RP("D", o1), RP("D", o1), BODY("k"), INNER("X")))], "%s e. LW" % INNER("X"))
    c.st("eqeltrd", [cl["bim"], ll], "( %s \" { X } ) e. LW" % BR("D", "S", "T", "Z"))
    p.done()



DOMSB = lambda U, Z="Z": "A. o e. %s A. k e. %s A. g e. %s A. j e. %s A. q e. %s %s e. %s" % (
    Mm, RP("D", "o"), KXT(Bo("D", "o"), "k", "S", Z, UT("D", "T")), NY(DM("D", "o", "k")), KXT(DM("D", "o", "k"), "j", "S", "g", UT("D", "T")),
    KI("( 1st ` ( 2nd ` ( ( KBd ` %s ) ` j ) ) )" % DM("D", "o", "k"), W("S", "q", UT("D", "T"))), U)
KBRU_H = (KBR_H[0], KBR_H[1], ((G3, G3R), ("Z e. %s" % D2, "X e. %s" % LB("D", "S", "T", "Z")), ("U e. Univ", "_om e. U", ("1o e. U", DOMSB("U")))))


def gen_kbru():
    p = P("kbru", "The branching set of a label is a set in a Grothendieck universe containing _om and the domains of the binders of the recursive fields' domains.")
    c = Ctx(p, KBRU_H)
    g = c.get
    sU, oU, uU, db = g("U e. Univ"), g("_om e. U"), g("1o e. U"), g(DOMSB("U"))
    com = br_common(p, c)
    cl = labs(com)
    o1 = "( 1st ` X )"
    f1 = fo(o1)
    UTt = UT("D", "T")
    fU = c.st("syl3anc", [sU, oU, cl["nO"], p.st("gruel", [], "( ( U e. Univ /\\ _om e. U /\\ %s e. _om ) -> %s e. U )" % (f1, f1))], "%s e. U" % f1)
    rU = c.st("syl3anc", [sU, fU, cl["rss"], p.st("gruss", [], "( ( U e. Univ /\\ %s e. U /\\ %s C_ %s ) -> %s e. U )" % (f1, RP("D", o1), f1, RP("D", o1)))], "%s e. U" % RP("D", o1))
    VQX = VQ("D", "S", "T", "Z", "X")
    BODY = lambda k: KCU(DM("D", o1, k), NY(DM("D", o1, k)), ONE, "S", SH(VQX, KSB(f1, k)), UTt)
    ofd = one_fd(p, c)

    def pb(c2):
        ch2 = [c.H, c2.H]
        cm = lift(p, com, ch2)
        L = lambda lab, st: up(p, lab, st, ch2)
        bR = c2.get("b e. %s" % RP("D", o1))
        ba = br_at(p, c2, cm, "b", bR)
        dm = DM("D", o1, "b")
        ny = NY(dm)
        Kb = KSB(f1, "b")
        BK = "( b +o %s )" % Kb
        SHb = SH(VQX, Kb)
        Eo = Bo("D", o1)
        # SH is reached through the first b fields
        kpb = c2.st("mpbird", [cm["kp"], c2.st("syl", [ba["ke"], p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (BK, f1, KPS(Eo, BK), KPS(Eo, f1)))], "( %s <-> %s )" % (KPS(Eo, BK), KPS(Eo, f1)))], KPS(Eo, BK))
        XTB = KXT(Eo, BK, "S", "Z", UTt)
        vqb = c2.st("mpbird", [cm["vqx"], c2.st("syl", [ba["ke"], p.st("!cong", [], "( %s = %s -> ( %s e. %s <-> %s e. %s ) )" % (BK, f1, VQX, XTB, VQX, KXT(Eo, f1, "S", "Z", UTt)))],
                                                "( %s e. %s <-> %s e. %s )" % (VQX, XTB, VQX, KXT(Eo, f1, "S", "Z", UTt)))], "%s e. %s" % (VQX, XTB))
        bo = c2.st("syl2anc", [ba["bf"], cm["nO"], p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (f1, f1))], "b e. _om")
        PX = "( ( ( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( b e. _om /\\ %s e. _om ) ) ) /\\ %s e. %s ) -> %s e. %s )" % (
            D1, D2, UTt, D3, Eo, KPS(Eo, BK), Kb, VQX, XTB, SHb, KXT(Eo, "b", "S", "Z", UTt))
        px = c2.st("syl2anc", [c2.st("jca", [c2.st("3jca", [cm["sS"], cm["sZ"], cm["ut"]], "( S e. %s /\\ Z e. %s /\\ %s e. %s )" % (D1, D2, UTt, D3)),
                                             c2.st("jca", [c2.st("jca", [cm["eK"], kpb], "( %s e. KEx /\\ %s )" % (Eo, KPS(Eo, BK))), c2.st("jca", [bo, ba["ko"]], "( b e. _om /\\ %s e. _om )" % Kb)],
                                                   "( ( %s e. KEx /\\ %s ) /\\ ( b e. _om /\\ %s e. _om ) )" % (Eo, KPS(Eo, BK), Kb))],
                                       "( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( b e. _om /\\ %s e. _om ) ) )" % (D1, D2, UTt, D3, Eo, KPS(Eo, BK), Kb)),
                               vqb, p.st("kparxt", [], PX)], "%s e. %s" % (SHb, KXT(Eo, "b", "S", "Z", UTt)))
        # the domain bound at SH
        IN3 = lambda gg: "A. j e. %s A. q e. %s %s e. U" % (ny, KXT(dm, "j", "S", gg, UTt), KI("( 1st ` ( 2nd ` ( ( KBd ` %s ) ` j ) ) )" % dm, W("S", "q", UTt)))
        d1 = rsp_at(p, c2, "o", o1, Mm, lambda o: "A. k e. %s A. g e. %s A. j e. %s A. q e. %s %s e. U" % (
            RP("D", o), KXT(Bo("D", o), "k", "S", "Z", UTt), NY(DM("D", o, "k")), KXT(DM("D", o, "k"), "j", "S", "g", UTt),
            KI("( 1st ` ( 2nd ` ( ( KBd ` %s ) ` j ) ) )" % DM("D", o, "k"), W("S", "q", UTt))), L(db, DOMSB("U")), cm["oM"])
        d2 = rsp_at(p, c2, "k", "b", RP("D", o1), lambda k: "A. g e. %s A. j e. %s A. q e. %s %s e. U" % (
            KXT(Eo, k, "S", "Z", UTt), NY(DM("D", o1, k)), KXT(DM("D", o1, k), "j", "S", "g", UTt), KI("( 1st ` ( 2nd ` ( ( KBd ` %s ) ` j ) ) )" % DM("D", o1, k), W("S", "q", UTt))), d1, bR)
        d3 = rsp_at(p, c2, "g", SHb, KXT(Eo, "b", "S", "Z", UTt), IN3, d2, px)
        # the body values at reached valuations
        XTN = KXT(dm, ny, "S", SHb, UTt)
        c3 = Ctx(p, (c2.t, "w e. %s" % XTN))
        ch3 = ch2 + [c3.H]
        L3 = lambda lab, st: up(p, lab, st, [c2.H, c3.H])
        wd = c3.st("simpld", [kxtsh_q(p, c3, dm, L3(ba["dK"], "%s e. KEx" % dm), SHb, L3(ba["shd"], "%s e. %s" % (SHb, D2)), ny, L3(ba["nY"], "%s e. _om" % ny), L3(ba["kpd"], KPS(dm, ny, "j")),
                                           UTt, L3(cm["ut"], UTD3), "w", c3.get("w e. %s" % XTN), "j")], "w e. %s" % D2)
        fv = c3.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("!cong", [], "( h = w -> 1o = 1o )"), wd, c3.st("a1i", [p.st("1oex", [], "1o e. _V")], "1o e. _V")], "( %s ` w ) = 1o" % ONE)
        fvu = c3.st("eqeltrd", [fv, up(p, uU, "1o e. U", ch3)], "( %s ` w ) e. U" % ONE)
        fvw = p.st("ralrimiva", [fvu], "( %s -> A. w e. %s ( %s ` w ) e. U )" % (c2.H, XTN, ONE))
        fva = c2.st("sylib", [fvw, p.st("cbvralvw", [p.st("!cong", [], "( w = q -> ( ( %s ` w ) e. U <-> ( %s ` q ) e. U ) )" % (ONE, ONE))],
                                         "( A. w e. %s ( %s ` w ) e. U <-> A. q e. %s ( %s ` q ) e. U )" % (XTN, ONE, XTN, ONE))], "A. q e. %s ( %s ` q ) e. U" % (XTN, ONE))
        CT = "( ( ( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s ) /\\ U e. Univ ) /\\ ( %s e. KEx /\\ %s e. %s ) )" % (D1, UTt, D3, ONE, FD, dm, SHb, D2)
        ct = c2.st("jca", [c2.st("jca", [c2.st("jca", [c2.st("jca", [cm["sS"], cm["ut"]], "( S e. %s /\\ %s e. %s )" % (D1, UTt, D3)), L(ofd, "%s e. %s" % (ONE, FD))],
                                                       "( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s )" % (D1, UTt, D3, ONE, FD)), L(sU, "U e. Univ")],
                                         "( ( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s ) /\\ U e. Univ )" % (D1, UTt, D3, ONE, FD)),
                           c2.st("jca", [ba["dK"], ba["shd"]], "( %s e. KEx /\\ %s e. %s )" % (dm, SHb, D2))], CT)
        an = c2.st("3jca", [ba["kpd"], d3, fva], "( %s /\\ %s /\\ A. q e. %s ( %s ` q ) e. U )" % (KPS(dm, ny, "j"), IN3(SHb), XTN, ONE))
        lem = p.st("kcugruc", [], "( ( ( %s e. _om /\\ %s ) /\\ ( %s /\\ %s /\\ A. q e. %s ( %s ` q ) e. U ) ) -> %s e. U )" % (ny, CT, KPS(dm, ny, "j"), IN3(SHb), XTN, ONE, BODY("b")))
        return c2.st("syl2anc", [c2.st("jca", [ba["nY"], ct], "( %s e. _om /\\ %s )" % (ny, CT)), an, lem], "%s e. U" % BODY("b"))
    al = ral_intro(p, c, "k", "b", RP("D", o1), lambda k: "%s e. U" % BODY(k), pb)
    ll = c.st("syl3anc", [sU, rU, al, p.st("lamlgru", [], "( ( U e. Univ /\\ %s e. U /\\ A. k e. %s %s e. U ) -> %s e. U )" % (RP("D", o1), RP("D", o1), BODY("k"), INNER("X")))], "%s e. U" % INNER("X"))
    c.st("eqeltrd", [cl["bim"], ll], "( %s \" { X } ) e. U" % BR("D", "S", "T", "Z"))
    p.done()


if __name__ == "__main__":
    gen_kutd3()
    gen_ktuinj()
    gen_klbel()
    gen_kvqxt()
    gen_klblw()
    gen_klbu()
    gen_ksbk()
    gen_kbrim()
    gen_kbrlw()
    gen_kbru()
    open("k24b.msrc", "w").write("\n".join(kh.L) + "\n")
