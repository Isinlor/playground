#!/usr/bin/env python3
"""Step 4a (k15, the model of a block, fourth part): the typing of a
constructor's value, ` kvctyp ` .  Helper facts: tuples of values are in
` LW ` ( ` ktulw ` ), positions in prepended valuations ( ` kppat ` ),
reached valuations agreeing below the telescope are equal ( ` kxteq ` ),
reached valuations depend only on the constants of the binder domains
( ` kxtnm ` ), the identity level instantiation ( ` klvid ` ).
Writes k15d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up
from k13c import XT, CU, AW, ral_intro, rsp_at, kxtsh_inst, xt0
from k14b import bd_pi, kps_sub, kxtcmp_inst
from k14c import KPV
from k15b import dpr, R0, FS, FIfun, VI, VIbody, VC, VCbody, FCfun
from k15c import BD, DM, WS, PARt, Dq, Aa, Pp, Qq, Mm, Co, fo, uu, G3, GO, GF, lw1o, g3at, gf_fd, EVu, NN

SRT = "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)


def XTg(e, N, r, t):
    return "( ( KXt ` %s ) ` <. %s , %s >. )" % (e, N, W("S", r, t))


def KIg(e, r, t):
    return KI(e, W("S", r, t))


# ------------------------------------------------------------------ closed forms of helpers
def gen_kxt0r():
    p = P("kxt0r", "The valuations reached through no binders.")
    c = Ctx(p, (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), "E e. KEx"))
    xt0(p, c, "E", c.get("E e. KEx"), "R", c.get("R e. %s" % D2))
    p.done()


def gen_kxtshr():
    p = P("kxtshr", "A reached valuation is a valuation, with the starting valuation below the values of the binders.")
    c = Ctx(p, (((("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "N e. _om", KPS("E", "N")))), "X e. %s" % XT("E", "N", "R")))
    kxtsh_inst(p, c, "E", c.get("E e. KEx"), "R", c.get("R e. %s" % D2), "N", c.get("N e. _om"), c.get(KPS("E", "N")), "X", c.get("X e. %s" % XT("E", "N", "R")))
    p.done()


def xtsh(p, c, E, El, R, Rl, N, Nl, kps, X, Xl, t="T", tl=None):
    """( H -> ( X e. D2 /\\ A. v e. _om ( X ` ( N +o v ) ) = ( R ` v ) ) ) at constant values t"""
    tl = tl or c.get("%s e. %s" % (t, D3))
    st = "( X e. %s /\\ A. v e. _om ( X ` ( N +o v ) ) = ( R ` v ) )"
    concl = "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (X, D2, X, N, R)
    k = p.st("kxtshr", [], "( ( ( ( S e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) /\\ %s e. %s ) -> %s )" % (
        D1, R, D2, t, D3, E, N, KPS(E, N), X, XTg(E, N, R, t), concl))
    a = c.st("3jca", [c.get("S e. %s" % D1), Rl, tl], "( S e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, R, D2, t, D3))
    b = c.st("3jca", [El, Nl, kps], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N)))
    ab = c.st("jca", [a, b], "( ( S e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R, D2, t, D3, E, N, KPS(E, N)))
    return c.st("syl2anc", [ab, Xl, k], concl)


def gen_kparxt2():
    p = P("kparxt2", "A valuation reached through ` N + K ` binders is reached through the last ` K ` binders from its values after the first ` K ` .")
    H_t = ((("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), (("E e. KEx", KPS("E", "( N +o K )")), ("N e. _om", "K e. _om"))), "X e. %s" % XT("E", "( N +o K )", "R"))
    c = Ctx(p, H_t)
    sE, sN, sK, sR, kp = c.get("E e. KEx"), c.get("N e. _om"), c.get("K e. _om"), c.get("R e. %s" % D2), c.get(KPS("E", "( N +o K )"))
    kpn = c.st("mpd", [kp, c.st("syl", [c.st("syl2anc", [sN, sK, p.st("nnaword1", [], "( ( N e. _om /\\ K e. _om ) -> N C_ ( N +o K ) )")], "N C_ ( N +o K )"),
                                      p.st("ssralv", [], "( N C_ ( N +o K ) -> ( %s -> %s ) )" % (KPS("E", "( N +o K )"), KPS("E", "N")))], "( %s -> %s )" % (KPS("E", "( N +o K )"), KPS("E", "N")))], KPS("E", "N"))
    cm = kxtcmp_inst(p, c, "E", sE, "R", sR, "N", sN, "K", sK, kpn)
    Y = lambda g: "( ( KXt ` %s ) ` <. K , %s >. )" % (BD("E", "N"), W("S", g, "T"))
    IU = "U_ g e. %s %s" % (XT("E", "N", "R"), Y("g"))
    x1 = c.st("eleqtrd", [c.get("X e. %s" % XT("E", "( N +o K )", "R")), cm], "X e. %s" % IU)
    x2 = c.st("sylib", [x1, p.st("eliun", [], "( X e. %s <-> E. g e. %s X e. %s )" % (IU, XT("E", "N", "R"), Y("g")))], "E. g e. %s X e. %s" % (XT("E", "N", "R"), Y("g")))
    bdx = c.st("syl3anc", [sE, sN, kpn, p.st("kbdex", [], "( ( E e. KEx /\\ N e. _om /\\ %s ) -> %s e. KEx )" % (KPS("E", "N"), BD("E", "N")))], "%s e. KEx" % BD("E", "N"))
    kpb = c.st("syl2anc", [c.st("jca", [sE, kp], "( E e. KEx /\\ %s )" % KPS("E", "( N +o K )")), c.st("jca", [sN, sK], "( N e. _om /\\ K e. _om )"),
                           p.st("kpsbd", [], "( ( ( E e. KEx /\\ %s ) /\\ ( N e. _om /\\ K e. _om ) ) -> %s )" % (KPS("E", "( N +o K )"), KPS(BD("E", "N"), "K")))], KPS(BD("E", "N"), "K"))
    c2 = Ctx(p, ((c.t, "g e. %s" % XT("E", "N", "R")), "X e. %s" % Y("g")))
    ch2 = [c.H, tstr((c.t, "g e. %s" % XT("E", "N", "R"))), c2.H]
    gX = c2.get("g e. %s" % XT("E", "N", "R"))
    shg = kxtsh_inst(p, c2, "E", up(p, sE, "E e. KEx", ch2), "R", up(p, sR, "R e. %s" % D2, ch2), "N", up(p, sN, "N e. _om", ch2), up(p, kpn, KPS("E", "N"), ch2), "g", gX)
    gD = c2.st("simpld", [shg], "g e. %s" % D2)
    xg = c2.get("X e. %s" % Y("g"))
    shx = kxtsh_inst(p, c2, BD("E", "N"), up(p, bdx, "%s e. KEx" % BD("E", "N"), ch2), "g", gD, "K", up(p, sK, "K e. _om", ch2), up(p, kpb, KPS(BD("E", "N"), "K"), ch2), "X", xg)
    allv = c2.st("simprd", [shx], "A. v e. _om ( X ` ( K +o v ) ) = ( g ` v )")
    c3 = Ctx(p, (c2.t, "w e. _om"))
    ev = rsp_at(p, c3, "v", "w", "_om", lambda v: "( X ` ( K +o %s ) ) = ( g ` %s )" % (v, v), up(p, allv, "A. v e. _om ( X ` ( K +o v ) ) = ( g ` v )", [c2.H, c3.H]), c3.get("w e. _om"))
    m1 = p.st("mpteq2dva", [ev], "( %s -> %s = ( w e. _om |-> ( g ` w ) ) )" % (c2.H, PARt("X", "K")))
    fg = c2.st("syl", [gD, p.st("elmapi", [], "( g e. %s -> g : _om --> LW )" % D2)], "g : _om --> LW")
    m2 = c2.st("feqmptd", [fg], "g = ( w e. _om |-> ( g ` w ) )")
    pe = c2.st("eqtr4d", [m1, m2], "%s = g" % PARt("X", "K"))
    pin = c2.st("eqeltrd", [pe, gX], "%s e. %s" % (PARt("X", "K"), XT("E", "N", "R")))
    ye = c2.st("syl", [pe, p.st("!cong", [], "( %s = g -> %s = %s )" % (PARt("X", "K"), Y(PARt("X", "K")), Y("g")))], "%s = %s" % (Y(PARt("X", "K")), Y("g")))
    xin = c2.st("eleqtrrd", [xg, ye], "X e. %s" % Y(PARt("X", "K")))
    CON = "( %s e. %s /\\ X e. %s )" % (PARt("X", "K"), XT("E", "N", "R"), Y(PARt("X", "K")))
    cj = c2.st("jca", [pin, xin], CON)
    i1 = p.st("ex", [cj], "( %s -> ( X e. %s -> %s ) )" % (tstr((c.t, "g e. %s" % XT("E", "N", "R"))), Y("g"), CON))
    r1 = p.st("rexlimdva", [i1], "( %s -> ( E. g e. %s X e. %s -> %s ) )" % (c.H, XT("E", "N", "R"), Y("g"), CON))
    c.st("mpd", [x2, r1], CON)
    p.done()


def gen_kvvd2():
    p = P("kvvd2", "The values of a list of expressions form a valuation.")
    from k14e import vv_d2
    c = Ctx(p, (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), "G e. _V"))
    vv_d2(p, c)
    p.done()


ARGSw = lambda b, r, t: "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (b, KIg("( %s KAg w )" % b, r, t))
ARGSo = lambda b, r, t: "( o e. _om |-> if ( ( %s KAg o ) e. KEx , %s , (/) ) )" % (b, KIg("( %s KAg o )" % b, r, t))


def gen_kargsd2():
    p = P("kargsd2", "The values of the arguments of an application spine form a valuation.")
    c = Ctx(p, (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), "B e. _V"))
    b, r = "B", "R"
    ITw = lambda o: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (b, o, KI("( %s KAg %s )" % (b, o), W("S", r, "T")))
    AW_ = ARGSw("B", "R", "T")
    c2 = Ctx(p, (c.t, "w e. _om"))
    c3 = Ctx(p, (c2.t, "( %s KAg w ) e. KEx" % b))
    v = c3.st("syl2anc", [c3.get("( %s KAg w ) e. KEx" % b), c3.get(SRT),
                          p.st("kilw", [], "( ( ( %s KAg w ) e. KEx /\\ %s ) -> %s e. LW )" % (b, SRT, KI("( %s KAg w )" % b, W("S", r, "T"))))],
              "%s e. LW" % KI("( %s KAg w )" % b, W("S", r, "T")))
    w = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. ( %s KAg w ) e. KEx ) -> (/) e. LW )" % (c2.H, b))
    ic = p.st("ifclda", [v, w], "( %s -> %s e. LW )" % (c2.H, ITw("w")))
    f = p.st("fmptd", [ic, p.st("eqid", [], "%s = %s" % (AW_, AW_))], "( %s -> %s : _om --> LW )" % (c.H, AW_))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (AW_, D2, AW_))],
             "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (AW_, D2, AW_))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> LW )" % (AW_, D2, AW_))
    c.st("mpbird", [f, m2], "%s e. %s" % (AW_, D2))
    p.done()


# ------------------------------------------------------------------ ktulw
def gen_ktulw():
    p = P("ktulw", "The tuple of the first ` N ` values of a valuation is in ` LW ` .")
    PH = lambda m: "( R e. %s -> ( R KTu %s ) e. LW )" % (D2, m)
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    c0 = Ctx(p, "R e. %s" % D2)
    rv = c0.st("elexd", [c0.get("R e. %s" % D2)], "R e. _V")
    b0 = c0.st("eqeltrd", [c0.st("syl", [rv, p.st("ktu0", [], "( R e. _V -> ( R KTu (/) ) = (/) )")], "( R KTu (/) ) = (/)"), c0.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( R KTu (/) ) e. LW")
    c = Ctx(p, (("n e. _om", PH("n")), "R e. %s" % D2))
    sR, sn = c.get("R e. %s" % D2), c.get("n e. _om")
    ih = c.st("mpd", [sR, c.get(PH("n"))], "( R KTu n ) e. LW")
    rv = c.st("elexd", [sR], "R e. _V")
    su = c.st("syl2anc", [rv, sn, p.st("ktusuc", [], "( ( R e. _V /\\ n e. _om ) -> ( R KTu suc n ) = <. ( R ` n ) , ( R KTu n ) >. )")], "( R KTu suc n ) = <. ( R ` n ) , ( R KTu n ) >.")
    rn = c.st("ffvelcdmd", [c.st("syl", [sR, p.st("elmapi", [], "( R e. %s -> R : _om --> LW )" % D2)], "R : _om --> LW"), sn], "( R ` n ) e. LW")
    op = c.st("syl3anc", [c.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ"), rn, ih,
                          p.st("gruop", [], "( ( LW e. Univ /\\ ( R ` n ) e. LW /\\ ( R KTu n ) e. LW ) -> <. ( R ` n ) , ( R KTu n ) >. e. LW )")], "<. ( R ` n ) , ( R KTu n ) >. e. LW")
    g = c.st("eqeltrd", [su, op], "( R KTu suc n ) e. LW")
    st = p.st("ex", [p.st("ex", [g], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [b0, st], "( N e. _om -> %s )" % PH("N"))
    c = Ctx(p, ("R e. %s" % D2, "N e. _om"))
    c.st("mpd", [c.get("R e. %s" % D2), c.st("syl", [c.get("N e. _om"), fin], PH("N"))], "( R KTu N ) e. LW")
    p.done()


# ------------------------------------------------------------------ nnsubsuc
def gen_nnsubsuc():
    p = P("nnsubsuc", "An element of a natural number is followed in it by the successor of some element.")
    c = Ctx(p, ("N e. _om", "O e. N"))
    sN, oN = c.get("N e. _om"), c.get("O e. N")
    oo = c.st("syl2anc", [oN, sN, p.st("elnn", [], "( ( O e. N /\\ N e. _om ) -> O e. _om )")], "O e. _om")
    ss = c.st("syl2anc", [c.st("syl", [sN, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), oN, p.st("ordelss", [], "( ( Ord N /\\ O e. N ) -> O C_ N )")], "O C_ N")
    ex = c.st("mpbid", [ss, c.st("syl2anc", [oo, sN, p.st("nnawordex", [], "( ( O e. _om /\\ N e. _om ) -> ( O C_ N <-> E. y e. _om ( O +o y ) = N ) )")], "( O C_ N <-> E. y e. _om ( O +o y ) = N )")],
               "E. y e. _om ( O +o y ) = N")
    one = c.st("syl", [oN, p.st("elneq", [], "( O e. N -> O =/= N )")], "O =/= N")
    CON = "E. j e. N ( O +o suc j ) = N"
    c2 = Ctx(p, ((c.t, "y e. _om"), "( O +o y ) = N"))
    ch2 = [c.H, tstr((c.t, "y e. _om")), c2.H]
    yo, ey = c2.get("y e. _om"), c2.get("( O +o y ) = N")
    oo2 = up(p, oo, "O e. _om", ch2)
    c3 = Ctx(p, (c2.t, "y = (/)"))
    e3 = c3.st("eqtr3d", [c3.st("oveq2d", [c3.get("y = (/)")], "( O +o y ) = ( O +o (/) )"), c3.get("( O +o y ) = N")], "( O +o (/) ) = N")
    e4 = c3.st("eqtr3d", [c3.st("syl", [up(p, oo2, "O e. _om", [c2.H, c3.H]), p.st("nna0", [], "( O e. _om -> ( O +o (/) ) = O )")], "( O +o (/) ) = O"), e3], "O = N")
    n0 = c2.st("mpd", [up(p, one, "O =/= N", ch2), p.st("necon3d", [p.st("ex", [e4], "( %s -> ( y = (/) -> O = N ) )" % c2.H)], "( %s -> ( O =/= N -> y =/= (/) ) )" % c2.H)], "y =/= (/)")
    ek = c2.st("syl2anc", [yo, n0, p.st("nnsuc", [], "( ( y e. _om /\\ y =/= (/) ) -> E. k e. _om y = suc k )")], "E. k e. _om y = suc k")
    c4 = Ctx(p, ((c2.t, "k e. _om"), "y = suc k"))
    ch4 = [c2.H, tstr((c2.t, "k e. _om")), c4.H]
    ko, yk = c4.get("k e. _om"), c4.get("y = suc k")
    e5 = c4.st("eqtr3d", [c4.st("oveq2d", [yk], "( O +o y ) = ( O +o suc k )"), c4.get("( O +o y ) = N")], "( O +o suc k ) = N")
    sko = c4.st("syl", [ko, p.st("peano2", [], "( k e. _om -> suc k e. _om )")], "suc k e. _om")
    sk = c4.st("syl2anc", [sko, up(p, oo2, "O e. _om", ch4), p.st("nnaword2", [], "( ( suc k e. _om /\\ O e. _om ) -> suc k C_ ( O +o suc k ) )")], "suc k C_ ( O +o suc k )")
    sk2 = c4.st("sseqtrd", [sk, e5], "suc k C_ N")
    kn = c4.st("sseldd", [sk2, c4.st("a1i", [p.st("sucid", [p.st("vex", [], "k e. _V")], "k e. suc k")], "k e. suc k")], "k e. N")
    re = c4.st("syl2anc", [kn, e5, p.st("rspcev", [p.st("!cong", [], "( j = k -> ( ( O +o suc j ) = N <-> ( O +o suc k ) = N ) )")], "( ( k e. N /\\ ( O +o suc k ) = N ) -> %s )" % CON)], CON)
    r1 = p.st("rexlimdva", [p.st("ex", [re], "( ( %s /\\ k e. _om ) -> ( y = suc k -> %s ) )" % (c2.H, CON))], "( %s -> ( E. k e. _om y = suc k -> %s ) )" % (c2.H, CON))
    g2 = c2.st("mpd", [ek, r1], CON)
    r2 = p.st("rexlimdva", [p.st("ex", [g2], "( ( %s /\\ y e. _om ) -> ( ( O +o y ) = N -> %s ) )" % (c.H, CON))], "( %s -> ( E. y e. _om ( O +o y ) = N -> %s ) )" % (c.H, CON))
    c.st("mpd", [ex, r2], CON)
    p.done()


# ------------------------------------------------------------------ kppat
def gen_kppat():
    p = P("kppat", "Position ` O ` of a valuation with ` M ` prepended values holds the value ` K ` of the list when ` O + K + 1 = M ` .")
    H2_t = ("R e. %s" % D2, "Z e. %s" % D2)
    H2 = tstr(H2_t)
    g = lambda a, b, m: "( ( %s +o suc %s ) = %s -> ( %s ` %s ) = ( Z ` %s ) )" % (a, b, m, KPV("R", "Z", m), a, b)
    PH = lambda m: "( %s -> A. a e. _om A. b e. _om %s )" % (H2, g("a", "b", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "M")]
    # base
    c0 = Ctx(p, (H2_t, ("a e. _om", "b e. _om")))
    s0 = c0.st("syl2anc", [c0.get("a e. _om"), c0.get("b e. _om"), p.st("nnasuc", [], "( ( a e. _om /\\ b e. _om ) -> ( a +o suc b ) = suc ( a +o b ) )")], "( a +o suc b ) = suc ( a +o b )")
    n0 = c0.st("eqnetrd", [s0, c0.st("a1i", [p.st("nsuceq0", [], "suc ( a +o b ) =/= (/)")], "suc ( a +o b ) =/= (/)")], "( a +o suc b ) =/= (/)")
    b1 = c0.st("pm2.21d", [c0.st("neneqd", [n0], "-. ( a +o suc b ) = (/)")], g("a", "b", "(/)"))
    base = p.st("ralrimivva", [b1], PH("(/)"))
    # step
    c = Ctx(p, (("n e. _om", PH("n")), H2_t))
    sN = c.get("n e. _om")
    sR, sZ = c.get("R e. %s" % D2), c.get("Z e. %s" % D2)
    ih = c.st("mpd", [c.get(H2), c.get(PH("n"))], "A. a e. _om A. b e. _om %s" % g("a", "b", "n"))
    sn = c.st("syl3anc", [sR, sZ, sN, p.st("kppsnoc", [], "( ( R e. %s /\\ Z e. %s /\\ n e. _om ) -> %s = ( %s KCons ( Z ` n ) ) )" % (D2, D2, KPV("R", "Z", "suc n"), KPV("R", "Z", "n")))],
              "%s = ( %s KCons ( Z ` n ) )" % (KPV("R", "Z", "suc n"), KPV("R", "Z", "n")))
    X = KPV("R", "Z", "n")
    KS = KPV("R", "Z", "suc n")
    SNs = "%s = ( %s KCons ( Z ` n ) )" % (KS, X)
    c1 = Ctx(p, (c.t, ("c e. _om", "d e. _om")))
    c2 = Ctx(p, (c1.t, "( c +o suc d ) = suc n"))
    ch2 = [c.H, c1.H, c2.H]
    ao, bo, eq = c2.get("c e. _om"), c2.get("d e. _om"), c2.get("( c +o suc d ) = suc n")
    sN2 = up(p, sN, "n e. _om", ch2)
    snu = up(p, sn, SNs, ch2)
    xv = c2.st("a1i", [p.st("fvex", [], "%s e. _V" % X)], "%s e. _V" % X)
    zv = c2.st("a1i", [p.st("fvex", [], "( Z ` n ) e. _V")], "( Z ` n ) e. _V")
    GOAL = "( %s ` c ) = ( Z ` d )" % KS
    # case c = (/)
    c3 = Ctx(p, (c2.t, "c = (/)"))
    u3 = lambda lab, st: up(p, lab, st, [c2.H, c3.H])
    a0 = c3.get("c = (/)")
    bo3 = u3(bo, "d e. _om")
    sbo = c3.st("syl", [bo3, p.st("peano2", [], "( d e. _om -> suc d e. _om )")], "suc d e. _om")
    e1 = c3.st("eqtr3d", [c3.st("oveq1d", [a0], "( c +o suc d ) = ( (/) +o suc d )"), u3(eq, "( c +o suc d ) = suc n")], "( (/) +o suc d ) = suc n")
    e2 = c3.st("eqtr3d", [c3.st("syl", [sbo, p.st("nna0r", [], "( suc d e. _om -> ( (/) +o suc d ) = suc d )")], "( (/) +o suc d ) = suc d"), e1], "suc d = suc n")
    bn = c3.st("mpbid", [e2, c3.st("syl2anc", [bo3, u3(sN2, "n e. _om"), p.st("peano4", [], "( ( d e. _om /\\ n e. _om ) -> ( suc d = suc n <-> d = n ) )")], "( suc d = suc n <-> d = n )")], "d = n")
    v0 = c3.st("eqtrd", [c3.st("fveq1d", [u3(snu, SNs)], "( %s ` (/) ) = ( ( %s KCons ( Z ` n ) ) ` (/) )" % (KS, X)),
                         c3.st("syl2anc", [u3(xv, "%s e. _V" % X), u3(zv, "( Z ` n ) e. _V"),
                                           p.st("kconsv0", [], "( ( %s e. _V /\\ ( Z ` n ) e. _V ) -> ( ( %s KCons ( Z ` n ) ) ` (/) ) = ( Z ` n ) )" % (X, X))], "( ( %s KCons ( Z ` n ) ) ` (/) ) = ( Z ` n )" % X)],
                 "( %s ` (/) ) = ( Z ` n )" % KS)
    v1 = c3.st("eqtr4d", [v0, c3.st("fveq2d", [bn], "( Z ` d ) = ( Z ` n )")], "( %s ` (/) ) = ( Z ` d )" % KS)
    v2 = c3.st("eqtrd", [c3.st("fveq2d", [a0], "( %s ` c ) = ( %s ` (/) )" % (KS, KS)), v1], GOAL)
    # case c =/= (/)
    c4 = Ctx(p, (c2.t, "-. c = (/)"))
    ane = c4.st("neqned", [c4.get("-. c = (/)")], "c =/= (/)")
    ex = c4.st("syl2anc", [up(p, ao, "c e. _om", [c2.H, c4.H]), ane, p.st("nnsuc", [], "( ( c e. _om /\\ c =/= (/) ) -> E. i e. _om c = suc i )")], "E. i e. _om c = suc i")
    c4b = Ctx(p, (c4.t, "i e. _om"))
    c5 = Ctx(p, (c4b.t, "c = suc i"))
    ch5 = [c2.H, c4.H, c4b.H, c5.H]
    io, ai = c5.get("i e. _om"), c5.get("c = suc i")
    bo5 = up(p, bo, "d e. _om", ch5)
    sio = c5.st("syl", [io, p.st("peano2", [], "( i e. _om -> suc i e. _om )")], "suc i e. _om")
    f1 = c5.st("eqtr3d", [c5.st("oveq1d", [ai], "( c +o suc d ) = ( suc i +o suc d )"), up(p, eq, "( c +o suc d ) = suc n", ch5)], "( suc i +o suc d ) = suc n")
    k1 = c5.st("syl2anc", [sio, bo5, p.st("nnasuc", [], "( ( suc i e. _om /\\ d e. _om ) -> ( suc i +o suc d ) = suc ( suc i +o d ) )")], "( suc i +o suc d ) = suc ( suc i +o d )")
    k2 = c5.st("syl2anc", [sio, bo5, p.st("nnacom", [], "( ( suc i e. _om /\\ d e. _om ) -> ( suc i +o d ) = ( d +o suc i ) )")], "( suc i +o d ) = ( d +o suc i )")
    k3 = c5.st("syl2anc", [bo5, io, p.st("nnasuc", [], "( ( d e. _om /\\ i e. _om ) -> ( d +o suc i ) = suc ( d +o i ) )")], "( d +o suc i ) = suc ( d +o i )")
    k4 = c5.st("syl2anc", [bo5, io, p.st("nnacom", [], "( ( d e. _om /\\ i e. _om ) -> ( d +o i ) = ( i +o d ) )")], "( d +o i ) = ( i +o d )")
    k5 = c5.st("syl2anc", [io, bo5, p.st("nnasuc", [], "( ( i e. _om /\\ d e. _om ) -> ( i +o suc d ) = suc ( i +o d ) )")], "( i +o suc d ) = suc ( i +o d )")
    k6 = c5.st("eqtrd", [c5.st("eqtrd", [k2, k3], "( suc i +o d ) = suc ( d +o i )"), c5.st("suceqd", [k4], "suc ( d +o i ) = suc ( i +o d )")], "( suc i +o d ) = suc ( i +o d )")
    k7 = c5.st("eqtr4d", [k6, k5], "( suc i +o d ) = ( i +o suc d )")
    k8 = c5.st("eqtr3d", [k1, f1], "suc ( suc i +o d ) = suc n")
    ab = c5.st("syl2anc", [sio, bo5, p.st("nnacl", [], "( ( suc i e. _om /\\ d e. _om ) -> ( suc i +o d ) e. _om )")], "( suc i +o d ) e. _om")
    k9 = c5.st("mpbid", [k8, c5.st("syl2anc", [ab, up(p, sN2, "n e. _om", ch5), p.st("peano4", [], "( ( ( suc i +o d ) e. _om /\\ n e. _om ) -> ( suc ( suc i +o d ) = suc n <-> ( suc i +o d ) = n ) )")],
                                   "( suc ( suc i +o d ) = suc n <-> ( suc i +o d ) = n )")], "( suc i +o d ) = n")
    k10 = c5.st("eqtr3d", [k7, k9], "( i +o suc d ) = n")
    ih5 = up(p, ih, "A. a e. _om A. b e. _om %s" % g("a", "b", "n"), [c.H, c1.H] + ch5)
    r2 = p.st("rspc2v", [p.st("!cong", [], "( a = i -> ( %s <-> %s ) )" % (g("a", "b", "n"), g("i", "b", "n"))), p.st("!cong", [], "( b = d -> ( %s <-> %s ) )" % (g("i", "b", "n"), g("i", "d", "n")))],
               "( ( i e. _om /\\ d e. _om ) -> ( A. a e. _om A. b e. _om %s -> %s ) )" % (g("a", "b", "n"), g("i", "d", "n")))
    g1 = c5.st("sylc", [c5.st("jca", [io, bo5], "( i e. _om /\\ d e. _om )"), ih5, r2], g("i", "d", "n"))
    gi = c5.st("mpd", [k10, g1], "( %s ` i ) = ( Z ` d )" % X)
    snu5 = up(p, snu, SNs, ch5)
    w1 = c5.st("eqtrd", [c5.st("fveq1d", [snu5], "( %s ` suc i ) = ( ( %s KCons ( Z ` n ) ) ` suc i )" % (KS, X)),
                         c5.st("syl3anc", [c5.st("a1i", [p.st("fvex", [], "%s e. _V" % X)], "%s e. _V" % X), c5.st("a1i", [p.st("fvex", [], "( Z ` n ) e. _V")], "( Z ` n ) e. _V"), io,
                                           p.st("kconsvs", [], "( ( %s e. _V /\\ ( Z ` n ) e. _V /\\ i e. _om ) -> ( ( %s KCons ( Z ` n ) ) ` suc i ) = ( %s ` i ) )" % (X, X, X))],
                               "( ( %s KCons ( Z ` n ) ) ` suc i ) = ( %s ` i )" % (X, X))], "( %s ` suc i ) = ( %s ` i )" % (KS, X))
    w2 = c5.st("eqtrd", [c5.st("eqtrd", [c5.st("fveq2d", [ai], "( %s ` c ) = ( %s ` suc i )" % (KS, KS)), w1], "( %s ` c ) = ( %s ` i )" % (KS, X)), gi], GOAL)
    r1 = p.st("rexlimdva", [p.st("ex", [w2], "( %s -> ( c = suc i -> %s ) )" % (c4b.H, GOAL))], "( %s -> ( E. i e. _om c = suc i -> %s ) )" % (c4.H, GOAL))
    g4 = c4.st("mpd", [ex, r1], GOAL)
    gg = p.st("pm2.61dan", [v2, g4], "( %s -> %s )" % (c2.H, GOAL))
    st1 = p.st("ex", [gg], "( %s -> %s )" % (c1.H, g("c", "d", "suc n")))
    st2a = p.st("ralrimivva", [st1], "( %s -> A. c e. _om A. d e. _om %s )" % (c.H, g("c", "d", "suc n")))
    cb = p.st("cbvral2vw", [p.st("!cong", [], "( c = a -> ( %s <-> %s ) )" % (g("c", "d", "suc n"), g("a", "d", "suc n"))), p.st("!cong", [], "( d = b -> ( %s <-> %s ) )" % (g("a", "d", "suc n"), g("a", "b", "suc n")))],
               "( A. c e. _om A. d e. _om %s <-> A. a e. _om A. b e. _om %s )" % (g("c", "d", "suc n"), g("a", "b", "suc n")))
    st2 = c.st("sylib", [st2a, cb], "A. a e. _om A. b e. _om %s" % g("a", "b", "suc n"))
    st = p.st("ex", [p.st("ex", [st2], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( M e. _om -> %s )" % PH("M"))
    cf = Ctx(p, ((("R e. %s" % D2, "Z e. %s" % D2), ("M e. _om", "O e. _om", "K e. _om"), "( O +o suc K ) = M")))
    al = cf.st("mpd", [cf.get(H2), cf.st("syl", [cf.get("M e. _om"), fin], PH("M"))], "A. a e. _om A. b e. _om %s" % g("a", "b", "M"))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( a = O -> ( %s <-> %s ) )" % (g("a", "b", "M"), g("O", "b", "M"))), p.st("!cong", [], "( b = K -> ( %s <-> %s ) )" % (g("O", "b", "M"), g("O", "K", "M")))],
               "( ( O e. _om /\\ K e. _om ) -> ( A. a e. _om A. b e. _om %s -> %s ) )" % (g("a", "b", "M"), g("O", "K", "M")))
    gk = cf.st("sylc", [cf.st("jca", [cf.get("O e. _om"), cf.get("K e. _om")], "( O e. _om /\\ K e. _om )"), al, r2], g("O", "K", "M"))
    cf.st("mpd", [cf.get("( O +o suc K ) = M"), gk], "( %s ` O ) = ( Z ` K )" % KPV("R", "Z", "M"))
    p.done()


# ------------------------------------------------------------------ kxteq
def gen_kxteq():
    p = P("kxteq", "Two valuations reached through ` P ` binders from the same valuation are equal when their first ` P ` values agree.")
    H_t = ((("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "F e. KEx", "P e. _om"), (KPS("E", "P"), KPS("F", "P"))),
           ("X e. %s" % XT("E", "P", "R"), "Z e. %s" % XT("F", "P", "R"), "A. a e. P ( X ` a ) = ( Z ` a )"))
    c = Ctx(p, H_t)
    sR, sP = c.get("R e. %s" % D2), c.get("P e. _om")
    shX = xtsh(p, c, "E", c.get("E e. KEx"), "R", sR, "P", sP, c.get(KPS("E", "P")), "X", c.get("X e. %s" % XT("E", "P", "R")))
    shZ = xtsh(p, c, "F", c.get("F e. KEx"), "R", sR, "P", sP, c.get(KPS("F", "P")), "Z", c.get("Z e. %s" % XT("F", "P", "R")))
    fn = lambda V, sh: c.st("ffnd", [c.st("syl", [c.st("simpld", [sh], "%s e. %s" % (V, D2)), p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (V, D2, V))], "%s : _om --> LW" % V)], "%s Fn _om" % V)
    fX, fZ = fn("X", shX), fn("Z", shZ)
    aX = c.st("simprd", [shX], "A. v e. _om ( X ` ( P +o v ) ) = ( R ` v )")
    aZ = c.st("simprd", [shZ], "A. v e. _om ( Z ` ( P +o v ) ) = ( R ` v )")
    c2 = Ctx(p, (c.t, "b e. _om"))
    G = "( X ` b ) = ( Z ` b )"
    c3 = Ctx(p, (c2.t, "b e. P"))
    g1 = rsp_at(p, c3, "a", "b", "P", lambda a: "( X ` %s ) = ( Z ` %s )" % (a, a), up(p, c.get("A. a e. P ( X ` a ) = ( Z ` a )"), "A. a e. P ( X ` a ) = ( Z ` a )", [c.H, c2.H, c3.H]), c3.get("b e. P"))
    c4 = Ctx(p, (c2.t, "-. b e. P"))
    ch4 = [c.H, c2.H, c4.H]
    sP4, bo = up(p, sP, "P e. _om", ch4), up(p, c2.get("b e. _om"), "b e. _om", [c2.H, c4.H])
    ob = c4.st("syl", [bo, p.st("nnord", [], "( b e. _om -> Ord b )")], "Ord b")
    oP = c4.st("syl", [sP4, p.st("nnord", [], "( P e. _om -> Ord P )")], "Ord P")
    ss = c4.st("mpbird", [c4.get("-. b e. P"), c4.st("syl2anc", [oP, ob, p.st("ordtri1", [], "( ( Ord P /\\ Ord b ) -> ( P C_ b <-> -. b e. P ) )")], "( P C_ b <-> -. b e. P )")], "P C_ b")
    ex = c4.st("mpbid", [ss, c4.st("syl2anc", [sP4, bo, p.st("nnawordex", [], "( ( P e. _om /\\ b e. _om ) -> ( P C_ b <-> E. c e. _om ( P +o c ) = b ) )")], "( P C_ b <-> E. c e. _om ( P +o c ) = b )")], "E. c e. _om ( P +o c ) = b")
    c5 = Ctx(p, ((c4.t, "c e. _om"), "( P +o c ) = b"))
    ch5 = ch4 + [tstr((c4.t, "c e. _om")), c5.H]
    co, pc = c5.get("c e. _om"), c5.get("( P +o c ) = b")
    vX = rsp_at(p, c5, "v", "c", "_om", lambda v: "( X ` ( P +o %s ) ) = ( R ` %s )" % (v, v), up(p, aX, "A. v e. _om ( X ` ( P +o v ) ) = ( R ` v )", ch5), co)
    vZ = rsp_at(p, c5, "v", "c", "_om", lambda v: "( Z ` ( P +o %s ) ) = ( R ` %s )" % (v, v), up(p, aZ, "A. v e. _om ( Z ` ( P +o v ) ) = ( R ` v )", ch5), co)
    e1 = c5.st("eqtr4d", [vX, vZ], "( X ` ( P +o c ) ) = ( Z ` ( P +o c ) )")
    e2 = c5.st("eqtr3d", [c5.st("fveq2d", [pc], "( X ` ( P +o c ) ) = ( X ` b )"), e1], "( X ` b ) = ( Z ` ( P +o c ) )")
    e3 = c5.st("eqtrd", [e2, c5.st("fveq2d", [pc], "( Z ` ( P +o c ) ) = ( Z ` b )")], G)
    r = p.st("rexlimdva", [p.st("ex", [e3], "( %s -> ( ( P +o c ) = b -> %s ) )" % (tstr((c4.t, "c e. _om")), G))], "( %s -> ( E. c e. _om ( P +o c ) = b -> %s ) )" % (c4.H, G))
    g2 = c4.st("mpd", [ex, r], G)
    gg = p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (c2.H, G))
    p.st("eqfnfvd", [fX, fZ, gg], "( %s -> X = Z )" % c.H)
    p.done()


# ------------------------------------------------------------------ kxtnm
def gen_kxtnm():
    p = P("kxtnm", "Reached valuations depend only on the values of the constants mentioned by the binder domains.")
    NMS = lambda m: "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (m, DM("E", "k"))
    AGR = "A. o e. Y ( T ` o ) = ( U ` o )"
    H0_t = ((("S e. %s" % D1, "R e. %s" % D2), ("T e. %s" % D3, "U e. %s" % D3)), ("E e. KEx", ("Y e. ~P _om", AGR)))
    H0 = tstr(H0_t)
    CONC = lambda m: "%s = %s" % (XTg("E", m, "R", "T"), XTg("E", m, "R", "U"))
    PH = lambda m: "( %s -> ( ( %s /\\ %s ) -> %s ) )" % (H0, KPS("E", m), NMS(m), CONC(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    # base
    c0 = Ctx(p, H0_t)
    k0 = lambda t: p.st("kxt0r", [], "( ( ( S e. %s /\\ R e. %s /\\ %s e. %s ) /\\ E e. KEx ) -> %s = { R } )" % (D1, D2, t, D3, XTg("E", "(/)", "R", t)))
    z = lambda t: c0.st("syl2anc", [c0.st("3jca", [c0.get("S e. %s" % D1), c0.get("R e. %s" % D2), c0.get("%s e. %s" % (t, D3))], "( S e. %s /\\ R e. %s /\\ %s e. %s )" % (D1, D2, t, D3)), c0.get("E e. KEx"), k0(t)],
                                    "%s = { R }" % XTg("E", "(/)", "R", t))
    b = c0.st("eqtr4d", [z("T"), z("U")], CONC("(/)"))
    base = p.st("a1d", [b], PH("(/)"))
    # step
    cA_t = (("n e. _om", PH("n")), H0_t)
    c = Ctx(p, (cA_t, (KPS("E", "suc n"), NMS("suc n"))))
    sn, sE, sR, sY, ag = c.get("n e. _om"), c.get("E e. KEx"), c.get("R e. %s" % D2), c.get("Y e. ~P _om"), c.get(AGR)
    kps1, nms1 = c.get(KPS("E", "suc n")), c.get(NMS("suc n"))
    kpsn = kps_sub(p, c, "E", "n", kps1)
    nmsn = c.st("syl", [nms1, p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (NMS("suc n"), NMS("n")))], "( %s -> %s )" % (NMS("suc n"), NMS("n")))], NMS("n"))
    ih = c.st("mpd", [c.st("jca", [kpsn, nmsn], "( %s /\\ %s )" % (KPS("E", "n"), NMS("n"))), c.st("mpd", [c.get(H0), c.get(PH("n"))], "( ( %s /\\ %s ) -> %s )" % (KPS("E", "n"), NMS("n"), CONC("n")))], CONC("n"))
    INNER = lambda t: "U_ y e. ( %s i^i LW ) { ( g KCons y ) }" % KIg(DM("E", "n"), "g", t)
    SN = lambda X, t: "U_ g e. %s %s" % (X, INNER(t))

    def snoc(t):
        st = "( ( ( S e. %s /\\ R e. %s /\\ %s e. %s ) /\\ ( E e. KEx /\\ n e. _om /\\ %s ) ) -> %s = %s )" % (D1, D2, t, D3, KPS("E", "suc n"), XTg("E", "suc n", "R", t), SN(XTg("E", "n", "R", t), t))
        a = c.st("3jca", [c.get("S e. %s" % D1), sR, c.get("%s e. %s" % (t, D3))], "( S e. %s /\\ R e. %s /\\ %s e. %s )" % (D1, D2, t, D3))
        b_ = c.st("3jca", [sE, sn, kps1], "( E e. KEx /\\ n e. _om /\\ %s )" % KPS("E", "suc n"))
        return c.st("syl2anc", [a, b_, p.st("kxtsnoc", [], st)], "%s = %s" % (XTg("E", "suc n", "R", t), SN(XTg("E", "n", "R", t), t)))
    sT, sU = snoc("T"), snoc("U")
    e1 = c.st("iuneq1d", [ih], "%s = %s" % (SN(XTg("E", "n", "R", "T"), "T"), SN(XTg("E", "n", "R", "U"), "T")))
    bp = bd_pi(p, c, "E", sE, "n", sn, kps1)
    nmn = rsp_at(p, c, "k", "n", "suc n", lambda k: "( ( KNm ` %s ) ` Y ) = 1o" % DM("E", k), nms1, c.st("syl", [sn, p.st("sucidg", [], "( n e. _om -> n e. suc n )")], "n e. suc n"))
    c2 = Ctx(p, (c.t, "g e. %s" % XTg("E", "n", "R", "U")))
    ch2 = [c.H, c2.H]
    L = lambda lab, st: up(p, lab, st, ch2)
    gsh = xtsh(p, c2, "E", L(sE, "E e. KEx"), "R", L(sR, "R e. %s" % D2), "n", L(sn, "n e. _om"), L(kpsn, KPS("E", "n")), "g", c2.get("g e. %s" % XTg("E", "n", "R", "U")), t="U", tl=c2.get("U e. %s" % D3))
    gD = c2.st("simpld", [gsh], "g e. %s" % D2)
    DMn = DM("E", "n")
    km = p.st("kinmo", [], "( ( ( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o ) /\\ ( S e. %s /\\ g e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) ) -> %s = %s )" % (
        DMn, DMn, D1, D2, D3, D3, AGR, KIg(DMn, "g", "T"), KIg(DMn, "g", "U")))
    h1 = c2.st("3jca", [L(bp["aK"], "%s e. KEx" % DMn), c2.get("Y e. ~P _om"), L(nmn, "( ( KNm ` %s ) ` Y ) = 1o" % DMn)], "( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o )" % (DMn, DMn))
    h2 = c2.st("jca", [c2.get("S e. %s" % D1), gD], "( S e. %s /\\ g e. %s )" % (D1, D2))
    h3 = c2.st("jca", [c2.get("( T e. %s /\\ U e. %s )" % (D3, D3)), c2.get(AGR)], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGR))
    kiq = c2.st("syl3anc", [h1, h2, h3, km], "%s = %s" % (KIg(DMn, "g", "T"), KIg(DMn, "g", "U")))
    ie = c2.st("iuneq1d", [c2.st("ineq1d", [kiq], "( %s i^i LW ) = ( %s i^i LW )" % (KIg(DMn, "g", "T"), KIg(DMn, "g", "U")))], "%s = %s" % (INNER("T"), INNER("U")))
    e2 = p.st("iuneq2dv", [ie], "( %s -> %s = %s )" % (c.H, SN(XTg("E", "n", "R", "U"), "T"), SN(XTg("E", "n", "R", "U"), "U")))
    g = c.st("eqtr4d", [c.st("eqtrd", [c.st("eqtrd", [sT, e1], "%s = %s" % (XTg("E", "suc n", "R", "T"), SN(XTg("E", "n", "R", "U"), "T"))), e2],
                                       "%s = %s" % (XTg("E", "suc n", "R", "T"), SN(XTg("E", "n", "R", "U"), "U"))), sU], CONC("suc n"))
    s1 = p.st("ex", [g], "( %s -> ( ( %s /\\ %s ) -> %s ) )" % (tstr(cA_t), KPS("E", "suc n"), NMS("suc n"), CONC("suc n")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( N e. _om -> %s )" % PH("N"))
    Hf_t = ((("S e. %s" % D1, "R e. %s" % D2), ("T e. %s" % D3, "U e. %s" % D3)), (("E e. KEx", "N e. _om", KPS("E", "N")), ("Y e. ~P _om", AGR, NMS("N"))))
    cf = Ctx(p, Hf_t)
    h0 = cf.st("jca", [cf.get(tstr(H0_t[0])), cf.st("jca", [cf.get("E e. KEx"), cf.st("jca", [cf.get("Y e. ~P _om"), cf.get(AGR)], "( Y e. ~P _om /\\ %s )" % AGR)], "( E e. KEx /\\ ( Y e. ~P _om /\\ %s ) )" % AGR)], H0)
    ph = cf.st("mpd", [h0, cf.st("syl", [cf.get("N e. _om"), fin], PH("N"))], "( ( %s /\\ %s ) -> %s )" % (KPS("E", "N"), NMS("N"), CONC("N")))
    cf.st("mpd", [cf.st("jca", [cf.get(KPS("E", "N")), cf.get(NMS("N"))], "( %s /\\ %s )" % (KPS("E", "N"), NMS("N"))), ph], CONC("N"))
    p.done()


# ------------------------------------------------------------------ klvid
LL = "( i e. _om |-> <. 4o , i >. )"


def gen_klvid():
    p = P("klvid", "Instantiating the level parameters by themselves gives the level valuation back.")
    c = Ctx(p, "S e. %s" % D1)
    c2 = Ctx(p, (c.t, "n e. _om"))
    f1 = c2.st("syl", [c2.get("n e. _om"), p.st("fvmpt", [p.st("!cong", [], "( i = n -> <. 4o , i >. = <. 4o , n >. )"), p.st("eqid", [], "%s = %s" % (LL, LL)), p.st("opex", [], "<. 4o , n >. e. _V")],
                                                     "( n e. _om -> ( %s ` n ) = <. 4o , n >. )" % LL)], "( %s ` n ) = <. 4o , n >." % LL)
    f2 = c2.st("fveq1d", [c2.st("fveq2d", [f1], "( KEv ` ( %s ` n ) ) = ( KEv ` <. 4o , n >. )" % LL)], "( ( KEv ` ( %s ` n ) ) ` S ) = ( ( KEv ` <. 4o , n >. ) ` S )" % LL)
    f3 = c2.st("syl", [c2.get("S e. %s" % D1), p.st("kevpv", [p.st("vex", [], "n e. _V")], "( S e. %s -> ( ( KEv ` <. 4o , n >. ) ` S ) = ( S ` n ) )" % D1)], "( ( KEv ` <. 4o , n >. ) ` S ) = ( S ` n )")
    f4 = c2.st("eqtrd", [f2, f3], "( ( KEv ` ( %s ` n ) ) ` S ) = ( S ` n )" % LL)
    m = p.st("mpteq2dva", [f4], "( %s -> ( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) = ( n e. _om |-> ( S ` n ) ) )" % (c.H, LL))
    fe = c.st("feqmptd", [c.st("syl", [c.get("S e. %s" % D1), p.st("elmapi", [], "( S e. %s -> S : _om --> _om )" % D1)], "S : _om --> _om")], "S = ( n e. _om |-> ( S ` n ) )")
    c.st("eqtr4d", [m, fe], "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) = S" % LL)
    p.done()


# ------------------------------------------------------------------ kvis, kfifd
FI = FIfun("D", "S", "T")
CUS = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (Aa, NN, FI, R0)


def gen_kvis():
    p = P("kvis", "The value of the type former at a level valuation.")
    c = Ctx(p, ("S e. %s" % D1, "D e. _V", "T e. _V"))
    vi = c.st("syl2anc", [c.get("D e. _V"), c.get("T e. _V"), p.st("kvival", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (VI("D", "T"), VIbody("D", "T")))], "%s = %s" % (VI("D", "T"), VIbody("D", "T")))
    body_s = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , T >. >. >. >. )" % (Aa, NN, FIfun("D", "s", "T"), R0)
    f1 = c.st("fveq1d", [vi], "( %s ` S ) = ( %s ` S )" % (VI("D", "T"), VIbody("D", "T")))
    f2 = c.st("syl", [c.get("S e. %s" % D1), p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (body_s, CUS)), p.st("eqid", [], "%s = %s" % (VIbody("D", "T"), VIbody("D", "T"))), p.st("fvex", [], "%s e. _V" % CUS)],
                                                  "( S e. %s -> ( %s ` S ) = %s )" % (D1, VIbody("D", "T"), CUS))], "( %s ` S ) = %s" % (VIbody("D", "T"), CUS))
    c.st("eqtrd", [f1, f2], "( %s ` S ) = %s" % (VI("D", "T"), CUS))
    p.done()


def fd_of(p, c, F, var, val, val_lw):
    """( H -> F e. FD ) for F = ( var e. D2 |-> val ), val_lw proving ( ( H /\\ var e. D2 ) -> val e. LW )"""
    f = p.st("fmptd", [val_lw, p.st("eqid", [], "%s = %s" % (F, F))], "( %s -> %s : %s --> LW )" % (c.H, F, D2))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, F, FD, F, D2))], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, F, FD, F, D2))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2)], "( %s e. %s <-> %s : %s --> LW )" % (F, FD, F, D2))
    return c.st("mpbird", [f, m2], "%s e. %s" % (F, FD))


def gen_kfifd():
    p = P("kfifd", "The body of the type former's value is a function from valuations to ` LW ` .")
    A1 = ("S e. %s" % D1, "T e. %s" % D3)
    A2 = (("D e. _V", "%s e. _om" % Qq, "%s e. _om" % Mm), G3)
    c = Ctx(p, (A1, A2))
    c2 = Ctx(p, (c.t, "z e. %s" % D2))
    fl = c2.st("syl3anc", [c2.get(tstr(A1)), c2.get(tstr(A2)), c2.get("z e. %s" % D2),
                           p.st("kfslw", [], "( ( %s /\\ %s /\\ z e. %s ) -> %s e. LW )" % (tstr(A1), tstr(A2), D2, FS("D", "S", "T", "z")))], "%s e. LW" % FS("D", "S", "T", "z"))
    i1 = c2.st("a1i", [p.st("ifcli", [p.st("lw0", [], "(/) e. LW"), lw1o(p)], "if ( %s = (/) , (/) , 1o ) e. LW" % FS("D", "S", "T", "z"))], "if ( %s = (/) , (/) , 1o ) e. LW" % FS("D", "S", "T", "z"))
    FVz = "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVu, FS("D", "S", "T", "z"), FS("D", "S", "T", "z"))
    fvl = c2.st("ifcld", [i1, fl], "%s e. LW" % FVz)
    fd_of(p, c, FI, "z", FVz, fvl)
    p.done()


# ------------------------------------------------------------------ kvctyp
I_ = Dq["I"]
Cj, Fj = Co("J"), fo("J")
NJ = "( %s +o %s )" % (Pp, Fj)
Bj = BD(Cj, NJ)
IC = "<. 2o , <. %s , %s >. >." % (I_, LL)
FC = FCfun("D", "J", "S")
TYk = lambda k: "( 1st ` ( 2nd ` ( <. %s , G >. KTy %s ) ) )" % (Aa, k)
VVx = "( k e. _om |-> if ( ( G ` k ) e. KEx , %s , (/) ) )" % KIg("( G ` k )", "x", "T")
Z0 = KPV(R0, VVx, NN)
TYP = lambda q: "A. k e. %s %s e. %s" % (NN, KIg("( G ` k )", q, "T"), KIg(TYk("k"), q, "T"))
TYPX = "A. q e. %s %s" % (XTg(Cj, NJ, R0, "T"), TYP("q"))
SHG = "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( G ` k ) )" % (NN, NN, NN, Bj)
SHP = "A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( %s +o w ) >." % (Pp, Bj, Qq, Fj)
AGR = "A. o e. Y ( T ` o ) = ( U ` o )"
NMC = "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (NJ, DM(Cj, "k"))
NMG = "A. k e. %s ( ( KNm ` ( G ` k ) ) ` Y ) = 1o" % NN
GKX = "A. k e. %s ( G ` k ) e. KEx" % NN
KVC_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3),
         (("D e. _V", "J e. %s" % Mm, "( U ` %s ) = %s" % (I_, VI("D", "T"))), ("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq), ("%s e. KEx" % Cj, "%s e. _om" % Fj, "%s e. _om" % Mm)),
         (((KPS(Aa, NN), "( ( KCl ` %s ) ` (/) ) = 1o" % Aa, G3), (KPS(Cj, NJ), "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, Bj), "( %s KSp %s ) = %s" % (Bj, NN, IC)), ("G e. _V", SHG, SHP)),
          (("Y e. ~P _om", AGR), (NMC, NMG), (GKX, TYPX))))


def gen_kvctyp():
    p = P("kvctyp", "The value of a constructor of an inductive declaration lies in the value of its type, at constant values ` U ` that give the type former the value of ` KVi ` at ` T ` and agree with ` T ` on the constants of the constructor's binder domains and of the arguments of its result type.")
    c = Ctx(p, KVC_H)
    g = c.get
    sS, sT, sU, sD, sJ, uI = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm), g("( U ` %s ) = %s" % (I_, VI("D", "T")))
    sA, sP, sQ, sC, sF, sM = g("%s e. KEx" % Aa), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. KEx" % Cj), g("%s e. _om" % Fj), g("%s e. _om" % Mm)
    kpA, clA, g3, kpC = g(KPS(Aa, NN)), g("( ( KCl ` %s ) ` (/) ) = 1o" % Aa), g(G3), g(KPS(Cj, NJ))
    sph, spn, sG, shg, shp = g("A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, Bj)), g("( %s KSp %s ) = %s" % (Bj, NN, IC)), g("G e. _V"), g(SHG), g(SHP)
    sY, agr, nmC, nmG, gK, typx = g("Y e. ~P _om"), g(AGR), g(NMC), g(NMG), g(GKX), g(TYPX)
    nNJ = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Fj, NJ))], "%s e. _om" % NJ)
    nNN = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    tV, uV, jV = c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sU], "U e. _V"), c.st("elexd", [sJ], "J e. _V")
    # the value
    vcb = c.st("syl3anc", [sD, jV, uV, p.st("kvcval", [], "( ( D e. _V /\\ J e. _V /\\ U e. _V ) -> %s = %s )" % (VC("D", "J", "U"), VCbody("D", "J", "U")))], "%s = %s" % (VC("D", "J", "U"), VCbody("D", "J", "U")))
    CUU = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (Cj, NJ, FC, R0)
    body_s = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , U >. >. >. >. )" % (Cj, NJ, FCfun("D", "J", "s"), R0)
    v1 = c.st("fveq1d", [vcb], "( %s ` S ) = ( %s ` S )" % (VC("D", "J", "U"), VCbody("D", "J", "U")))
    v2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (body_s, CUU)), p.st("eqid", [], "%s = %s" % (VCbody("D", "J", "U"), VCbody("D", "J", "U"))), p.st("fvex", [], "%s e. _V" % CUU)],
                                  "( S e. %s -> ( %s ` S ) = %s )" % (D1, VCbody("D", "J", "U"), CUU))], "( %s ` S ) = %s" % (VCbody("D", "J", "U"), CUU))
    vS = c.st("eqtrd", [v1, v2], "( %s ` S ) = %s" % (VC("D", "J", "U"), CUU))
    # FC e. FD
    TUz = "<. J , ( z KTu %s ) >." % Fj
    IFz = "if ( %s = (/) , (/) , %s )" % (EVu, TUz)
    cz = Ctx(p, (c.t, "z e. %s" % D2))
    jo = c.st("syl2anc", [sJ, sM, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    jl = c.st("syl", [jo, p.st("kuomlw", [], "( J e. _om -> J e. LW )")], "J e. LW")
    tl = cz.st("syl2anc", [cz.get("z e. %s" % D2), up(p, sF, "%s e. _om" % Fj, [c.H, cz.H]), p.st("ktulw", [], "( ( z e. %s /\\ %s e. _om ) -> ( z KTu %s ) e. LW )" % (D2, Fj, Fj))], "( z KTu %s ) e. LW" % Fj)
    opl = cz.st("syl3anc", [cz.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ"), up(p, jl, "J e. LW", [c.H, cz.H]), tl,
                            p.st("gruop", [], "( ( LW e. Univ /\\ J e. LW /\\ ( z KTu %s ) e. LW ) -> %s e. LW )" % (Fj, TUz))], "%s e. LW" % TUz)
    ifl = cz.st("ifcld", [cz.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), opl], "%s e. LW" % IFz)
    fcD = fd_of(p, c, FC, "z", IFz, ifl)
    # facts at the outer level
    bjK = c.st("syl3anc", [sC, nNJ, kpC, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cj, NJ, KPS(Cj, NJ), Bj))], "%s e. KEx" % Bj)
    eqXT = c.st("syl2anc", [c.st("jca", [c.st("jca", [sS, r0], "( S e. %s /\\ %s e. %s )" % (D1, R0, D2)), c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3))], "( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (D1, R0, D2, D3, D3)),
                            c.st("jca", [c.st("3jca", [sC, nNJ, kpC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Cj, NJ, KPS(Cj, NJ))), c.st("3jca", [sY, agr, nmC], "( Y e. ~P _om /\\ %s /\\ %s )" % (AGR, NMC))],
                                  "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (Cj, NJ, KPS(Cj, NJ), AGR, NMC)),
                            p.st("kxtnm", [], "( ( ( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) ) -> %s = %s )" % (
                                D1, R0, D2, D3, D3, Cj, NJ, KPS(Cj, NJ), AGR, NMC, XTg(Cj, NJ, R0, "T"), XTg(Cj, NJ, R0, "U")))], "%s = %s" % (XTg(Cj, NJ, R0, "T"), XTg(Cj, NJ, R0, "U")))
    h3 = c.st("fveq2d", [c.st("syl", [sS, p.st("klvid", [], "( S e. %s -> ( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) = S )" % (D1, LL))], "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) = S" % LL)],
              "( ( U ` %s ) ` ( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) ) = ( ( U ` %s ) ` S )" % (I_, LL, I_))
    h4 = c.st("fveq1d", [uI], "( ( U ` %s ) ` S ) = ( %s ` S )" % (I_, VI("D", "T")))
    h5 = c.st("syl3anc", [sS, sD, tV, p.st("kvis", [], "( ( S e. %s /\\ D e. _V /\\ T e. _V ) -> ( %s ` S ) = %s )" % (D1, VI("D", "T"), CUS))], "( %s ` S ) = %s" % (VI("D", "T"), CUS))
    h345 = c.st("eqtrd", [c.st("eqtrd", [h3, h4], "( ( U ` %s ) ` ( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) ) = ( %s ` S )" % (I_, LL, VI("D", "T"))), h5],
                "( ( U ` %s ) ` ( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) ) = %s" % (I_, LL, CUS))
    fiD = c.st("syl2anc", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), c.st("jca", [c.st("3jca", [sD, sQ, sM], "( D e. _V /\\ %s e. _om /\\ %s e. _om )" % (Qq, Mm)), g3], "( ( D e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s )" % (Qq, Mm, G3)),
                           p.st("kfifd", [], "( ( ( S e. %s /\\ T e. %s ) /\\ ( ( D e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s ) ) -> %s e. %s )" % (D1, D3, Qq, Mm, G3, FI, FD))], "%s e. %s" % (FI, FD))
    # kcuapp at T for the former
    CUq = lambda e, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (e, NN, FI, r)
    APB = lambda e, r: "( %s -> A. q e. %s %s = ( %s ` q ) )" % (KPS(e, NN), XTg(e, NN, r, "T"), AW(CUq(e, r), NN, "q"), FI)
    kca = p.st("kcuapp", [], "( %s e. _om -> ( ( ( S e. %s /\\ T e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NN, D1, D3, FI, FD, D2, APB("e", "r")))
    kca1 = c.st("sylc", [nNN, c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), fiD], "( ( S e. %s /\\ T e. %s ) /\\ %s e. %s )" % (D1, D3, FI, FD)), kca], "A. e e. KEx A. r e. %s %s" % (D2, APB("e", "r")))
    kca2 = c.st("sylc", [c.st("jca", [sA, r0], "( %s e. KEx /\\ %s e. %s )" % (Aa, R0, D2)), kca1,
                         p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (Aa, APB("e", "r"), APB(Aa, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, APB(Aa, "r"), APB(Aa, R0)))],
                              "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (Aa, R0, D2, D2, APB("e", "r"), APB(Aa, R0)))], APB(Aa, R0))
    capp = c.st("mpd", [kpA, kca2], "A. q e. %s %s = ( %s ` q )" % (XTg(Aa, NN, R0, "T"), AW(CUS, NN, "q"), FI))
    # Pp below NJ and NN
    kpCP = c.st("mpd", [kpC, c.st("syl", [c.st("syl2anc", [sP, sF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fj, Pp, NJ))], "%s C_ %s" % (Pp, NJ)),
                                       p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NJ, KPS(Cj, NJ), KPS(Cj, Pp)))], "( %s -> %s )" % (KPS(Cj, NJ), KPS(Cj, Pp)))], KPS(Cj, Pp))
    kpAP = c.st("mpd", [kpA, c.st("syl", [c.st("syl2anc", [sP, sQ, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN)),
                                       p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NN, KPS(Aa, NN), KPS(Aa, Pp)))], "( %s -> %s )" % (KPS(Aa, NN), KPS(Aa, Pp)))], KPS(Aa, Pp))
    qsN = c.st("syl2anc", [sQ, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
    f3 = g3at(p, c, "J", sJ, g3)
    BP = BD(Cj, Pp)
    ITU = "( FC ` x )"

    def px(c3):
        ch3 = [c.H, c3.H]
        L = lambda lab, st: up(p, lab, st, ch3)
        xU = c3.get("x e. %s" % XTg(Cj, NJ, R0, "U"))
        shU = xtsh(p, c3, Cj, L(sC, "%s e. KEx" % Cj), R0, L(r0, "%s e. %s" % (R0, D2)), NJ, L(nNJ, "%s e. _om" % NJ), L(kpC, KPS(Cj, NJ)), "x", xU, t="U", tl=c3.get("U e. %s" % D3))
        xD = c3.st("simpld", [shU], "x e. %s" % D2)
        xT = c3.st("eleqtrrd", [xU, L(eqXT, "%s = %s" % (XTg(Cj, NJ, R0, "T"), XTg(Cj, NJ, R0, "U")))], "x e. %s" % XTg(Cj, NJ, R0, "T"))
        IFc = "if ( %s = (/) , (/) , <. J , ( x KTu %s ) >. )" % (EVu, Fj)
        fcx = c3.st("syl", [xD, p.st("fvmpt", [p.st("!cong", [], "( z = x -> %s = %s )" % (IFz, IFc)), p.st("eqid", [], "%s = %s" % (FC, FC)),
                                               p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "<. J , ( x KTu %s ) >. e. _V" % Fj)], "%s e. _V" % IFc)],
                                        "( x e. %s -> ( %s ` x ) = %s )" % (D2, FC, IFc))], "( %s ` x ) = %s" % (FC, IFc))
        # kisp at U
        HD = "( %s KSp %s )" % (Bj, NN)
        KSPB = lambda b, r: "( A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o -> %s = %s )" % (NN, b, KIg(b, r, "U"), AW(KIg("( %s KSp %s )" % (b, NN), r, "U"), NN, ARGSo(b, r, "U")))
        ks = p.st("kisp", [], "( %s e. _om -> ( ( S e. %s /\\ U e. %s ) -> A. b e. KEx A. r e. %s %s ) )" % (NN, D1, D3, D2, KSPB("b", "r")))
        ks1 = c3.st("sylc", [L(nNN, "%s e. _om" % NN), c3.st("jca", [c3.get("S e. %s" % D1), c3.get("U e. %s" % D3)], "( S e. %s /\\ U e. %s )" % (D1, D3)), ks], "A. b e. KEx A. r e. %s %s" % (D2, KSPB("b", "r")))
        ks2 = c3.st("sylc", [c3.st("jca", [L(bjK, "%s e. KEx" % Bj), xD], "( %s e. KEx /\\ x e. %s )" % (Bj, D2)), ks1,
                             p.st("rspc2v", [p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (Bj, KSPB("b", "r"), KSPB(Bj, "r"))), p.st("!cong", [], "( r = x -> ( %s <-> %s ) )" % (KSPB(Bj, "r"), KSPB(Bj, "x")))],
                                  "( ( %s e. KEx /\\ x e. %s ) -> ( A. b e. KEx A. r e. %s %s -> %s ) )" % (Bj, D2, D2, KSPB("b", "r"), KSPB(Bj, "x")))], KSPB(Bj, "x"))
        kiB = c3.st("mpd", [L(sph, "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, Bj)), ks2], "%s = %s" % (KIg(Bj, "x", "U"), AW(KIg(HD, "x", "U"), NN, ARGSo(Bj, "x", "U"))))
        # the head
        h1 = c3.st("fveq1d", [c3.st("fveq2d", [L(spn, "%s = %s" % (HD, IC))], "( KI ` %s ) = ( KI ` %s )" % (HD, IC))], "%s = %s" % (KIg(HD, "x", "U"), KIg(IC, "x", "U")))
        h2 = c3.st("syl", [c3.st("3jca", [c3.get("S e. %s" % D1), xD, c3.get("U e. %s" % D3)], "( S e. %s /\\ x e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           p.st("kict", [p.st("fvex", [], "%s e. _V" % I_), p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % LL)],
                                "( ( S e. %s /\\ x e. %s /\\ U e. %s ) -> %s = ( ( U ` %s ) ` ( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) ) )" % (D1, D2, D3, KIg(IC, "x", "U"), I_, LL))],
                   "%s = ( ( U ` %s ) ` ( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) )" % (KIg(IC, "x", "U"), I_, LL))
        hv = c3.st("eqtrd", [c3.st("eqtrd", [h1, h2], "%s = ( ( U ` %s ) ` ( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) )" % (KIg(HD, "x", "U"), I_, LL)),
                             L(h345, "( ( U ` %s ) ` ( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) ) = %s" % (I_, LL, CUS))], "%s = %s" % (KIg(HD, "x", "U"), CUS))
        AO, AWW = ARGSo(Bj, "x", "U"), ARGSw(Bj, "x", "U")
        ITo = lambda o: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (Bj, o, KIg("( %s KAg %s )" % (Bj, o), "x", "U"))
        cbv = p.st("cbvmptv", [p.st("!cong", [], "( o = w -> %s = %s )" % (ITo("o"), ITo("w")))], "%s = %s" % (AO, AWW))
        e1 = c3.st("syl", [hv, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KIg(HD, "x", "U"), CUS, AW(KIg(HD, "x", "U"), NN, AO), AW(CUS, NN, AO)))], "%s = %s" % (AW(KIg(HD, "x", "U"), NN, AO), AW(CUS, NN, AO)))
        e2 = c3.st("a1i", [p.st("ax-mp", [cbv, p.st("!cong", [], "( %s = %s -> %s = %s )" % (AO, AWW, AW(CUS, NN, AO), AW(CUS, NN, AWW)))], "%s = %s" % (AW(CUS, NN, AO), AW(CUS, NN, AWW)))],
                   "%s = %s" % (AW(CUS, NN, AO), AW(CUS, NN, AWW)))
        kiB2 = c3.st("eqtrd", [c3.st("eqtrd", [kiB, e1], "%s = %s" % (KIg(Bj, "x", "U"), AW(CUS, NN, AO))), e2], "%s = %s" % (KIg(Bj, "x", "U"), AW(CUS, NN, AWW)))
        # kity at T
        typ = rsp_at(p, c3, "q", "x", XTg(Cj, NJ, R0, "T"), TYP, L(typx, TYPX), xT)
        KYH = (((("S e. %s" % D1, "x e. %s" % D2, "T e. %s" % D3), ("%s e. %s" % (R0, D2), "G e. _V")), (("%s e. KEx" % Aa, "( ( KCl ` %s ) ` (/) ) = 1o" % Aa), ("%s e. _om" % NN, KPS(Aa, NN)), GKX)), TYP("x"))
        a1 = c3.st("jca", [c3.st("3jca", [c3.get("S e. %s" % D1), xD, c3.get("T e. %s" % D3)], tstr(KYH[0][0][0])), c3.st("jca", [L(r0, "%s e. %s" % (R0, D2)), c3.get("G e. _V")], tstr(KYH[0][0][1]))], tstr(KYH[0][0]))
        a2 = c3.st("3jca", [c3.st("jca", [c3.get("%s e. KEx" % Aa), c3.get("( ( KCl ` %s ) ` (/) ) = 1o" % Aa)], tstr(KYH[0][1][0])), c3.st("jca", [L(nNN, "%s e. _om" % NN), c3.get(KPS(Aa, NN))], tstr(KYH[0][1][1])), c3.get(GKX)], tstr(KYH[0][1]))
        zX = c3.st("syl2anc", [c3.st("jca", [a1, a2], tstr(KYH[0])), typ, p.st("kity", [], "( %s -> %s e. %s )" % (tstr(KYH), Z0, XTg(Aa, NN, R0, "T")))], "%s e. %s" % (Z0, XTg(Aa, NN, R0, "T")))
        zsh = xtsh(p, c3, Aa, c3.get("%s e. KEx" % Aa), R0, L(r0, "%s e. %s" % (R0, D2)), NN, L(nNN, "%s e. _om" % NN), c3.get(KPS(Aa, NN)), Z0, zX)
        zD = c3.st("simpld", [zsh], "%s e. %s" % (Z0, D2))
        vvD = c3.st("syl2anc", [c3.st("3jca", [c3.get("S e. %s" % D1), xD, c3.get("T e. %s" % D3)], "( S e. %s /\\ x e. %s /\\ T e. %s )" % (D1, D2, D3)), c3.get("G e. _V"),
                                p.st("kvvd2", [], "( ( ( S e. %s /\\ x e. %s /\\ T e. %s ) /\\ G e. _V ) -> %s e. %s )" % (D1, D2, D3, VVx, D2))], "%s e. %s" % (VVx, D2))
        # positions
        KIT = lambda a: KIg("( %s KAg %s )" % (Bj, a), "x", "T")
        POS = lambda a: "( ( %s ` %s ) = %s /\\ ( %s ` %s ) = %s )" % (Z0, a, KIT(a), AWW, a, KIT(a))

        def pos(c4):
            ch4 = ch3 + [c4.H]
            M4 = lambda lab, st: up(p, lab, st, ch4)
            cN = c4.get("c e. %s" % NN)
            nN4 = M4(nNN, "%s e. _om" % NN)
            co = c4.st("syl2anc", [cN, nN4, p.st("elnn", [], "( ( c e. %s /\\ %s e. _om ) -> c e. _om )" % (NN, NN))], "c e. _om")
            ex = c4.st("syl2anc", [nN4, cN, p.st("nnsubsuc", [], "( ( %s e. _om /\\ c e. %s ) -> E. j e. %s ( c +o suc j ) = %s )" % (NN, NN, NN, NN))], "E. j e. %s ( c +o suc j ) = %s" % (NN, NN))
            c45 = Ctx(p, (c4.t, "j e. %s" % NN))
            c5 = Ctx(p, (c45.t, "( c +o suc j ) = %s" % NN))
            ch5 = ch4 + [c45.H, c5.H]
            M5 = lambda lab, st: up(p, lab, st, ch5)
            jN, cj = c5.get("j e. %s" % NN), c5.get("( c +o suc j ) = %s" % NN)
            cN5 = up(p, cN, "c e. %s" % NN, [c4.H, c45.H, c5.H])
            jo = c5.st("syl2anc", [jN, M5(nNN, "%s e. _om" % NN), p.st("elnn", [], "( ( j e. %s /\\ %s e. _om ) -> j e. _om )" % (NN, NN))], "j e. _om")
            SB = lambda o, k: "( ( %s +o suc %s ) = %s -> ( %s KAg %s ) = ( G ` %s ) )" % (o, k, NN, Bj, o, k)
            r2 = p.st("rspc2v", [p.st("!cong", [], "( o = c -> ( %s <-> %s ) )" % (SB("o", "k"), SB("c", "k"))), p.st("!cong", [], "( k = j -> ( %s <-> %s ) )" % (SB("c", "k"), SB("c", "j")))],
                       "( ( c e. %s /\\ j e. %s ) -> ( %s -> %s ) )" % (NN, NN, SHG, SB("c", "j")))
            sg = c5.st("mpd", [cj, c5.st("sylc", [c5.st("jca", [cN5, jN], "( c e. %s /\\ j e. %s )" % (NN, NN)), M5(shg, SHG), r2], SB("c", "j"))], "( %s KAg c ) = ( G ` j )" % Bj)
            gj = rsp_at(p, c5, "k", "j", NN, lambda k: "( G ` %s ) e. KEx" % k, M5(gK, GKX), jN)
            bk = c5.st("eqeltrd", [sg, gj], "( %s KAg c ) e. KEx" % Bj)
            nmj = rsp_at(p, c5, "k", "j", NN, lambda k: "( ( KNm ` ( G ` %s ) ) ` Y ) = 1o" % k, M5(nmG, NMG), jN)
            xD5 = up(p, xD, "x e. %s" % D2, [c3.H, c4.H, c45.H, c5.H])
            km = p.st("kinmo", [], "( ( ( ( G ` j ) e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` ( G ` j ) ) ` Y ) = 1o ) /\\ ( S e. %s /\\ x e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) ) -> %s = %s )" % (
                D1, D2, D3, D3, AGR, KIg("( G ` j )", "x", "T"), KIg("( G ` j )", "x", "U")))
            kin = c5.st("syl3anc", [c5.st("3jca", [gj, c5.get("Y e. ~P _om"), nmj], "( ( G ` j ) e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` ( G ` j ) ) ` Y ) = 1o )"),
                                    c5.st("jca", [c5.get("S e. %s" % D1), xD5], "( S e. %s /\\ x e. %s )" % (D1, D2)),
                                    c5.st("jca", [c5.st("jca", [c5.get("T e. %s" % D3), c5.get("U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3)), c5.get(AGR)], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGR)), km],
                         "%s = %s" % (KIg("( G ` j )", "x", "T"), KIg("( G ` j )", "x", "U")))
            ITk = lambda k: "if ( ( G ` %s ) e. KEx , %s , (/) )" % (k, KIg("( G ` %s )" % k, "x", "T"))
            vv1 = c5.st("syl", [jo, p.st("fvmpt", [p.st("!cong", [], "( k = j -> %s = %s )" % (ITk("k"), ITk("j"))), p.st("eqid", [], "%s = %s" % (VVx, VVx)),
                                                   p.st("ifex", [p.st("fvex", [], "%s e. _V" % KIg("( G ` j )", "x", "T")), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITk("j"))],
                                            "( j e. _om -> ( %s ` j ) = %s )" % (VVx, ITk("j")))], "( %s ` j ) = %s" % (VVx, ITk("j")))
            vvj = c5.st("eqtrd", [vv1, c5.st("iftrued", [gj], "%s = %s" % (ITk("j"), KIg("( G ` j )", "x", "T")))], "( %s ` j ) = %s" % (VVx, KIg("( G ` j )", "x", "T")))
            zj = c5.st("syl3anc", [c5.st("jca", [M5(r0, "%s e. %s" % (R0, D2)), up(p, vvD, "%s e. %s" % (VVx, D2), [c3.H, c4.H, c45.H, c5.H])], "( %s e. %s /\\ %s e. %s )" % (R0, D2, VVx, D2)),
                                   c5.st("3jca", [M5(nNN, "%s e. _om" % NN), up(p, co, "c e. _om", [c4.H, c45.H, c5.H]), jo], "( %s e. _om /\\ c e. _om /\\ j e. _om )" % NN), cj,
                                   p.st("kppat", [], "( ( ( %s e. %s /\\ %s e. %s ) /\\ ( %s e. _om /\\ c e. _om /\\ j e. _om ) /\\ ( c +o suc j ) = %s ) -> ( %s ` c ) = ( %s ` j ) )" % (R0, D2, VVx, D2, NN, NN, Z0, VVx))],
                       "( %s ` c ) = ( %s ` j )" % (Z0, VVx))
            kiaT = c5.st("fveq1d", [c5.st("fveq2d", [sg], "( KI ` ( %s KAg c ) ) = ( KI ` ( G ` j ) )" % Bj)], "%s = %s" % (KIT("c"), KIg("( G ` j )", "x", "T")))
            kiaU = c5.st("fveq1d", [c5.st("fveq2d", [sg], "( KI ` ( %s KAg c ) ) = ( KI ` ( G ` j ) )" % Bj)], "%s = %s" % (KIg("( %s KAg c )" % Bj, "x", "U"), KIg("( G ` j )", "x", "U")))
            p1 = c5.st("eqtr4d", [c5.st("eqtrd", [zj, vvj], "( %s ` c ) = %s" % (Z0, KIg("( G ` j )", "x", "T"))), kiaT], "( %s ` c ) = %s" % (Z0, KIT("c")))
            ITw = lambda o: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (Bj, o, KIg("( %s KAg %s )" % (Bj, o), "x", "U"))
            aw1 = c5.st("syl", [up(p, co, "c e. _om", [c4.H, c45.H, c5.H]), p.st("fvmpt", [p.st("!cong", [], "( w = c -> %s = %s )" % (ITw("w"), ITw("c"))), p.st("eqid", [], "%s = %s" % (AWW, AWW)),
                                                                                        p.st("ifex", [p.st("fvex", [], "%s e. _V" % KIg("( %s KAg c )" % Bj, "x", "U")), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITw("c"))],
                                                                                 "( c e. _om -> ( %s ` c ) = %s )" % (AWW, ITw("c")))], "( %s ` c ) = %s" % (AWW, ITw("c")))
            aw2 = c5.st("eqtrd", [aw1, c5.st("iftrued", [bk], "%s = %s" % (ITw("c"), KIg("( %s KAg c )" % Bj, "x", "U")))], "( %s ` c ) = %s" % (AWW, KIg("( %s KAg c )" % Bj, "x", "U")))
            aw3 = c5.st("eqtr4d", [c5.st("eqtr4d", [c5.st("eqtrd", [aw2, kiaU], "( %s ` c ) = %s" % (AWW, KIg("( G ` j )", "x", "U"))), kin], "( %s ` c ) = %s" % (AWW, KIg("( G ` j )", "x", "T"))), kiaT],
                        "( %s ` c ) = %s" % (AWW, KIT("c")))
            pc = c5.st("jca", [p1, aw3], POS("c"))
            r = p.st("rexlimdva", [p.st("ex", [pc], "( %s -> ( ( c +o suc j ) = %s -> %s ) )" % (c45.H, NN, POS("c")))], "( %s -> ( E. j e. %s ( c +o suc j ) = %s -> %s ) )" % (c4.H, NN, NN, POS("c")))
            return c4.st("mpd", [ex, r], POS("c"))
        allpos = ral_intro(p, c3, "c", "c", NN, POS, pos)

        def pos2(c4):
            pd = rsp_at(p, c4, "c", "d", NN, POS, up(p, allpos, "A. c e. %s %s" % (NN, POS("c")), [c3.H, c4.H]), c4.get("d e. %s" % NN))
            return c4.st("eqtr4d", [c4.st("simprd", [pd], "( %s ` d ) = %s" % (AWW, KIT("d"))), c4.st("simpld", [pd], "( %s ` d ) = %s" % (Z0, KIT("d")))], "( %s ` d ) = ( %s ` d )" % (AWW, Z0))
        aeq = ral_intro(p, c3, "o", "d", NN, lambda o: "( %s ` %s ) = ( %s ` %s )" % (AWW, o, Z0, o), pos2)
        # kawext
        EXB = lambda a_, b_: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> %s = %s )" % (NN, b_, Z0, AW(a_, NN, b_), AW(a_, NN, Z0))
        kx = p.st("kawext", [], "( %s e. _om -> ( %s e. %s -> A. a e. _V A. b e. %s %s ) )" % (NN, Z0, D2, D2, EXB("a", "b")))
        kx1 = c3.st("sylc", [L(nNN, "%s e. _om" % NN), zD, kx], "A. a e. _V A. b e. %s %s" % (D2, EXB("a", "b")))
        ad2 = c3.st("syl2anc", [c3.st("3jca", [c3.get("S e. %s" % D1), xD, c3.get("U e. %s" % D3)], "( S e. %s /\\ x e. %s /\\ U e. %s )" % (D1, D2, D3)), c3.st("a1i", [p.st("fvex", [], "%s e. _V" % Bj)], "%s e. _V" % Bj),
                                p.st("kargsd2", [], "( ( ( S e. %s /\\ x e. %s /\\ U e. %s ) /\\ %s e. _V ) -> %s e. %s )" % (D1, D2, D3, Bj, AWW, D2))], "%s e. %s" % (AWW, D2))
        kx2 = c3.st("sylc", [c3.st("jca", [c3.st("a1i", [p.st("fvex", [], "%s e. _V" % CUS)], "%s e. _V" % CUS), ad2], "( %s e. _V /\\ %s e. %s )" % (CUS, AWW, D2)), kx1,
                             p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (CUS, EXB("a", "b"), EXB(CUS, "b"))), p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (AWW, EXB(CUS, "b"), EXB(CUS, AWW)))],
                                  "( ( %s e. _V /\\ %s e. %s ) -> ( A. a e. _V A. b e. %s %s -> %s ) )" % (CUS, AWW, D2, D2, EXB("a", "b"), EXB(CUS, AWW)))], EXB(CUS, AWW))
        awz = c3.st("mpd", [aeq, kx2], "%s = %s" % (AW(CUS, NN, AWW), AW(CUS, NN, Z0)))
        apz = rsp_at(p, c3, "q", Z0, XTg(Aa, NN, R0, "T"), lambda q: "%s = ( %s ` %s )" % (AW(CUS, NN, q), FI, q), L(capp, "A. q e. %s %s = ( %s ` q )" % (XTg(Aa, NN, R0, "T"), AW(CUS, NN, "q"), FI)), zX)
        kiBz = c3.st("eqtrd", [c3.st("eqtrd", [kiB2, awz], "%s = %s" % (KIg(Bj, "x", "U"), AW(CUS, NN, Z0))), apz], "%s = ( %s ` %s )" % (KIg(Bj, "x", "U"), FI, Z0))
        FSz = FS("D", "S", "T", Z0)
        IFi = "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVu, FSz, FSz)
        FVz = "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVu, FS("D", "S", "T", "z"), FS("D", "S", "T", "z"))
        fiz = c3.st("syl", [zD, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (Z0, FVz, IFi)), p.st("eqid", [], "%s = %s" % (FI, FI)),
                                               p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % FSz), p.st("fvex", [], "%s e. _V" % FSz)], "%s e. _V" % IFi)],
                                        "( %s e. %s -> ( %s ` %s ) = %s )" % (Z0, D2, FI, Z0, IFi))], "( %s ` %s ) = %s" % (FI, Z0, IFi))
        # the fields of x lie in the former's fields at z0
        from k15b import FSbody
        FB = FSbody("D", "S", "T", Z0)
        assert FB.startswith("LamL o e. %s " % Mm)
        BODY = FB[len("LamL o e. %s " % Mm):]
        CJ = trep(BODY, "o", "J")
        GZJ = "( h e. %s |-> if ( A. i e. %s ( ( KI ` ( %s KAg i ) ) ` <. S , <. h , T >. >. ) = ( %s ` i ) , 1o , (/) ) )" % (D2, Qq, Bj, Z0)
        PZ = PARt(Z0, Qq)
        assert CJ == CU(BP, Fj, GZJ, PZ), (CJ, CU(BP, Fj, GZJ, PZ))
        fsv = c3.st("syl2anc", [c3.st("jca", [c3.get("D e. _V"), c3.st("elexd", [c3.get("S e. %s" % D1)], "S e. _V")], "( D e. _V /\\ S e. _V )"),
                                c3.st("jca", [L(tV, "T e. _V"), c3.st("a1i", [p.st("fvex", [], "%s e. _V" % Z0)], "%s e. _V" % Z0)], "( T e. _V /\\ %s e. _V )" % Z0),
                                p.st("kfsval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (Z0, FSz, FB))], "%s = %s" % (FSz, FB))
        # z0's parameters, and x below its fields
        pzX = c3.st("syl2anc", [c3.st("jca", [c3.st("3jca", [c3.get("S e. %s" % D1), L(r0, "%s e. %s" % (R0, D2)), c3.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)),
                                              c3.st("jca", [c3.st("jca", [c3.get("%s e. KEx" % Aa), c3.get(KPS(Aa, NN))], "( %s e. KEx /\\ %s )" % (Aa, KPS(Aa, NN))), c3.st("jca", [c3.get("%s e. _om" % Pp), c3.get("%s e. _om" % Qq)], "( %s e. _om /\\ %s e. _om )" % (Pp, Qq))],
                                                    "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) )" % (Aa, KPS(Aa, NN), Pp, Qq))],
                                        "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (D1, R0, D2, D3, Aa, KPS(Aa, NN), Pp, Qq)), zX,
                                p.st("kparxt", [], "( ( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ %s e. %s ) -> %s e. %s )" % (
                                    D1, R0, D2, D3, Aa, KPS(Aa, NN), Pp, Qq, Z0, XTg(Aa, NN, R0, "T"), PZ, XTg(Aa, Pp, R0, "T")))], "%s e. %s" % (PZ, XTg(Aa, Pp, R0, "T")))
        pzsh = xtsh(p, c3, Aa, c3.get("%s e. KEx" % Aa), R0, L(r0, "%s e. %s" % (R0, D2)), Pp, c3.get("%s e. _om" % Pp), L(kpAP, KPS(Aa, Pp)), PZ, pzX)
        pzD = c3.st("simpld", [pzsh], "%s e. %s" % (PZ, D2))
        PX = PARt("x", Fj)
        YX = lambda r: XTg(BP, Fj, r, "T")
        K2 = "( %s e. %s /\\ x e. %s )" % (PX, XTg(Cj, Pp, R0, "T"), YX(PX))
        k2 = c3.st("syl2anc", [c3.st("jca", [c3.st("3jca", [c3.get("S e. %s" % D1), L(r0, "%s e. %s" % (R0, D2)), c3.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)),
                                             c3.st("jca", [c3.st("jca", [c3.get("%s e. KEx" % Cj), c3.get(KPS(Cj, NJ))], "( %s e. KEx /\\ %s )" % (Cj, KPS(Cj, NJ))), c3.st("jca", [c3.get("%s e. _om" % Pp), c3.get("%s e. _om" % Fj)], "( %s e. _om /\\ %s e. _om )" % (Pp, Fj))],
                                                   "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) )" % (Cj, KPS(Cj, NJ), Pp, Fj))],
                                       "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (D1, R0, D2, D3, Cj, KPS(Cj, NJ), Pp, Fj)), xT,
                               p.st("kparxt2", [], "( ( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ x e. %s ) -> %s )" % (
                                   D1, R0, D2, D3, Cj, KPS(Cj, NJ), Pp, Fj, XTg(Cj, NJ, R0, "T"), K2))], K2)

        def pare(c6):
            ch6 = ch3 + [c6.H]
            dP = c6.get("d e. %s" % Pp)
            sP6, sQ6, sF6 = c6.get("%s e. _om" % Pp), c6.get("%s e. _om" % Qq), c6.get("%s e. _om" % Fj)
            do = c6.st("syl2anc", [dP, sP6, p.st("elnn", [], "( ( d e. %s /\\ %s e. _om ) -> d e. _om )" % (Pp, Pp))], "d e. _om")
            l = c6.st("syl", [do, p.st("fvmpt", [p.st("!cong", [], "( w = d -> ( x ` ( %s +o w ) ) = ( x ` ( %s +o d ) ) )" % (Fj, Fj)), p.st("eqid", [], "%s = %s" % (PX, PX)), p.st("fvex", [], "( x ` ( %s +o d ) ) e. _V" % Fj)],
                                             "( d e. _om -> ( %s ` d ) = ( x ` ( %s +o d ) ) )" % (PX, Fj))], "( %s ` d ) = ( x ` ( %s +o d ) )" % (PX, Fj))
            r = c6.st("syl", [do, p.st("fvmpt", [p.st("!cong", [], "( w = d -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o d ) ) )" % (Z0, Qq, Z0, Qq)), p.st("eqid", [], "%s = %s" % (PZ, PZ)), p.st("fvex", [], "( %s ` ( %s +o d ) ) e. _V" % (Z0, Qq))],
                                             "( d e. _om -> ( %s ` d ) = ( %s ` ( %s +o d ) ) )" % (PZ, Z0, Qq))], "( %s ` d ) = ( %s ` ( %s +o d ) )" % (PZ, Z0, Qq))
            qd1 = c6.st("mpd", [dP, c6.st("syl2anc", [sP6, sQ6, p.st("nnaordi", [], "( ( %s e. _om /\\ %s e. _om ) -> ( d e. %s -> ( %s +o d ) e. ( %s +o %s ) ) )" % (Pp, Qq, Pp, Qq, Qq, Pp))],
                                         "( d e. %s -> ( %s +o d ) e. ( %s +o %s ) )" % (Pp, Qq, Qq, Pp))], "( %s +o d ) e. ( %s +o %s )" % (Qq, Qq, Pp))
            qd = c6.st("eleqtrd", [qd1, c6.st("syl2anc", [sQ6, sP6, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = %s )" % (Qq, Pp, Qq, Pp, NN))], "( %s +o %s ) = %s" % (Qq, Pp, NN))], "( %s +o d ) e. %s" % (Qq, NN))
            pq = rsp_at(p, c6, "c", "( %s +o d )" % Qq, NN, POS, up(p, allpos, "A. c e. %s %s" % (NN, POS("c")), [c3.H, c6.H]), qd)
            zq = c6.st("simpld", [pq], "( %s ` ( %s +o d ) ) = %s" % (Z0, Qq, KIT("( %s +o d )" % Qq)))
            sh = rsp_at(p, c6, "w", "d", Pp, lambda w: "( %s KAg ( %s +o %s ) ) = <. (/) , ( %s +o %s ) >." % (Bj, Qq, w, Fj, w), up(p, shp, SHP, ch6), dP)
            kb1 = c6.st("fveq1d", [c6.st("fveq2d", [sh], "( KI ` ( %s KAg ( %s +o d ) ) ) = ( KI ` <. (/) , ( %s +o d ) >. )" % (Bj, Qq, Fj))],
                        "%s = %s" % (KIT("( %s +o d )" % Qq), KIg("<. (/) , ( %s +o d ) >." % Fj, "x", "T")))
            kb2 = c6.st("syl", [c6.st("3jca", [c6.get("S e. %s" % D1), up(p, xD, "x e. %s" % D2, [c3.H, c6.H]), c6.get("T e. %s" % D3)], "( S e. %s /\\ x e. %s /\\ T e. %s )" % (D1, D2, D3)),
                                p.st("kibt", [p.st("ovex", [], "( %s +o d ) e. _V" % Fj)], "( ( S e. %s /\\ x e. %s /\\ T e. %s ) -> %s = ( x ` ( %s +o d ) ) )" % (D1, D2, D3, KIg("<. (/) , ( %s +o d ) >." % Fj, "x", "T"), Fj))],
                        "%s = ( x ` ( %s +o d ) )" % (KIg("<. (/) , ( %s +o d ) >." % Fj, "x", "T"), Fj))
            zz = c6.st("eqtrd", [c6.st("eqtrd", [zq, kb1], "( %s ` ( %s +o d ) ) = %s" % (Z0, Qq, KIg("<. (/) , ( %s +o d ) >." % Fj, "x", "T"))), kb2], "( %s ` ( %s +o d ) ) = ( x ` ( %s +o d ) )" % (Z0, Qq, Fj))
            return c6.st("eqtr4d", [l, c6.st("eqtrd", [r, zz], "( %s ` d ) = ( x ` ( %s +o d ) )" % (PZ, Fj))], "( %s ` d ) = ( %s ` d )" % (PX, PZ))
        pa = ral_intro(p, c3, "a", "d", Pp, lambda a: "( %s ` %s ) = ( %s ` %s )" % (PX, a, PZ, a), pare)
        XH = ((("S e. %s" % D1, "%s e. %s" % (R0, D2), "T e. %s" % D3), ("%s e. KEx" % Cj, "%s e. KEx" % Aa, "%s e. _om" % Pp), (KPS(Cj, Pp), KPS(Aa, Pp))),
              ("%s e. %s" % (PX, XTg(Cj, Pp, R0, "T")), "%s e. %s" % (PZ, XTg(Aa, Pp, R0, "T")), "A. a e. %s ( %s ` a ) = ( %s ` a )" % (Pp, PX, PZ)))
        xh1 = c3.st("3jca", [c3.st("3jca", [c3.get("S e. %s" % D1), L(r0, "%s e. %s" % (R0, D2)), c3.get("T e. %s" % D3)], tstr(XH[0][0])), c3.st("3jca", [c3.get("%s e. KEx" % Cj), c3.get("%s e. KEx" % Aa), c3.get("%s e. _om" % Pp)], tstr(XH[0][1])),
                             c3.st("jca", [L(kpCP, KPS(Cj, Pp)), L(kpAP, KPS(Aa, Pp))], tstr(XH[0][2]))], tstr(XH[0]))
        xh2 = c3.st("3jca", [c3.st("simpld", [k2], "%s e. %s" % (PX, XTg(Cj, Pp, R0, "T"))), pzX, pa], tstr(XH[1]))
        peq = c3.st("syl2anc", [xh1, xh2, p.st("kxteq", [], "( ( %s /\\ %s ) -> %s = %s )" % (tstr(XH[0]), tstr(XH[1]), PX, PZ))], "%s = %s" % (PX, PZ))
        xin = c3.st("eleqtrd", [c3.st("simprd", [k2], "x e. %s" % YX(PX)), c3.st("syl", [peq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (PX, PZ, YX(PX), YX(PZ)))], "%s = %s" % (YX(PX), YX(PZ)))], "x e. %s" % YX(PZ))
        # the index condition
        COND = "A. i e. %s ( ( KI ` ( %s KAg i ) ) ` <. S , <. x , T >. >. ) = ( %s ` i )" % (Qq, Bj, Z0)

        def ci(c6):
            dQ = c6.get("d e. %s" % Qq)
            dN = c6.st("sseldd", [up(p, qsN, "%s C_ %s" % (Qq, NN), [c.H, c3.H, c6.H]), dQ], "d e. %s" % NN)
            pd = rsp_at(p, c6, "c", "d", NN, POS, up(p, allpos, "A. c e. %s %s" % (NN, POS("c")), [c3.H, c6.H]), dN)
            return c6.st("eqcomd", [c6.st("simpld", [pd], "( %s ` d ) = %s" % (Z0, KIT("d")))], "%s = ( %s ` d )" % (KIT("d"), Z0))
        cnd = ral_intro(p, c3, "i", "d", Qq, lambda i: "( ( KI ` ( %s KAg %s ) ) ` <. S , <. x , T >. >. ) = ( %s ` %s )" % (Bj, i, Z0, i), ci)
        GOh = lambda h: "if ( A. i e. %s ( ( KI ` ( %s KAg i ) ) ` <. S , <. %s , T >. >. ) = ( %s ` i ) , 1o , (/) )" % (Qq, Bj, h, Z0)
        gzx = c3.st("syl", [xD, p.st("fvmpt", [p.st("!cong", [], "( h = x -> %s = %s )" % (GOh("h"), GOh("x"))), p.st("eqid", [], "%s = %s" % (GZJ, GZJ)),
                                               p.st("ifex", [p.st("1oex", [], "1o e. _V"), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % GOh("x"))],
                                        "( x e. %s -> ( %s ` x ) = %s )" % (D2, GZJ, GOh("x")))], "( %s ` x ) = %s" % (GZJ, GOh("x")))
        g1o = c3.st("eqtrd", [gzx, c3.st("iftrued", [cnd], "%s = 1o" % GOh("x"))], "( %s ` x ) = 1o" % GZJ)
        e0 = c3.st("eleqtrrd", [c3.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), g1o], "(/) e. ( %s ` x )" % GZJ)
        # GZJ e. FD
        c7 = Ctx(p, (c3.t, "h e. %s" % D2))
        gv = c7.st("a1i", [p.st("ifcli", [lw1o(p), p.st("lw0", [], "(/) e. LW")], "%s e. LW" % GOh("h"))], "%s e. LW" % GOh("h"))
        gzD = fd_of(p, c3, GZJ, "h", GOh("h"), gv)
        # kcutu at T
        TUB = lambda e, r: "( %s -> A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s ) )" % (KPS(e, Fj), XTg(e, Fj, r, "T"), GZJ, Fj, CU(e, Fj, GZJ, r))
        ku = p.st("kcutu", [], "( %s e. _om -> ( ( ( S e. %s /\\ T e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (Fj, D1, D3, GZJ, FD, D2, TUB("e", "r")))
        ku1 = c3.st("sylc", [c3.get("%s e. _om" % Fj), c3.st("jca", [c3.st("jca", [c3.get("S e. %s" % D1), c3.get("T e. %s" % D3)], "( S e. %s /\\ T e. %s )" % (D1, D3)), gzD], "( ( S e. %s /\\ T e. %s ) /\\ %s e. %s )" % (D1, D3, GZJ, FD)), ku],
                        "A. e e. KEx A. r e. %s %s" % (D2, TUB("e", "r")))
        ku2 = c3.st("sylc", [c3.st("jca", [L(f3[1], "%s e. KEx" % BP), pzD], "( %s e. KEx /\\ %s e. %s )" % (BP, PZ, D2)), ku1,
                             p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (BP, TUB("e", "r"), TUB(BP, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (PZ, TUB(BP, "r"), TUB(BP, PZ)))],
                                  "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (BP, PZ, D2, D2, TUB("e", "r"), TUB(BP, PZ)))], TUB(BP, PZ))
        ku3 = c3.st("mpd", [L(f3[2], KPS(BP, Fj)), ku2], "A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s )" % (YX(PZ), GZJ, Fj, CJ))
        ku4 = rsp_at(p, c3, "q", "x", YX(PZ), lambda q: "( (/) e. ( %s ` %s ) -> ( %s KTu %s ) e. %s )" % (GZJ, q, q, Fj, CJ), ku3, xin)
        tin = c3.st("mpd", [e0, ku4], "( x KTu %s ) e. %s" % (Fj, CJ))
        TUx = "<. J , ( x KTu %s ) >." % Fj
        ol = p.st("opellaml", [p.st("!cong", [], "( o = J -> %s = %s )" % (BODY, CJ))], "( ( J e. %s /\\ ( x KTu %s ) e. %s ) -> %s e. %s )" % (Mm, Fj, CJ, TUx, FB))
        m1 = c3.st("syl2anc", [c3.get("J e. %s" % Mm), tin, ol], "%s e. %s" % (TUx, FB))
        mem = c3.st("eleqtrrd", [m1, fsv], "%s e. %s" % (TUx, FSz))
        # cases on Prop
        c8 = Ctx(p, (c3.t, "%s = (/)" % EVu))
        ev8 = c8.get("%s = (/)" % EVu)
        mem8 = up(p, mem, "%s e. %s" % (TUx, FSz), [c3.H, c8.H])
        q1 = c8.st("iftrued", [ev8], "%s = (/)" % IFc)
        q2 = c8.st("iftrued", [ev8], "%s = if ( %s = (/) , (/) , 1o )" % (IFi, FSz))
        q3 = c8.st("syl", [c8.st("syl", [mem8, p.st("ne0i", [], "( %s e. %s -> %s =/= (/) )" % (TUx, FSz, FSz))], "%s =/= (/)" % FSz),
                           p.st("ifnefalse", [], "( %s =/= (/) -> if ( %s = (/) , (/) , 1o ) = 1o )" % (FSz, FSz))], "if ( %s = (/) , (/) , 1o ) = 1o" % FSz)
        q4 = c8.st("eleqtrrd", [c8.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), c8.st("eqtrd", [q2, q3], "%s = 1o" % IFi)], "(/) e. %s" % IFi)
        ca = c8.st("eqeltrd", [q1, q4], "%s e. %s" % (IFc, IFi))
        c9 = Ctx(p, (c3.t, "-. %s = (/)" % EVu))
        ev9 = c9.get("-. %s = (/)" % EVu)
        w1 = c9.st("iffalsed", [ev9], "%s = %s" % (IFc, TUx))
        w2 = c9.st("iffalsed", [ev9], "%s = %s" % (IFi, FSz))
        cb = c9.st("eqeltrd", [w1, c9.st("eleqtrrd", [up(p, mem, "%s e. %s" % (TUx, FSz), [c3.H, c9.H]), w2], "%s e. %s" % (TUx, IFi))], "%s e. %s" % (IFc, IFi))
        gif = p.st("pm2.61dan", [ca, cb], "( %s -> %s e. %s )" % (c3.H, IFc, IFi))
        kfull = c3.st("eqtrd", [kiBz, fiz], "%s = %s" % (KIg(Bj, "x", "U"), IFi))
        return c3.st("eqeltrd", [fcx, c3.st("eleqtrrd", [gif, kfull], "%s e. %s" % (IFc, KIg(Bj, "x", "U")))], "( %s ` x ) e. %s" % (FC, KIg(Bj, "x", "U")))
    hyp = ral_intro(p, c, "q", "x", XTg(Cj, NJ, R0, "U"), lambda q: "( %s ` %s ) e. %s" % (FC, q, KIg(Bj, q, "U")), px)
    HYPU = lambda e, r: "A. q e. %s ( %s ` q ) e. %s" % (XTg(e, NJ, r, "U"), FC, KIg(BD(e, NJ), "q", "U"))
    CONU = lambda e, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. ) e. %s" % (e, NJ, FC, r, KIg(e, r, "U"))
    body = lambda e, r: "( ( %s /\\ %s ) -> %s )" % (KPS(e, NJ), HYPU(e, r), CONU(e, r))
    k = p.st("kcutyp", [], "( %s e. _om -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NJ, D1, D3, FC, FD, D2, body("e", "r")))
    allr = c.st("sylc", [nNJ, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), fcD], "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FC, FD)), k], "A. e e. KEx A. r e. %s %s" % (D2, body("e", "r")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (Cj, body("e", "r"), body(Cj, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, body(Cj, "r"), body(Cj, R0)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (Cj, R0, D2, D2, body("e", "r"), body(Cj, R0)))
    b = c.st("sylc", [c.st("jca", [sC, r0], "( %s e. KEx /\\ %s e. %s )" % (Cj, R0, D2)), allr, r2s], body(Cj, R0))
    cn = c.st("mpd", [c.st("jca", [kpC, hyp], "( %s /\\ %s )" % (KPS(Cj, NJ), HYPU(Cj, R0))), b], CONU(Cj, R0))
    c.st("eqeltrd", [vS, cn], "( %s ` S ) e. %s" % (VC("D", "J", "U"), KIg(Cj, R0, "U")))
    p.done()


if __name__ == "__main__":
    gen_kxt0r()
    gen_kxtshr()
    gen_kparxt2()
    gen_kvvd2()
    gen_kargsd2()
    gen_ktulw()
    gen_nnsubsuc()
    gen_kppat()
    gen_kxteq()
    gen_kxtnm()
    gen_klvid()
    gen_kvis()
    gen_kfifd()
    gen_kvctyp()
    open("k15d.msrc", "w").write("\n".join(kh.L) + "\n")
