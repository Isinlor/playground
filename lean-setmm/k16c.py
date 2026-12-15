#!/usr/bin/env python3
"""Step 4a (k16, the recursor's value, third part): semantic facts about
reached valuations.  Equality from equal binder types ( kxteqv ) with the
instances for level instantiation ( kxtinsl ) and for replaced bodies
( kxtrc ); joining two telescopes ( kxtjoin ); each value lies in its binder
type at the values below it ( kxtpt ); lifted telescopes ( kxtliftf ,
kxtliftb ); elements of iterated lambdas with values in ` 1o ` ( kcuinv ).
Writes k16c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up
from k13c import XT, CU, AW, ral_intro, rsp_at, TInd, Pi, xt0, cu0, at_n
from k14b import kps_sub, bd_pi, kxtcmp_inst
from k16a import BD, DM, LIFT, INSL, RC, UL, PARt, SHv, exl, bdpi_at, kps_sub2

XTl = lambda e, N, r, s, t: "( ( KXt ` %s ) ` <. %s , <. %s , <. %s , %s >. >. >. )" % (e, N, s, r, t)
KIl = lambda e, r, s, t: "( ( KI ` %s ) ` <. %s , <. %s , %s >. >. )" % (e, s, r, t)


# ------------------------------------------------------------------ kxteqv
def gen_kxteqv():
    p = P("kxteqv", "Reached valuations are equal when the binder types have equal values at every reached valuation.")
    H0_t = (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("V e. %s" % D1, "U e. %s" % D3), ("E e. KEx", "F e. KEx"))
    H0 = tstr(H0_t)
    PT = lambda m: "A. k e. %s A. h e. %s %s = %s" % (m, XTl("E", "k", "R", "S", "T"), KIl(DM("E", "k"), "h", "S", "T"), KIl(DM("F", "k"), "h", "V", "U"))
    ANT = lambda m: "( %s /\\ %s /\\ %s )" % (KPS("E", m), KPS("F", m), PT(m))
    CONC = lambda m: "%s = %s" % (XTl("E", m, "R", "S", "T"), XTl("F", m, "R", "V", "U"))
    PH = lambda m: "( %s -> ( %s -> %s ) )" % (H0, ANT(m), CONC(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    c0 = Ctx(p, H0_t)
    k0 = lambda e, s_, t: c0.st("syl2anc", [c0.st("3jca", [c0.get("%s e. %s" % (s_, D1)), c0.get("R e. %s" % D2), c0.get("%s e. %s" % (t, D3))], "( %s e. %s /\\ R e. %s /\\ %s e. %s )" % (s_, D1, D2, t, D3)), c0.get("%s e. KEx" % e),
                                           p.st("kxt0r", [], "( ( ( %s e. %s /\\ R e. %s /\\ %s e. %s ) /\\ %s e. KEx ) -> %s = { R } )" % (s_, D1, D2, t, D3, e, XTl(e, "(/)", "R", s_, t)))], "%s = { R }" % XTl(e, "(/)", "R", s_, t))
    base = p.st("a1d", [c0.st("eqtr4d", [k0("E", "S", "T"), k0("F", "V", "U")], CONC("(/)"))], PH("(/)"))
    cA_t = (("n e. _om", PH("n")), H0_t)
    c = Ctx(p, (cA_t, (KPS("E", "suc n"), KPS("F", "suc n"), PT("suc n"))))
    sn, sE, sF, sR = c.get("n e. _om"), c.get("E e. KEx"), c.get("F e. KEx"), c.get("R e. %s" % D2)
    kE1, kF1, pt1 = c.get(KPS("E", "suc n")), c.get(KPS("F", "suc n")), c.get(PT("suc n"))
    kEn, kFn = kps_sub(p, c, "E", "n", kE1), kps_sub(p, c, "F", "n", kF1)
    ptn = c.st("syl", [pt1, p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (PT("suc n"), PT("n")))], "( %s -> %s )" % (PT("suc n"), PT("n")))], PT("n"))
    ih = c.st("mpd", [c.st("3jca", [kEn, kFn, ptn], ANT("n")), c.st("mpd", [c.get(H0), c.get(PH("n"))], "( %s -> %s )" % (ANT("n"), CONC("n")))], CONC("n"))
    INNER = lambda e, s_, t: "U_ y e. ( %s i^i LW ) { ( g KCons y ) }" % KIl(DM(e, "n"), "g", s_, t)
    SN = lambda X, e, s_, t: "U_ g e. %s %s" % (X, INNER(e, s_, t))

    def snoc(e, s_, t, ke):
        st = "( ( ( %s e. %s /\\ R e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ n e. _om /\\ %s ) ) -> %s = %s )" % (s_, D1, D2, t, D3, e, KPS(e, "suc n"), XTl(e, "suc n", "R", s_, t), SN(XTl(e, "n", "R", s_, t), e, s_, t))
        a = c.st("3jca", [c.get("%s e. %s" % (s_, D1)), sR, c.get("%s e. %s" % (t, D3))], "( %s e. %s /\\ R e. %s /\\ %s e. %s )" % (s_, D1, D2, t, D3))
        b_ = c.st("3jca", [c.get("%s e. KEx" % e), sn, ke], "( %s e. KEx /\\ n e. _om /\\ %s )" % (e, KPS(e, "suc n")))
        return c.st("syl2anc", [a, b_, p.st("kxtsnoc", [], st)], "%s = %s" % (XTl(e, "suc n", "R", s_, t), SN(XTl(e, "n", "R", s_, t), e, s_, t)))
    sT, sU = snoc("E", "S", "T", kE1), snoc("F", "V", "U", kF1)
    ptN = rsp_at(p, c, "k", "n", "suc n", lambda k: "A. h e. %s %s = %s" % (XTl("E", k, "R", "S", "T"), KIl(DM("E", k), "h", "S", "T"), KIl(DM("F", k), "h", "V", "U")), pt1,
                 c.st("syl", [sn, p.st("sucidg", [], "( n e. _om -> n e. suc n )")], "n e. suc n"))
    c2 = Ctx(p, (c.t, "g e. %s" % XTl("E", "n", "R", "S", "T")))
    XE = XTl("E", "n", "R", "S", "T")
    PHI = "%s = %s" % (KIl(DM("E", "n"), "g", "S", "T"), KIl(DM("F", "n"), "g", "V", "U"))
    PHh = "%s = %s" % (KIl(DM("E", "n"), "h", "S", "T"), KIl(DM("F", "n"), "h", "V", "U"))
    rs = p.st("rspcv", [p.st("!cong", [], "( h = g -> ( %s <-> %s ) )" % (PHh, PHI))], "( g e. %s -> ( A. h e. %s %s -> %s ) )" % (XE, XE, PHh, PHI))
    kiq = c2.st("sylc", [c2.get("g e. %s" % XE), up(p, ptN, "A. h e. %s %s" % (XE, PHh), [c.H, c2.H]), rs], PHI)
    ie = c2.st("iuneq1d", [c2.st("ineq1d", [kiq], "( %s i^i LW ) = ( %s i^i LW )" % (KIl(DM("E", "n"), "g", "S", "T"), KIl(DM("F", "n"), "g", "V", "U")))], "%s = %s" % (INNER("E", "S", "T"), INNER("F", "V", "U")))
    e1 = p.st("iuneq2dv", [ie], "( %s -> %s = %s )" % (c.H, SN(XTl("E", "n", "R", "S", "T"), "E", "S", "T"), SN(XTl("E", "n", "R", "S", "T"), "F", "V", "U")))
    e2 = c.st("iuneq1d", [ih], "%s = %s" % (SN(XTl("E", "n", "R", "S", "T"), "F", "V", "U"), SN(XTl("F", "n", "R", "V", "U"), "F", "V", "U")))
    g = c.st("eqtr4d", [c.st("eqtrd", [c.st("eqtrd", [sT, e1], "%s = %s" % (XTl("E", "suc n", "R", "S", "T"), SN(XTl("E", "n", "R", "S", "T"), "F", "V", "U"))), e2],
                                       "%s = %s" % (XTl("E", "suc n", "R", "S", "T"), SN(XTl("F", "n", "R", "V", "U"), "F", "V", "U"))), sU], CONC("suc n"))
    s1 = p.st("ex", [g], "( %s -> ( %s -> %s ) )" % (tstr(cA_t), ANT("suc n"), CONC("suc n")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( N e. _om -> %s )" % PH("N"))
    cf = Ctx(p, (H0_t, ("N e. _om", (KPS("E", "N"), KPS("F", "N"), PT("N")))))
    ph = cf.st("mpd", [cf.get(H0), cf.st("syl", [cf.get("N e. _om"), fin], PH("N"))], "( %s -> %s )" % (ANT("N"), CONC("N")))
    cf.st("mpd", [cf.get(ANT("N")), ph], CONC("N"))
    p.done()



def xtsh_l(p, c, E, El, N, Nl, kps, X, Xl, R="R", Rl=None, s_="S", t="T"):
    Rl = Rl or c.get("%s e. %s" % (R, D2))
    concl = "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (X, D2, X, N, R)
    k = p.st("kxtshr", [], "( ( ( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) /\\ %s e. %s ) -> %s )" % (
        s_, D1, R, D2, t, D3, E, N, KPS(E, N), X, XTl(E, N, R, s_, t), concl))
    a = c.st("3jca", [c.get("%s e. %s" % (s_, D1)), Rl, c.get("%s e. %s" % (t, D3))], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (s_, D1, R, D2, t, D3))
    b = c.st("3jca", [El, Nl, kps], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N)))
    return c.st("syl2anc", [c.st("jca", [a, b], "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (s_, D1, R, D2, t, D3, E, N, KPS(E, N))), Xl, k], concl)


SRTt = ("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3)


def gen_kxtpt():
    p = P("kxtpt", "Each value of a reached valuation lies in its binder type at the values below it.")
    H_t = ((SRTt, ("E e. KEx", "N e. _om", KPS("E", "N"))), ("X e. %s" % XT("E", "N", "R"), ("O e. _om", "K e. _om"), "( O +o suc K ) = N"))
    c = Ctx(p, H_t)
    sE, sN, kp, xX, sO, sK, eq = c.get("E e. KEx"), c.get("N e. _om"), c.get(KPS("E", "N")), c.get("X e. %s" % XT("E", "N", "R")), c.get("O e. _om"), c.get("K e. _om"), c.get("( O +o suc K ) = N")
    sk = c.st("syl", [sK, p.st("peano2", [], "( K e. _om -> suc K e. _om )")], "suc K e. _om")
    cm = c.st("eqtr3d", [c.st("syl2anc", [sO, sk, p.st("nnacom", [], "( ( O e. _om /\\ suc K e. _om ) -> ( O +o suc K ) = ( suc K +o O ) )")], "( O +o suc K ) = ( suc K +o O )"), eq], "( suc K +o O ) = N")
    NK = "( suc K +o O )"
    xX2, _ = rw(p, c, xX, "X e. %s" % XT("E", "N", "R"), c.st("eqcomd", [cm], "N = %s" % NK), "N", NK)
    kp2, _ = rw(p, c, kp, KPS("E", "N"), c.st("eqcomd", [cm], "N = %s" % NK), "N", NK)
    Y = lambda g: "( ( KXt ` %s ) ` <. O , %s >. )" % (BD("E", "suc K"), W("S", g, "T"))
    K2 = "( %s e. %s /\\ X e. %s )" % (PARt("X", "O"), XT("E", "suc K", "R"), Y(PARt("X", "O")))
    k2 = c.st("syl2anc", [c.st("jca", [c.get(tstr(SRTt)), c.st("jca", [c.st("jca", [sE, kp2], "( E e. KEx /\\ %s )" % KPS("E", NK)), c.st("jca", [sk, sO], "( suc K e. _om /\\ O e. _om )")], "( ( E e. KEx /\\ %s ) /\\ ( suc K e. _om /\\ O e. _om ) )" % KPS("E", NK))],
                                 "( %s /\\ ( ( E e. KEx /\\ %s ) /\\ ( suc K e. _om /\\ O e. _om ) ) )" % (tstr(SRTt), KPS("E", NK))), xX2,
                          p.st("kparxt2", [], "( ( ( %s /\\ ( ( E e. KEx /\\ %s ) /\\ ( suc K e. _om /\\ O e. _om ) ) ) /\\ X e. %s ) -> %s )" % (tstr(SRTt), KPS("E", NK), XT("E", NK, "R"), K2))], K2)
    pX = c.st("simpld", [k2], "%s e. %s" % (PARt("X", "O"), XT("E", "suc K", "R")))
    ss = c.st("syl2anc", [sk, sO, p.st("nnaword1", [], "( ( suc K e. _om /\\ O e. _om ) -> suc K C_ %s )" % NK)], "suc K C_ %s" % NK)
    kps1 = c.st("mpd", [kp2, c.st("syl", [ss, p.st("ssralv", [], "( suc K C_ %s -> ( %s -> %s ) )" % (NK, KPS("E", NK), KPS("E", "suc K")))], "( %s -> %s )" % (KPS("E", NK), KPS("E", "suc K")))], KPS("E", "suc K"))
    DOM = lambda g: "( %s i^i LW )" % KI(DM("E", "K"), W("S", g, "T"))
    IU2 = lambda g: "U_ y e. %s { ( %s KCons y ) }" % (DOM(g), g)
    IU = "U_ g e. %s %s" % (XT("E", "K", "R"), IU2("g"))
    sn = c.st("syl2anc", [c.get(tstr(SRTt)), c.st("3jca", [sE, sK, kps1], "( E e. KEx /\\ K e. _om /\\ %s )" % KPS("E", "suc K")),
                          p.st("kxtsnoc", [], "( ( %s /\\ ( E e. KEx /\\ K e. _om /\\ %s ) ) -> %s = %s )" % (tstr(SRTt), KPS("E", "suc K"), XT("E", "suc K", "R"), IU))], "%s = %s" % (XT("E", "suc K", "R"), IU))
    p1 = c.st("eleqtrd", [pX, sn], "%s e. %s" % (PARt("X", "O"), IU))
    p2 = c.st("sylib", [p1, p.st("eliun", [], "( %s e. %s <-> E. g e. %s %s e. %s )" % (PARt("X", "O"), IU, XT("E", "K", "R"), PARt("X", "O"), IU2("g")))], "E. g e. %s %s e. %s" % (XT("E", "K", "R"), PARt("X", "O"), IU2("g")))
    GOAL = "( X ` O ) e. ( %s i^i LW )" % KI(DM("E", "K"), W("S", PARt("X", "suc O"), "T"))
    c2 = Ctx(p, (c.t, "g e. %s" % XT("E", "K", "R")))
    ch2 = [c.H, c2.H]
    c3 = Ctx(p, ((c2.t, "y e. %s" % DOM("g")), "%s e. { ( g KCons y ) }" % PARt("X", "O")))
    ch3 = ch2 + [tstr((c2.t, "y e. %s" % DOM("g"))), c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    pe = c3.st("syl", [c3.get("%s e. { ( g KCons y ) }" % PARt("X", "O")), p.st("elsni", [], "( %s e. { ( g KCons y ) } -> %s = ( g KCons y ) )" % (PARt("X", "O"), PARt("X", "O")))], "%s = ( g KCons y )" % PARt("X", "O"))
    yD = c3.get("y e. %s" % DOM("g"))
    yL = c3.st("syl", [yD, p.st("elinel2", [], "( y e. %s -> y e. LW )" % DOM("g"))], "y e. LW")
    gD = c3.st("simpld", [xtsh_l(p, c3, "E", L3(sE, "E e. KEx"), "K", L3(sK, "K e. _om"), L3(c.st("syl", [kps1, p.st("ax-mp", [p.st("sssucid", [], "K C_ suc K"), p.st("ssralv", [], "( K C_ suc K -> ( %s -> %s ) )" % (KPS("E", "suc K"), KPS("E", "K")))], "( %s -> %s )" % (KPS("E", "suc K"), KPS("E", "K")))], KPS("E", "K")), KPS("E", "K")),
                                  "g", up(p, c2.get("g e. %s" % XT("E", "K", "R")), "g e. %s" % XT("E", "K", "R"), ch3[1:]))], "g e. %s" % D2)
    sO3 = L3(sO, "O e. _om")
    # ( X ` O ) = y
    v0 = c3.st("syl", [c3.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("fvmpt", [p.st("!cong", [], "( w = (/) -> ( X ` ( O +o w ) ) = ( X ` ( O +o (/) ) ) )"), p.st("eqid", [], "%s = %s" % (PARt("X", "O"), PARt("X", "O"))), p.st("fvex", [], "( X ` ( O +o (/) ) ) e. _V")],
                                                                                                   "( (/) e. _om -> ( %s ` (/) ) = ( X ` ( O +o (/) ) ) )" % PARt("X", "O"))], "( %s ` (/) ) = ( X ` ( O +o (/) ) )" % PARt("X", "O"))
    v1 = c3.st("eqtrd", [v0, c3.st("fveq2d", [c3.st("syl", [sO3, p.st("nna0", [], "( O e. _om -> ( O +o (/) ) = O )")], "( O +o (/) ) = O")], "( X ` ( O +o (/) ) ) = ( X ` O )")], "( %s ` (/) ) = ( X ` O )" % PARt("X", "O"))
    v2 = c3.st("eqtrd", [c3.st("fveq1d", [pe], "( %s ` (/) ) = ( ( g KCons y ) ` (/) )" % PARt("X", "O")), c3.st("syl2anc", [c3.st("a1i", [p.st("vex", [], "g e. _V")], "g e. _V"), yL, p.st("kconsv0", [], "( ( g e. _V /\\ y e. LW ) -> ( ( g KCons y ) ` (/) ) = y )")], "( ( g KCons y ) ` (/) ) = y")],
                "( %s ` (/) ) = y" % PARt("X", "O"))
    xo = c3.st("eqtr3d", [v1, v2], "( X ` O ) = y")
    # PARt ( X , suc O ) = g
    c4 = Ctx(p, (c3.t, "u e. _om"))
    ch4 = ch3 + [c4.H]
    uo = c4.get("u e. _om")
    sO4 = up(p, sO3, "O e. _om", [c3.H, c4.H])
    a1 = c4.st("syl2anc", [sO4, uo, p.st("nnsucadd", [], "( ( O e. _om /\\ u e. _om ) -> ( suc O +o u ) = ( O +o suc u ) )")], "( suc O +o u ) = ( O +o suc u )")
    suo = c4.st("syl", [uo, p.st("peano2", [], "( u e. _om -> suc u e. _om )")], "suc u e. _om")
    a2 = c4.st("syl", [suo, p.st("fvmpt", [p.st("!cong", [], "( w = suc u -> ( X ` ( O +o w ) ) = ( X ` ( O +o suc u ) ) )"), p.st("eqid", [], "%s = %s" % (PARt("X", "O"), PARt("X", "O"))), p.st("fvex", [], "( X ` ( O +o suc u ) ) e. _V")],
                                           "( suc u e. _om -> ( %s ` suc u ) = ( X ` ( O +o suc u ) ) )" % PARt("X", "O"))], "( %s ` suc u ) = ( X ` ( O +o suc u ) )" % PARt("X", "O"))
    a3 = c4.st("eqtrd", [c4.st("fveq1d", [up(p, pe, "%s = ( g KCons y )" % PARt("X", "O"), [c3.H, c4.H])], "( %s ` suc u ) = ( ( g KCons y ) ` suc u )" % PARt("X", "O")),
                         c4.st("syl3anc", [c4.st("a1i", [p.st("vex", [], "g e. _V")], "g e. _V"), up(p, yL, "y e. LW", [c3.H, c4.H]), uo, p.st("kconsvs", [], "( ( g e. _V /\\ y e. LW /\\ u e. _om ) -> ( ( g KCons y ) ` suc u ) = ( g ` u ) )")], "( ( g KCons y ) ` suc u ) = ( g ` u )")],
               "( %s ` suc u ) = ( g ` u )" % PARt("X", "O"))
    a4 = c4.st("eqtr3d", [a2, a3], "( X ` ( O +o suc u ) ) = ( g ` u )")
    a5 = c4.st("eqtrd", [c4.st("fveq2d", [a1], "( X ` ( suc O +o u ) ) = ( X ` ( O +o suc u ) )"), a4], "( X ` ( suc O +o u ) ) = ( g ` u )")
    PU = "( u e. _om |-> ( X ` ( suc O +o u ) ) )"
    m1 = p.st("mpteq2dva", [a5], "( %s -> %s = ( u e. _om |-> ( g ` u ) ) )" % (c3.H, PU))
    m2 = c3.st("feqmptd", [c3.st("syl", [gD, p.st("elmapi", [], "( g e. %s -> g : _om --> LW )" % D2)], "g : _om --> LW")], "g = ( u e. _om |-> ( g ` u ) )")
    m3 = c3.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = u -> ( X ` ( suc O +o w ) ) = ( X ` ( suc O +o u ) ) )")], "%s = %s" % (PARt("X", "suc O"), PU))], "%s = %s" % (PARt("X", "suc O"), PU))
    pg = c3.st("eqtr4d", [c3.st("eqtrd", [m3, m1], "%s = ( u e. _om |-> ( g ` u ) )" % PARt("X", "suc O")), m2], "%s = g" % PARt("X", "suc O"))
    y2 = c3.st("eqeltrd", [xo, yD], "( X ` O ) e. %s" % DOM("g"))
    g3 = c3.st("eleqtrrd", [y2, c3.st("syl", [pg, p.st("!cong", [], "( %s = g -> %s = %s )" % (PARt("X", "suc O"), "( %s i^i LW )" % KI(DM("E", "K"), W("S", PARt("X", "suc O"), "T")), DOM("g")))],
                                     "( %s i^i LW ) = %s" % (KI(DM("E", "K"), W("S", PARt("X", "suc O"), "T")), DOM("g")))], GOAL)
    r3 = p.st("rexlimdva", [p.st("ex", [g3], "( %s -> ( %s e. { ( g KCons y ) } -> %s ) )" % (tstr((c2.t, "y e. %s" % DOM("g"))), PARt("X", "O"), GOAL))], "( %s -> ( E. y e. %s %s e. { ( g KCons y ) } -> %s ) )" % (c2.H, DOM("g"), PARt("X", "O"), GOAL))
    r3b = p.st("biimtrid", [p.st("eliun", [], "( %s e. %s <-> E. y e. %s %s e. { ( g KCons y ) } )" % (PARt("X", "O"), IU2("g"), DOM("g"), PARt("X", "O"))), r3], "( %s -> ( %s e. %s -> %s ) )" % (c2.H, PARt("X", "O"), IU2("g"), GOAL))
    r2 = p.st("rexlimdva", [r3b], "( %s -> ( E. g e. %s %s e. %s -> %s ) )" % (c.H, XT("E", "K", "R"), PARt("X", "O"), IU2("g"), GOAL))
    c.st("mpd", [p2, r2], GOAL)
    p.done()



# ------------------------------------------------------------------ lifted telescopes
MAP = lambda q, n: "( v e. _om |-> ( %s ` if ( v e. %s , v , ( L +o v ) ) ) )" % (q, n)
YL = "( v e. _om |-> ( Y ` ( L +o v ) ) )"


def gen_kmapcons():
    p = P("kmapcons", "Reindexing a valuation for a lift commutes with adding a value below.")
    c = Ctx(p, (("G e. %s" % D2, "X e. LW"), ("N e. _om", "L e. _om")))
    sG, sX, sN, sL = c.get("G e. %s" % D2), c.get("X e. LW"), c.get("N e. _om"), c.get("L e. _om")
    GX = "( G KCons X )"
    gxD = c.st("syl2anc", [sG, sX, p.st("kconscl", [], "( ( G e. %s /\\ X e. LW ) -> %s e. %s )" % (D2, GX, D2))], "%s e. %s" % (GX, D2))
    # pointwise on u
    c2 = Ctx(p, (c.t, "u e. _om"))
    ch2 = [c.H, c2.H]
    uo = c2.get("u e. _om")
    IFs = lambda u, n: "if ( %s e. %s , %s , ( L +o %s ) )" % (u, n, u, u)
    lhs = lambda u: "( %s ` %s )" % (GX, IFs(u, "suc N"))
    MG = MAP("G", "N")
    vG = c2.st("elexd", [up(p, sG, "G e. %s" % D2, ch2)], "G e. _V")
    xL2 = up(p, sX, "X e. LW", ch2)
    # case u = (/)
    c3 = Ctx(p, (c2.t, "u = (/)"))
    ch3 = ch2 + [c3.H]
    u0 = c3.get("u = (/)")
    on3 = c3.st("syl", [up(p, sN, "N e. _om", ch3), p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
    zs = c3.st("syl", [on3, p.st("0elsuc", [], "( Ord N -> (/) e. suc N )")], "(/) e. suc N")
    us = c3.st("eqeltrd", [u0, zs], "u e. suc N")
    i1 = c3.st("iftrued", [us], "%s = u" % IFs("u", "suc N"))
    l1 = c3.st("eqtrd", [c3.st("fveq2d", [c3.st("eqtrd", [i1, u0], "%s = (/)" % IFs("u", "suc N"))], "%s = ( %s ` (/) )" % (lhs("u"), GX)),
                         c3.st("syl2anc", [up(p, vG, "G e. _V", [c2.H, c3.H]), up(p, xL2, "X e. LW", [c2.H, c3.H]), p.st("kconsv0", [], "( ( G e. _V /\\ X e. LW ) -> ( %s ` (/) ) = X )" % GX)], "( %s ` (/) ) = X" % GX)], "%s = X" % lhs("u"))
    MGX = "( %s KCons X )" % MG
    vM = c3.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % MG)], "%s e. _V" % MG)
    r1 = c3.st("eqtrd", [c3.st("fveq2d", [u0], "( %s ` u ) = ( %s ` (/) )" % (MGX, MGX)), c3.st("syl2anc", [vM, up(p, xL2, "X e. LW", [c2.H, c3.H]), p.st("kconsv0", [], "( ( %s e. _V /\\ X e. LW ) -> ( %s ` (/) ) = X )" % (MG, MGX))], "( %s ` (/) ) = X" % MGX)],
               "( %s ` u ) = X" % MGX)
    g0 = c3.st("eqtr4d", [l1, r1], "%s = ( %s ` u )" % (lhs("u"), MGX))
    # case u = suc i
    c4 = Ctx(p, (c2.t, "-. u = (/)"))
    ex = c4.st("syl2anc", [up(p, uo, "u e. _om", [c2.H, c4.H]), c4.st("neqned", [c4.get("-. u = (/)")], "u =/= (/)"), p.st("nnsuc", [], "( ( u e. _om /\\ u =/= (/) ) -> E. i e. _om u = suc i )")], "E. i e. _om u = suc i")
    c4b = Ctx(p, (c4.t, "i e. _om"))
    c5 = Ctx(p, (c4b.t, "u = suc i"))
    ch5 = ch2 + [c4.H, c4b.H, c5.H]
    io, ui = c5.get("i e. _om"), c5.get("u = suc i")
    sN5, sL5 = up(p, sN, "N e. _om", ch5), up(p, sL, "L e. _om", ch5)
    on5 = c5.st("syl", [sN5, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
    rM = c5.st("eqtrd", [c5.st("fveq2d", [ui], "( %s ` u ) = ( %s ` suc i )" % (MGX, MGX)), c5.st("syl3anc", [c5.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % MG)], "%s e. _V" % MG), up(p, xL2, "X e. LW", ch5[1:]), io,
                                                                                                                    p.st("kconsvs", [], "( ( %s e. _V /\\ X e. LW /\\ i e. _om ) -> ( %s ` suc i ) = ( %s ` i ) )" % (MG, MGX, MG))], "( %s ` suc i ) = ( %s ` i )" % (MGX, MG))],
                "( %s ` u ) = ( %s ` i )" % (MGX, MG))
    rM2 = c5.st("syl", [io, p.st("fvmpt", [p.st("!cong", [], "( v = i -> ( G ` %s ) = ( G ` %s ) )" % (IFs("v", "N"), IFs("i", "N"))), p.st("eqid", [], "%s = %s" % (MG, MG)), p.st("fvex", [], "( G ` %s ) e. _V" % IFs("i", "N"))],
                                           "( i e. _om -> ( %s ` i ) = ( G ` %s ) )" % (MG, IFs("i", "N")))], "( %s ` i ) = ( G ` %s )" % (MG, IFs("i", "N")))
    RR = c5.st("eqtrd", [rM, rM2], "( %s ` u ) = ( G ` %s )" % (MGX, IFs("i", "N")))
    lu = c5.st("fveq2d", [c5.st("syl", [ui, p.st("!cong", [], "( u = suc i -> %s = %s )" % (IFs("u", "suc N"), IFs("suc i", "suc N")))], "%s = %s" % (IFs("u", "suc N"), IFs("suc i", "suc N")))], "%s = ( %s ` %s )" % (lhs("u"), GX, IFs("suc i", "suc N")))
    # sub case i e. N
    c6 = Ctx(p, (c5.t, "i e. N"))
    ch6 = ch5 + [c6.H]
    si6 = c6.st("mpbid", [c6.get("i e. N"), c6.st("syl", [up(p, on5, "Ord N", [c5.H, c6.H]), p.st("ordsucelsuc", [], "( Ord N -> ( i e. N <-> suc i e. suc N ) )")], "( i e. N <-> suc i e. suc N )")], "suc i e. suc N")
    a1 = c6.st("iftrued", [si6], "%s = suc i" % IFs("suc i", "suc N"))
    a2 = c6.st("iftrued", [c6.get("i e. N")], "%s = i" % IFs("i", "N"))
    a3 = c6.st("syl3anc", [up(p, vG, "G e. _V", ch6[1:]), up(p, xL2, "X e. LW", ch6[1:]), up(p, io, "i e. _om", [c5.H, c6.H]), p.st("kconsvs", [], "( ( G e. _V /\\ X e. LW /\\ i e. _om ) -> ( %s ` suc i ) = ( G ` i ) )" % GX)], "( %s ` suc i ) = ( G ` i )" % GX)
    gA = c6.st("eqtr4d", [c6.st("eqtrd", [c6.st("fveq2d", [a1], "( %s ` %s ) = ( %s ` suc i )" % (GX, IFs("suc i", "suc N"), GX)), a3], "( %s ` %s ) = ( G ` i )" % (GX, IFs("suc i", "suc N"))),
                          c6.st("fveq2d", [a2], "( G ` %s ) = ( G ` i )" % IFs("i", "N"))], "( %s ` %s ) = ( G ` %s )" % (GX, IFs("suc i", "suc N"), IFs("i", "N")))
    # sub case -. i e. N
    c7 = Ctx(p, (c5.t, "-. i e. N"))
    ch7 = ch5 + [c7.H]
    ns7 = c7.st("mtbid", [c7.get("-. i e. N"), c7.st("syl", [up(p, on5, "Ord N", [c5.H, c7.H]), p.st("ordsucelsuc", [], "( Ord N -> ( i e. N <-> suc i e. suc N ) )")], "( i e. N <-> suc i e. suc N )")], "-. suc i e. suc N")
    b1 = c7.st("iffalsed", [ns7], "%s = ( L +o suc i )" % IFs("suc i", "suc N"))
    b2 = c7.st("iffalsed", [c7.get("-. i e. N")], "%s = ( L +o i )" % IFs("i", "N"))
    li = c7.st("syl2anc", [up(p, sL5, "L e. _om", [c5.H, c7.H]), up(p, io, "i e. _om", [c5.H, c7.H]), p.st("nnasuc", [], "( ( L e. _om /\\ i e. _om ) -> ( L +o suc i ) = suc ( L +o i ) )")], "( L +o suc i ) = suc ( L +o i )")
    lio = c7.st("syl2anc", [up(p, sL5, "L e. _om", [c5.H, c7.H]), up(p, io, "i e. _om", [c5.H, c7.H]), p.st("nnacl", [], "( ( L e. _om /\\ i e. _om ) -> ( L +o i ) e. _om )")], "( L +o i ) e. _om")
    b3 = c7.st("syl3anc", [up(p, vG, "G e. _V", ch7[1:]), up(p, xL2, "X e. LW", ch7[1:]), lio, p.st("kconsvs", [], "( ( G e. _V /\\ X e. LW /\\ ( L +o i ) e. _om ) -> ( %s ` suc ( L +o i ) ) = ( G ` ( L +o i ) ) )" % GX)], "( %s ` suc ( L +o i ) ) = ( G ` ( L +o i ) )" % GX)
    gB = c7.st("eqtr4d", [c7.st("eqtrd", [c7.st("fveq2d", [c7.st("eqtrd", [b1, li], "%s = suc ( L +o i )" % IFs("suc i", "suc N"))], "( %s ` %s ) = ( %s ` suc ( L +o i ) )" % (GX, IFs("suc i", "suc N"), GX)), b3],
                                    "( %s ` %s ) = ( G ` ( L +o i ) )" % (GX, IFs("suc i", "suc N"))), c7.st("fveq2d", [b2], "( G ` %s ) = ( G ` ( L +o i ) )" % IFs("i", "N"))], "( %s ` %s ) = ( G ` %s )" % (GX, IFs("suc i", "suc N"), IFs("i", "N")))
    gAB = p.st("pm2.61dan", [gA, gB], "( %s -> ( %s ` %s ) = ( G ` %s ) )" % (c5.H, GX, IFs("suc i", "suc N"), IFs("i", "N")))
    g5 = c5.st("eqtr4d", [c5.st("eqtrd", [lu, gAB], "%s = ( G ` %s )" % (lhs("u"), IFs("i", "N"))), RR], "%s = ( %s ` u )" % (lhs("u"), MGX))
    r5 = p.st("rexlimdva", [p.st("ex", [g5], "( %s -> ( u = suc i -> %s = ( %s ` u ) ) )" % (c4b.H, lhs("u"), MGX))], "( %s -> ( E. i e. _om u = suc i -> %s = ( %s ` u ) ) )" % (c4.H, lhs("u"), MGX))
    g4 = c4.st("mpd", [ex, r5], "%s = ( %s ` u )" % (lhs("u"), MGX))
    gu = p.st("pm2.61dan", [g0, g4], "( %s -> %s = ( %s ` u ) )" % (c2.H, lhs("u"), MGX))
    MU = "( u e. _om |-> %s )" % lhs("u")
    m1 = p.st("mpteq2dva", [gu], "( %s -> %s = ( u e. _om |-> ( %s ` u ) ) )" % (c.H, MU, MGX))
    # MAP ( G , N ) is a valuation
    cv = Ctx(p, (c.t, "v e. _om"))
    vo = cv.get("v e. _om")
    lv = cv.st("syl2anc", [up(p, sL, "L e. _om", [c.H, cv.H]), vo, p.st("nnacl", [], "( ( L e. _om /\\ v e. _om ) -> ( L +o v ) e. _om )")], "( L +o v ) e. _om")
    ifo = cv.st("ifcld", [vo, lv], "%s e. _om" % IFs("v", "N"))
    gv = cv.st("ffvelcdmd", [cv.st("syl", [up(p, sG, "G e. %s" % D2, [c.H, cv.H]), p.st("elmapi", [], "( G e. %s -> G : _om --> LW )" % D2)], "G : _om --> LW"), ifo], "( G ` %s ) e. LW" % IFs("v", "N"))
    fm = p.st("fmptd", [gv, p.st("eqid", [], "%s = %s" % (MG, MG))], "( %s -> %s : _om --> LW )" % (c.H, MG))
    em = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (MG, D2, MG))], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (MG, D2, MG))
    em2 = c.st("mp2ani", [em, p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> LW )" % (MG, D2, MG))
    mgD = c.st("mpbird", [fm, em2], "%s e. %s" % (MG, D2))
    mgxD = c.st("syl2anc", [mgD, sX, p.st("kconscl", [], "( ( %s e. %s /\\ X e. LW ) -> %s e. %s )" % (MG, D2, MGX, D2))], "%s e. %s" % (MGX, D2))
    m2 = c.st("feqmptd", [c.st("syl", [mgxD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (MGX, D2, MGX))], "%s : _om --> LW" % MGX)], "%s = ( u e. _om |-> ( %s ` u ) )" % (MGX, MGX))
    m3 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = u -> ( %s ` %s ) = %s )" % (GX, IFs("v", "suc N"), lhs("u")))], "%s = %s" % (MAP(GX, "suc N"), MU))], "%s = %s" % (MAP(GX, "suc N"), MU))
    c.st("eqtr4d", [c.st("eqtrd", [m3, m1], "%s = ( u e. _om |-> ( %s ` u ) )" % (MAP(GX, "suc N"), MGX)), m2], "%s = %s" % (MAP(GX, "suc N"), MGX))
    p.done()



YLs = PARt("Y", "L")
LE = LIFT("E", "L", "(/)")


def gen_kdmliftv():
    p = P("kdmliftv", "The binder type ` N ` of a lifted expression, at a valuation, is the binder type of the expression at the reindexed valuation.")
    c = Ctx(p, (("S e. %s" % D1, "G e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "N e. _om", KPS("E", "suc N")), "L e. _om"))
    sE, sN, kp, sL = c.get("E e. KEx"), c.get("N e. _om"), c.get(KPS("E", "suc N")), c.get("L e. _om")
    sno = c.st("syl", [sN, p.st("peano2", [], "( N e. _om -> suc N e. _om )")], "suc N e. _om")
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. suc N %s = %s /\\ %s = %s ) )" % (LE, KPS(LE, "suc N"), DM(LE, "k"), LIFT(DM("E", "k"), "L", "( (/) +o k )"), BD(LE, "suc N"), LIFT(BD("E", "suc N"), "L", "( (/) +o suc N )"))
    kl = c.st("syl2anc", [c.st("3jca", [sE, sno, kp], "( E e. KEx /\\ suc N e. _om /\\ %s )" % KPS("E", "suc N")), c.st("jca", [sL, z0], "( L e. _om /\\ (/) e. _om )"),
                          p.st("kdmlift", [], "( ( ( E e. KEx /\\ suc N e. _om /\\ %s ) /\\ ( L e. _om /\\ (/) e. _om ) ) -> %s )" % (KPS("E", "suc N"), KL))], KL)
    dml = c.st("simpld", [c.st("simp3d", [kl], "( A. k e. suc N %s = %s /\\ %s = %s )" % (DM(LE, "k"), LIFT(DM("E", "k"), "L", "( (/) +o k )"), BD(LE, "suc N"), LIFT(BD("E", "suc N"), "L", "( (/) +o suc N )")))],
               "A. k e. suc N %s = %s" % (DM(LE, "k"), LIFT(DM("E", "k"), "L", "( (/) +o k )")))
    d1 = rsp_at(p, c, "k", "N", "suc N", lambda k: "%s = %s" % (DM(LE, k), LIFT(DM("E", k), "L", "( (/) +o %s )" % k)), dml, c.st("syl", [sN, p.st("sucidg", [], "( N e. _om -> N e. suc N )")], "N e. suc N"))
    d2, d2t = rw(p, c, d1, "%s = %s" % (DM(LE, "N"), LIFT(DM("E", "N"), "L", "( (/) +o N )")), c.st("syl", [sN, p.st("nna0r", [], "( N e. _om -> ( (/) +o N ) = N )")], "( (/) +o N ) = N"), "( (/) +o N )", "N")
    bp = bd_pi(p, c, "E", sE, "N", sN, kp)
    WG = W("S", "G", "T")
    k1 = c.st("fveq1d", [c.st("fveq2d", [d2], "( KI ` %s ) = ( KI ` %s )" % (DM(LE, "N"), LIFT(DM("E", "N"), "L", "N")))], "%s = %s" % (KI(DM(LE, "N"), WG), KI(LIFT(DM("E", "N"), "L", "N"), WG)))
    k2 = c.st("syl3anc", [bp["aK"], c.st("jca", [sL, sN], "( L e. _om /\\ N e. _om )"), c.get("( S e. %s /\\ G e. %s /\\ T e. %s )" % (D1, D2, D3)),
                          p.st("kilift", [], "( ( %s e. KEx /\\ ( L e. _om /\\ N e. _om ) /\\ ( S e. %s /\\ G e. %s /\\ T e. %s ) ) -> %s = %s )" % (DM("E", "N"), D1, D2, D3, KI(LIFT(DM("E", "N"), "L", "N"), WG), KI(DM("E", "N"), W("S", MAP("G", "N"), "T"))))],
              "%s = %s" % (KI(LIFT(DM("E", "N"), "L", "N"), WG), KI(DM("E", "N"), W("S", MAP("G", "N"), "T"))))
    c.st("eqtrd", [k1, k2], "%s = %s" % (KI(DM(LE, "N"), WG), KI(DM("E", "N"), W("S", MAP("G", "N"), "T"))))
    p.done()


def lift_base(p, c, sE, sL, sY):
    """( H -> MAP ( Y , (/) ) = YL ) and ( H -> YL e. D2 ) , and kxt0r values"""
    cv = Ctx(p, (c.t, "v e. _om"))
    i0 = cv.st("a1i", [p.st("noel", [], "-. v e. (/)")], "-. v e. (/)")
    a = cv.st("fveq2d", [cv.st("iffalsed", [i0], "if ( v e. (/) , v , ( L +o v ) ) = ( L +o v )")], "( Y ` if ( v e. (/) , v , ( L +o v ) ) ) = ( Y ` ( L +o v ) )")
    m = p.st("mpteq2dva", [a], "( %s -> %s = ( v e. _om |-> ( Y ` ( L +o v ) ) ) )" % (c.H, MAP("Y", "(/)")))
    cb = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( Y ` ( L +o w ) ) = ( Y ` ( L +o v ) ) )")], "%s = ( v e. _om |-> ( Y ` ( L +o v ) ) )" % YLs)], "%s = ( v e. _om |-> ( Y ` ( L +o v ) ) )" % YLs)
    mm = c.st("eqtr4d", [m, cb], "%s = %s" % (MAP("Y", "(/)"), YLs))
    yl = c.st("syl2anc", [sY, sL, p.st("kshncl", [], "( ( Y e. %s /\\ L e. _om ) -> %s e. %s )" % (D2, YLs, D2))], "%s e. %s" % (YLs, D2))
    return mm, yl


def snoc_e(p, c, E, El, n, nl, kps1, R, Rl):
    """( H -> XT(E, suc n, R) = U_ g U_ y { g KCons y } )"""
    IU = "U_ g e. %s U_ y e. ( %s i^i LW ) { ( g KCons y ) }" % (XT(E, n, R), KI(DM(E, n), W("S", "g", "T")))
    st = "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s = %s )" % (D1, R, D2, D3, E, n, KPS(E, "suc %s" % n), XT(E, "suc %s" % n, R), IU)
    a = c.st("3jca", [c.get("S e. %s" % D1), Rl, c.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R, D2, D3))
    b = c.st("3jca", [El, nl, kps1], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, n, KPS(E, "suc %s" % n)))
    return c.st("syl2anc", [a, b, p.st("kxtsnoc", [], st)], "%s = %s" % (XT(E, "suc %s" % n, R), IU)), IU


def snoc_in(p, c, E, n, R, gname, glab, y, ylab, IU):
    """( H -> ( g KCons y ) e. IU ) from g e. XT(E,n,R) and y e. DOM(g)"""
    DOMg = "( %s i^i LW )" % KI(DM(E, n), W("S", gname, "T"))
    gy = "( %s KCons %s )" % (gname, y)
    i1 = p.st("snid", [p.st("ovex", [], "%s e. _V" % gy)], "%s e. { %s }" % (gy, gy))
    IN = lambda g_: "U_ y e. ( %s i^i LW ) { ( %s KCons y ) }" % (KI(DM(E, n), W("S", g_, "T")), g_)
    e1 = c.st("syl2anc", [ylab, c.st("a1i", [i1], "%s e. { %s }" % (gy, gy)), p.st("rspcev", [p.st("!cong", [], "( y = %s -> ( %s e. { ( %s KCons y ) } <-> %s e. { %s } ) )" % (y, gy, gname, gy, gy))],
                                                                                       "( ( %s e. %s /\\ %s e. { %s } ) -> E. y e. %s %s e. { ( %s KCons y ) } )" % (y, DOMg, gy, gy, DOMg, gy, gname))],
               "E. y e. %s %s e. { ( %s KCons y ) }" % (DOMg, gy, gname))
    e2 = c.st("sylibr", [e1, p.st("eliun", [], "( %s e. %s <-> E. y e. %s %s e. { ( %s KCons y ) } )" % (gy, IN(gname), DOMg, gy, gname))], "%s e. %s" % (gy, IN(gname)))
    e3 = c.st("syl2anc", [glab, e2, p.st("rspcev", [p.st("!cong", [], "( g = %s -> ( %s e. %s <-> %s e. %s ) )" % (gname, gy, IN("g"), gy, IN(gname)))],
                                                    "( ( %s e. %s /\\ %s e. %s ) -> E. g e. %s %s e. %s )" % (gname, XT(E, n, R), gy, IN(gname), XT(E, n, R), gy, IN("g")))],
               "E. g e. %s %s e. %s" % (XT(E, n, R), gy, IN("g")))
    return c.st("sylibr", [e3, p.st("eliun", [], "( %s e. %s <-> E. g e. %s %s e. %s )" % (gy, IU, XT(E, n, R), gy, IN("g")))], "%s e. %s" % (gy, IU))



H0L_t = (("S e. %s" % D1, "Y e. %s" % D2, "T e. %s" % D3), "E e. KEx", "L e. _om")


def lift_common(p, c, H0):
    """in a context with H0L_t : LE e. KEx"""
    return c.st("syl3anc", [c.get("E e. KEx"), c.get("L e. _om"), c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"),
                            p.st("kliftex", [], "( ( E e. KEx /\\ L e. _om /\\ (/) e. _om ) -> %s e. KEx )" % LE)], "%s e. KEx" % LE)


def x0(p, c, e, el, r, rl):
    return c.st("syl2anc", [c.st("3jca", [c.get("S e. %s" % D1), rl, c.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, r, D2, D3)), el,
                            p.st("kxt0r", [], "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ %s e. KEx ) -> %s = { %s } )" % (D1, r, D2, D3, e, XT(e, "(/)", r), r))], "%s = { %s }" % (XT(e, "(/)", r), r))


def kps_le(p, c, n, nl, kpl):
    """KPS ( LE , n ) from KPS ( E , n )"""
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LE, KPS(LE, n), n, DM(LE, "k"), LIFT(DM("E", "k"), "L", "( (/) +o k )"), BD(LE, n), LIFT(BD("E", n), "L", "( (/) +o %s )" % n))
    kl = c.st("syl2anc", [c.st("3jca", [c.get("E e. KEx"), nl, kpl], "( E e. KEx /\\ %s e. _om /\\ %s )" % (n, KPS("E", n))), c.st("jca", [c.get("L e. _om"), c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( L e. _om /\\ (/) e. _om )"),
                          p.st("kdmlift", [], "( ( ( E e. KEx /\\ %s e. _om /\\ %s ) /\\ ( L e. _om /\\ (/) e. _om ) ) -> %s )" % (n, KPS("E", n), KL))], KL)
    return c.st("simp2d", [kl], KPS(LE, n))


def dmlv(p, c, g, gl, n, nl, kps1):
    """KI ( DM ( LE , n ) ) ( W g ) = KI ( DM ( E , n ) ) ( W ( MAP ( g , n ) ) )"""
    WG = W("S", g, "T")
    st = "%s = %s" % (KI(DM(LE, n), WG), KI(DM("E", n), W("S", MAP(g, n), "T")))
    return c.st("syl3anc", [c.st("3jca", [c.get("S e. %s" % D1), gl, c.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, g, D2, D3)), c.st("3jca", [c.get("E e. KEx"), nl, kps1], "( E e. KEx /\\ %s e. _om /\\ %s )" % (n, KPS("E", "suc %s" % n))),
                            c.get("L e. _om"), p.st("kdmliftv", [], "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( E e. KEx /\\ %s e. _om /\\ %s ) /\\ L e. _om ) -> %s )" % (D1, g, D2, D3, n, KPS("E", "suc %s" % n), st))], st)


def gen_kxtliftf():
    p = P("kxtliftf", "A valuation reached through the binders of a lifted expression, reindexed, is reached through the binders of the expression.")
    H0 = tstr(H0L_t)
    BOD = lambda q, m: "%s e. %s" % (MAP(q, m), XT("E", m, YLs))
    PH = lambda m: "( %s -> ( %s -> A. q e. %s %s ) )" % (H0, KPS("E", m), XT(LE, m, "Y"), BOD("q", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    c0 = Ctx(p, (H0L_t, KPS("E", "(/)")))
    leK = lift_common(p, c0, H0)
    mm, yl = lift_base(p, c0, c0.get("E e. KEx"), c0.get("L e. _om"), c0.get("Y e. %s" % D2))
    xl0, xe0 = x0(p, c0, LE, leK, "Y", c0.get("Y e. %s" % D2)), x0(p, c0, "E", c0.get("E e. KEx"), YLs, yl)

    def b0(c1):
        xin = c1.st("eleqtrd", [c1.get("x e. %s" % XT(LE, "(/)", "Y")), up(p, xl0, "%s = { Y }" % XT(LE, "(/)", "Y"), [c0.H, c1.H])], "x e. { Y }")
        xy = c1.st("syl", [xin, p.st("elsni", [], "( x e. { Y } -> x = Y )")], "x = Y")
        m1 = c1.st("syl", [xy, p.st("!cong", [], "( x = Y -> %s = %s )" % (MAP("x", "(/)"), MAP("Y", "(/)")))], "%s = %s" % (MAP("x", "(/)"), MAP("Y", "(/)")))
        m2 = c1.st("eqtrd", [m1, up(p, mm, "%s = %s" % (MAP("Y", "(/)"), YLs), [c0.H, c1.H])], "%s = %s" % (MAP("x", "(/)"), YLs))
        sn = c1.st("a1i", [p.st("snid", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % YLs)], "%s e. { %s }" % (YLs, YLs))], "%s e. { %s }" % (YLs, YLs))
        m3 = c1.st("eqeltrd", [m2, sn], "%s e. { %s }" % (MAP("x", "(/)"), YLs))
        return c1.st("eleqtrrd", [m3, up(p, xe0, "%s = { %s }" % (XT("E", "(/)", YLs), YLs), [c0.H, c1.H])], BOD("x", "(/)"))
    al0 = ral_intro(p, c0, "q", "x", XT(LE, "(/)", "Y"), lambda q: BOD(q, "(/)"), b0)
    base = p.st("ex", [al0], PH("(/)"))
    cA_t = (("n e. _om", PH("n")), H0L_t)
    c = Ctx(p, (cA_t, KPS("E", "suc n")))
    sn, sE, sY, sL, kps1 = c.get("n e. _om"), c.get("E e. KEx"), c.get("Y e. %s" % D2), c.get("L e. _om"), c.get(KPS("E", "suc n"))
    kpsn = kps_sub(p, c, "E", "n", kps1)
    ih = c.st("mpd", [kpsn, c.st("mpd", [c.get(H0), c.get(PH("n"))], "( %s -> A. q e. %s %s )" % (KPS("E", "n"), XT(LE, "n", "Y"), BOD("q", "n")))], "A. q e. %s %s" % (XT(LE, "n", "Y"), BOD("q", "n")))
    leK = lift_common(p, c, H0)
    sno = c.st("syl", [sn, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
    kpl1 = kps_le(p, c, "suc n", sno, kps1)
    kpln = kps_sub(p, c, LE, "n", kpl1)
    sl, IUL = snoc_e(p, c, LE, leK, "n", sn, kpl1, "Y", sY)
    yl = c.st("syl2anc", [sY, sL, p.st("kshncl", [], "( ( Y e. %s /\\ L e. _om ) -> %s e. %s )" % (D2, YLs, D2))], "%s e. %s" % (YLs, D2))
    se, IUE = snoc_e(p, c, "E", sE, "n", sn, kps1, YLs, yl)

    def stp(c2):
        x1 = c2.st("eleqtrd", [c2.get("x e. %s" % XT(LE, "suc n", "Y")), up(p, sl, "%s = %s" % (XT(LE, "suc n", "Y"), IUL), [c.H, c2.H])], "x e. %s" % IUL)
        DL = lambda g: "( %s i^i LW )" % KI(DM(LE, "n"), W("S", g, "T"))
        IN2 = lambda g: "U_ y e. %s { ( %s KCons y ) }" % (DL(g), g)
        c3 = Ctx(p, (c2.t, "a e. %s" % XT(LE, "n", "Y")))
        c4 = Ctx(p, ((c3.t, "b e. %s" % DL("a")), "x e. { ( a KCons b ) }"))
        ch4 = [c.H, c2.H, c3.H, tstr((c3.t, "b e. %s" % DL("a"))), c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        xg = c4.st("syl", [c4.get("x e. { ( a KCons b ) }"), p.st("elsni", [], "( x e. { ( a KCons b ) } -> x = ( a KCons b ) )")], "x = ( a KCons b )")
        yD = c4.get("b e. %s" % DL("a"))
        yL = c4.st("syl", [yD, p.st("elinel2", [], "( b e. %s -> b e. LW )" % DL("a"))], "b e. LW")
        gX = c4.get("a e. %s" % XT(LE, "n", "Y"))
        gD = c4.st("simpld", [xtsh_l(p, c4, LE, L4(leK, "%s e. KEx" % LE), "n", L4(sn, "n e. _om"), L4(kpln, KPS(LE, "n")), "a", gX, R="Y", Rl=L4(sY, "Y e. %s" % D2))], "a e. %s" % D2)
        mc = c4.st("syl2anc", [c4.st("jca", [gD, yL], "( a e. %s /\\ b e. LW )" % D2), c4.st("jca", [L4(sn, "n e. _om"), L4(sL, "L e. _om")], "( n e. _om /\\ L e. _om )"),
                               p.st("kmapcons", [], "( ( ( a e. %s /\\ b e. LW ) /\\ ( n e. _om /\\ L e. _om ) ) -> %s = ( %s KCons b ) )" % (D2, MAP("( a KCons b )", "suc n"), MAP("a", "n")))],
                   "%s = ( %s KCons b )" % (MAP("( a KCons b )", "suc n"), MAP("a", "n")))
        mx = c4.st("eqtrd", [c4.st("syl", [xg, p.st("!cong", [], "( x = ( a KCons b ) -> %s = %s )" % (MAP("x", "suc n"), MAP("( a KCons b )", "suc n")))], "%s = %s" % (MAP("x", "suc n"), MAP("( a KCons b )", "suc n"))), mc],
                    "%s = ( %s KCons b )" % (MAP("x", "suc n"), MAP("a", "n")))
        ihg = rsp_at(p, c4, "q", "a", XT(LE, "n", "Y"), lambda q: BOD(q, "n"), L4(ih, "A. q e. %s %s" % (XT(LE, "n", "Y"), BOD("q", "n"))), gX)
        dv = dmlv(p, c4, "a", gD, "n", L4(sn, "n e. _om"), L4(kps1, KPS("E", "suc n")))
        yD2 = c4.st("eleqtrd", [yD, c4.st("ineq1d", [dv], "%s = ( %s i^i LW )" % (DL("a"), KI(DM("E", "n"), W("S", MAP("a", "n"), "T"))))], "b e. ( %s i^i LW )" % KI(DM("E", "n"), W("S", MAP("a", "n"), "T")))
        si = snoc_in(p, c4, "E", "n", YLs, MAP("a", "n"), ihg, "b", yD2, IUE)
        g4 = c4.st("eleqtrrd", [c4.st("eqeltrd", [mx, si], "%s e. %s" % (MAP("x", "suc n"), IUE)), L4(se, "%s = %s" % (XT("E", "suc n", YLs), IUE))], BOD("x", "suc n"))
        r4 = p.st("rexlimdva", [p.st("ex", [g4], "( %s -> ( x e. { ( a KCons b ) } -> %s ) )" % (tstr((c3.t, "b e. %s" % DL("a"))), BOD("x", "suc n")))], "( %s -> ( E. b e. %s x e. { ( a KCons b ) } -> %s ) )" % (c3.H, DL("a"), BOD("x", "suc n")))
        bi = p.st("bitri", [p.st("eliun", [], "( x e. %s <-> E. y e. %s x e. { ( a KCons y ) } )" % (IN2("a"), DL("a"))),
                            p.st("cbvrexvw", [p.st("!cong", [], "( y = b -> ( x e. { ( a KCons y ) } <-> x e. { ( a KCons b ) } ) )")], "( E. y e. %s x e. { ( a KCons y ) } <-> E. b e. %s x e. { ( a KCons b ) } )" % (DL("a"), DL("a")))],
                   "( x e. %s <-> E. b e. %s x e. { ( a KCons b ) } )" % (IN2("a"), DL("a")))
        r4b = p.st("biimtrid", [bi, r4], "( %s -> ( x e. %s -> %s ) )" % (c3.H, IN2("a"), BOD("x", "suc n")))
        r3 = p.st("rexlimdva", [r4b], "( %s -> ( E. a e. %s x e. %s -> %s ) )" % (c2.H, XT(LE, "n", "Y"), IN2("a"), BOD("x", "suc n")))
        bi2 = p.st("bitri", [p.st("eliun", [], "( x e. %s <-> E. g e. %s x e. %s )" % (IUL, XT(LE, "n", "Y"), IN2("g"))),
                             p.st("cbvrexvw", [p.st("!cong", [], "( g = a -> ( x e. %s <-> x e. %s ) )" % (IN2("g"), IN2("a")))], "( E. g e. %s x e. %s <-> E. a e. %s x e. %s )" % (XT(LE, "n", "Y"), IN2("g"), XT(LE, "n", "Y"), IN2("a")))],
                    "( x e. %s <-> E. a e. %s x e. %s )" % (IUL, XT(LE, "n", "Y"), IN2("a")))
        return c2.st("mpd", [c2.st("sylib", [x1, bi2], "E. a e. %s x e. %s" % (XT(LE, "n", "Y"), IN2("a"))), r3], BOD("x", "suc n"))
    al = ral_intro(p, c, "q", "x", XT(LE, "suc n", "Y"), lambda q: BOD(q, "suc n"), stp)
    s1 = p.st("ex", [al], "( %s -> ( %s -> A. q e. %s %s ) )" % (tstr(cA_t), KPS("E", "suc n"), XT(LE, "suc n", "Y"), BOD("q", "suc n")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( N e. _om -> %s )" % PH("N"))
    cf = Ctx(p, ((H0L_t, ("N e. _om", KPS("E", "N"))), "X e. %s" % XT(LE, "N", "Y")))
    al2 = cf.st("mpd", [cf.get(KPS("E", "N")), cf.st("mpd", [cf.get(H0), cf.st("syl", [cf.get("N e. _om"), fin], PH("N"))], "( %s -> A. q e. %s %s )" % (KPS("E", "N"), XT(LE, "N", "Y"), BOD("q", "N")))],
                "A. q e. %s %s" % (XT(LE, "N", "Y"), BOD("q", "N")))
    rsp_at(p, cf, "q", "X", XT(LE, "N", "Y"), lambda q: BOD(q, "N"), al2, cf.get("X e. %s" % XT(LE, "N", "Y")))
    p.done()



def gen_kxtliftb():
    p = P("kxtliftb", "Every valuation reached through the binders of an expression is the reindexing of one reached through the binders of the lifted expression.")
    H0 = tstr(H0L_t)
    BOD = lambda h, m: "E. q e. %s %s = %s" % (XT(LE, m, "Y"), MAP("q", m), h)
    PH = lambda m: "( %s -> ( %s -> A. h e. %s %s ) )" % (H0, KPS("E", m), XT("E", m, YLs), BOD("h", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    c0 = Ctx(p, (H0L_t, KPS("E", "(/)")))
    leK = lift_common(p, c0, H0)
    mm, yl = lift_base(p, c0, c0.get("E e. KEx"), c0.get("L e. _om"), c0.get("Y e. %s" % D2))
    xl0, xe0 = x0(p, c0, LE, leK, "Y", c0.get("Y e. %s" % D2)), x0(p, c0, "E", c0.get("E e. KEx"), YLs, yl)

    def b0(c1):
        ch = [c0.H, c1.H]
        xin = c1.st("eleqtrd", [c1.get("x e. %s" % XT("E", "(/)", YLs)), up(p, xe0, "%s = { %s }" % (XT("E", "(/)", YLs), YLs), ch)], "x e. { %s }" % YLs)
        xy = c1.st("syl", [xin, p.st("elsni", [], "( x e. { %s } -> x = %s )" % (YLs, YLs))], "x = %s" % YLs)
        m2 = c1.st("eqtr4d", [up(p, mm, "%s = %s" % (MAP("Y", "(/)"), YLs), ch), xy], "%s = x" % MAP("Y", "(/)"))
        yin = c1.st("eleqtrrd", [c1.st("syl", [c1.st("elexd", [c1.get("Y e. %s" % D2)], "Y e. _V"), p.st("snidg", [], "( Y e. _V -> Y e. { Y } )")], "Y e. { Y }"),
                                 up(p, xl0, "%s = { Y }" % XT(LE, "(/)", "Y"), ch)], "Y e. %s" % XT(LE, "(/)", "Y"))
        return c1.st("syl2anc", [yin, m2, p.st("rspcev", [p.st("!cong", [], "( q = Y -> ( %s = x <-> %s = x ) )" % (MAP("q", "(/)"), MAP("Y", "(/)")))], "( ( Y e. %s /\\ %s = x ) -> %s )" % (XT(LE, "(/)", "Y"), MAP("Y", "(/)"), BOD("x", "(/)")))], BOD("x", "(/)"))
    al0 = ral_intro(p, c0, "h", "x", XT("E", "(/)", YLs), lambda h: BOD(h, "(/)"), b0)
    base = p.st("ex", [al0], PH("(/)"))
    cA_t = (("n e. _om", PH("n")), H0L_t)
    c = Ctx(p, (cA_t, KPS("E", "suc n")))
    sn, sE, sY, sL, kps1 = c.get("n e. _om"), c.get("E e. KEx"), c.get("Y e. %s" % D2), c.get("L e. _om"), c.get(KPS("E", "suc n"))
    kpsn = kps_sub(p, c, "E", "n", kps1)
    ih = c.st("mpd", [kpsn, c.st("mpd", [c.get(H0), c.get(PH("n"))], "( %s -> A. h e. %s %s )" % (KPS("E", "n"), XT("E", "n", YLs), BOD("h", "n")))], "A. h e. %s %s" % (XT("E", "n", YLs), BOD("h", "n")))
    leK = lift_common(p, c, H0)
    sno = c.st("syl", [sn, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
    kpl1 = kps_le(p, c, "suc n", sno, kps1)
    kpln = kps_sub(p, c, LE, "n", kpl1)
    sl, IUL = snoc_e(p, c, LE, leK, "n", sn, kpl1, "Y", sY)
    yl = c.st("syl2anc", [sY, sL, p.st("kshncl", [], "( ( Y e. %s /\\ L e. _om ) -> %s e. %s )" % (D2, YLs, D2))], "%s e. %s" % (YLs, D2))
    se, IUE = snoc_e(p, c, "E", sE, "n", sn, kps1, YLs, yl)

    def stp(c2):
        x1 = c2.st("eleqtrd", [c2.get("x e. %s" % XT("E", "suc n", YLs)), up(p, se, "%s = %s" % (XT("E", "suc n", YLs), IUE), [c.H, c2.H])], "x e. %s" % IUE)
        DE = lambda g: "( %s i^i LW )" % KI(DM("E", "n"), W("S", g, "T"))
        IN2 = lambda g: "U_ y e. %s { ( %s KCons y ) }" % (DE(g), g)
        GOAL = BOD("x", "suc n")
        c3 = Ctx(p, (c2.t, "a e. %s" % XT("E", "n", YLs)))
        c4 = Ctx(p, ((c3.t, "b e. %s" % DE("a")), "x e. { ( a KCons b ) }"))
        ch4 = [c.H, c2.H, c3.H, tstr((c3.t, "b e. %s" % DE("a"))), c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        xg = c4.st("syl", [c4.get("x e. { ( a KCons b ) }"), p.st("elsni", [], "( x e. { ( a KCons b ) } -> x = ( a KCons b ) )")], "x = ( a KCons b )")
        yD = c4.get("b e. %s" % DE("a"))
        yL = c4.st("syl", [yD, p.st("elinel2", [], "( b e. %s -> b e. LW )" % DE("a"))], "b e. LW")
        aX = c4.get("a e. %s" % XT("E", "n", YLs))
        iha = rsp_at(p, c4, "h", "a", XT("E", "n", YLs), lambda h: BOD(h, "n"), L4(ih, "A. h e. %s %s" % (XT("E", "n", YLs), BOD("h", "n"))), aX)
        iha2 = c4.st("sylib", [iha, p.st("cbvrexvw", [p.st("!cong", [], "( q = z -> ( %s = a <-> %s = a ) )" % (MAP("q", "n"), MAP("z", "n")))], "( %s <-> E. z e. %s %s = a )" % (BOD("a", "n"), XT(LE, "n", "Y"), MAP("z", "n")))],
                     "E. z e. %s %s = a" % (XT(LE, "n", "Y"), MAP("z", "n")))
        c5 = Ctx(p, ((c4.t, "z e. %s" % XT(LE, "n", "Y")), "%s = a" % MAP("z", "n")))
        ch5 = ch4 + [tstr((c4.t, "z e. %s" % XT(LE, "n", "Y"))), c5.H]
        L5 = lambda lab, st: up(p, lab, st, ch5)
        zX = c5.get("z e. %s" % XT(LE, "n", "Y"))
        za = c5.get("%s = a" % MAP("z", "n"))
        zD = c5.st("simpld", [xtsh_l(p, c5, LE, L5(leK, "%s e. KEx" % LE), "n", L5(sn, "n e. _om"), L5(kpln, KPS(LE, "n")), "z", zX, R="Y", Rl=L5(sY, "Y e. %s" % D2))], "z e. %s" % D2)
        dv = dmlv(p, c5, "z", zD, "n", L5(sn, "n e. _om"), L5(kps1, KPS("E", "suc n")))
        de1 = c5.st("syl", [za, p.st("!cong", [], "( %s = a -> %s = %s )" % (MAP("z", "n"), "( %s i^i LW )" % KI(DM("E", "n"), W("S", MAP("z", "n"), "T")), DE("a")))], "( %s i^i LW ) = %s" % (KI(DM("E", "n"), W("S", MAP("z", "n"), "T")), DE("a")))
        DLz = "( %s i^i LW )" % KI(DM(LE, "n"), W("S", "z", "T"))
        de2 = c5.st("eqtrd", [c5.st("ineq1d", [dv], "%s = ( %s i^i LW )" % (DLz, KI(DM("E", "n"), W("S", MAP("z", "n"), "T")))), de1], "%s = %s" % (DLz, DE("a")))
        bz = c5.st("eleqtrrd", [up(p, yD, "b e. %s" % DE("a"), [c4.H, tstr((c4.t, "z e. %s" % XT(LE, "n", "Y"))), c5.H]), de2], "b e. %s" % DLz)
        si = snoc_in(p, c5, LE, "n", "Y", "z", zX, "b", bz, IUL)
        zin = c5.st("eleqtrrd", [si, L5(sl, "%s = %s" % (XT(LE, "suc n", "Y"), IUL))], "( z KCons b ) e. %s" % XT(LE, "suc n", "Y"))
        mc = c5.st("syl2anc", [c5.st("jca", [zD, up(p, yL, "b e. LW", [c4.H, tstr((c4.t, "z e. %s" % XT(LE, "n", "Y"))), c5.H])], "( z e. %s /\\ b e. LW )" % D2), c5.st("jca", [L5(sn, "n e. _om"), L5(sL, "L e. _om")], "( n e. _om /\\ L e. _om )"),
                               p.st("kmapcons", [], "( ( ( z e. %s /\\ b e. LW ) /\\ ( n e. _om /\\ L e. _om ) ) -> %s = ( %s KCons b ) )" % (D2, MAP("( z KCons b )", "suc n"), MAP("z", "n")))],
                   "%s = ( %s KCons b )" % (MAP("( z KCons b )", "suc n"), MAP("z", "n")))
        mz = c5.st("eqtr4d", [c5.st("eqtrd", [mc, c5.st("syl", [za, p.st("!cong", [], "( %s = a -> ( %s KCons b ) = ( a KCons b ) )" % (MAP("z", "n"), MAP("z", "n")))], "( %s KCons b ) = ( a KCons b )" % MAP("z", "n"))], "%s = ( a KCons b )" % MAP("( z KCons b )", "suc n")),
                              up(p, xg, "x = ( a KCons b )", [c4.H, tstr((c4.t, "z e. %s" % XT(LE, "n", "Y"))), c5.H])], "%s = x" % MAP("( z KCons b )", "suc n"))
        g5 = c5.st("syl2anc", [zin, mz, p.st("rspcev", [p.st("!cong", [], "( q = ( z KCons b ) -> ( %s = x <-> %s = x ) )" % (MAP("q", "suc n"), MAP("( z KCons b )", "suc n")))],
                                                      "( ( ( z KCons b ) e. %s /\\ %s = x ) -> %s )" % (XT(LE, "suc n", "Y"), MAP("( z KCons b )", "suc n"), GOAL))], GOAL)
        r5 = p.st("rexlimdva", [p.st("ex", [g5], "( %s -> ( %s = a -> %s ) )" % (tstr((c4.t, "z e. %s" % XT(LE, "n", "Y"))), MAP("z", "n"), GOAL))], "( %s -> ( E. z e. %s %s = a -> %s ) )" % (c4.H, XT(LE, "n", "Y"), MAP("z", "n"), GOAL))
        g4 = c4.st("mpd", [iha2, r5], GOAL)
        r4 = p.st("rexlimdva", [p.st("ex", [g4], "( %s -> ( x e. { ( a KCons b ) } -> %s ) )" % (tstr((c3.t, "b e. %s" % DE("a"))), GOAL))], "( %s -> ( E. b e. %s x e. { ( a KCons b ) } -> %s ) )" % (c3.H, DE("a"), GOAL))
        bi = p.st("bitri", [p.st("eliun", [], "( x e. %s <-> E. y e. %s x e. { ( a KCons y ) } )" % (IN2("a"), DE("a"))),
                            p.st("cbvrexvw", [p.st("!cong", [], "( y = b -> ( x e. { ( a KCons y ) } <-> x e. { ( a KCons b ) } ) )")], "( E. y e. %s x e. { ( a KCons y ) } <-> E. b e. %s x e. { ( a KCons b ) } )" % (DE("a"), DE("a")))],
                   "( x e. %s <-> E. b e. %s x e. { ( a KCons b ) } )" % (IN2("a"), DE("a")))
        r4b = p.st("biimtrid", [bi, r4], "( %s -> ( x e. %s -> %s ) )" % (c3.H, IN2("a"), GOAL))
        r3 = p.st("rexlimdva", [r4b], "( %s -> ( E. a e. %s x e. %s -> %s ) )" % (c2.H, XT("E", "n", YLs), IN2("a"), GOAL))
        bi2 = p.st("bitri", [p.st("eliun", [], "( x e. %s <-> E. g e. %s x e. %s )" % (IUE, XT("E", "n", YLs), IN2("g"))),
                             p.st("cbvrexvw", [p.st("!cong", [], "( g = a -> ( x e. %s <-> x e. %s ) )" % (IN2("g"), IN2("a")))], "( E. g e. %s x e. %s <-> E. a e. %s x e. %s )" % (XT("E", "n", YLs), IN2("g"), XT("E", "n", YLs), IN2("a")))],
                    "( x e. %s <-> E. a e. %s x e. %s )" % (IUE, XT("E", "n", YLs), IN2("a")))
        return c2.st("mpd", [c2.st("sylib", [x1, bi2], "E. a e. %s x e. %s" % (XT("E", "n", YLs), IN2("a"))), r3], GOAL)
    al = ral_intro(p, c, "h", "x", XT("E", "suc n", YLs), lambda h: BOD(h, "suc n"), stp)
    s1 = p.st("ex", [al], "( %s -> ( %s -> A. h e. %s %s ) )" % (tstr(cA_t), KPS("E", "suc n"), XT("E", "suc n", YLs), BOD("h", "suc n")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( N e. _om -> %s )" % PH("N"))
    cf = Ctx(p, ((H0L_t, ("N e. _om", KPS("E", "N"))), "X e. %s" % XT("E", "N", YLs)))
    al2 = cf.st("mpd", [cf.get(KPS("E", "N")), cf.st("mpd", [cf.get(H0), cf.st("syl", [cf.get("N e. _om"), fin], PH("N"))], "( %s -> A. h e. %s %s )" % (KPS("E", "N"), XT("E", "N", YLs), BOD("h", "N")))],
                "A. h e. %s %s" % (XT("E", "N", YLs), BOD("h", "N")))
    rsp_at(p, cf, "h", "X", XT("E", "N", YLs), lambda h: BOD(h, "N"), al2, cf.get("X e. %s" % XT("E", "N", YLs)))
    p.done()




# ------------------------------------------------------------------ kcuinv
def gen_kcuinv():
    p = P("kcuinv", "An element of an iterated lambda whose body takes values in ` 1o ` is the tuple of the values of a reached valuation at which the body contains ` (/) ` .")
    SUB = "A. q e. %s ( F ` q ) C_ 1o" % D2
    ctx_t = (("S e. %s" % D1, "T e. %s" % D3), ("F e. %s" % FD, SUB))
    BODY = lambda N, z, q: "( %s = ( %s KTu %s ) /\\ (/) e. ( F ` %s ) )" % (z, q, N, q)
    EX = lambda e, r, N, z: "E. q e. %s %s" % (XT(e, N, r), BODY(N, z, "q"))
    concl = lambda e, r, N: "A. z e. %s %s" % (CU(e, N, "F", r), EX(e, r, N, "z"))
    ti = TInd(p, ctx_t, lambda e, r, N: KPS(e, N), concl)
    c = ti.base_ctx()
    sE, sR = c.get("e e. KEx"), c.get("r e. %s" % D2)
    xc = xt0(p, c, "e", sE, "r", sR)
    cu = cu0(p, c, "e", sE, "F", "r", sR)
    sub = c.get(SUB)
    C0 = CU("e", "(/)", "F", "r")

    def b0(c1):
        ch = [c.H, c1.H]
        x1 = c1.st("eleqtrd", [c1.get("x e. %s" % C0), up(p, cu, "%s = ( F ` r )" % C0, ch)], "x e. ( F ` r )")
        sr = rsp_at(p, c1, "q", "r", D2, lambda q: "( F ` %s ) C_ 1o" % q, up(p, sub, SUB, ch), up(p, sR, "r e. %s" % D2, ch))
        x2 = c1.st("sseldd", [sr, x1], "x e. 1o")
        xz = c1.st("sylib", [x2, p.st("el1o", [], "( x e. 1o <-> x = (/) )")], "x = (/)")
        k0 = c1.st("a1i", [p.st("ax-mp", [p.st("vex", [], "r e. _V"), p.st("ktu0", [], "( r e. _V -> ( r KTu (/) ) = (/) )")], "( r KTu (/) ) = (/)")], "( r KTu (/) ) = (/)")
        e1 = c1.st("eqtr4d", [xz, k0], "x = ( r KTu (/) )")
        e2 = c1.st("eqeltrrd", [xz, x1], "(/) e. ( F ` r )")
        rin = c1.st("eleqtrrd", [c1.st("a1i", [p.st("snid", [p.st("vex", [], "r e. _V")], "r e. { r }")], "r e. { r }"),
                                 up(p, xc, "%s = { r }" % XT("e", "(/)", "r"), ch)], "r e. %s" % XT("e", "(/)", "r"))
        rs = p.st("rspcev", [p.st("!cong", [], "( q = r -> ( %s <-> %s ) )" % (BODY("(/)", "x", "q"), BODY("(/)", "x", "r")))],
                  "( ( r e. %s /\\ %s ) -> %s )" % (XT("e", "(/)", "r"), BODY("(/)", "x", "r"), EX("e", "r", "(/)", "x")))
        return c1.st("syl2anc", [rin, c1.st("jca", [e1, e2], BODY("(/)", "x", "r")), rs], EX("e", "r", "(/)", "x"))
    b2 = ti.base_close(ral_intro(p, c, "z", "x", C0, lambda z: EX("e", "r", "(/)", z), b0))

    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR = c.get("r e. %s" % D2)
    pi.Rlabs = {"r": sR}
    cueq, LAM = pi.cueq("F", "r", sR)
    xeq, IU = pi.xeq("r", sR)
    DOM = pi.DOM("r")
    RK = "( r KCons y )"
    CUy = CU(pi.B1, "n", "F", RK)
    XB = XT(pi.B1, "n", RK)
    CS = CU("e", "suc n", "F", "r")
    XS = XT("e", "suc n", "r")
    G = EX("e", "r", "suc n", "x")
    SX = "( { y } X. %s )" % CUy
    UU = "U_ y e. %s %s" % (DOM, SX)

    def stp(c2):
        x1 = c2.st("eleqtrd", [c2.get("x e. %s" % CS), up(p, cueq, "%s = %s" % (CS, LAM), [c.H, c2.H])], "x e. %s" % LAM)
        x2 = c2.st("eleqtrd", [x1, c2.st("a1i", [p.st("df-laml", [], "%s = %s" % (LAM, UU))], "%s = %s" % (LAM, UU))], "x e. %s" % UU)
        x3 = c2.st("sylib", [x2, p.st("eliun", [], "( x e. %s <-> E. y e. %s x e. %s )" % (UU, DOM, SX))], "E. y e. %s x e. %s" % (DOM, SX))
        c3 = Ctx(p, (c2.t, "y e. %s" % DOM))
        EB = "E. b e. %s x = <. y , b >." % CUy
        x4 = c3.st("a1i", [p.st("ax-mp", [p.st("vex", [], "y e. _V"), p.st("elsnxp", [], "( y e. _V -> ( x e. %s <-> %s ) )" % (SX, EB))],
                                "( x e. %s <-> %s )" % (SX, EB))], "( x e. %s <-> %s )" % (SX, EB))
        c3b = Ctx(p, (c3.t, "b e. %s" % CUy))
        c4 = Ctx(p, (c3b.t, "x = <. y , b >."))
        ch4 = [c.H, c2.H, c3.H, c3b.H, c4.H]
        yD = up(p, c3.get("y e. %s" % DOM), "y e. %s" % DOM, [c3.H, c3b.H, c4.H])
        rk, _ = pi.rkcons(c4, ch4, "r", up(p, sR, "r e. %s" % D2, ch4), yD)
        ihl = pi.ih(c4, ch4, RK, rk, [])
        ib = rsp_at(p, c4, "z", "b", CUy, lambda z: EX(pi.B1, RK, "n", z), ihl, c4.get("b e. %s" % CUy))
        EXa = "E. a e. %s %s" % (XB, BODY("n", "b", "a"))
        ib2 = c4.st("sylib", [ib, p.st("cbvrexvw", [p.st("!cong", [], "( q = a -> ( %s <-> %s ) )" % (BODY("n", "b", "q"), BODY("n", "b", "a")))],
                                       "( %s <-> %s )" % (EX(pi.B1, RK, "n", "b"), EXa))], EXa)
        c4a = Ctx(p, (c4.t, "a e. %s" % XB))
        c5 = Ctx(p, (c4a.t, ("b = ( a KTu n )", "(/) e. ( F ` a )")))
        ch5 = ch4 + [c4a.H, c5.H]
        aX = up(p, c4a.get("a e. %s" % XB), "a e. %s" % XB, [c4a.H, c5.H])
        yD5 = up(p, yD, "y e. %s" % DOM, [c4.H, c4a.H, c5.H])
        an, _, _ = at_n(pi, c5, ch5, "r", yD5, aX, "a")
        ks = c5.st("syl2anc", [c5.st("a1i", [p.st("vex", [], "a e. _V")], "a e. _V"), up(p, pi.sN, "n e. _om", ch5),
                               p.st("ktusuc", [], "( ( a e. _V /\\ n e. _om ) -> ( a KTu suc n ) = <. ( a ` n ) , ( a KTu n ) >. )")],
                   "( a KTu suc n ) = <. ( a ` n ) , ( a KTu n ) >.")
        op = c5.st("opeq12d", [c5.st("eqcomd", [an], "y = ( a ` n )"), c5.get("b = ( a KTu n )")], "<. y , b >. = <. ( a ` n ) , ( a KTu n ) >.")
        xy = up(p, c4.get("x = <. y , b >."), "x = <. y , b >.", [c4.H, c4a.H, c5.H])
        xe = c5.st("eqtr4d", [c5.st("eqtrd", [xy, op], "x = <. ( a ` n ) , ( a KTu n ) >."), ks], "x = ( a KTu suc n )")
        IUa = "E. y e. %s a e. %s" % (DOM, XB)
        ex1 = c5.st("syl2anc", [yD5, aX, p.st("rspe", [], "( ( y e. %s /\\ a e. %s ) -> %s )" % (DOM, XB, IUa))], IUa)
        ai = c5.st("sylibr", [ex1, p.st("eliun", [], "( a e. %s <-> %s )" % (IU, IUa))], "a e. %s" % IU)
        aS = c5.st("eleqtrrd", [ai, up(p, xeq, "%s = %s" % (XS, IU), ch5)], "a e. %s" % XS)
        bd = c5.st("jca", [xe, c5.get("(/) e. ( F ` a )")], BODY("suc n", "x", "a"))
        rs = p.st("rspcev", [p.st("!cong", [], "( q = a -> ( %s <-> %s ) )" % (BODY("suc n", "x", "q"), BODY("suc n", "x", "a")))],
                  "( ( a e. %s /\\ %s ) -> %s )" % (XS, BODY("suc n", "x", "a"), G))
        g5 = c5.st("syl2anc", [aS, bd, rs], G)
        CJ = "( b = ( a KTu n ) /\\ (/) e. ( F ` a ) )"
        g4a = p.st("ex", [g5], "( %s -> ( %s -> %s ) )" % (c4a.H, CJ, G))
        g4 = c4.st("mpd", [ib2, p.st("rexlimdva", [g4a], "( %s -> ( %s -> %s ) )" % (c4.H, EXa, G))], G)
        g3b = p.st("ex", [g4], "( %s -> ( x = <. y , b >. -> %s ) )" % (c3b.H, G))
        g3 = p.st("rexlimdva", [g3b], "( %s -> ( %s -> %s ) )" % (c3.H, EB, G))
        g3x = c3.st("syld", [c3.st("biimpd", [x4], "( x e. %s -> %s )" % (SX, EB)), g3], "( x e. %s -> %s )" % (SX, G))
        g2 = p.st("rexlimdva", [g3x], "( %s -> ( E. y e. %s x e. %s -> %s ) )" % (c2.H, DOM, SX, G))
        return c2.st("mpd", [x3, g2], G)
    al = ral_intro(p, c, "z", "x", CS, lambda z: EX("e", "r", "suc n", z), stp)
    ti.finish(b2, ti.step_close(al))
    p.done()



# ------------------------------------------------------------------ kxtinsl, kxtdm, kxtjoin
SG = "( j e. _om |-> ( ( KEv ` ( G ` j ) ) ` S ) )"


def kxteqv_inst(p, c, E, El, F, Fl, N, Nl, kE, kF, pt, V, Vl, U, Ul, R="R", Rl=None):
    """( H -> XT(E,N,R)(S,T) = XT(F,N,R)(V,U) ) from kxteqv; pt: label of the PT premise"""
    Rl = Rl or c.get("%s e. %s" % (R, D2))
    PT = "A. k e. %s A. h e. %s %s = %s" % (N, XTl(E, "k", R, "S", "T"), KIl(DM(E, "k"), "h", "S", "T"), KIl(DM(F, "k"), "h", V, U))
    a = c.st("3jca", [c.get("S e. %s" % D1), Rl, c.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R, D2, D3))
    b = c.st("jca", [Vl, Ul], "( %s e. %s /\\ %s e. %s )" % (V, D1, U, D3))
    e = c.st("jca", [El, Fl], "( %s e. KEx /\\ %s e. KEx )" % (E, F))
    H0 = "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (D1, R, D2, D3, V, D1, U, D3, E, F)
    A = "( %s e. _om /\\ ( %s /\\ %s /\\ %s ) )" % (N, KPS(E, N), KPS(F, N), PT)
    CON = "%s = %s" % (XTl(E, N, R, "S", "T"), XTl(F, N, R, V, U))
    return c.st("syl2anc", [c.st("3jca", [a, b, e], H0), c.st("jca", [Nl, c.st("3jca", [kE, kF, pt], "( %s /\\ %s /\\ %s )" % (KPS(E, N), KPS(F, N), PT))], A),
                            p.st("kxteqv", [], "( ( %s /\\ %s ) -> %s )" % (H0, A, CON))], CON)


def gen_kxtinsl():
    p = P("kxtinsl", "Reached valuations through the binders of an expression with its level parameters instantiated are those of the expression at the instantiated level valuation.")
    c = Ctx(p, (SRTt, ("E e. KEx", "N e. _om", KPS("E", "N")), "G e. %s" % UL))
    sE, sN, kp, sG = c.get("E e. KEx"), c.get("N e. _om"), c.get(KPS("E", "N")), c.get("G e. %s" % UL)
    IE = INSL("E", "G")
    sg = c.st("syl2anc", [c.get("S e. %s" % D1), sG, p.st("kusucl", [], "( ( S e. %s /\\ G e. %s ) -> %s e. %s )" % (D1, UL, SG, D1))], "%s e. %s" % (SG, D1))
    DMI = "A. k e. N %s = %s" % (DM(IE, "k"), INSL(DM("E", "k"), "G"))
    KD = "( %s e. KEx /\\ %s /\\ ( %s /\\ %s = %s ) )" % (IE, KPS(IE, "N"), DMI, BD(IE, "N"), INSL(BD("E", "N"), "G"))
    kd = c.st("syl2anc", [c.st("3jca", [sE, sN, kp], "( E e. KEx /\\ N e. _om /\\ %s )" % KPS("E", "N")), sG,
                          p.st("kdminsl", [], "( ( ( E e. KEx /\\ N e. _om /\\ %s ) /\\ G e. %s ) -> %s )" % (KPS("E", "N"), UL, KD))], KD)
    iK, kI = c.st("simp1d", [kd], "%s e. KEx" % IE), c.st("simp2d", [kd], KPS(IE, "N"))
    dmi = c.st("simpld", [c.st("simp3d", [kd], "( %s /\\ %s = %s )" % (DMI, BD(IE, "N"), INSL(BD("E", "N"), "G")))], DMI)
    BOD = lambda k, h: "%s = %s" % (KIl(DM(IE, k), h, "S", "T"), KIl(DM("E", k), h, SG, "T"))

    def pk(c2):
        ch = [c.H, c2.H]
        aN = c2.get("a e. N")
        d = bdpi_at(p, c2, "E", up(p, sE, "E e. KEx", ch), "N", up(p, sN, "N e. _om", ch), up(p, kp, KPS("E", "N"), ch), "a", aN)
        dq = rsp_at(p, c2, "k", "a", "N", lambda k: "%s = %s" % (DM(IE, k), INSL(DM("E", k), "G")), up(p, dmi, DMI, ch), aN)
        ss = c2.st("syl2anc", [c2.st("syl", [up(p, sN, "N e. _om", ch), p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), aN, p.st("ordelss", [], "( ( Ord N /\\ a e. N ) -> a C_ N )")], "a C_ N")
        kIa = kps_sub2(p, c2, IE, "a", "N", ss, up(p, kI, KPS(IE, "N"), ch))

        def ph(c3):
            ch3 = ch + [c3.H]
            bX = c3.get("b e. %s" % XTl(IE, "a", "R", "S", "T"))
            bD = c3.st("simpld", [xtsh_l(p, c3, IE, up(p, iK, "%s e. KEx" % IE, ch3), "a", up(p, d["ko"], "a e. _om", [c2.H, c3.H]), up(p, kIa, KPS(IE, "a"), [c2.H, c3.H]), "b", bX)], "b e. %s" % D2)
            e1 = c3.st("fveq1d", [c3.st("fveq2d", [up(p, dq, "%s = %s" % (DM(IE, "a"), INSL(DM("E", "a"), "G")), [c2.H, c3.H])], "( KI ` %s ) = ( KI ` %s )" % (DM(IE, "a"), INSL(DM("E", "a"), "G")))],
                       "%s = %s" % (KIl(DM(IE, "a"), "b", "S", "T"), KIl(INSL(DM("E", "a"), "G"), "b", "S", "T")))
            e2 = c3.st("syl3anc", [up(p, d["aK"], "%s e. KEx" % DM("E", "a"), [c2.H, c3.H]), up(p, sG, "G e. %s" % UL, ch3), c3.st("3jca", [c3.get("S e. %s" % D1), bD, c3.get("T e. %s" % D3)], "( S e. %s /\\ b e. %s /\\ T e. %s )" % (D1, D2, D3)),
                                   p.st("kiinsl", [], "( ( %s e. KEx /\\ G e. %s /\\ ( S e. %s /\\ b e. %s /\\ T e. %s ) ) -> %s = %s )" % (DM("E", "a"), UL, D1, D2, D3, KIl(INSL(DM("E", "a"), "G"), "b", "S", "T"), KIl(DM("E", "a"), "b", SG, "T")))],
                       "%s = %s" % (KIl(INSL(DM("E", "a"), "G"), "b", "S", "T"), KIl(DM("E", "a"), "b", SG, "T")))
            return c3.st("eqtrd", [e1, e2], BOD("a", "b"))
        return ral_intro(p, c2, "h", "b", XTl(IE, "a", "R", "S", "T"), lambda h: BOD("a", h), ph)
    pt = ral_intro(p, c, "k", "a", "N", lambda k: "A. h e. %s %s" % (XTl(IE, k, "R", "S", "T"), BOD(k, "h")), pk)
    kxteqv_inst(p, c, IE, iK, "E", sE, "N", sN, kI, kp, pt, SG, sg, "T", c.get("T e. %s" % D3))
    p.done()


def gen_kxtdm():
    p = P("kxtdm", "Reached valuations through binders with the same types are the same.")
    DMQ = "A. k e. N %s = %s" % (DM("E", "k"), DM("F", "k"))
    c = Ctx(p, (SRTt, ("E e. KEx", "F e. KEx", "N e. _om"), (KPS("E", "N"), KPS("F", "N"), DMQ)))
    BOD = lambda k, h: "%s = %s" % (KIl(DM("E", k), h, "S", "T"), KIl(DM("F", k), h, "S", "T"))

    def pk(c2):
        dq = rsp_at(p, c2, "k", "a", "N", lambda k: "%s = %s" % (DM("E", k), DM("F", k)), up(p, c.get(DMQ), DMQ, [c.H, c2.H]), c2.get("a e. N"))

        def ph(c3):
            return c3.st("fveq1d", [c3.st("fveq2d", [up(p, dq, "%s = %s" % (DM("E", "a"), DM("F", "a")), [c2.H, c3.H])], "( KI ` %s ) = ( KI ` %s )" % (DM("E", "a"), DM("F", "a")))], BOD("a", "b"))
        return ral_intro(p, c2, "h", "b", XTl("E", "a", "R", "S", "T"), lambda h: BOD("a", h), ph)
    pt = ral_intro(p, c, "k", "a", "N", lambda k: "A. h e. %s %s" % (XTl("E", k, "R", "S", "T"), BOD(k, "h")), pk)
    kxteqv_inst(p, c, "E", c.get("E e. KEx"), "F", c.get("F e. KEx"), "N", c.get("N e. _om"), c.get(KPS("E", "N")), c.get(KPS("F", "N")), pt, "S", c.get("S e. %s" % D1), "T", c.get("T e. %s" % D3))
    p.done()


def gen_kxtjoin():
    p = P("kxtjoin", "A valuation reached through ` K ` binders after one reached through ` N ` binders is reached through ` N + K ` binders.")
    c = Ctx(p, ((SRTt, ("E e. KEx", KPS("E", "N"), ("N e. _om", "K e. _om"))), ("G e. %s" % XT("E", "N", "R"), "Z e. %s" % XT(BD("E", "N"), "K", "G"))))
    eq = kxtcmp_inst(p, c, "E", c.get("E e. KEx"), "R", c.get("R e. %s" % D2), "N", c.get("N e. _om"), "K", c.get("K e. _om"), c.get(KPS("E", "N")))
    IU = "U_ g e. %s %s" % (XT("E", "N", "R"), XT(BD("E", "N"), "K", "g"))
    ex = c.st("syl2anc", [c.get("G e. %s" % XT("E", "N", "R")), c.get("Z e. %s" % XT(BD("E", "N"), "K", "G")),
                          p.st("rspcev", [p.st("!cong", [], "( g = G -> ( Z e. %s <-> Z e. %s ) )" % (XT(BD("E", "N"), "K", "g"), XT(BD("E", "N"), "K", "G")))],
                               "( ( G e. %s /\\ Z e. %s ) -> E. g e. %s Z e. %s )" % (XT("E", "N", "R"), XT(BD("E", "N"), "K", "G"), XT("E", "N", "R"), XT(BD("E", "N"), "K", "g")))],
              "E. g e. %s Z e. %s" % (XT("E", "N", "R"), XT(BD("E", "N"), "K", "g")))
    zi = c.st("sylibr", [ex, p.st("eliun", [], "( Z e. %s <-> E. g e. %s Z e. %s )" % (IU, XT("E", "N", "R"), XT(BD("E", "N"), "K", "g")))], "Z e. %s" % IU)
    c.st("eleqtrrd", [zi, eq], "Z e. %s" % XT("E", "( N +o K )", "R"))
    p.done()


if __name__ == "__main__":
    gen_kxteqv()
    gen_kxtpt()
    gen_kmapcons()
    gen_kdmliftv()
    gen_kxtliftf()
    gen_kxtliftb()
    gen_kcuinv()
    gen_kxtinsl()
    gen_kxtdm()
    gen_kxtjoin()
    open("k16c.msrc", "w").write("\n".join(kh.L) + "\n")
