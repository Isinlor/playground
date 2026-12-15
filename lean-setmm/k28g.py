#!/usr/bin/env python3
"""Step 4b (k28, seventh part): valuations through an expression lifted
above a cut ` C ` ( ` kxtliftc ` , generalizing ` kxtliftf ` , which is the
case ` C = (/) ` ), with the binder types of such a lift at a valuation
( ` kdmliftc ` ).  Needed to read a valuation of an induction
hypothesis's binders (the field's domain lifted over the later fields and
induction hypotheses) back as a valuation of the field's domain in the
constructor's context.  Writes k28g.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, W, KI, KPS, rw, up
from k13c import XT, ral_intro, rsp_at
from k14b import kps_sub, bd_pi
from k16a import BD, DM, LIFT
from k16c import xtsh_l, x0, snoc_e, snoc_in, MAP

LEc = LIFT("E", "L", "C")
MAPc = lambda q, n: MAP(q, "( C +o %s )" % n)
YC = MAP("Y", "C")
H0C_t = (("S e. %s" % D1, "Y e. %s" % D2, "T e. %s" % D3), "E e. KEx", ("L e. _om", "C e. _om"))


def lift_common_c(p, c):
    return c.st("syl3anc", [c.get("E e. KEx"), c.get("L e. _om"), c.get("C e. _om"),
                            p.st("kliftex", [], "( ( E e. KEx /\\ L e. _om /\\ C e. _om ) -> %s e. KEx )" % LEc)], "%s e. KEx" % LEc)


def map_d2(p, c, G, Gl, N):
    """( H -> MAP ( G , N ) e. D2 ) from G e. D2 , with L e. _om and N e. _om in the context (kmapcl)"""
    st = "( ( %s e. %s /\\ L e. _om /\\ %s e. _om ) -> %s e. %s )" % (G, D2, N, MAP(G, N), D2)
    return c.st("syl3anc", [Gl, c.get("L e. _om"), c.get("%s e. _om" % N), p.st("kmapcl", [], st)], "%s e. %s" % (MAP(G, N), D2))


def gen_kmapcl():
    p = P("kmapcl", "A valuation reindexed for a lift is a valuation.")
    c = Ctx(p, ("G e. %s" % D2, "L e. _om", "N e. _om"))
    IFs = lambda u: "if ( %s e. N , %s , ( L +o %s ) )" % (u, u, u)
    MG = MAP("G", "N")
    cv = Ctx(p, (c.t, "v e. _om"))
    vo = cv.get("v e. _om")
    lv = cv.st("syl2anc", [up(p, c.get("L e. _om"), "L e. _om", [c.H, cv.H]), vo, p.st("nnacl", [], "( ( L e. _om /\\ v e. _om ) -> ( L +o v ) e. _om )")], "( L +o v ) e. _om")
    ifo = cv.st("ifcld", [vo, lv], "%s e. _om" % IFs("v"))
    gv = cv.st("ffvelcdmd", [cv.st("syl", [up(p, c.get("G e. %s" % D2), "G e. %s" % D2, [c.H, cv.H]), p.st("elmapi", [], "( G e. %s -> G : _om --> LW )" % D2)], "G : _om --> LW"), ifo], "( G ` %s ) e. LW" % IFs("v"))
    fm = p.st("fmptd", [gv, p.st("eqid", [], "%s = %s" % (MG, MG))], "( %s -> %s : _om --> LW )" % (c.H, MG))
    em = p.st("elmap", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> LW )" % (MG, D2, MG))
    c.st("sylibr", [fm, em], "%s e. %s" % (MG, D2))
    p.done()


def lift_base_c(p, c0):
    """( H -> MAPc ( Y , (/) ) = YC ) and ( H -> YC e. D2 )"""
    sC = c0.get("C e. _om")
    e = c0.st("syl", [sC, p.st("nna0", [], "( C e. _om -> ( C +o (/) ) = C )")], "( C +o (/) ) = C")
    mm = c0.st("syl", [e, p.st("!cong", [], "( ( C +o (/) ) = C -> %s = %s )" % (MAPc("Y", "(/)"), YC))], "%s = %s" % (MAPc("Y", "(/)"), YC))
    return mm, map_d2(p, c0, "Y", c0.get("Y e. %s" % D2), "C")


def kps_le_c(p, c, n, nl, kpl):
    """KPS ( LEc , n ) from KPS ( E , n )"""
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LEc, KPS(LEc, n), n, DM(LEc, "k"), LIFT(DM("E", "k"), "L", "( C +o k )"), BD(LEc, n), LIFT(BD("E", n), "L", "( C +o %s )" % n))
    kl = c.st("syl2anc", [c.st("3jca", [c.get("E e. KEx"), nl, kpl], "( E e. KEx /\\ %s e. _om /\\ %s )" % (n, KPS("E", n))), c.st("jca", [c.get("L e. _om"), c.get("C e. _om")], "( L e. _om /\\ C e. _om )"),
                          p.st("kdmlift", [], "( ( ( E e. KEx /\\ %s e. _om /\\ %s ) /\\ ( L e. _om /\\ C e. _om ) ) -> %s )" % (n, KPS("E", n), KL))], KL)
    return c.st("simp2d", [kl], KPS(LEc, n))


def dmlv_c(p, c, g, gl, n, nl, kps1):
    """KI ( DM ( LEc , n ) ) ( W g ) = KI ( DM ( E , n ) ) ( W ( MAPc ( g , n ) ) )"""
    st = "%s = %s" % (KI(DM(LEc, n), W("S", g, "T")), KI(DM("E", n), W("S", MAPc(g, n), "T")))
    return c.st("syl3anc", [c.st("3jca", [c.get("S e. %s" % D1), gl, c.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, g, D2, D3)),
                            c.st("3jca", [c.get("E e. KEx"), nl, kps1], "( E e. KEx /\\ %s e. _om /\\ %s )" % (n, KPS("E", "suc %s" % n))),
                            c.st("jca", [c.get("L e. _om"), c.get("C e. _om")], "( L e. _om /\\ C e. _om )"),
                            p.st("kdmliftc", [], "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( E e. KEx /\\ %s e. _om /\\ %s ) /\\ ( L e. _om /\\ C e. _om ) ) -> %s )" % (D1, g, D2, D3, n, KPS("E", "suc %s" % n), st))], st)


def mapcons_c(p, c, gD, yL, sn, sL, sC):
    """MAPc ( ( a KCons b ) , suc n ) = ( MAPc ( a , n ) KCons b ) via kmapcons at ( C +o n )"""
    CN = "( C +o n )"
    cnO = c.st("syl2anc", [sC, sn, p.st("nnacl", [], "( ( C e. _om /\\ n e. _om ) -> %s e. _om )" % CN)], "%s e. _om" % CN)
    k = c.st("syl2anc", [c.st("jca", [gD, yL], "( a e. %s /\\ b e. LW )" % D2), c.st("jca", [cnO, sL], "( %s e. _om /\\ L e. _om )" % CN),
                         p.st("kmapcons", [], "( ( ( a e. %s /\\ b e. LW ) /\\ ( %s e. _om /\\ L e. _om ) ) -> %s = ( %s KCons b ) )" % (D2, CN, MAP("( a KCons b )", "suc %s" % CN), MAPc("a", "n")))],
             "%s = ( %s KCons b )" % (MAP("( a KCons b )", "suc %s" % CN), MAPc("a", "n")))
    cs = c.st("syl2anc", [sC, sn, p.st("nnasuc", [], "( ( C e. _om /\\ n e. _om ) -> ( C +o suc n ) = suc %s )" % CN)], "( C +o suc n ) = suc %s" % CN)
    e = c.st("syl", [cs, p.st("!cong", [], "( ( C +o suc n ) = suc %s -> %s = %s )" % (CN, MAPc("( a KCons b )", "suc n"), MAP("( a KCons b )", "suc %s" % CN)))],
             "%s = %s" % (MAPc("( a KCons b )", "suc n"), MAP("( a KCons b )", "suc %s" % CN)))
    return c.st("eqtrd", [e, k], "%s = ( %s KCons b )" % (MAPc("( a KCons b )", "suc n"), MAPc("a", "n")))


def gen_kdmliftc():
    p = P("kdmliftc", "The binder type ` N ` of an expression lifted above a cut ` C ` , at a valuation, is the binder type of the expression at the reindexed valuation.")
    c = Ctx(p, (("S e. %s" % D1, "G e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "N e. _om", KPS("E", "suc N")), ("L e. _om", "C e. _om")))
    sE, sN, kp, sL, sC = c.get("E e. KEx"), c.get("N e. _om"), c.get(KPS("E", "suc N")), c.get("L e. _om"), c.get("C e. _om")
    sno = c.st("syl", [sN, p.st("peano2", [], "( N e. _om -> suc N e. _om )")], "suc N e. _om")
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. suc N %s = %s /\\ %s = %s ) )" % (LEc, KPS(LEc, "suc N"), DM(LEc, "k"), LIFT(DM("E", "k"), "L", "( C +o k )"), BD(LEc, "suc N"), LIFT(BD("E", "suc N"), "L", "( C +o suc N )"))
    kl = c.st("syl2anc", [c.st("3jca", [sE, sno, kp], "( E e. KEx /\\ suc N e. _om /\\ %s )" % KPS("E", "suc N")), c.st("jca", [sL, sC], "( L e. _om /\\ C e. _om )"),
                          p.st("kdmlift", [], "( ( ( E e. KEx /\\ suc N e. _om /\\ %s ) /\\ ( L e. _om /\\ C e. _om ) ) -> %s )" % (KPS("E", "suc N"), KL))], KL)
    dml = c.st("simpld", [c.st("simp3d", [kl], "( A. k e. suc N %s = %s /\\ %s = %s )" % (DM(LEc, "k"), LIFT(DM("E", "k"), "L", "( C +o k )"), BD(LEc, "suc N"), LIFT(BD("E", "suc N"), "L", "( C +o suc N )")))],
               "A. k e. suc N %s = %s" % (DM(LEc, "k"), LIFT(DM("E", "k"), "L", "( C +o k )")))
    d1 = rsp_at(p, c, "k", "N", "suc N", lambda k: "%s = %s" % (DM(LEc, k), LIFT(DM("E", k), "L", "( C +o %s )" % k)), dml, c.st("syl", [sN, p.st("sucidg", [], "( N e. _om -> N e. suc N )")], "N e. suc N"))
    bp = bd_pi(p, c, "E", sE, "N", sN, kp)
    WG = W("S", "G", "T")
    CN = "( C +o N )"
    cnO = c.st("syl2anc", [sC, sN, p.st("nnacl", [], "( ( C e. _om /\\ N e. _om ) -> %s e. _om )" % CN)], "%s e. _om" % CN)
    k1 = c.st("fveq1d", [c.st("fveq2d", [d1], "( KI ` %s ) = ( KI ` %s )" % (DM(LEc, "N"), LIFT(DM("E", "N"), "L", CN)))], "%s = %s" % (KI(DM(LEc, "N"), WG), KI(LIFT(DM("E", "N"), "L", CN), WG)))
    k2 = c.st("syl3anc", [bp["aK"], c.st("jca", [sL, cnO], "( L e. _om /\\ %s e. _om )" % CN), c.get("( S e. %s /\\ G e. %s /\\ T e. %s )" % (D1, D2, D3)),
                          p.st("kilift", [], "( ( %s e. KEx /\\ ( L e. _om /\\ %s e. _om ) /\\ ( S e. %s /\\ G e. %s /\\ T e. %s ) ) -> %s = %s )" % (DM("E", "N"), CN, D1, D2, D3, KI(LIFT(DM("E", "N"), "L", CN), WG), KI(DM("E", "N"), W("S", MAPc("G", "N"), "T"))))],
              "%s = %s" % (KI(LIFT(DM("E", "N"), "L", CN), WG), KI(DM("E", "N"), W("S", MAPc("G", "N"), "T"))))
    c.st("eqtrd", [k1, k2], "%s = %s" % (KI(DM(LEc, "N"), WG), KI(DM("E", "N"), W("S", MAPc("G", "N"), "T"))))
    p.done()


def gen_kxtliftc():
    p = P("kxtliftc", "A valuation reached through the binders of an expression lifted above a cut ` C ` , reindexed, is reached through the binders of the expression from the reindexed base.")
    H0 = tstr(H0C_t)
    BOD = lambda q, m: "%s e. %s" % (MAPc(q, m), XT("E", m, YC))
    PH = lambda m: "( %s -> ( %s -> A. q e. %s %s ) )" % (H0, KPS("E", m), XT(LEc, m, "Y"), BOD("q", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    c0 = Ctx(p, (H0C_t, KPS("E", "(/)")))
    leK = lift_common_c(p, c0)
    mm, yl = lift_base_c(p, c0)
    xl0, xe0 = x0(p, c0, LEc, leK, "Y", c0.get("Y e. %s" % D2)), x0(p, c0, "E", c0.get("E e. KEx"), YC, yl)

    def b0(c1):
        xin = c1.st("eleqtrd", [c1.get("x e. %s" % XT(LEc, "(/)", "Y")), up(p, xl0, "%s = { Y }" % XT(LEc, "(/)", "Y"), [c0.H, c1.H])], "x e. { Y }")
        xy = c1.st("syl", [xin, p.st("elsni", [], "( x e. { Y } -> x = Y )")], "x = Y")
        m1 = c1.st("syl", [xy, p.st("!cong", [], "( x = Y -> %s = %s )" % (MAPc("x", "(/)"), MAPc("Y", "(/)")))], "%s = %s" % (MAPc("x", "(/)"), MAPc("Y", "(/)")))
        m2 = c1.st("eqtrd", [m1, up(p, mm, "%s = %s" % (MAPc("Y", "(/)"), YC), [c0.H, c1.H])], "%s = %s" % (MAPc("x", "(/)"), YC))
        sn = c1.st("a1i", [p.st("snid", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % YC)], "%s e. { %s }" % (YC, YC))], "%s e. { %s }" % (YC, YC))
        m3 = c1.st("eqeltrd", [m2, sn], "%s e. { %s }" % (MAPc("x", "(/)"), YC))
        return c1.st("eleqtrrd", [m3, up(p, xe0, "%s = { %s }" % (XT("E", "(/)", YC), YC), [c0.H, c1.H])], BOD("x", "(/)"))
    al0 = ral_intro(p, c0, "q", "x", XT(LEc, "(/)", "Y"), lambda q: BOD(q, "(/)"), b0)
    base = p.st("ex", [al0], PH("(/)"))
    cA_t = (("n e. _om", PH("n")), H0C_t)
    c = Ctx(p, (cA_t, KPS("E", "suc n")))
    sn, sE, sY, sL, kps1 = c.get("n e. _om"), c.get("E e. KEx"), c.get("Y e. %s" % D2), c.get("L e. _om"), c.get(KPS("E", "suc n"))
    sC = c.get("C e. _om")
    kpsn = kps_sub(p, c, "E", "n", kps1)
    ih = c.st("mpd", [kpsn, c.st("mpd", [c.get(H0), c.get(PH("n"))], "( %s -> A. q e. %s %s )" % (KPS("E", "n"), XT(LEc, "n", "Y"), BOD("q", "n")))], "A. q e. %s %s" % (XT(LEc, "n", "Y"), BOD("q", "n")))
    leK = lift_common_c(p, c)
    sno = c.st("syl", [sn, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
    kpl1 = kps_le_c(p, c, "suc n", sno, kps1)
    kpln = kps_sub(p, c, LEc, "n", kpl1)
    sl, IUL = snoc_e(p, c, LEc, leK, "n", sn, kpl1, "Y", sY)
    yl = map_d2(p, c, "Y", sY, "C")
    se, IUE = snoc_e(p, c, "E", sE, "n", sn, kps1, YC, yl)

    def stp(c2):
        x1 = c2.st("eleqtrd", [c2.get("x e. %s" % XT(LEc, "suc n", "Y")), up(p, sl, "%s = %s" % (XT(LEc, "suc n", "Y"), IUL), [c.H, c2.H])], "x e. %s" % IUL)
        DL = lambda g: "( %s i^i LW )" % KI(DM(LEc, "n"), W("S", g, "T"))
        IN2 = lambda g: "U_ y e. %s { ( %s KCons y ) }" % (DL(g), g)
        c3 = Ctx(p, (c2.t, "a e. %s" % XT(LEc, "n", "Y")))
        c4 = Ctx(p, ((c3.t, "b e. %s" % DL("a")), "x e. { ( a KCons b ) }"))
        ch4 = [c.H, c2.H, c3.H, tstr((c3.t, "b e. %s" % DL("a"))), c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        xg = c4.st("syl", [c4.get("x e. { ( a KCons b ) }"), p.st("elsni", [], "( x e. { ( a KCons b ) } -> x = ( a KCons b ) )")], "x = ( a KCons b )")
        yD = c4.get("b e. %s" % DL("a"))
        yL = c4.st("syl", [yD, p.st("elinel2", [], "( b e. %s -> b e. LW )" % DL("a"))], "b e. LW")
        gX = c4.get("a e. %s" % XT(LEc, "n", "Y"))
        gD = c4.st("simpld", [xtsh_l(p, c4, LEc, L4(leK, "%s e. KEx" % LEc), "n", L4(sn, "n e. _om"), L4(kpln, KPS(LEc, "n")), "a", gX, R="Y", Rl=L4(sY, "Y e. %s" % D2))], "a e. %s" % D2)
        mc = mapcons_c(p, c4, gD, yL, L4(sn, "n e. _om"), L4(sL, "L e. _om"), L4(sC, "C e. _om"))
        mx = c4.st("eqtrd", [c4.st("syl", [xg, p.st("!cong", [], "( x = ( a KCons b ) -> %s = %s )" % (MAPc("x", "suc n"), MAPc("( a KCons b )", "suc n")))], "%s = %s" % (MAPc("x", "suc n"), MAPc("( a KCons b )", "suc n"))), mc],
                    "%s = ( %s KCons b )" % (MAPc("x", "suc n"), MAPc("a", "n")))
        ihg = rsp_at(p, c4, "q", "a", XT(LEc, "n", "Y"), lambda q: BOD(q, "n"), L4(ih, "A. q e. %s %s" % (XT(LEc, "n", "Y"), BOD("q", "n"))), gX)
        dv = dmlv_c(p, c4, "a", gD, "n", L4(sn, "n e. _om"), L4(kps1, KPS("E", "suc n")))
        yD2 = c4.st("eleqtrd", [yD, c4.st("ineq1d", [dv], "%s = ( %s i^i LW )" % (DL("a"), KI(DM("E", "n"), W("S", MAPc("a", "n"), "T"))))], "b e. ( %s i^i LW )" % KI(DM("E", "n"), W("S", MAPc("a", "n"), "T")))
        si = snoc_in(p, c4, "E", "n", YC, MAPc("a", "n"), ihg, "b", yD2, IUE)
        g4 = c4.st("eleqtrrd", [c4.st("eqeltrd", [mx, si], "%s e. %s" % (MAPc("x", "suc n"), IUE)), L4(se, "%s = %s" % (XT("E", "suc n", YC), IUE))], BOD("x", "suc n"))
        r4 = p.st("rexlimdva", [p.st("ex", [g4], "( %s -> ( x e. { ( a KCons b ) } -> %s ) )" % (tstr((c3.t, "b e. %s" % DL("a"))), BOD("x", "suc n")))], "( %s -> ( E. b e. %s x e. { ( a KCons b ) } -> %s ) )" % (c3.H, DL("a"), BOD("x", "suc n")))
        bi = p.st("bitri", [p.st("eliun", [], "( x e. %s <-> E. y e. %s x e. { ( a KCons y ) } )" % (IN2("a"), DL("a"))),
                            p.st("cbvrexvw", [p.st("!cong", [], "( y = b -> ( x e. { ( a KCons y ) } <-> x e. { ( a KCons b ) } ) )")], "( E. y e. %s x e. { ( a KCons y ) } <-> E. b e. %s x e. { ( a KCons b ) } )" % (DL("a"), DL("a")))],
                   "( x e. %s <-> E. b e. %s x e. { ( a KCons b ) } )" % (IN2("a"), DL("a")))
        r4b = p.st("biimtrid", [bi, r4], "( %s -> ( x e. %s -> %s ) )" % (c3.H, IN2("a"), BOD("x", "suc n")))
        r3 = p.st("rexlimdva", [r4b], "( %s -> ( E. a e. %s x e. %s -> %s ) )" % (c2.H, XT(LEc, "n", "Y"), IN2("a"), BOD("x", "suc n")))
        bi2 = p.st("bitri", [p.st("eliun", [], "( x e. %s <-> E. g e. %s x e. %s )" % (IUL, XT(LEc, "n", "Y"), IN2("g"))),
                             p.st("cbvrexvw", [p.st("!cong", [], "( g = a -> ( x e. %s <-> x e. %s ) )" % (IN2("g"), IN2("a")))], "( E. g e. %s x e. %s <-> E. a e. %s x e. %s )" % (XT(LEc, "n", "Y"), IN2("g"), XT(LEc, "n", "Y"), IN2("a")))],
                    "( x e. %s <-> E. a e. %s x e. %s )" % (IUL, XT(LEc, "n", "Y"), IN2("a")))
        return c2.st("mpd", [c2.st("sylib", [x1, bi2], "E. a e. %s x e. %s" % (XT(LEc, "n", "Y"), IN2("a"))), r3], BOD("x", "suc n"))
    al = ral_intro(p, c, "q", "x", XT(LEc, "suc n", "Y"), lambda q: BOD(q, "suc n"), stp)
    s1 = p.st("ex", [al], "( %s -> ( %s -> A. q e. %s %s ) )" % (tstr(cA_t), KPS("E", "suc n"), XT(LEc, "suc n", "Y"), BOD("q", "suc n")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( N e. _om -> %s )" % PH("N"))
    cf = Ctx(p, ((H0C_t, ("N e. _om", KPS("E", "N"))), "X e. %s" % XT(LEc, "N", "Y")))
    al2 = cf.st("mpd", [cf.get(KPS("E", "N")), cf.st("mpd", [cf.get(H0), cf.st("syl", [cf.get("N e. _om"), fin], PH("N"))], "( %s -> A. q e. %s %s )" % (KPS("E", "N"), XT(LEc, "N", "Y"), BOD("q", "N")))],
                "A. q e. %s %s" % (XT(LEc, "N", "Y"), BOD("q", "N")))
    rsp_at(p, cf, "q", "X", XT(LEc, "N", "Y"), lambda q: BOD(q, "N"), al2, cf.get("X e. %s" % XT(LEc, "N", "Y")))
    p.done()





if __name__ == "__main__":
    gen_kmapcl()
    gen_kdmliftc()
    gen_kxtliftc()
    open("k28g.msrc", "w").write("\n".join(kh.L) + "\n")
