#!/usr/bin/env python3
"""Step 4a (k21, second part): large elimination from a Prop.  Tuples of
equal entries are equal ( ktueq ); the entries of a valuation reached
through binders lie in the binder domains' values ( kxtent , with the
arithmetic ksbinv ); the elements of a proposition's value are empty
( kel2o ).  Writes k21b.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import KPS, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM
from k16c import XTl, KIl
from k18a import ral_suc
from karith import Arith
from kasm import tsub, tinst, apply
del kh.L[:]

KIv = lambda X, s, f, t: "( ( KI ` %s ) ` <. %s , <. %s , %s >. >. )" % (X, s, f, t)


def gen_ktueq():
    p = P("ktueq", "Tuples of the first ` N ` values of two families are equal when those values are.")
    TA = "( R e. _V /\\ Q e. _V )"
    EQ = lambda n: "A. k e. %s ( R ` k ) = ( Q ` k )" % n
    BOD = lambda n: "( %s -> ( R KTu %s ) = ( Q KTu %s ) )" % (EQ(n), n, n)
    PH = lambda n: "( %s -> %s )" % (TA, BOD(n))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    c0 = Ctx(p, ("R e. _V", "Q e. _V"))
    b = c0.st("eqtr4d", [c0.st("syl", [c0.get("R e. _V"), p.st("ktu0", [], "( R e. _V -> ( R KTu (/) ) = (/) )")], "( R KTu (/) ) = (/)"),
                         c0.st("syl", [c0.get("Q e. _V"), p.st("ktu0", [], "( Q e. _V -> ( Q KTu (/) ) = (/) )")], "( Q KTu (/) ) = (/)")], "( R KTu (/) ) = ( Q KTu (/) )")
    base = c0.st("a1d", [b], BOD("(/)"))
    c = Ctx(p, ((("n e. _om", PH("n")), ("R e. _V", "Q e. _V")), EQ("suc n")))
    sN, sR, sQ = c.get("n e. _om"), c.get("R e. _V"), c.get("Q e. _V")
    rs = c.st("sylib", [c.get(EQ("suc n")), ral_suc(p, "k", "n", "( R ` k ) = ( Q ` k )")], "( %s /\\ ( R ` n ) = ( Q ` n ) )" % EQ("n"))
    ih = c.st("mpd", [c.st("simpld", [rs], EQ("n")), c.st("mpd", [c.get(TA), c.get(PH("n"))], BOD("n"))], "( R KTu n ) = ( Q KTu n )")
    e = c.st("opeq12d", [c.st("simprd", [rs], "( R ` n ) = ( Q ` n )"), ih], "<. ( R ` n ) , ( R KTu n ) >. = <. ( Q ` n ) , ( Q KTu n ) >.")
    s1 = c.st("syl2anc", [sR, sN, p.st("ktusuc", [], "( ( R e. _V /\\ n e. _om ) -> ( R KTu suc n ) = <. ( R ` n ) , ( R KTu n ) >. )")], "( R KTu suc n ) = <. ( R ` n ) , ( R KTu n ) >.")
    s2 = c.st("syl2anc", [sQ, sN, p.st("ktusuc", [], "( ( Q e. _V /\\ n e. _om ) -> ( Q KTu suc n ) = <. ( Q ` n ) , ( Q KTu n ) >. )")], "( Q KTu suc n ) = <. ( Q ` n ) , ( Q KTu n ) >.")
    fin0 = c.st("eqtr4d", [c.st("eqtrd", [s1, e], "( R KTu suc n ) = <. ( Q ` n ) , ( Q KTu n ) >."), s2], "( R KTu suc n ) = ( Q KTu suc n )")
    H0 = "( ( n e. _om /\\ %s ) /\\ %s )" % (PH("n"), TA)
    st1 = p.st("ex", [fin0], "( %s -> %s )" % (H0, BOD("suc n")))
    st2 = p.st("ex", [st1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st3 = p.st("ex", [st2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st3], "( N e. _om -> %s )" % PH("N"))
    c = Ctx(p, ((("R e. _V", "Q e. _V"), "N e. _om"), EQ("N")))
    a = c.st("mpd", [c.get(TA), c.st("syl", [c.get("N e. _om"), fin], PH("N"))], BOD("N"))
    c.st("mpd", [c.get(EQ("N")), a], "( R KTu N ) = ( Q KTu N )")
    p.done()


def gen_ksbinv():
    p = P("ksbinv", "The number of positions after position ` o ` in ` N ` .")
    c = Ctx(p, ("N e. _om", "o e. N"))
    nN, oN = c.get("N e. _om"), c.get("o e. N")
    oo = c.st("syl2anc", [oN, nN, p.st("elnn", [], "( ( o e. N /\\ N e. _om ) -> o e. _om )")], "o e. _om")
    so = c.st("syl", [oo, p.st("peano2", [], "( o e. _om -> suc o e. _om )")], "suc o e. _om")
    ss = c.st("sylc", [c.st("syl", [nN, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), oN, p.st("ordsucss", [], "( Ord N -> ( o e. N -> suc o C_ N ) )")], "suc o C_ N")
    ex = c.st("mpbid", [ss, c.st("syl2anc", [so, nN, p.st("nnawordex", [], "( ( suc o e. _om /\\ N e. _om ) -> ( suc o C_ N <-> E. m e. _om ( suc o +o m ) = N ) )")],
                                  "( suc o C_ N <-> E. m e. _om ( suc o +o m ) = N )")], "E. m e. _om ( suc o +o m ) = N")
    cm = Ctx(p, (c.t, "m e. _om"))
    ce = Ctx(p, (cm.t, "( suc o +o m ) = N"))
    mm, e = ce.get("m e. _om"), ce.get("( suc o +o m ) = N")
    so3 = up(p, so, "suc o e. _om", [c.H, cm.H, ce.H])
    k0 = ce.st("syl2anc", [so3, mm, p.st("ksbadd", [], "( ( suc o e. _om /\\ m e. _om ) -> ( KSb ` <. ( suc o +o m ) , suc o >. ) = m )")], "( KSb ` <. ( suc o +o m ) , suc o >. ) = m")
    kA, _ = rw(p, ce, k0, "( KSb ` <. ( suc o +o m ) , suc o >. ) = m", e, "( suc o +o m )", "N")
    G = lambda x: "( suc o +o %s ) = N" % x
    g = ce.st("mpbird", [e, ce.st("syl", [kA, p.st("!cong", [], "( ( KSb ` <. N , suc o >. ) = m -> ( %s <-> %s ) )" % (G("( KSb ` <. N , suc o >. )"), G("m")))],
                                  "( %s <-> %s )" % (G("( KSb ` <. N , suc o >. )"), G("m")))], G("( KSb ` <. N , suc o >. )"))
    r = p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( ( suc o +o m ) = N -> %s ) )" % (cm.H, G("( KSb ` <. N , suc o >. )")))], "( %s -> ( E. m e. _om ( suc o +o m ) = N -> %s ) )" % (c.H, G("( KSb ` <. N , suc o >. )")))
    c.st("mpd", [ex, r], G("( KSb ` <. N , suc o >. )"))
    p.done()


KSBI = "( suc o +o ( KSb ` <. N , suc o >. ) ) = N"
TAX = ("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3)
ENTB = lambda x, n, m, g: "( %s ` ( KSb ` <. %s , suc %s >. ) ) e. %s" % (x, n, m, KIv(DM("E", m), "S", g, "T"))
ENTA = lambda x, n: "A. m e. %s E. g e. %s %s" % (n, XTl("E", "m", "R", "S", "T"), ENTB(x, n, "m", "g"))
KXTENT_H = ((TAX, ("E e. KEx", "N e. _om", KPS("E", "N"))), "X e. %s" % XTl("E", "N", "R", "S", "T"))


def gen_kxtent():
    p = P("kxtent", "Each value of a valuation reached through ` N ` binders lies in the value of its binder's domain at a valuation reached through the earlier binders.")
    TA_t = (TAX, "E e. KEx")
    TA = tstr(TA_t)
    BOD = lambda n: "( %s -> A. x e. %s %s )" % (KPS("E", n), XTl("E", n, "R", "S", "T"), ENTA("x", n))
    PH = lambda n: "( %s -> %s )" % (TA, BOD(n))
    f = [p.st("!cong", [], "( m' = %s -> ( %s <-> %s ) )" % (v, PH("m'"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    r0 = p.st("rgenw", [p.st("ral0", [], "A. m e. (/) E. g e. %s %s" % (XTl("E", "m", "R", "S", "T"), ENTB("x", "(/)", "m", "g")))], "A. x e. %s %s" % (XTl("E", "(/)", "R", "S", "T"), ENTA("x", "(/)")))
    base = p.st("a1i", [p.st("a1i", [r0], BOD("(/)"))], PH("(/)"))
    c = Ctx(p, ((("n e. _om", PH("n")), TA_t), KPS("E", "suc n")))
    g = c.get
    sN, sE = g("n e. _om"), g("E e. KEx")
    T5 = lambda k: "( 1st ` ( ( KBd ` E ) ` %s ) ) = 5o" % k
    rs = c.st("sylib", [g(KPS("E", "suc n")), ral_suc(p, "k", "n", T5("k"))], "( %s /\\ %s )" % (KPS("E", "n"), T5("n")))
    kpn = c.st("simpld", [rs], KPS("E", "n"))
    ih = c.st("mpd", [kpn, c.st("mpd", [g(TA), g(PH("n"))], BOD("n"))], "A. x e. %s %s" % (XTl("E", "n", "R", "S", "T"), ENTA("x", "n")))
    YB = lambda h: "( %s i^i LW )" % KIv(DM("E", "n"), "S", h, "T")
    IU = "U_ h' e. %s U_ y' e. %s { ( h' KCons y' ) }" % (XTl("E", "n", "R", "S", "T"), YB("h'"))
    HS = "( ( S e. %s /\\ R e. %s /\\ T e. %s ) /\\ ( E e. KEx /\\ n e. _om /\\ %s ) )" % (D1, D2, D3, KPS("E", "suc n"))
    sn = c.st("syl2anc", [g(tstr(TAX)), c.st("3jca", [sE, sN, g(KPS("E", "suc n"))], "( E e. KEx /\\ n e. _om /\\ %s )" % KPS("E", "suc n")),
                          p.st("kxtsnoc", [], "( %s -> %s = %s )" % (HS, XTl("E", "suc n", "R", "S", "T"), IU))], "%s = %s" % (XTl("E", "suc n", "R", "S", "T"), IU))

    XS = XTl("E", "suc n", "R", "S", "T")
    XN = XTl("E", "n", "R", "S", "T")

    def px(c2):
        xX = c2.get("x' e. %s" % XS)
        L2 = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        x1 = c2.st("eleqtrd", [xX, L2(sn, "%s = %s" % (XS, IU))], "x' e. %s" % IU)
        IN = lambda h: "U_ y' e. %s { ( %s KCons y' ) }" % (YB(h), h)
        EY = "E. y' e. %s x' e. { ( h' KCons y' ) }" % YB("h'")
        x2a = c2.st("sylib", [x1, p.st("eliun", [], "( x' e. %s <-> E. h' e. %s x' e. %s )" % (IU, XN, IN("h'")))], "E. h' e. %s x' e. %s" % (XN, IN("h'")))
        x2 = c2.st("sylib", [x2a, p.st("rexbii", [p.st("eliun", [], "( x' e. %s <-> %s )" % (IN("h'"), EY))], "( E. h' e. %s x' e. %s <-> E. h' e. %s %s )" % (XN, IN("h'"), XN, EY))], "E. h' e. %s %s" % (XN, EY))
        G6 = ENTA("x'", "suc n")
        c3 = Ctx(p, (c2.t, "h' e. %s" % XN))
        c5 = Ctx(p, (c3.t, "y' e. %s" % YB("h'")))
        c6 = Ctx(p, (c5.t, "x' e. { ( h' KCons y' ) }"))
        ch6 = [c.H, c2.H, c3.H, c5.H, c6.H]
        xe = c6.st("sylib", [c6.get("x' e. { ( h' KCons y' ) }"), p.st("velsn", [], "( x' e. { ( h' KCons y' ) } <-> x' = ( h' KCons y' ) )")], "x' = ( h' KCons y' )")
        hX = c6.get("h' e. %s" % XN)
        yI = c6.st("elin1d", [c6.get("y' e. %s" % YB("h'"))], "y' e. %s" % KIv(DM("E", "n"), "S", "h'", "T"))
        hV = c6.st("a1i", [p.st("vex", [], "h' e. _V")], "h' e. _V")
        yV = c6.st("a1i", [p.st("vex", [], "y' e. _V")], "y' e. _V")
        ih6 = up(p, ih, "A. x e. %s %s" % (XN, ENTA("x", "n")), ch6)
        GM = lambda m: "E. g e. %s %s" % (XTl("E", m, "R", "S", "T"), ENTB("x'", "suc n", m, "g"))

        def pm(c7):
            wS = c7.get("w' e. suc n")
            ch7 = ch6 + [c7.H]
            L7 = lambda lab, st: up(p, lab, st, [c6.H, c7.H])
            sN7 = up(p, sN, "n e. _om", ch7)
            ssn = c7.st("syl", [sN7, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
            xv = lambda cc, ch, k: cc.st("fveq1d", [up(p, xe, "x' = ( h' KCons y' )", ch)], "( x' ` %s ) = ( ( h' KCons y' ) ` %s )" % (k, k))
            # the last value
            ce = Ctx(p, (c7.t, "w' = n"))
            Le = lambda lab, st: up(p, lab, st, [c7.H, ce.H])
            ssn_e = Le(ssn, "suc n e. _om")
            k0 = ce.st("syl2anc", [ssn_e, ce.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("ksbadd", [], "( ( suc n e. _om /\\ (/) e. _om ) -> ( KSb ` <. ( suc n +o (/) ) , suc n >. ) = (/) )")],
                        "( KSb ` <. ( suc n +o (/) ) , suc n >. ) = (/)")
            k1, _ = rw(p, ce, k0, "( KSb ` <. ( suc n +o (/) ) , suc n >. ) = (/)", ce.st("syl", [ssn_e, p.st("nna0", [], "( suc n e. _om -> ( suc n +o (/) ) = suc n )")], "( suc n +o (/) ) = suc n"), "( suc n +o (/) )", "suc n")
            v0 = ce.st("eqtrd", [ce.st("fveq2d", [k1], "( x' ` ( KSb ` <. suc n , suc n >. ) ) = ( x' ` (/) )"),
                                 ce.st("eqtrd", [xv(ce, [c6.H, c7.H, ce.H], "(/)"), ce.st("syl2anc", [up(p, hV, "h' e. _V", [c6.H, c7.H, ce.H]), up(p, yV, "y' e. _V", [c6.H, c7.H, ce.H]),
                                                                                       p.st("kconsv0", [], "( ( h' e. _V /\\ y' e. _V ) -> ( ( h' KCons y' ) ` (/) ) = y' )")], "( ( h' KCons y' ) ` (/) ) = y'")],
                                        "( x' ` (/) ) = y'")], "( x' ` ( KSb ` <. suc n , suc n >. ) ) = y'")
            yi = ce.st("eqeltrd", [v0, up(p, yI, "y' e. %s" % KIv(DM("E", "n"), "S", "h'", "T"), [c6.H, c7.H, ce.H])], ENTB("x'", "suc n", "n", "h'"))
            en = ce.st("syl2anc", [up(p, hX, "h' e. %s" % XN, [c6.H, c7.H, ce.H]), yi, p.st("rspcev", [p.st("!cong", [], "( g = h' -> ( %s <-> %s ) )" % (ENTB("x'", "suc n", "n", "g"), ENTB("x'", "suc n", "n", "h'")))],
                                                                                  "( ( h' e. %s /\\ %s ) -> %s )" % (XN, ENTB("x'", "suc n", "n", "h'"), GM("n")))], GM("n"))
            ge = ce.st("mpbird", [en, ce.st("syl", [ce.get("w' = n"), p.st("!cong", [], "( w' = n -> ( %s <-> %s ) )" % (GM("w'"), GM("n")))], "( %s <-> %s )" % (GM("w'"), GM("n")))], GM("w'"))
            case_e = p.st("ex", [ge], "( %s -> ( w' = n -> %s ) )" % (c7.H, GM("w'")))
            # an earlier value
            cl = Ctx(p, (c7.t, "w' e. n"))
            chl = [c6.H, c7.H, cl.H]
            Ll = lambda lab, st: up(p, lab, st, [c7.H, cl.H])
            wN = cl.get("w' e. n")
            sNl = Ll(sN7, "n e. _om")
            D_ = "( KSb ` <. n , suc w' >. )"
            sb = cl.st("syl2anc", [sNl, wN, p.st("ksbre", [], "( ( n e. _om /\\ w' e. n ) -> ( %s e. n /\\ ( KSb ` <. n , suc %s >. ) = w' ) )" % (D_, D_))], "( %s e. n /\\ ( KSb ` <. n , suc %s >. ) = w' )" % (D_, D_))
            dN = cl.st("simpld", [sb], "%s e. n" % D_)
            do = cl.st("syl2anc", [dN, sNl, p.st("elnn", [], "( ( %s e. n /\\ n e. _om ) -> %s e. _om )" % (D_, D_))], "%s e. _om" % D_)
            wo = cl.st("syl2anc", [wN, sNl, p.st("elnn", [], "( ( w' e. n /\\ n e. _om ) -> w' e. _om )")], "w' e. _om")
            sw = cl.st("syl", [wo, p.st("peano2", [], "( w' e. _om -> suc w' e. _om )")], "suc w' e. _om")
            sd = cl.st("syl", [do, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (D_, D_))], "suc %s e. _om" % D_)
            iv = cl.st("syl2anc", [sNl, wN, p.st("ksbinv", [], "( ( n e. _om /\\ w' e. n ) -> ( suc w' +o %s ) = n )" % D_)], "( suc w' +o %s ) = n" % D_)
            e1 = cl.st("eqtrd", [cl.st("syl2anc", [sw, do, p.st("nnasuc", [], "( ( suc w' e. _om /\\ %s e. _om ) -> ( suc w' +o suc %s ) = suc ( suc w' +o %s ) )" % (D_, D_, D_))], "( suc w' +o suc %s ) = suc ( suc w' +o %s )" % (D_, D_)),
                                 cl.st("suceqd", [iv], "suc ( suc w' +o %s ) = suc n" % D_)], "( suc w' +o suc %s ) = suc n" % D_)
            k2 = cl.st("syl2anc", [sw, sd, p.st("ksbadd", [], "( ( suc w' e. _om /\\ suc %s e. _om ) -> ( KSb ` <. ( suc w' +o suc %s ) , suc w' >. ) = suc %s )" % (D_, D_, D_))], "( KSb ` <. ( suc w' +o suc %s ) , suc w' >. ) = suc %s" % (D_, D_))
            k3, _ = rw(p, cl, k2, "( KSb ` <. ( suc w' +o suc %s ) , suc w' >. ) = suc %s" % (D_, D_), e1, "( suc w' +o suc %s )" % D_, "suc n")
            K1 = "( KSb ` <. suc n , suc w' >. )"
            v1 = cl.st("eqtrd", [cl.st("fveq2d", [k3], "( x' ` %s ) = ( x' ` suc %s )" % (K1, D_)),
                                 cl.st("eqtrd", [xv(cl, chl, "suc %s" % D_), cl.st("syl3anc", [up(p, hV, "h' e. _V", chl), up(p, yV, "y' e. _V", chl), do,
                                                                                               p.st("kconsvs", [], "( ( h' e. _V /\\ y' e. _V /\\ %s e. _om ) -> ( ( h' KCons y' ) ` suc %s ) = ( h' ` %s ) )" % (D_, D_, D_))],
                                                                                    "( ( h' KCons y' ) ` suc %s ) = ( h' ` %s )" % (D_, D_))], "( x' ` suc %s ) = ( h' ` %s )" % (D_, D_))],
                        "( x' ` %s ) = ( h' ` %s )" % (K1, D_))
            ihh = rsp_at(p, cl, "x", "h'", XN, lambda x: ENTA(x, "n"), up(p, ih6, "A. x e. %s %s" % (XN, ENTA("x", "n")), chl), up(p, hX, "h' e. %s" % XN, chl))
            GH = "E. g e. %s %s" % (XTl("E", "w'", "R", "S", "T"), ENTB("h'", "n", "w'", "g"))
            ihw = rsp_at(p, cl, "m", "w'", "n", lambda m: "E. g e. %s %s" % (XTl("E", m, "R", "S", "T"), ENTB("h'", "n", m, "g")), ihh, wN)
            cg = p.st("!cong", [], "( ( x' ` %s ) = ( h' ` %s ) -> ( %s <-> %s ) )" % (K1, D_, GM("w'"), GH))
            gl = cl.st("mpbird", [ihw, cl.st("syl", [v1, cg], "( %s <-> %s )" % (GM("w'"), GH))], GM("w'"))
            case_l = p.st("ex", [gl], "( %s -> ( w' e. n -> %s ) )" % (c7.H, GM("w'")))
            return c7.st("mpjaod", [case_l, case_e, c7.st("syl", [wS, p.st("elsuci", [], "( w' e. suc n -> ( w' e. n \\/ w' = n ) )")], "( w' e. n \\/ w' = n )")], GM("w'"))
        GMm = lambda m: "E. g e. %s %s" % (XTl("E", m, "R", "S", "T"), ENTB("x'", "suc n", m, "g"))
        g6 = ral_intro(p, c6, "m", "w'", "suc n", GMm, pm)
        r5 = p.st("rexlimdva", [p.st("ex", [g6], "( %s -> ( x' e. { ( h' KCons y' ) } -> %s ) )" % (c5.H, G6))], "( %s -> ( %s -> %s ) )" % (c3.H, EY, G6))
        r3 = p.st("rexlimdva", [r5], "( %s -> ( E. h' e. %s %s -> %s ) )" % (c2.H, XN, EY, G6))
        return c2.st("mpd", [x2, r3], G6)
    gx = ral_intro(p, c, "x", "x'", XS, lambda x: ENTA(x, "suc n"), px)
    H0 = "( ( n e. _om /\\ %s ) /\\ %s )" % (PH("n"), TA)
    s1 = p.st("ex", [gx], "( %s -> %s )" % (H0, BOD("suc n")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s3 = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PH("N"))
    c = Ctx(p, KXTENT_H)
    a = c.st("mpd", [c.st("jca", [c.get(tstr(TAX)), c.get("E e. KEx")], TA), c.st("syl", [c.get("N e. _om"), fin], PH("N"))], BOD("N"))
    b = c.st("mpd", [c.get(KPS("E", "N")), a], "A. x e. %s %s" % (XTl("E", "N", "R", "S", "T"), ENTA("x", "N")))
    rsp_at(p, c, "x", "X", XTl("E", "N", "R", "S", "T"), lambda x: ENTA(x, "N"), b, c.get("X e. %s" % XTl("E", "N", "R", "S", "T")))
    p.done()



def gen_kel2o():
    p = P("kel2o", "The elements of a truth value are empty.")
    c = Ctx(p, ("A e. 2o", "B e. A"))
    a2 = c.st("eleqtrd", [c.get("A e. 2o"), c.st("a1i", [p.st("df2o3", [], "2o = { (/) , 1o }")], "2o = { (/) , 1o }")], "A e. { (/) , 1o }")
    d = c.st("syl", [a2, p.st("elpri", [], "( A e. { (/) , 1o } -> ( A = (/) \\/ A = 1o ) )")], "( A = (/) \\/ A = 1o )")
    c0 = Ctx(p, (c.t, "A = (/)"))
    b0 = c0.st("eleqtrd", [c0.get("B e. A"), c0.get("A = (/)")], "B e. (/)")
    g0 = c0.st("syl", [b0, p.st("pm2.21i", [p.st("noel", [], "-. B e. (/)")], "( B e. (/) -> B = (/) )")], "B = (/)")
    c1 = Ctx(p, (c.t, "A = 1o"))
    b1 = c1.st("eleqtrd", [c1.get("B e. A"), c1.get("A = 1o")], "B e. 1o")
    g1 = c1.st("sylib", [b1, p.st("el1o", [], "( B e. 1o <-> B = (/) )")], "B = (/)")
    c.st("mpjaod", [p.st("ex", [g0], "( %s -> ( A = (/) -> B = (/) ) )" % c.H), p.st("ex", [g1], "( %s -> ( A = 1o -> B = (/) ) )" % c.H), d], "B = (/)")
    p.done()


IF1 = "if ( ph , 1o , (/) )"


def gen_kif1o():
    p = P("kif1o", "A truth value chosen by a condition is at most ` 1o ` .")
    t = p.st("eqsstrd", [p.st("iftrue", [], "( ph -> %s = 1o )" % IF1), p.st("a1i", [p.st("ssid", [], "1o C_ 1o")], "( ph -> 1o C_ 1o )")], "( ph -> %s C_ 1o )" % IF1)
    f = p.st("eqsstrd", [p.st("iffalse", [], "( -. ph -> %s = (/) )" % IF1), p.st("a1i", [p.st("0ss", [], "(/) C_ 1o")], "( -. ph -> (/) C_ 1o )")], "( -. ph -> %s C_ 1o )" % IF1)
    p.st("pm2.61i", [t, f], "%s C_ 1o" % IF1)
    p.done()


def gen_kelif():
    p = P("kelif", "A truth value chosen by a condition is inhabited only if the condition holds.")
    e = p.st("eleq2d", [p.st("iffalse", [], "( -. ph -> %s = (/) )" % IF1)], "( -. ph -> ( (/) e. %s <-> (/) e. (/) ) )" % IF1)
    n = p.st("mtbird", [p.st("a1i", [p.st("noel", [], "-. (/) e. (/)")], "( -. ph -> -. (/) e. (/) )"), e], "( -. ph -> -. (/) e. %s )" % IF1)
    p.st("con4i", [n], "( (/) e. %s -> ph )" % IF1)
    p.done()


# ------------------------------------------------------------------ one field of the single constructor
from k16b import Cs, Fs, Pp, Qq, Mm, As, NN, HD_t, GC, GCo, Bs
from k15b import R0
from k15c import PARt
from k14b import kxtcmp_inst
from k16d import kxtdm_inst, kps_le_n, xtshr_g
import k21a as K21A
del kh.L[:]
K21A_KPARXT_H = ((("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), (("E e. KEx", KPS("E", "( N +o K )")), ("N e. _om", "K e. _om"))), "X e. %s" % XTl("E", "( N +o K )", "R", "S", "T"))
Cs0, Fs0 = Cs("(/)"), Fs("(/)")
NPk = lambda k: "( %s +o %s )" % (Pp, k)
E0 = BD(Cs0, Pp)
BJ0 = BD(Cs0, NPk(Fs0))
RPz = PARt("z", Qq)
XTs = lambda e, n, r: XTl(e, n, r, "S", "T")
Z0L = "<. (/) , (/) >."
JF0 = lambda m: K21A.JF("(/)", m, Z0L)
IDX = lambda q: "A. i e. %s ( ( KI ` ( %s KAg i ) ) ` <. S , <. %s , T >. >. ) = ( z ` i )" % (Qq, BJ0, q)
CRm = lambda m: "( %s e. ( KDer ` F ) \\/ E. i e. %s ( %s KAg i ) = <. (/) , ( KSb ` <. %s , suc %s >. ) >. )" % (JF0(m), Qq, BJ0, Fs0, m)
UNIF0 = "A. k e. %s %s = %s" % (Pp, DM(Cs0, "k"), DM(As, "k"))
MX = "( KSb ` <. %s , suc x >. )" % Fs0
KH1_H = (("T KMod F", "S e. %s" % D1),
         (("%s e. KEx" % Cs0, "%s e. _om" % Fs0, KPS(Cs0, NPk(Fs0))), ("%s e. _om" % Pp, "%s e. _om" % Qq), ("%s e. KEx" % As, KPS(As, NN), UNIF0)),
         (("z e. %s" % XTs(As, NN, R0), "Q e. %s" % XTs(E0, Fs0, RPz), "V e. %s" % XTs(E0, Fs0, RPz)), (IDX("Q"), IDX("V")), ("x e. %s" % Fs0, CRm(MX))))
KH1 = "( Q ` x ) = ( V ` x )"


def xtcmp(p, c, E, El, R, Rl, N, Nl, K, Kl, kpslab, sl, tl):
    """( H -> XT(E, ( N +o K ), R) = U_ g e. XT(E, N, R) XT(KBd(E,N), K, g) ), level valuation S, constants T"""
    Y = lambda e, g: XTl(BD(e, N), K, g, "S", "T")
    concl = lambda e, r: "%s = U_ g e. %s %s" % (XTl(e, "( %s +o %s )" % (N, K), r, "S", "T"), XTl(e, N, r, "S", "T"), Y(e, "g"))
    body = lambda e, r: "( %s -> %s )" % (KPS(e, N), concl(e, r))
    CT = "( ( S e. %s /\\ T e. %s ) /\\ %s e. _om )" % (D1, D3, K)
    k = p.st("kxtcmp", [], "( %s e. _om -> ( %s -> A. a e. KEx A. b e. %s %s ) )" % (N, CT, D2, body("a", "b")))
    ctx = c.st("jca", [c.st("jca", [sl, tl], "( S e. %s /\\ T e. %s )" % (D1, D3)), Kl], CT)
    allr = c.st("sylc", [Nl, ctx, k], "A. a e. KEx A. b e. %s %s" % (D2, body("a", "b")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (E, body("a", "b"), body(E, "b"))), p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (R, body(E, "b"), body(E, R)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. a e. KEx A. b e. %s %s -> %s ) )" % (E, R, D2, D2, body("a", "b"), body(E, R)))
    b = c.st("sylc", [c.st("jca", [El, Rl], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2)), allr, r2s], body(E, R))
    return c.st("mpd", [kpslab, b], concl(E, R))


def gen_khle1():
    p = P("khle1", "Two valuations through the fields of the single constructor of a large-eliminating Prop, both meeting the index condition, agree at a field that is a proof or that is an index.")
    c = Ctx(p, KH1_H)
    g = c.get
    sS, cK, fF, kpC, sP, sQ, sA, kpA = g("S e. %s" % D1), g("%s e. KEx" % Cs0), g("%s e. _om" % Fs0), g(KPS(Cs0, NPk(Fs0))), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. KEx" % As), g(KPS(As, NN))
    tD = c.st("syl", [g("T KMod F"), p.st("kmodd3", [], "( T KMod F -> T e. %s )" % D3)], "T e. %s" % D3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    xF = g("x e. %s" % Fs0)
    sb = c.st("syl2anc", [fF, xF, p.st("ksbre", [], "( ( %s e. _om /\\ x e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = x ) )" % (Fs0, Fs0, MX, Fs0, Fs0, MX))],
              "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = x )" % (MX, Fs0, Fs0, MX))
    mF, mb = c.st("simpld", [sb], "%s e. %s" % (MX, Fs0)), c.st("simprd", [sb], "( KSb ` <. %s , suc %s >. ) = x" % (Fs0, MX))
    mo = c.st("syl2anc", [mF, fF, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (MX, Fs0, Fs0, MX))], "%s e. _om" % MX)
    pF = c.st("syl2anc", [sP, fF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs0, Pp, NPk(Fs0)))], "%s C_ %s" % (Pp, NPk(Fs0)))
    kpCP = kps_le_n(p, c, Cs0, Pp, NPk(Fs0), None, None, pF, kpC)
    e0K = c.st("syl3anc", [cK, sP, kpCP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs0, Pp, KPS(Cs0, Pp), E0))], "%s e. KEx" % E0)
    hb = "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) )" % (Cs0, KPS(Cs0, NPk(Fs0)), Pp, Fs0)
    kpE = c.st("syl", [c.st("jca", [c.st("jca", [cK, kpC], "( %s e. KEx /\\ %s )" % (Cs0, KPS(Cs0, NPk(Fs0)))), c.st("jca", [sP, fF], "( %s e. _om /\\ %s e. _om )" % (Pp, Fs0))], hb),
                       p.st("kpsbd", [], "( %s -> %s )" % (hb, KPS(E0, Fs0)))], KPS(E0, Fs0))
    zX = g("z e. %s" % XTs(As, NN, R0))
    zD = c.st("simpld", [xtshr_g(p, c, As, sA, NN, c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN), kpA, R0, r0, "z", zX, "S", sS, "T", tD)], "z e. %s" % D2)
    rD = c.st("syl2anc", [zD, sQ, p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, Qq, RPz, D2))], "%s e. %s" % (RPz, D2))
    vD = lambda Vv: c.st("simpld", [xtshr_g(p, c, E0, e0K, Fs0, fF, kpE, RPz, rD, Vv, g("%s e. %s" % (Vv, XTs(E0, Fs0, RPz))), "S", sS, "T", tD)], "%s e. %s" % (Vv, D2))
    qD, wD = vD("Q"), vD("V")
    CR = g(CRm(MX))
    EXI = lambda kk: "E. i e. %s ( %s KAg i ) = <. (/) , %s >." % (Qq, BJ0, kk)
    KSM = "( KSb ` <. %s , suc %s >. )" % (Fs0, MX)
    # an index: the value is the index's
    cd = Ctx(p, (c.t, EXI(KSM)))
    chd = [c.H, cd.H]
    Ld = lambda lab, st: up(p, lab, st, chd)
    e1 = cd.st("mpbid", [cd.get(EXI(KSM)), cd.st("syl", [Ld(mb, "%s = x" % KSM), p.st("!cong", [], "( %s = x -> ( %s <-> %s ) )" % (KSM, EXI(KSM), EXI("x")))], "( %s <-> %s )" % (EXI(KSM), EXI("x")))], EXI("x"))
    ET = lambda t: "( %s KAg %s ) = <. (/) , x >." % (BJ0, t)
    e2 = cd.st("sylib", [e1, p.st("cbvrexvw", [p.st("!cong", [], "( i = t' -> ( %s <-> %s ) )" % (ET("i"), ET("t'")))], "( %s <-> E. t' e. %s %s )" % (EXI("x"), Qq, ET("t'")))], "E. t' e. %s %s" % (Qq, ET("t'")))
    ct = Ctx(p, (cd.t, "t' e. %s" % Qq))
    ce = Ctx(p, (ct.t, ET("t'")))
    che = chd + [ct.H, ce.H]

    def at_idx(Vv, vDl):
        IX = lambda i: "( ( KI ` ( %s KAg %s ) ) ` <. S , <. %s , T >. >. ) = ( z ` %s )" % (BJ0, i, Vv, i)
        ix = rsp_at(p, ce, "i", "t'", Qq, IX, up(p, g(IDX(Vv)), IDX(Vv), che), ce.get("t' e. %s" % Qq))
        ix2, st2 = rw(p, ce, ix, IX("t'"), ce.get(ET("t'")), "( %s KAg t' )" % BJ0, "<. (/) , x >.")
        kb = ce.st("syl3anc", [up(p, sS, "S e. %s" % D1, che), up(p, vDl, "%s e. %s" % (Vv, D2), che), up(p, tD, "T e. %s" % D3, che),
                               p.st("kibt", [p.st("vex", [], "x e. _V")], "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) -> ( ( KI ` <. (/) , x >. ) ` <. S , <. %s , T >. >. ) = ( %s ` x ) )" % (D1, Vv, D2, D3, Vv, Vv))],
                   "( ( KI ` <. (/) , x >. ) ` <. S , <. %s , T >. >. ) = ( %s ` x )" % (Vv, Vv))
        return ce.st("eqtr3d", [kb, ix2], "( %s ` x ) = ( z ` t' )" % Vv)
    gd = ce.st("eqtr4d", [at_idx("Q", qD), at_idx("V", wD)], KH1)
    rd = p.st("rexlimdva", [p.st("ex", [gd], "( %s -> ( %s -> %s ) )" % (ct.H, ET("t'"), KH1))], "( %s -> ( E. t' e. %s %s -> %s ) )" % (cd.H, Qq, ET("t'"), KH1))
    case_d = p.st("ex", [cd.st("mpd", [e2, rd], KH1)], "( %s -> ( %s -> %s ) )" % (c.H, EXI(KSM), KH1))
    # a proof: the value is empty
    cp = Ctx(p, (c.t, "%s e. ( KDer ` F )" % JF0(MX)))
    chp = [c.H, cp.H]
    Lp = lambda lab, st: up(p, lab, st, chp)
    kpAP = kps_le_n(p, cp, As, Pp, NN, None, None, cp.st("syl2anc", [Lp(sP, "%s e. _om" % Pp), Lp(sQ, "%s e. _om" % Qq), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN)), Lp(kpA, KPS(As, NN)))
    HP = tinst(K21A_KPARXT_H, {"E": As, "N": Pp, "K": Qq, "R": R0, "X": "z"})
    rA = apply(p, cp, "kparxt", HP, "%s e. %s" % (RPz, XTs(As, Pp, R0)), {"%s e. %s" % (R0, D2): Lp(r0, "%s e. %s" % (R0, D2)), "T e. %s" % D3: Lp(tD, "T e. %s" % D3)})
    xq = kxtdm_inst(p, cp, Cs0, Lp(cK, "%s e. KEx" % Cs0), As, Lp(sA, "%s e. KEx" % As), Pp, Lp(sP, "%s e. _om" % Pp), Lp(kpCP, KPS(Cs0, Pp)), kpAP, cp.get(UNIF0), R0, Lp(r0, "%s e. %s" % (R0, D2)), s="S", sl=Lp(sS, "S e. %s" % D1), t="T", tl=Lp(tD, "T e. %s" % D3))
    rC = cp.st("eleqtrrd", [rA, xq], "%s e. %s" % (RPz, XTs(Cs0, Pp, R0)))
    mo_p, mF_p, fF_p = Lp(mo, "%s e. _om" % MX), Lp(mF, "%s e. %s" % (MX, Fs0)), Lp(fF, "%s e. _om" % Fs0)
    NM_ = NPk(MX)
    nm = cp.st("syl2anc", [Lp(sP, "%s e. _om" % Pp), mo_p, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, MX, NM_))], "%s e. _om" % NM_)
    mss = cp.st("syl2anc", [cp.st("syl", [fF_p, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (Fs0, Fs0))], "Ord %s" % Fs0), mF_p, p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (Fs0, MX, Fs0, MX, Fs0))], "%s C_ %s" % (MX, Fs0))
    nss = cp.st("mpbid", [mss, cp.st("syl3anc", [mo_p, fF_p, Lp(sP, "%s e. _om" % Pp), p.st("nnaword", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s C_ %s <-> %s C_ %s ) )" % (MX, Fs0, Pp, MX, Fs0, NM_, NPk(Fs0)))],
                                     "( %s C_ %s <-> %s C_ %s )" % (MX, Fs0, NM_, NPk(Fs0)))], "%s C_ %s" % (NM_, NPk(Fs0)))
    kpCM = kps_le_n(p, cp, Cs0, NM_, NPk(Fs0), None, None, nss, Lp(kpC, KPS(Cs0, NPk(Fs0))))
    cmp = xtcmp(p, cp, Cs0, Lp(cK, "%s e. KEx" % Cs0), R0, Lp(r0, "%s e. %s" % (R0, D2)), Pp, Lp(sP, "%s e. _om" % Pp), MX, mo_p, Lp(kpCP, KPS(Cs0, Pp)), Lp(sS, "S e. %s" % D1), Lp(tD, "T e. %s" % D3))
    YY = lambda gg: XTs(E0, MX, gg)
    IUU = "U_ g e. %s %s" % (XTs(Cs0, Pp, R0), YY("g"))
    ssi = cp.st("syl", [rC, p.st("ssiun2s", [p.st("!cong", [], "( g = %s -> %s = %s )" % (RPz, YY("g"), YY(RPz)))], "( %s e. %s -> %s C_ %s )" % (RPz, XTs(Cs0, Pp, R0), YY(RPz), IUU))], "%s C_ %s" % (YY(RPz), IUU))
    sub = cp.st("sseqtrrd", [ssi, cmp], "%s C_ %s" % (YY(RPz), XTs(Cs0, NM_, R0)))
    DMx = DM(Cs0, NM_)
    SRT = "<. 1o , %s >." % Z0L
    HD = tinst(K21A.KDERXT_H, {"E": Cs0, "N": NM_, "X": DMx, "A": SRT, "S": "S", "R": R0})
    assert HD[1][0] == "%s e. ( KDer ` F )" % JF0(MX)
    kdx = apply(p, cp, "kderxt", HD, "A. q e. %s %s e. %s" % (XTs(Cs0, NM_, R0), K21A.KIv(DMx, "S", "q", "T"), K21A.KIv(SRT, "S", "q", "T")),
                {"%s e. KEx" % Cs0: Lp(cK, "%s e. KEx" % Cs0), "%s e. _om" % NM_: nm, KPS(Cs0, NM_): kpCM, "%s e. _V" % DMx: cp.st("a1i", [p.st("fvex", [], "%s e. _V" % DMx)], "%s e. _V" % DMx),
                 "%s e. _V" % SRT: cp.st("a1i", [p.st("opex", [], "%s e. _V" % SRT)], "%s e. _V" % SRT), "%s e. %s" % (R0, D2): Lp(r0, "%s e. %s" % (R0, D2))})
    hb2 = "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) )" % (Cs0, KPS(Cs0, Pp), Pp, MX)
    bc = cp.st("syl", [cp.st("jca", [cp.st("jca", [Lp(cK, "%s e. KEx" % Cs0), Lp(kpCP, KPS(Cs0, Pp))], "( %s e. KEx /\\ %s )" % (Cs0, KPS(Cs0, Pp))), cp.st("jca", [Lp(sP, "%s e. _om" % Pp), mo_p], "( %s e. _om /\\ %s e. _om )" % (Pp, MX))], hb2),
                       p.st("kbdcmp", [], "( %s -> %s = %s )" % (hb2, BD(E0, MX), BD(Cs0, NM_)))], "%s = %s" % (BD(E0, MX), BD(Cs0, NM_)))
    dq = cp.st("fveq2d", [cp.st("fveq2d", [bc], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(E0, MX), BD(Cs0, NM_)))], "%s = %s" % (DM(E0, MX), DMx))

    def prf_zero(Vv):
        ENT = lambda gg: "( %s ` %s ) e. %s" % (Vv, KSM, K21A.KIv(DM(E0, MX), "S", gg, "T"))
        HX = tinst(KXTENT_H, {"E": E0, "N": Fs0, "R": RPz, "X": Vv})
        ea = apply(p, cp, "kxtent", HX, tsub(ENTA(Vv, Fs0), {"E": E0, "R": RPz}),
                   {"%s e. %s" % (RPz, D2): Lp(rD, "%s e. %s" % (RPz, D2)), "T e. %s" % D3: Lp(tD, "T e. %s" % D3), "%s e. KEx" % E0: Lp(e0K, "%s e. KEx" % E0), KPS(E0, Fs0): Lp(kpE, KPS(E0, Fs0))})
        em = rsp_at(p, cp, "m", MX, Fs0, lambda m: tsub("E. g e. %s %s" % (XTl("E", m, "R", "S", "T"), ENTB(Vv, Fs0, m, "g")), {"E": E0, "R": RPz}), ea, mF_p)
        EV = lambda kk: "E. g e. %s ( %s ` %s ) e. %s" % (YY(RPz), Vv, kk, K21A.KIv(DM(E0, MX), "S", "g", "T"))
        assert tsub("E. g e. %s %s" % (XTl("E", MX, "R", "S", "T"), ENTB(Vv, Fs0, MX, "g")), {"E": E0, "R": RPz}) == EV(KSM)
        em2 = cp.st("mpbid", [em, cp.st("syl", [Lp(mb, "%s = x" % KSM), p.st("!cong", [], "( %s = x -> ( %s <-> %s ) )" % (KSM, EV(KSM), EV("x")))], "( %s <-> %s )" % (EV(KSM), EV("x")))], EV("x"))
        cg = Ctx(p, (cp.t, "g e. %s" % YY(RPz)))
        cv = Ctx(p, (cg.t, "( %s ` x ) e. %s" % (Vv, K21A.KIv(DM(E0, MX), "S", "g", "T"))))
        chv = [cp.H, cg.H, cv.H]
        Lv = lambda lab, st: up(p, lab, st, chv)
        gC = cv.st("sseldd", [Lv(sub, "%s C_ %s" % (YY(RPz), XTs(Cs0, NM_, R0))), cv.get("g e. %s" % YY(RPz))], "g e. %s" % XTs(Cs0, NM_, R0))
        k1 = rsp_at(p, cv, "q", "g", XTs(Cs0, NM_, R0), lambda q: "%s e. %s" % (K21A.KIv(DMx, "S", q, "T"), K21A.KIv(SRT, "S", q, "T")), Lv(kdx, "A. q e. %s %s e. %s" % (XTs(Cs0, NM_, R0), K21A.KIv(DMx, "S", "q", "T"), K21A.KIv(SRT, "S", "q", "T"))), gC)
        gD = cv.st("simpld", [xtshr_g(p, cv, Cs0, up(p, cK, "%s e. KEx" % Cs0, [c.H] + chv), NM_, Lv(nm, "%s e. _om" % NM_), Lv(kpCM, KPS(Cs0, NM_)), R0, up(p, r0, "%s e. %s" % (R0, D2), [c.H] + chv), "g", gC, "S", up(p, sS, "S e. %s" % D1, [c.H] + chv), "T", up(p, tD, "T e. %s" % D3, [c.H] + chv))], "g e. %s" % D2)
        s3 = cv.st("3jca", [up(p, sS, "S e. %s" % D1, [c.H] + chv), gD, up(p, tD, "T e. %s" % D3, [c.H] + chv)], "( S e. %s /\\ g e. %s /\\ T e. %s )" % (D1, D2, D3))
        ks = cv.st("syl", [s3, p.st("kist", [p.st("opex", [], "%s e. _V" % Z0L)], "( ( S e. %s /\\ g e. %s /\\ T e. %s ) -> %s = ( LSort ` ( ( KEv ` %s ) ` S ) ) )" % (D1, D2, D3, K21A.KIv(SRT, "S", "g", "T"), Z0L))],
                   "%s = ( LSort ` ( ( KEv ` %s ) ` S ) )" % (K21A.KIv(SRT, "S", "g", "T"), Z0L))
        ev = cv.st("syl", [up(p, sS, "S e. %s" % D1, [c.H] + chv), p.st("kev0v", [], "( S e. %s -> ( ( KEv ` %s ) ` S ) = (/) )" % (D1, Z0L))], "( ( KEv ` %s ) ` S ) = (/)" % Z0L)
        l2 = cv.st("eqtrd", [cv.st("eqtrd", [ks, cv.st("fveq2d", [ev], "( LSort ` ( ( KEv ` %s ) ` S ) ) = ( LSort ` (/) )" % Z0L)], "%s = ( LSort ` (/) )" % K21A.KIv(SRT, "S", "g", "T")),
                             cv.st("a1i", [p.st("lsort0", [], "( LSort ` (/) ) = 2o")], "( LSort ` (/) ) = 2o")], "%s = 2o" % K21A.KIv(SRT, "S", "g", "T"))
        i2 = cv.st("eleqtrd", [k1, l2], "%s e. 2o" % K21A.KIv(DMx, "S", "g", "T"))
        vx, _ = rw(p, cv, cv.get("( %s ` x ) e. %s" % (Vv, K21A.KIv(DM(E0, MX), "S", "g", "T"))), "( %s ` x ) e. %s" % (Vv, K21A.KIv(DM(E0, MX), "S", "g", "T")), Lv(dq, "%s = %s" % (DM(E0, MX), DMx)), DM(E0, MX), DMx)
        z_ = cv.st("syl2anc", [i2, vx, p.st("kel2o", [], "( ( %s e. 2o /\\ ( %s ` x ) e. %s ) -> ( %s ` x ) = (/) )" % (K21A.KIv(DMx, "S", "g", "T"), Vv, K21A.KIv(DMx, "S", "g", "T"), Vv))], "( %s ` x ) = (/)" % Vv)
        r = p.st("rexlimdva", [p.st("ex", [z_], "( %s -> ( ( %s ` x ) e. %s -> ( %s ` x ) = (/) ) )" % (cg.H, Vv, K21A.KIv(DM(E0, MX), "S", "g", "T"), Vv))], "( %s -> ( %s -> ( %s ` x ) = (/) ) )" % (cp.H, EV("x"), Vv))
        return cp.st("mpd", [em2, r], "( %s ` x ) = (/)" % Vv)
    gp = cp.st("eqtr4d", [prf_zero("Q"), prf_zero("V")], KH1)
    case_p = p.st("ex", [gp], "( %s -> ( %s e. ( KDer ` F ) -> %s ) )" % (c.H, JF0(MX), KH1))
    c.st("mpjaod", [case_p, case_d, CR], KH1)
    p.done()



# ------------------------------------------------------------------ large elimination from a Prop
from k15b import FSbody, FS
from k15c import lw1o
import k20c as K20
from k20c import CV
del kh.L[:]
FL = "( 1st ` ( 2nd ` ( 2nd ` D ) ) )"
EVu = K21A.EVu
CRALL = "( %s C_ 1o /\\ A. m e. %s %s )" % (Mm, Fs0, CRm("m"))
LEC = "( -. %s = (/) -> ( A. s e. %s %s =/= (/) \\/ %s ) )" % (FL, D1, EVu("s"), CRALL)
KHLE_H = (("T KMod F", "S e. %s" % D1), (HD_t[0], GC, K20.UNIFd), LEC)
KFZ = FS("D", "S", "T", "z")
LAM = FSbody("D", "S", "T", "z")
_pre = "LamL o e. %s " % Mm
assert LAM.startswith(_pre)
Bo = lambda o: tsub(LAM[len(_pre):], {"o": o})
B0 = Bo("(/)")
FI0 = "( h e. %s |-> if ( %s , 1o , (/) ) )" % (D2, IDX("h"))
assert B0 == "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (E0, Fs0, FI0, RPz), B0
XQ = XTs(E0, Fs0, RPz)
KHLE = "( ( %s = (/) /\\ -. %s = (/) ) -> A. z e. %s A. a e. %s A. b e. %s a = b )" % (EVu("S"), FL, XTs(As, NN, R0), KFZ, KFZ)
A1 = lambda x: "E. q' e. %s ( %s = <. (/) , ( q' KTu %s ) >. /\\ %s )" % (XQ, x, Fs0, IDX("q'"))


def gen_khle():
    p = P("khle", "When large elimination from a Prop meets Lean's condition, at most one tuple of fields matches each index valuation.")
    c = Ctx(p, KHLE_H)
    c1 = Ctx(p, (c.t, "( %s = (/) /\\ -. %s = (/) )" % (EVu("S"), FL)))
    ch1 = [c.H, c1.H]
    ev0 = c1.st("simpld", [c1.get("( %s = (/) /\\ -. %s = (/) )" % (EVu("S"), FL))], "%s = (/)" % EVu("S"))
    dis = c1.st("mpd", [c1.st("simprd", [c1.get("( %s = (/) /\\ -. %s = (/) )" % (EVu("S"), FL))], "-. %s = (/)" % FL), c1.get(LEC)], "( A. s e. %s %s =/= (/) \\/ %s )" % (D1, EVu("s"), CRALL))
    GOAL = "A. z e. %s A. a e. %s A. b e. %s a = b" % (XTs(As, NN, R0), KFZ, KFZ)
    # the level never vanishes: impossible here
    ca = Ctx(p, (c1.t, "A. s e. %s %s =/= (/)" % (D1, EVu("s"))))
    nz = rsp_at(p, ca, "s", "S", D1, lambda s_: "%s =/= (/)" % EVu(s_), ca.get("A. s e. %s %s =/= (/)" % (D1, EVu("s"))), ca.get("S e. %s" % D1))
    gA = ca.st("pm2.21dd", [up(p, ev0, "%s = (/)" % EVu("S"), [c1.H, ca.H]), ca.st("neneqd", [nz], "-. %s = (/)" % EVu("S"))], GOAL)
    case_a = p.st("ex", [gA], "( %s -> ( A. s e. %s %s =/= (/) -> %s ) )" % (c1.H, D1, EVu("s"), GOAL))
    # Lean's condition
    cb = Ctx(p, (c1.t, CRALL))
    chb = ch1 + [cb.H]
    mm1 = cb.st("simpld", [cb.get(CRALL)], "%s C_ 1o" % Mm)
    cra = cb.st("simprd", [cb.get(CRALL)], "A. m e. %s %s" % (Fs0, CRm("m")))
    g = cb.get
    tD = cb.st("syl", [g("T KMod F"), p.st("kmodd3", [], "( T KMod F -> T e. %s )" % D3)], "T e. %s" % D3)
    sS, sD = g("S e. %s" % D1), g("D e. _V")

    def pz(cz):
        chz = chb + [cz.H]
        Lz = lambda lab, st: up(p, lab, st, [cb.H, cz.H])
        zX = cz.get("z e. %s" % XTs(As, NN, R0))
        kf = cz.st("syl2anc", [cz.st("jca", [cz.get("D e. _V"), cz.st("elexd", [cz.get("S e. %s" % D1)], "S e. _V")], "( D e. _V /\\ S e. _V )"),
                               cz.st("jca", [cz.st("elexd", [Lz(tD, "T e. %s" % D3)], "T e. _V"), cz.st("a1i", [p.st("vex", [], "z e. _V")], "z e. _V")], "( T e. _V /\\ z e. _V )"),
                               p.st("kfsval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ z e. _V ) ) -> %s = %s )" % (KFZ, LAM))], "%s = %s" % (KFZ, LAM))
        IU = "U_ o e. %s ( { o } X. %s )" % (Mm, Bo("o"))
        dl = p.st("df-laml", [], "%s = %s" % (LAM, IU))
        kfi = cz.st("eqtrd", [kf, cz.st("a1i", [dl], "%s = %s" % (LAM, IU))], "%s = %s" % (KFZ, IU))
        R1 = lambda x: "( (/) e. %s /\\ %s e. ( { (/) } X. %s ) )" % (Mm, x, B0)

        def rone(cc, x, ch):
            """( cc.H -> R1(x) ) from x e. KFZ in cc"""
            xi = cc.st("eleqtrd", [cc.get("%s e. %s" % (x, KFZ)), up(p, kfi, "%s = %s" % (KFZ, IU), ch[3:])], "%s e. %s" % (x, IU))
            XB = lambda o: "%s e. ( { %s } X. %s )" % (x, o, Bo(o))
            e1 = cc.st("sylib", [xi, p.st("eliun", [], "( %s e. %s <-> E. o e. %s %s )" % (x, IU, Mm, XB("o")))], "E. o e. %s %s" % (Mm, XB("o")))
            e2 = cc.st("sylib", [e1, p.st("cbvrexvw", [p.st("!cong", [], "( o = d' -> ( %s <-> %s ) )" % (XB("o"), XB("d'")))], "( E. o e. %s %s <-> E. d' e. %s %s )" % (Mm, XB("o"), Mm, XB("d'")))], "E. d' e. %s %s" % (Mm, XB("d'")))
            cd = Ctx(p, (cc.t, "d' e. %s" % Mm))
            cdx = Ctx(p, (cd.t, XB("d'")))
            chx = ch + [cd.H, cdx.H]
            dM = cdx.get("d' e. %s" % Mm)
            d1 = cdx.st("sseldd", [up(p, mm1, "%s C_ 1o" % Mm, ch[2:] + [cd.H, cdx.H]), dM], "d' e. 1o")
            d0 = cdx.st("sylib", [d1, p.st("el1o", [], "( d' e. 1o <-> d' = (/) )")], "d' = (/)")
            zM = cdx.st("eqeltrrd", [d0, dM], "(/) e. %s" % Mm)
            x0 = cdx.st("mpbid", [cdx.get(XB("d'")), cdx.st("syl", [d0, p.st("!cong", [], "( d' = (/) -> ( %s <-> %s ) )" % (XB("d'"), XB("(/)")))], "( %s <-> %s )" % (XB("d'"), XB("(/)")))], XB("(/)"))
            r = cdx.st("jca", [zM, x0], R1(x))
            rx = p.st("rexlimdva", [p.st("ex", [r], "( %s -> ( %s -> %s ) )" % (cd.H, XB("d'"), R1(x)))], "( %s -> ( E. d' e. %s %s -> %s ) )" % (cc.H, Mm, XB("d'"), R1(x)))
            return cc.st("mpd", [e2, rx], R1(x))

        def pa(ca_):
            def pb(cab):
                chab = chz + [ca_.H, cab.H]
                Lab = lambda lab, st: up(p, lab, st, [cz.H, ca_.H, cab.H])
                Lb = lambda lab, st: up(p, lab, st, [cb.H, cz.H, ca_.H, cab.H])
                ra = rone(cab, "a", chab)
                rb = rone(cab, "b", chab)
                zM = cab.st("simpld", [ra], "(/) e. %s" % Mm)
                gc0 = rsp_at(p, cab, "j'", "(/)", Mm, GCo, cab.get(GC), zM)
                G2 = "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (K20.Ks("(/)"), KPS(Cs0, NPk(Fs0)), Qq, Bs("(/)"))
                g1 = cab.st("simpld", [gc0], "( %s e. KEx /\\ %s e. _om )" % (Cs0, Fs0))
                cK, fF = cab.st("simpld", [g1], "%s e. KEx" % Cs0), cab.st("simprd", [g1], "%s e. _om" % Fs0)
                kpC = cab.st("simp2d", [cab.st("simprd", [gc0], G2)], KPS(Cs0, NPk(Fs0)))
                un0 = rsp_at(p, cab, "j", "(/)", Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), cab.get(K20.UNIFd), zM)
                sP, sQ, sA, kpA = cab.get("%s e. _om" % Pp), cab.get("%s e. _om" % Qq), cab.get("%s e. KEx" % As), cab.get(KPS(As, NN))
                sS2, tD2 = cab.get("S e. %s" % D1), Lb(tD, "T e. %s" % D3)
                r0 = cab.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
                nn = cab.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
                zD = cab.st("simpld", [xtshr_g(p, cab, As, sA, NN, nn, kpA, R0, r0, "z", cab.get("z e. %s" % XTs(As, NN, R0)), "S", sS2, "T", tD2)], "z e. %s" % D2)
                rD = cab.st("syl2anc", [zD, sQ, p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, Qq, RPz, D2))], "%s e. %s" % (RPz, D2))
                pF = cab.st("syl2anc", [sP, fF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs0, Pp, NPk(Fs0)))], "%s C_ %s" % (Pp, NPk(Fs0)))
                kpCP = kps_le_n(p, cab, Cs0, Pp, NPk(Fs0), None, None, pF, kpC)
                e0K = cab.st("syl3anc", [cK, sP, kpCP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs0, Pp, KPS(Cs0, Pp), E0))], "%s e. KEx" % E0)
                hb = "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) )" % (Cs0, KPS(Cs0, NPk(Fs0)), Pp, Fs0)
                kpE = cab.st("syl", [cab.st("jca", [cab.st("jca", [cK, kpC], "( %s e. KEx /\\ %s )" % (Cs0, KPS(Cs0, NPk(Fs0)))), cab.st("jca", [sP, fF], "( %s e. _om /\\ %s e. _om )" % (Pp, Fs0))], hb),
                                      p.st("kpsbd", [], "( %s -> %s )" % (hb, KPS(E0, Fs0)))], KPS(E0, Fs0))
                # the index condition as a family of truth values
                IFh = lambda h: "if ( %s , 1o , (/) )" % IDX(h)
                lwi = p.st("mp2an", [lw1o(p), p.st("lw0", [], "(/) e. LW"), p.st("ifcl", [], "( ( 1o e. LW /\\ (/) e. LW ) -> %s e. LW )" % IFh("h"))], "%s e. LW" % IFh("h"))
                fm = p.st("mpbi", [p.st("rgenw", [lwi], "A. h e. %s %s e. LW" % (D2, IFh("h"))), p.st("fmpt", [p.st("eqid", [], "%s = %s" % (FI0, FI0))], "( A. h e. %s %s e. LW <-> %s : %s --> LW )" % (D2, IFh("h"), FI0, D2))],
                          "%s : %s --> LW" % (FI0, D2))
                fiM = p.st("mpbir", [fm, p.st("elmap", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2)], "( %s e. ( LW ^m %s ) <-> %s : %s --> LW )" % (FI0, D2, FI0, D2))], "%s e. ( LW ^m %s )" % (FI0, D2))
                fvq = lambda q: p.st("fvmpt", [p.st("!cong", [], "( h = %s -> %s = %s )" % (q, IFh("h"), IFh(q))), p.st("eqid", [], "%s = %s" % (FI0, FI0)), p.st("ifex", [p.st("1oex", [], "1o e. _V"), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % IFh(q))],
                                     "( %s e. %s -> ( %s ` %s ) = %s )" % (q, D2, FI0, q, IFh(q)))

                def pss(c2):
                    e = c2.st("syl", [c2.get("q' e. %s" % D2), fvq("q'")], "( %s ` q' ) = %s" % (FI0, IFh("q'")))
                    return c2.st("eqsstrd", [e, c2.st("a1i", [p.st("kif1o", [], "%s C_ 1o" % IFh("q'"))], "%s C_ 1o" % IFh("q'"))], "( %s ` q' ) C_ 1o" % FI0)
                fss = ral_intro(p, cab, "q'", "q'", D2, lambda q: "( %s ` %s ) C_ 1o" % (FI0, q), pss)
                KC = lambda e, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (e, Fs0, FI0, r)
                CIb = lambda e, r: "( %s -> A. x' e. %s E. q' e. %s ( x' = ( q' KTu %s ) /\\ (/) e. ( %s ` q' ) ) )" % (KPS(e, Fs0), KC(e, r), XTs(e, Fs0, r), Fs0, FI0)
                CT = "( ( S e. %s /\\ T e. %s ) /\\ ( %s e. ( LW ^m %s ) /\\ A. q' e. %s ( %s ` q' ) C_ 1o ) )" % (D1, D3, FI0, D2, D2, FI0)
                ki = p.st("kcuinv", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (Fs0, CT, D2, CIb("e", "r")))
                ct = cab.st("jca", [cab.st("jca", [sS2, tD2], "( S e. %s /\\ T e. %s )" % (D1, D3)), cab.st("jca", [cab.st("a1i", [fiM], "%s e. ( LW ^m %s )" % (FI0, D2)), fss], "( %s e. ( LW ^m %s ) /\\ A. q' e. %s ( %s ` q' ) C_ 1o )" % (FI0, D2, D2, FI0))], CT)
                al = cab.st("sylc", [fF, ct, ki], "A. e e. KEx A. r e. %s %s" % (D2, CIb("e", "r")))
                r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (E0, CIb("e", "r"), CIb(E0, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (RPz, CIb(E0, "r"), CIb(E0, RPz)))],
                          "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (E0, RPz, D2, D2, CIb("e", "r"), CIb(E0, RPz)))
                ci = cab.st("sylc", [cab.st("jca", [e0K, rD], "( %s e. KEx /\\ %s e. %s )" % (E0, RPz, D2)), al, r2], CIb(E0, RPz))
                assert KC(E0, RPz) == B0
                KCI = "A. x' e. %s E. q' e. %s ( x' = ( q' KTu %s ) /\\ (/) e. ( %s ` q' ) )" % (B0, XQ, Fs0, FI0)
                kci = cab.st("mpd", [kpE, ci], KCI)

                def a1(x, rx):
                    x0 = cab.st("simprd", [rx], "%s e. ( { (/) } X. %s )" % (x, B0))
                    es = cab.st("sylib", [x0, p.st("ax-mp", [p.st("0ex", [], "(/) e. _V"), p.st("elsnxp", [], "( (/) e. _V -> ( %s e. ( { (/) } X. %s ) <-> E. f' e. %s %s = <. (/) , f' >. ) )" % (x, B0, B0, x))],
                                                       "( %s e. ( { (/) } X. %s ) <-> E. f' e. %s %s = <. (/) , f' >. )" % (x, B0, B0, x))], "E. f' e. %s %s = <. (/) , f' >." % (B0, x))
                    cy = Ctx(p, (cab.t, "f' e. %s" % B0))
                    cy2 = Ctx(p, (cy.t, "%s = <. (/) , f' >." % x))
                    chy = [cab.H, cy.H, cy2.H]
                    QB = lambda xx: "E. q' e. %s ( %s = ( q' KTu %s ) /\\ (/) e. ( %s ` q' ) )" % (XQ, xx, Fs0, FI0)
                    k1 = rsp_at(p, cy2, "x'", "f'", B0, QB, up(p, kci, KCI, chy), cy2.get("f' e. %s" % B0))
                    cq = Ctx(p, (cy2.t, "q' e. %s" % XQ))
                    cq2 = Ctx(p, (cq.t, "( f' = ( q' KTu %s ) /\\ (/) e. ( %s ` q' ) )" % (Fs0, FI0)))
                    chq = chy + [cq.H, cq2.H]
                    Lq = lambda lab, st: up(p, lab, st, chq)
                    fq = cq2.st("simpld", [cq2.get("( f' = ( q' KTu %s ) /\\ (/) e. ( %s ` q' ) )" % (Fs0, FI0))], "f' = ( q' KTu %s )" % Fs0)
                    zi = cq2.st("simprd", [cq2.get("( f' = ( q' KTu %s ) /\\ (/) e. ( %s ` q' ) )" % (Fs0, FI0))], "(/) e. ( %s ` q' )" % FI0)
                    xe = cq2.st("eqtrd", [cq2.get("%s = <. (/) , f' >." % x), cq2.st("opeq2d", [fq], "<. (/) , f' >. = <. (/) , ( q' KTu %s ) >." % Fs0)], "%s = <. (/) , ( q' KTu %s ) >." % (x, Fs0))
                    qD = cq2.st("simpld", [xtshr_g(p, cq2, E0, Lq(e0K, "%s e. KEx" % E0), Fs0, Lq(fF, "%s e. _om" % Fs0), Lq(kpE, KPS(E0, Fs0)), RPz, Lq(rD, "%s e. %s" % (RPz, D2)), "q'", cq2.get("q' e. %s" % XQ),
                                                       "S", Lq(sS2, "S e. %s" % D1), "T", Lq(tD2, "T e. %s" % D3))], "q' e. %s" % D2)
                    zi2 = cq2.st("eleqtrd", [zi, cq2.st("syl", [qD, fvq("q'")], "( %s ` q' ) = %s" % (FI0, IFh("q'")))], "(/) e. %s" % IFh("q'"))
                    ix = cq2.st("syl", [zi2, p.st("kelif", [], "( (/) e. %s -> %s )" % (IFh("q'"), IDX("q'")))], IDX("q'"))
                    res = cq2.st("jca", [xe, ix], "( %s = <. (/) , ( q' KTu %s ) >. /\\ %s )" % (x, Fs0, IDX("q'")))
                    rx2 = p.st("reximdva", [p.st("ex", [res], "( %s -> ( ( f' = ( q' KTu %s ) /\\ (/) e. ( %s ` q' ) ) -> ( %s = <. (/) , ( q' KTu %s ) >. /\\ %s ) ) )" % (cq.H, Fs0, FI0, x, Fs0, IDX("q'")))],
                               "( %s -> ( %s -> %s ) )" % (cy2.H, QB("f'"), A1(x)))
                    a1y = cy2.st("mpd", [k1, rx2], A1(x))
                    r3 = p.st("rexlimdva", [p.st("ex", [a1y], "( %s -> ( %s = <. (/) , f' >. -> %s ) )" % (cy.H, x, A1(x)))], "( %s -> ( E. f' e. %s %s = <. (/) , f' >. -> %s ) )" % (cab.H, B0, x, A1(x)))
                    return cab.st("mpd", [es, r3], A1(x))
                a1a, a1b = a1("a", ra), a1("b", rb)
                AU = lambda v: "( a = <. (/) , ( %s KTu %s ) >. /\\ %s )" % (v, Fs0, IDX(v))
                BU = lambda v: "( b = <. (/) , ( %s KTu %s ) >. /\\ %s )" % (v, Fs0, IDX(v))
                ea = cab.st("sylib", [a1a, p.st("cbvrexvw", [p.st("!cong", [], "( q' = u' -> ( %s <-> %s ) )" % (AU("q'"), AU("u'")))], "( %s <-> E. u' e. %s %s )" % (A1("a"), XQ, AU("u'")))], "E. u' e. %s %s" % (XQ, AU("u'")))
                eb = cab.st("sylib", [a1b, p.st("cbvrexvw", [p.st("!cong", [], "( q' = r' -> ( %s <-> %s ) )" % (BU("q'"), BU("r'")))], "( %s <-> E. r' e. %s %s )" % (A1("b"), XQ, BU("r'")))], "E. r' e. %s %s" % (XQ, BU("r'")))
                cu = Ctx(p, (cab.t, "u' e. %s" % XQ))
                cu2 = Ctx(p, (cu.t, AU("u'")))
                cr = Ctx(p, (cu2.t, "r' e. %s" % XQ))
                cr2 = Ctx(p, (cr.t, BU("r'")))
                chr_ = [cab.H, cu.H, cu2.H, cr.H, cr2.H]
                Lr = lambda lab, st: up(p, lab, st, chr_)
                iu = cr2.st("simprd", [cr2.get(AU("u'"))], IDX("u'"))
                ir = cr2.st("simprd", [cr2.get(BU("r'"))], IDX("r'"))

                def pw(c3):
                    L3 = lambda lab, st: up(p, lab, st, [cr2.H, c3.H])
                    wF = c3.get("w' e. %s" % Fs0)
                    fF3 = up(p, fF, "%s e. _om" % Fs0, chr_ + [c3.H])
                    KW = "( KSb ` <. %s , suc w' >. )" % Fs0
                    sb = c3.st("syl2anc", [fF3, wF, p.st("ksbre", [], "( ( %s e. _om /\\ w' e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = w' ) )" % (Fs0, Fs0, KW, Fs0, Fs0, KW))],
                               "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = w' )" % (KW, Fs0, Fs0, KW))
                    crm = rsp_at(p, c3, "m", KW, Fs0, CRm, up(p, cra, "A. m e. %s %s" % (Fs0, CRm("m")), [cb.H, cz.H, ca_.H] + chr_ + [c3.H]), c3.st("simpld", [sb], "%s e. %s" % (KW, Fs0)))
                    up3 = lambda lab, st: up(p, lab, st, chr_ + [c3.H])
                    f = {"%s e. KEx" % Cs0: up3(cK, "%s e. KEx" % Cs0), "%s e. _om" % Fs0: fF3, KPS(Cs0, NPk(Fs0)): up3(kpC, KPS(Cs0, NPk(Fs0))), UNIF0: up3(un0, UNIF0),
                         IDX("u'"): L3(iu, IDX("u'")), IDX("r'"): L3(ir, IDX("r'")), CRm(KW): crm}
                    return apply(p, c3, "khle1", tinst(KH1_H, {"Q": "u'", "V": "r'", "x": "w'"}), "( u' ` w' ) = ( r' ` w' )", f)
                eqw = ral_intro(p, cr2, "k", "w'", Fs0, lambda k: "( u' ` %s ) = ( r' ` %s )" % (k, k), pw)
                kt = cr2.st("syl2anc", [cr2.st("jca", [cr2.st("jca", [cr2.st("a1i", [p.st("vex", [], "u' e. _V")], "u' e. _V"), cr2.st("a1i", [p.st("vex", [], "r' e. _V")], "r' e. _V")], "( u' e. _V /\\ r' e. _V )"),
                                                        Lr(fF, "%s e. _om" % Fs0)], "( ( u' e. _V /\\ r' e. _V ) /\\ %s e. _om )" % Fs0), eqw,
                                        p.st("ktueq", [], "( ( ( ( u' e. _V /\\ r' e. _V ) /\\ %s e. _om ) /\\ A. k e. %s ( u' ` k ) = ( r' ` k ) ) -> ( u' KTu %s ) = ( r' KTu %s ) )" % (Fs0, Fs0, Fs0, Fs0))],
                             "( u' KTu %s ) = ( r' KTu %s )" % (Fs0, Fs0))
                ae = cr2.st("simpld", [cr2.get(AU("u'"))], "a = <. (/) , ( u' KTu %s ) >." % Fs0)
                be = cr2.st("simpld", [cr2.get(BU("r'"))], "b = <. (/) , ( r' KTu %s ) >." % Fs0)
                ab = cr2.st("eqtr4d", [cr2.st("eqtrd", [ae, cr2.st("opeq2d", [kt], "<. (/) , ( u' KTu %s ) >. = <. (/) , ( r' KTu %s ) >." % (Fs0, Fs0))], "a = <. (/) , ( r' KTu %s ) >." % Fs0), be], "a = b")
                rr = p.st("rexlimdva", [p.st("ex", [ab], "( %s -> ( %s -> a = b ) )" % (cr.H, BU("r'")))], "( %s -> ( E. r' e. %s %s -> a = b ) )" % (cu2.H, XQ, BU("r'")))
                gu = cu2.st("mpd", [up(p, eb, "E. r' e. %s %s" % (XQ, BU("r'")), [cab.H, cu.H, cu2.H]), rr], "a = b")
                ru = p.st("rexlimdva", [p.st("ex", [gu], "( %s -> ( %s -> a = b ) )" % (cu.H, AU("u'")))], "( %s -> ( E. u' e. %s %s -> a = b ) )" % (cab.H, XQ, AU("u'")))
                return cab.st("mpd", [ea, ru], "a = b")
            return ral_intro(p, ca_, "b", "b", KFZ, lambda b: "a = %s" % b, pb)
        return ral_intro(p, cz, "a", "a", KFZ, lambda a: "A. b e. %s %s = b" % (KFZ, a), pa)
    gB = ral_intro(p, cb, "z", "z", XTs(As, NN, R0), lambda z: "A. a e. %s A. b e. %s a = b" % (tsub(KFZ, {"z": z}), tsub(KFZ, {"z": z})), pz)
    case_b = p.st("ex", [gB], "( %s -> ( %s -> %s ) )" % (c1.H, CRALL, GOAL))
    g1 = c1.st("mpjaod", [case_a, case_b, dis], GOAL)
    p.st("ex", [g1], "( %s -> %s )" % (c.H, KHLE))
    p.done()


if __name__ == "__main__":
    gen_ktueq()
    gen_ksbinv()
    gen_kxtent()
    gen_kel2o()
    gen_kif1o()
    gen_kelif()
    gen_khle1()
    gen_khle()
    open("k21b.msrc", "w").write("\n".join(kh.L) + "\n")
