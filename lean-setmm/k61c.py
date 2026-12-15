#!/usr/bin/env python3
"""Step 4d (k61, third part): the application spine of a restored
expression.  krstspn: below the parameter count ` N ` , an application spine
that ends after ` O ` arguments keeps its shape under ` KRst ` : the same
number of applications, each argument restored, the head restored (k16a's
kspls, kspis for ` KRst ` , whose application case is structural there).
kex2l: a constant's level list.  krstex: ` KRst ` maps expressions to
expressions when the templates are expressions.  Writes k61c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import rw, up, cases, tag_of, TAGN, vexl, OMM
from k13c import ral_intro, rsp_at
del kh.L[:]

SPA = lambda x, m: "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (m, x)
SPA2 = lambda x, m: "( %s /\\ -. ( 1st ` ( %s KSp %s ) ) = 3o /\\ %s e. N )" % (SPA(x, m), x, m, m)
DQ = "~P ( _om X. LW )"
KQ = "<. N , M >."
TRst = lambda x: "( ( KRst ` %s ) ` %s )" % (x, KQ)


def gen_ksptr2(name, desc, TR, ctx_t, tr_app):
    p = P(name, desc)
    CTX = tstr(ctx_t)
    ITEM = lambda x, o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (TR(x), o, TR(x), o, TR("( %s KAg %s )" % (x, o)))
    CON = lambda x, m: "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (m, ITEM(x, "o"), TR(x), m, TR("( %s KSp %s )" % (x, m)))
    BOD = lambda x, m: "( %s -> %s )" % (SPA2(x, m), CON(x, m))
    PH = lambda m: "( %s -> A. x e. KEx %s )" % (CTX, BOD("x", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "O")]
    # base
    c0 = Ctx(p, ((ctx_t, "x e. KEx"), SPA2("x", "(/)")))
    xv = c0.st("elexd", [c0.get("x e. KEx")], "x e. _V")
    s1 = c0.st("a1i", [p.st("ksp0", [p.st("fvex", [], "%s e. _V" % TR("x"))], "( %s KSp (/) ) = %s" % (TR("x"), TR("x")))], "( %s KSp (/) ) = %s" % (TR("x"), TR("x")))
    s2 = c0.st("syl", [c0.st("a1i", [p.st("ksp0", [p.st("vex", [], "x e. _V")], "( x KSp (/) ) = x")], "( x KSp (/) ) = x"), p.st("!cong", [], "( ( x KSp (/) ) = x -> %s = %s )" % (TR("( x KSp (/) )"), TR("x")))],
               "%s = %s" % (TR("( x KSp (/) )"), TR("x")))
    b0 = c0.st("jca", [c0.st("a1i", [p.st("ral0", [], "A. o e. (/) %s" % ITEM("x", "o"))], "A. o e. (/) %s" % ITEM("x", "o")), c0.st("eqtr4d", [s1, s2], "( %s KSp (/) ) = %s" % (TR("x"), TR("( x KSp (/) )")))], CON("x", "(/)"))
    b1 = p.st("ex", [b0], "( ( %s /\\ x e. KEx ) -> %s )" % (CTX, BOD("x", "(/)")))
    base = p.st("ralrimiva", [b1], PH("(/)"))
    # step, through y1
    cy_t = ((("n e. _om", PH("n")), ctx_t), "y1 e. KEx")
    c = Ctx(p, (cy_t, SPA2("y1", "suc n")))
    sn, sy, spa3 = c.get("n e. _om"), c.get("y1 e. KEx"), c.get(SPA2("y1", "suc n"))
    spa = c.st("simp1d", [spa3], SPA("y1", "suc n"))
    sye = c.st("simp2d", [spa3], "-. ( 1st ` ( y1 KSp suc n ) ) = 3o")
    snN = c.st("simp3d", [spa3], "suc n e. N")
    yv = c.st("elexd", [sy], "y1 e. _V")
    on = c.st("syl", [sn, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
    z = c.st("syl", [on, p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
    t0 = rsp_at(p, c, "o", "(/)", "suc n", lambda o: "( 1st ` ( y1 KSp %s ) ) = 3o" % o, spa, z)
    k0y = p.st("ksp0", [p.st("vex", [], "y1 e. _V")], "( y1 KSp (/) ) = y1")
    t1, _ = rw(p, c, t0, "( 1st ` ( y1 KSp (/) ) ) = 3o", c.st("a1i", [k0y], "( y1 KSp (/) ) = y1"), "( y1 KSp (/) )", "y1")
    F, A = "( 1st ` ( 2nd ` y1 ) )", "( 2nd ` ( 2nd ` y1 ) )"
    Y3 = "<. 3o , <. %s , %s >. >." % (F, A)
    cj = c.st("sylc", [sy, t1, p.st("kex3", [], "( y1 e. KEx -> ( ( 1st ` y1 ) = 3o -> ( y1 = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (Y3, F, A))], "( y1 = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (Y3, F, A))
    yX, fK = c.st("simpld", [cj], "y1 = %s" % Y3), c.st("simprld", [cj], "%s e. KEx" % F)
    TA = "<. 3o , <. %s , %s >. >." % (TR(F), TR(A))
    ty = c.st("eqtrd", [c.st("syl", [yX, p.st("!cong", [], "( y1 = %s -> %s = %s )" % (Y3, TR("y1"), TR(Y3)))], "%s = %s" % (TR("y1"), TR(Y3))), tr_app(p, c, F, A, TA, yX, sye, snN)], "%s = %s" % (TR("y1"), TA))
    vF, vA = p.st("fvex", [], "%s e. _V" % TR(F)), p.st("fvex", [], "%s e. _V" % TR(A))
    v3 = p.st("elexi", [p.st("3on", [], "3o e. On")], "3o e. _V")
    o1 = p.st("op1st", [v3, p.st("opex", [], "<. %s , %s >. e. _V" % (TR(F), TR(A)))], "( 1st ` %s ) = 3o" % TA)
    o2 = p.st("op2nd", [v3, p.st("opex", [], "<. %s , %s >. e. _V" % (TR(F), TR(A)))], "( 2nd ` %s ) = <. %s , %s >." % (TA, TR(F), TR(A)))
    o21 = p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (TA, TR(F), TR(A))), p.st("op1st", [vF, vA], "( 1st ` <. %s , %s >. ) = %s" % (TR(F), TR(A), TR(F)))],
                    "( 1st ` ( 2nd ` %s ) ) = %s" % (TA, TR(F)))
    o22 = p.st("eqtri", [p.st("fveq2i", [o2], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. %s , %s >. )" % (TA, TR(F), TR(A))), p.st("op2nd", [vF, vA], "( 2nd ` <. %s , %s >. ) = %s" % (TR(F), TR(A), TR(A)))],
                    "( 2nd ` ( 2nd ` %s ) ) = %s" % (TA, TR(A)))
    tf = c.st("eqtrd", [c.st("fveq2d", [c.st("fveq2d", [ty], "( 2nd ` %s ) = ( 2nd ` %s )" % (TR("y1"), TA))], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` ( 2nd ` %s ) )" % (TR("y1"), TA)), c.st("a1i", [o21], "( 1st ` ( 2nd ` %s ) ) = %s" % (TA, TR(F)))],
              "( 1st ` ( 2nd ` %s ) ) = %s" % (TR("y1"), TR(F)))
    # successor positions: ( y1 KSp suc i ) = ( F KSp i ) , ( TR(y1) KSp suc i ) = ( TR(F) KSp i )
    def sucs(cc, i, il, chain):
        a = cc.st("syl", [il, p.st("kspsuc", [p.st("vex", [], "y1 e. _V")], "( %s e. _om -> ( y1 KSp suc %s ) = ( %s KSp %s ) )" % (i, i, F, i))], "( y1 KSp suc %s ) = ( %s KSp %s )" % (i, F, i))
        b0 = cc.st("syl", [il, p.st("kspsuc", [p.st("fvex", [], "%s e. _V" % TR("y1"))], "( %s e. _om -> ( %s KSp suc %s ) = ( ( 1st ` ( 2nd ` %s ) ) KSp %s ) )" % (i, TR("y1"), i, TR("y1"), i))],
                   "( %s KSp suc %s ) = ( ( 1st ` ( 2nd ` %s ) ) KSp %s )" % (TR("y1"), i, TR("y1"), i))
        b1 = cc.st("syl", [up(p, tf, "( 1st ` ( 2nd ` %s ) ) = %s" % (TR("y1"), TR(F)), chain), p.st("!cong", [], "( ( 1st ` ( 2nd ` %s ) ) = %s -> ( ( 1st ` ( 2nd ` %s ) ) KSp %s ) = ( %s KSp %s ) )" % (TR("y1"), TR(F), TR("y1"), i, TR(F), i))],
                   "( ( 1st ` ( 2nd ` %s ) ) KSp %s ) = ( %s KSp %s )" % (TR("y1"), i, TR(F), i))
        return a, cc.st("eqtrd", [b0, b1], "( %s KSp suc %s ) = ( %s KSp %s )" % (TR("y1"), i, TR(F), i))
    # F's spine hypothesis
    def fsp(c2):
        ch2 = [c.H, c2.H]
        an = c2.get("a e. n")
        ao = c2.st("syl2anc", [an, up(p, sn, "n e. _om", ch2), p.st("elnn", [], "( ( a e. n /\\ n e. _om ) -> a e. _om )")], "a e. _om")
        sa = c2.st("mpbid", [an, c2.st("syl", [up(p, on, "Ord n", ch2), p.st("ordsucelsuc", [], "( Ord n -> ( a e. n <-> suc a e. suc n ) )")], "( a e. n <-> suc a e. suc n )")], "suc a e. suc n")
        g0 = rsp_at(p, c2, "o", "suc a", "suc n", lambda o: "( 1st ` ( y1 KSp %s ) ) = 3o" % o, up(p, spa, SPA("y1", "suc n"), ch2), sa)
        ya, _ = sucs(c2, "a", ao, ch2)
        g1, _ = rw(p, c2, g0, "( 1st ` ( y1 KSp suc a ) ) = 3o", ya, "( y1 KSp suc a )", "( %s KSp a )" % F)
        return g1
    fs = ral_intro(p, c, "o", "a", "n", lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (F, o), fsp)
    ih0 = c.st("mpd", [c.get(CTX), c.get(PH("n"))], "A. x e. KEx %s" % BOD("x", "n"))
    ih1 = rsp_at(p, c, "x", F, "KEx", lambda x: BOD(x, "n"), ih0, fK)
    yn0, _ = sucs(c, "n", sn, [c.H])
    fe = c.st("mtbid", [sye, c.st("eqeq1d", [c.st("fveq2d", [yn0], "( 1st ` ( y1 KSp suc n ) ) = ( 1st ` ( %s KSp n ) )" % F)], "( ( 1st ` ( y1 KSp suc n ) ) = 3o <-> ( 1st ` ( %s KSp n ) ) = 3o )" % F)],
              "-. ( 1st ` ( %s KSp n ) ) = 3o" % F)
    ordN = c.st("syl", [c.get("N e. _om"), p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
    nsn = c.st("syl", [sn, p.st("sucidg", [], "( n e. _om -> n e. suc n )")], "n e. suc n")
    nN = c.st("mpd", [c.st("jca", [nsn, snN], "( n e. suc n /\\ suc n e. N )"),
                      c.st("syl", [ordN, p.st("ordtr1", [], "( Ord N -> ( ( n e. suc n /\\ suc n e. N ) -> n e. N ) )")], "( ( n e. suc n /\\ suc n e. N ) -> n e. N )")], "n e. N")
    fs3 = c.st("3jca", [fs, fe, nN], SPA2(F, "n"))
    ih = c.st("mpd", [fs3, ih1], CON(F, "n"))
    ihi, ihs = c.st("simpld", [ih], "A. o e. n %s" % ITEM(F, "o")), c.st("simprd", [ih], "( %s KSp n ) = %s" % (TR(F), TR("( %s KSp n )" % F)))
    ya, tya = sucs(c, "n", sn, [c.H])
    sp1 = c.st("eqtrd", [tya, ihs], "( %s KSp suc n ) = %s" % (TR("y1"), TR("( %s KSp n )" % F)))
    sp2 = c.st("syl", [ya, p.st("!cong", [], "( ( y1 KSp suc n ) = ( %s KSp n ) -> %s = %s )" % (F, TR("( y1 KSp suc n )"), TR("( %s KSp n )" % F)))], "%s = %s" % (TR("( y1 KSp suc n )"), TR("( %s KSp n )" % F)))
    spn = c.st("eqtr4d", [sp1, sp2], "( %s KSp suc n ) = %s" % (TR("y1"), TR("( y1 KSp suc n )")))
    KAGV = lambda E, M: p.st("kagval", [], "( ( %s e. _V /\\ %s e. _om ) -> ( %s KAg %s ) = ( 2nd ` ( 2nd ` ( %s KSp %s ) ) ) )" % (E, M, E, M, E, M))

    def items(c2):
        ch2 = [c.H, c2.H]
        an = c2.get("a e. suc n")
        sno = c2.st("syl", [up(p, sn, "n e. _om", ch2), p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
        ao = c2.st("syl2anc", [an, sno, p.st("elnn", [], "( ( a e. suc n /\\ suc n e. _om ) -> a e. _om )")], "a e. _om")
        G = ITEM("y1", "a")
        # a = (/)
        c3 = Ctx(p, (c2.t, "a = (/)"))
        ch3 = ch2 + [c3.H]
        a0 = c3.get("a = (/)")
        tyu = up(p, ty, "%s = %s" % (TR("y1"), TA), ch3)
        s0t = c3.st("a1i", [p.st("ksp0", [p.st("fvex", [], "%s e. _V" % TR("y1"))], "( %s KSp (/) ) = %s" % (TR("y1"), TR("y1")))], "( %s KSp (/) ) = %s" % (TR("y1"), TR("y1")))
        q1 = c3.st("eqtrd", [c3.st("eqtrd", [c3.st("fveq2d", [c3.st("oveq2d", [a0], "( %s KSp a ) = ( %s KSp (/) )" % (TR("y1"), TR("y1")))], "( 1st ` ( %s KSp a ) ) = ( 1st ` ( %s KSp (/) ) )" % (TR("y1"), TR("y1"))),
                                             c3.st("fveq2d", [c3.st("eqtrd", [s0t, tyu], "( %s KSp (/) ) = %s" % (TR("y1"), TA))], "( 1st ` ( %s KSp (/) ) ) = ( 1st ` %s )" % (TR("y1"), TA))],
                                   "( 1st ` ( %s KSp a ) ) = ( 1st ` %s )" % (TR("y1"), TA)), c3.st("a1i", [o1], "( 1st ` %s ) = 3o" % TA)], "( 1st ` ( %s KSp a ) ) = 3o" % TR("y1"))
        ag1 = c3.st("syl2anc", [c3.st("a1i", [p.st("fvex", [], "%s e. _V" % TR("y1"))], "%s e. _V" % TR("y1")), c3.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), KAGV(TR("y1"), "(/)")],
                    "( %s KAg (/) ) = ( 2nd ` ( 2nd ` ( %s KSp (/) ) ) )" % (TR("y1"), TR("y1")))
        ag2 = c3.st("eqtrd", [ag1, c3.st("fveq2d", [c3.st("fveq2d", [c3.st("eqtrd", [s0t, tyu], "( %s KSp (/) ) = %s" % (TR("y1"), TA))], "( 2nd ` ( %s KSp (/) ) ) = ( 2nd ` %s )" % (TR("y1"), TA))],
                                               "( 2nd ` ( 2nd ` ( %s KSp (/) ) ) ) = ( 2nd ` ( 2nd ` %s ) )" % (TR("y1"), TA))], "( %s KAg (/) ) = ( 2nd ` ( 2nd ` %s ) )" % (TR("y1"), TA))
        ag3 = c3.st("eqtrd", [ag2, c3.st("a1i", [o22], "( 2nd ` ( 2nd ` %s ) ) = %s" % (TA, TR(A)))], "( %s KAg (/) ) = %s" % (TR("y1"), TR(A)))
        yg1 = c3.st("syl2anc", [up(p, yv, "y1 e. _V", ch3), c3.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), KAGV("y1", "(/)")], "( y1 KAg (/) ) = ( 2nd ` ( 2nd ` ( y1 KSp (/) ) ) )")
        yg2 = c3.st("eqtrd", [yg1, c3.st("fveq2d", [c3.st("fveq2d", [c3.st("a1i", [k0y], "( y1 KSp (/) ) = y1")], "( 2nd ` ( y1 KSp (/) ) ) = ( 2nd ` y1 )")], "( 2nd ` ( 2nd ` ( y1 KSp (/) ) ) ) = %s" % A)], "( y1 KAg (/) ) = %s" % A)
        tg = c3.st("syl", [yg2, p.st("!cong", [], "( ( y1 KAg (/) ) = %s -> %s = %s )" % (A, TR("( y1 KAg (/) )"), TR(A)))], "%s = %s" % (TR("( y1 KAg (/) )"), TR(A)))
        q2 = c3.st("eqtr4d", [ag3, tg], "( %s KAg (/) ) = %s" % (TR("y1"), TR("( y1 KAg (/) )")))
        q2a, _ = rw(p, c3, q2, "( %s KAg (/) ) = %s" % (TR("y1"), TR("( y1 KAg (/) )")), c3.st("eqcomd", [a0], "(/) = a"), "(/)", "a")
        g0 = c3.st("jca", [q1, q2a], G)
        # a = suc i
        c4 = Ctx(p, (c2.t, "-. a = (/)"))
        ex = c4.st("syl2anc", [up(p, ao, "a e. _om", [c2.H, c4.H]), c4.st("neqned", [c4.get("-. a = (/)")], "a =/= (/)"), p.st("nnsuc", [], "( ( a e. _om /\\ a =/= (/) ) -> E. i e. _om a = suc i )")], "E. i e. _om a = suc i")
        c4b = Ctx(p, (c4.t, "i e. _om"))
        c5 = Ctx(p, (c4b.t, "a = suc i"))
        ch5 = ch2 + [c4.H, c4b.H, c5.H]
        io, ai = c5.get("i e. _om"), c5.get("a = suc i")
        sin = c5.st("eqeltrrd", [ai, up(p, an, "a e. suc n", ch5[1:])], "suc i e. suc n")
        inn = c5.st("mpbird", [sin, c5.st("syl", [up(p, on, "Ord n", ch5), p.st("ordsucelsuc", [], "( Ord n -> ( i e. n <-> suc i e. suc n ) )")], "( i e. n <-> suc i e. suc n )")], "i e. n")
        it = rsp_at(p, c5, "o", "i", "n", lambda o: ITEM(F, o), up(p, ihi, "A. o e. n %s" % ITEM(F, "o"), ch5), inn)
        yi, tyi = sucs(c5, "i", io, ch5)
        w1 = c5.st("eqtrd", [c5.st("fveq2d", [tyi], "( 1st ` ( %s KSp suc i ) ) = ( 1st ` ( %s KSp i ) )" % (TR("y1"), TR(F))), c5.st("simpld", [it], "( 1st ` ( %s KSp i ) ) = 3o" % TR(F))], "( 1st ` ( %s KSp suc i ) ) = 3o" % TR("y1"))
        sio = c5.st("syl", [io, p.st("peano2", [], "( i e. _om -> suc i e. _om )")], "suc i e. _om")
        z1 = c5.st("syl2anc", [c5.st("a1i", [p.st("fvex", [], "%s e. _V" % TR("y1"))], "%s e. _V" % TR("y1")), sio, KAGV(TR("y1"), "suc i")], "( %s KAg suc i ) = ( 2nd ` ( 2nd ` ( %s KSp suc i ) ) )" % (TR("y1"), TR("y1")))
        z2 = c5.st("syl2anc", [c5.st("a1i", [p.st("fvex", [], "%s e. _V" % TR(F))], "%s e. _V" % TR(F)), io, KAGV(TR(F), "i")], "( %s KAg i ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % (TR(F), TR(F)))
        z3 = c5.st("eqtr4d", [c5.st("eqtrd", [z1, c5.st("fveq2d", [c5.st("fveq2d", [tyi], "( 2nd ` ( %s KSp suc i ) ) = ( 2nd ` ( %s KSp i ) )" % (TR("y1"), TR(F)))], "( 2nd ` ( 2nd ` ( %s KSp suc i ) ) ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % (TR("y1"), TR(F)))],
                                       "( %s KAg suc i ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % (TR("y1"), TR(F))), z2], "( %s KAg suc i ) = ( %s KAg i )" % (TR("y1"), TR(F)))
        z4 = c5.st("eqtrd", [z3, c5.st("simprd", [it], "( %s KAg i ) = %s" % (TR(F), TR("( %s KAg i )" % F)))], "( %s KAg suc i ) = %s" % (TR("y1"), TR("( %s KAg i )" % F)))
        u1 = c5.st("syl2anc", [up(p, yv, "y1 e. _V", ch5), sio, KAGV("y1", "suc i")], "( y1 KAg suc i ) = ( 2nd ` ( 2nd ` ( y1 KSp suc i ) ) )")
        u2 = c5.st("syl2anc", [c5.st("a1i", [p.st("fvex", [], "%s e. _V" % F)], "%s e. _V" % F), io, KAGV(F, "i")], "( %s KAg i ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % (F, F))
        u3 = c5.st("eqtr4d", [c5.st("eqtrd", [u1, c5.st("fveq2d", [c5.st("fveq2d", [yi], "( 2nd ` ( y1 KSp suc i ) ) = ( 2nd ` ( %s KSp i ) )" % F)], "( 2nd ` ( 2nd ` ( y1 KSp suc i ) ) ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % F)],
                                       "( y1 KAg suc i ) = ( 2nd ` ( 2nd ` ( %s KSp i ) ) )" % F), u2], "( y1 KAg suc i ) = ( %s KAg i )" % F)
        u4 = c5.st("syl", [u3, p.st("!cong", [], "( ( y1 KAg suc i ) = ( %s KAg i ) -> %s = %s )" % (F, TR("( y1 KAg suc i )"), TR("( %s KAg i )" % F)))], "%s = %s" % (TR("( y1 KAg suc i )"), TR("( %s KAg i )" % F)))
        z5 = c5.st("eqtr4d", [z4, u4], "( %s KAg suc i ) = %s" % (TR("y1"), TR("( y1 KAg suc i )")))
        gs = c5.st("jca", [w1, z5], ITEM("y1", "suc i"))
        gs2, _ = rw(p, c5, gs, ITEM("y1", "suc i"), c5.st("eqcomd", [ai], "suc i = a"), "suc i", "a")
        r = p.st("rexlimdva", [p.st("ex", [gs2], "( %s -> ( a = suc i -> %s ) )" % (c4b.H, G))], "( %s -> ( E. i e. _om a = suc i -> %s ) )" % (c4.H, G))
        g1 = c4.st("mpd", [ex, r], G)
        return p.st("pm2.61dan", [g0, g1], "( %s -> %s )" % (c2.H, G))
    its = ral_intro(p, c, "o", "a", "suc n", lambda o: ITEM("y1", o), items)
    con = c.st("jca", [its, spn], CON("y1", "suc n"))
    s1 = p.st("ex", [con], "( %s -> %s )" % (tstr(cy_t), BOD("y1", "suc n")))
    s2 = p.st("ralrimiva", [s1], "( %s -> A. y1 e. KEx %s )" % (tstr(cy_t[0]), BOD("y1", "suc n")))
    cbv = p.st("cbvralvw", [p.st("!cong", [], "( y1 = x -> ( %s <-> %s ) )" % (BOD("y1", "suc n"), BOD("x", "suc n")))], "( A. y1 e. KEx %s <-> A. x e. KEx %s )" % (BOD("y1", "suc n"), BOD("x", "suc n")))
    s3 = p.st("sylib", [s2, cbv], "( %s -> A. x e. KEx %s )" % (tstr(cy_t[0]), BOD("x", "suc n")))
    s4 = p.st("ex", [s3], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st = p.st("ex", [s4], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( O e. _om -> %s )" % PH("O"))
    cf = Ctx(p, (ctx_t, ("X e. KEx", "O e. _om", SPA2("X", "O"))))
    al = cf.st("mpd", [cf.get(CTX), cf.st("syl", [cf.get("O e. _om"), fin], PH("O"))], "A. x e. KEx %s" % BOD("x", "O"))
    b = rsp_at(p, cf, "x", "X", "KEx", lambda x: BOD(x, "O"), al, cf.get("X e. KEx"))
    cf.st("mpd", [cf.get(SPA2("X", "O")), b], CON("X", "O"))
    p.done()




def gen_krstsp():
    NQ = "( N e. _om /\\ M e. %s )" % DQ

    def tr_app(p, c, F, A, TA, yX, sye, snN):
        Y3 = "<. 3o , <. %s , %s >. >." % (F, A)
        nq = c.st("jca", [c.get("N e. _om"), c.get("M e. %s" % DQ)], NQ)
        SPN = "( %s KSp N )" % Y3
        ALLi = "A. i e. N ( 1st ` ( %s KSp i ) ) = 3o" % Y3
        HD = "( 1st ` ( 2nd ` %s ) )" % SPN
        FULL = "( %s /\\ ( 1st ` %s ) = 2o /\\ %s e. dom M )" % (ALLi, SPN, HD)
        S3 = "<. 3o , <. %s , %s >. >." % (TRst(F), TRst(A))
        assert S3 == TA
        MI = ("( seqom ( ( i e. _om , y e. _V |-> ( ( KInst ` y ) ` <. ( 2nd ` ( 2nd ` ( %s KSp i ) ) ) , (/) >. ) ) , "
              "( ( KInsL ` ( M ` %s ) ) ` ( 2nd ` ( 2nd ` %s ) ) ) ) ` N )") % (S3, HD, SPN)
        IFR = "if ( %s , %s , %s )" % (FULL, MI, S3)
        kr = c.st("syl", [nq, p.st("krstap", [p.st("fvex", [], "%s e. _V" % F), p.st("fvex", [], "%s e. _V" % A)], "( %s -> %s = %s )" % (NQ, TRst(Y3), IFR))], "%s = %s" % (TRst(Y3), IFR))
        # not FULL: the spine of y ends at suc n, which is below N
        cf = Ctx(p, (c.t, FULL))
        L = lambda lab, st: up(p, lab, st, [c.H, cf.H])
        al = cf.st("simp1d", [cf.get(FULL)], ALLi)
        t3 = rsp_at(p, cf, "i", "suc n", "N", lambda i: "( 1st ` ( %s KSp %s ) ) = 3o" % (Y3, i), al, L(snN, "suc n e. N"))
        yy = L(yX, "y1 = %s" % Y3)
        e3 = cf.st("syl", [yy, p.st("!cong", [], "( y1 = %s -> ( ( 1st ` ( y1 KSp suc n ) ) = 3o <-> ( 1st ` ( %s KSp suc n ) ) = 3o ) )" % (Y3, Y3))],
                   "( ( 1st ` ( y1 KSp suc n ) ) = 3o <-> ( 1st ` ( %s KSp suc n ) ) = 3o )" % Y3)
        t4 = cf.st("mpbird", [t3, e3], "( 1st ` ( y1 KSp suc n ) ) = 3o")
        nf = p.st("pm2.65da", [t4, L(sye, "-. ( 1st ` ( y1 KSp suc n ) ) = 3o")], "( %s -> -. %s )" % (c.H, FULL))
        return c.st("eqtrd", [kr, c.st("iffalsed", [nf], "%s = %s" % (IFR, S3))], "%s = %s" % (TRst(Y3), TA))
    gen_ksptr2("krstspn", "The application spine of a restored expression, below the parameter count.", TRst, ("N e. _om", "M e. %s" % DQ), tr_app)


def tag_ne(p, t, u):
    a, b = TAGN[t], TAGN[u]
    if a > b:
        return p.st("kutag%d%d" % (a, b), [], "%s =/= %s" % (t, u))
    return p.st("necomi", [p.st("kutag%d%d" % (b, a), [], "%s =/= %s" % (u, t))], "%s =/= %s" % (t, u))


def texl(p, t):
    if t in ("(/)", "1o", "2o"):
        return p.st({"(/)": "0ex", "1o": "1oex", "2o": "2oex"}[t], [], "%s e. _V" % t)
    return p.st("elexi", [p.st("%sonn" % t[0], [], "%s e. _om" % t)], "%s e. _V" % t)


def gen_kex2l():
    PH = lambda w: "( ( 1st ` %s ) = 2o -> ( 2nd ` ( 2nd ` %s ) ) e. %s )" % (w, w, OMM)

    def case(p, c, w, hs):
        t = tag_of(w)
        inner = " ".join(w.split()[3:-1])
        cex = hs[0] if len(hs) == 1 else p.st("opex", [], "%s e. _V" % inner)
        o1 = p.st("op1st", [texl(p, t), cex], "( 1st ` %s ) = %s" % (w, t))
        if t != "2o":
            q = p.st("eqeq1i", [o1], "( ( 1st ` %s ) = 2o <-> %s = 2o )" % (w, t))
            n2 = p.st("mtbir", [p.st("neii", [tag_ne(p, t, "2o")], "-. %s = 2o" % t), q], "-. ( 1st ` %s ) = 2o" % w)
            return c.st("a1i", [p.st("pm2.21i", [n2], PH(w))], PH(w))
        o2 = p.st("op2nd", [texl(p, t), cex], "( 2nd ` %s ) = <. c , u >." % w)
        g3 = p.st("eqtri", [p.st("fveq2i", [o2], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. c , u >. )" % w), p.st("op2nd", [vexl(p, "c"), vexl(p, "u")], "( 2nd ` <. c , u >. ) = u")],
                  "( 2nd ` ( 2nd ` %s ) ) = u" % w)
        y1 = c.st("sylibr", [c.get("u e. %s" % OMM), p.st("eleq1i", [g3], "( ( 2nd ` ( 2nd ` %s ) ) e. %s <-> u e. %s )" % (w, OMM, OMM))], "( 2nd ` ( 2nd ` %s ) ) e. %s" % (w, OMM))
        return c.st("a1d", [y1], PH(w))
    p, r = cases("kex2l", "The level list of an expression whose tag is that of a constant is a list of levels.", "T.", PH, case)
    p.st("mpan", [p.st("tru", [], "T."), r], "( A e. KEx -> %s )" % PH("A"))
    p.done()


def gen_krstex():
    TM = "A. o e. dom M ( M ` o ) e. KEx"
    KA = ("N e. _om", "M e. %s" % DQ, TM)
    NQ = "( N e. _om /\\ M e. %s )" % DQ
    PH = lambda w: "%s e. KEx" % TRst(w)

    def case(p, c, w, hs):
        t = tag_of(w)
        nq = c.st("jca", [c.get("N e. _om"), c.get("M e. %s" % DQ)], NQ)
        R = TRst(w)
        if t == "(/)":
            e = c.st("syl", [nq, p.st("krstbp", hs, "( %s -> %s = %s )" % (NQ, R, w))], "%s = %s" % (R, w))
            return c.st("eqeltrd", [e, c.st("syl", [c.get("i e. _om"), p.st("kexbv", [], "( i e. _om -> %s e. KEx )" % w)], "%s e. KEx" % w)], PH(w))
        if t == "1o":
            e = c.st("syl", [nq, p.st("krstsp", hs, "( %s -> %s = %s )" % (NQ, R, w))], "%s = %s" % (R, w))
            return c.st("eqeltrd", [e, c.st("syl", [c.get("l e. ( KLv ` _om )"), p.st("kexso", [], "( l e. ( KLv ` _om ) -> %s e. KEx )" % w)], "%s e. KEx" % w)], PH(w))
        if t == "2o":
            CND = "( c e. dom M /\\ N = (/) )"
            IL = "( ( KInsL ` ( M ` c ) ) ` u )"
            IFR = "if ( %s , %s , %s )" % (CND, IL, w)
            kr = c.st("syl", [nq, p.st("krstcp", hs, "( %s -> %s = %s )" % (NQ, R, IFR))], "%s = %s" % (R, IFR))
            ct = Ctx(p, (c.t, CND))
            ch = [c.H, ct.H]
            cd = ct.st("simpld", [ct.get(CND)], "c e. dom M")
            mc = rsp_at(p, ct, "o", "c", "dom M", lambda o: "( M ` %s ) e. KEx" % o, up(p, c.get(TM), TM, ch), cd)
            k1 = ct.st("syl2anc", [mc, up(p, c.get("u e. %s" % OMM), "u e. %s" % OMM, ch), p.st("kinslex", [], "( ( ( M ` c ) e. KEx /\\ u e. %s ) -> %s e. KEx )" % (OMM, IL))], "%s e. KEx" % IL)
            k2 = c.st("syl2anc", [c.get("c e. _om"), c.get("u e. %s" % OMM), p.st("kexco", [], "( ( c e. _om /\\ u e. %s ) -> %s e. KEx )" % (OMM, w))], "%s e. KEx" % w)
            cf = Ctx(p, (c.t, "-. %s" % CND))
            k2f = up(p, k2, "%s e. KEx" % w, [c.H, cf.H])
            ic = p.st("ifclda", [k1, k2f], "( %s -> %s e. KEx )" % (c.H, IFR))
            return c.st("eqeltrd", [kr, ic], PH(w))
        ka, kb = c.get("a e. KEx"), c.get("b e. KEx")
        ra, rb = c.get(PH("a")), c.get(PH("b"))
        S3 = "<. %s , <. %s , %s >. >." % (t, TRst("a"), TRst("b"))
        BIN = lambda x, y: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (x, y, x, y, x, y)
        kbr = c.st("syl2anc", [ra, rb, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (TRst("a"), TRst("b"), BIN(TRst("a"), TRst("b"))))], BIN(TRst("a"), TRst("b")))
        s3k = c.st({"3o": "simp1d", "4o": "simp2d", "5o": "simp3d"}[t], [kbr], "%s e. KEx" % S3)
        lt = {"3o": "a", "4o": "l", "5o": "f"}[t]
        if t in ("4o", "5o"):
            kr = c.st("syl", [nq, p.st("krst%sp" % lt, hs, "( %s -> %s = %s )" % (NQ, R, S3))], "%s = %s" % (R, S3))
            return c.st("eqeltrd", [kr, s3k], PH(w))
        SPN = "( %s KSp N )" % w
        ALLi = "A. i e. N ( 1st ` ( %s KSp i ) ) = 3o" % w
        ALLo = "A. o e. N ( 1st ` ( %s KSp o ) ) = 3o" % w
        HD = "( 1st ` ( 2nd ` %s ) )" % SPN
        TL = "( 2nd ` ( 2nd ` %s ) )" % SPN
        FULL = "( %s /\\ ( 1st ` %s ) = 2o /\\ %s e. dom M )" % (ALLi, SPN, HD)
        ARG = lambda i: "( 2nd ` ( 2nd ` ( %s KSp %s ) ) )" % (S3, i)
        IL = "( ( KInsL ` ( M ` %s ) ) ` %s )" % (HD, TL)
        FM = "( i e. _om , y e. _V |-> ( ( KInst ` y ) ` <. %s , (/) >. ) )" % ARG("i")
        SEQ = "seqom ( %s , %s )" % (FM, IL)
        MI = "( %s ` N )" % SEQ
        IFR = "if ( %s , %s , %s )" % (FULL, MI, S3)
        kr = c.st("syl", [nq, p.st("krstap", hs, "( %s -> %s = %s )" % (NQ, R, IFR))], "%s = %s" % (R, IFR))
        # the FULL case
        c3 = Ctx(p, (c.t, FULL))
        ch3 = [c.H, c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        fu = c3.get(FULL)
        ai = c3.st("simp1d", [fu], ALLi)
        ao = c3.st("sylib", [ai, p.st("cbvralvw", [p.st("!cong", [], "( i = o -> ( ( 1st ` ( %s KSp i ) ) = 3o <-> ( 1st ` ( %s KSp o ) ) = 3o ) )" % (w, w))], "( %s <-> %s )" % (ALLi, ALLo))], ALLo)
        t2 = c3.st("simp2d", [fu], "( 1st ` %s ) = 2o" % SPN)
        hm = c3.st("simp3d", [fu], "%s e. dom M" % HD)
        wk = c.st("simp1d", [c.st("syl2anc", [ka, kb, p.st("kexbin", [], "( ( a e. KEx /\\ b e. KEx ) -> %s )" % BIN("a", "b"))], BIN("a", "b"))], "%s e. KEx" % w)
        n3 = L3(c.get("N e. _om"), "N e. _om")
        sx = c3.st("simpld", [c3.st("syl3anc", [L3(wk, "%s e. KEx" % w), n3, ao, p.st("kspex", [], "( ( %s e. KEx /\\ N e. _om /\\ %s ) -> ( %s e. KEx /\\ A. o e. N ( %s KAg o ) e. KEx ) )" % (w, ALLo, SPN, w))],
                                    "( %s e. KEx /\\ A. o e. N ( %s KAg o ) e. KEx )" % (SPN, w))], "%s e. KEx" % SPN)
        tlo = c3.st("mpd", [t2, c3.st("syl", [sx, p.st("kex2l", [], "( %s e. KEx -> ( ( 1st ` %s ) = 2o -> %s e. %s ) )" % (SPN, SPN, TL, OMM))], "( ( 1st ` %s ) = 2o -> %s e. %s )" % (SPN, TL, OMM))], "%s e. %s" % (TL, OMM))
        mh = rsp_at(p, c3, "o", HD, "dom M", lambda o: "( M ` %s ) e. KEx" % o, L3(c.get(TM), TM), hm)
        ilk = c3.st("syl2anc", [mh, tlo, p.st("kinslex", [], "( ( ( M ` %s ) e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (HD, TL, OMM, IL))], "%s e. KEx" % IL)
        # N is a successor: the spine's head at zero is the application itself
        w0 = p.st("ksp0", [p.st("opex", [], "%s e. _V" % w)], "( %s KSp (/) ) = %s" % (w, w))
        c4 = Ctx(p, (c3.t, "N = (/)"))
        ch4 = ch3 + [c4.H]
        t20 = c4.st("eqtrd", [c4.st("fveq2d", [c4.st("eqtrd", [c4.st("oveq2d", [c4.get("N = (/)")], "%s = ( %s KSp (/) )" % (SPN, w)), c4.st("a1i", [w0], "( %s KSp (/) ) = %s" % (w, w))], "%s = %s" % (SPN, w))], "( 1st ` %s ) = ( 1st ` %s )" % (SPN, w)),
                                c4.st("a1i", [p.st("op1st", [texl(p, "3o"), p.st("opex", [], "<. a , b >. e. _V")], "( 1st ` %s ) = 3o" % w)], "( 1st ` %s ) = 3o" % w)], "( 1st ` %s ) = 3o" % SPN)
        t2b = c4.st("eqtr3d", [t20, up(p, t2, "( 1st ` %s ) = 2o" % SPN, ch4)], "3o = 2o")
        nn0 = p.st("pm2.65da", [t2b, c4.st("a1i", [p.st("neii", [tag_ne(p, "3o", "2o")], "-. 3o = 2o")], "-. 3o = 2o")], "( %s -> -. N = (/) )" % c3.H)
        exs = c3.st("syl2anc", [n3, c3.st("neqned", [nn0], "N =/= (/)"), p.st("nnsuc", [], "( ( N e. _om /\\ N =/= (/) ) -> E. x1 e. _om N = suc x1 )")], "E. x1 e. _om N = suc x1")
        # the spine of S3: applications below N
        c5a = Ctx(p, (c3.t, "x1 e. _om"))
        c5 = Ctx(p, (c5a.t, "N = suc x1"))
        ch5 = ch3 + [c5a.H, c5.H]
        L5 = lambda lab, st: up(p, lab, st, ch5)
        xo, nx = c5.get("x1 e. _om"), c5.get("N = suc x1")
        a2w = p.st("op2nd", [texl(p, "3o"), p.st("opex", [], "<. a , b >. e. _V")], "( 2nd ` %s ) = <. a , b >." % w)
        f1w = p.st("eqtri", [p.st("fveq2i", [a2w], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. a , b >. )" % w), p.st("op1st", [vexl(p, "a"), vexl(p, "b")], "( 1st ` <. a , b >. ) = a")], "( 1st ` ( 2nd ` %s ) ) = a" % w)
        SUCW = lambda o: "( %s KSp suc %s ) = ( a KSp %s )" % (w, o, o)

        def sucw(cc, o, ol):
            k = cc.st("syl", [ol, p.st("kspsuc", [p.st("opex", [], "%s e. _V" % w)], "( %s e. _om -> ( %s KSp suc %s ) = ( ( 1st ` ( 2nd ` %s ) ) KSp %s ) )" % (o, w, o, w, o))],
                      "( %s KSp suc %s ) = ( ( 1st ` ( 2nd ` %s ) ) KSp %s )" % (w, o, w, o))
            return cc.st("eqtrd", [k, cc.st("a1i", [p.st("oveq1i", [f1w], "( ( 1st ` ( 2nd ` %s ) ) KSp %s ) = ( a KSp %s )" % (w, o, o))], "( ( 1st ` ( 2nd ` %s ) ) KSp %s ) = ( a KSp %s )" % (w, o, o))], SUCW(o))
        # a's spine: applications below x1, ending at the head constant
        ALLa = "A. o e. x1 ( 1st ` ( a KSp o ) ) = 3o"

        def pa(c6):
            ch6 = [c5.H, c6.H]
            ox = c6.get("v1 e. x1")
            x6 = up(p, xo, "x1 e. _om", ch6)
            vo = c6.st("syl2anc", [ox, x6, p.st("elnn", [], "( ( v1 e. x1 /\\ x1 e. _om ) -> v1 e. _om )")], "v1 e. _om")
            ord1 = c6.st("syl", [x6, p.st("nnord", [], "( x1 e. _om -> Ord x1 )")], "Ord x1")
            ss = c6.st("mpbid", [ox, c6.st("syl", [ord1, p.st("ordsucelsuc", [], "( Ord x1 -> ( v1 e. x1 <-> suc v1 e. suc x1 ) )")], "( v1 e. x1 <-> suc v1 e. suc x1 )")], "suc v1 e. suc x1")
            sv = c6.st("eleqtrrd", [ss, up(p, nx, "N = suc x1", ch6)], "suc v1 e. N")
            g0 = rsp_at(p, c6, "o", "suc v1", "N", lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (w, o), up(p, ao, ALLo, [c3.H, c5a.H, c5.H, c6.H]), sv)
            return c6.st("eqtr3d", [c6.st("fveq2d", [sucw(c6, "v1", vo)], "( 1st ` ( %s KSp suc v1 ) ) = ( 1st ` ( a KSp v1 ) )" % w), g0], "( 1st ` ( a KSp v1 ) ) = 3o")
        ala = ral_intro(p, c5, "o", "v1", "x1", lambda o: "( 1st ` ( a KSp %s ) ) = 3o" % o, pa)
        sx1 = c5.st("eqtrd", [c5.st("oveq2d", [nx], "%s = ( %s KSp suc x1 )" % (SPN, w)), sucw(c5, "x1", xo)], "%s = ( a KSp x1 )" % SPN)
        t2a = c5.st("eqtr3d", [c5.st("fveq2d", [sx1], "( 1st ` %s ) = ( 1st ` ( a KSp x1 ) )" % SPN), L5(t2, "( 1st ` %s ) = 2o" % SPN)], "( 1st ` ( a KSp x1 ) ) = 2o")
        nax = c5.st("neneqd", [c5.st("eqnetrd", [t2a, c5.st("a1i", [tag_ne(p, "2o", "3o")], "2o =/= 3o")], "( 1st ` ( a KSp x1 ) ) =/= 3o")], "-. ( 1st ` ( a KSp x1 ) ) = 3o")
        xn = c5.st("eleqtrrd", [c5.st("syl", [xo, p.st("sucidg", [], "( x1 e. _om -> x1 e. suc x1 )")], "x1 e. suc x1"), nx], "x1 e. N")
        SPA2a = SPA2("a", "x1")
        spa = c5.st("3jca", [ala, nax, xn], SPA2a)
        ITM = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (TRst("a"), o, TRst("a"), o, TRst("( a KAg %s )" % o))
        CONa = "( A. o e. x1 %s /\\ ( %s KSp x1 ) = %s )" % (ITM("o"), TRst("a"), TRst("( a KSp x1 )"))
        HSP = "( ( N e. _om /\\ M e. %s ) /\\ ( a e. KEx /\\ x1 e. _om /\\ %s ) )" % (DQ, SPA2a)
        hsp = c5.st("jca", [L5(nq, NQ), c5.st("3jca", [L5(ka, "a e. KEx"), xo, spa], "( a e. KEx /\\ x1 e. _om /\\ %s )" % SPA2a)], HSP)
        con = c5.st("syl", [hsp, p.st("krstspn", [], "( %s -> %s )" % (HSP, CONa))], CONa)
        ral1 = c5.st("syl", [c5.st("simpld", [con], "A. o e. x1 %s" % ITM("o")), p.st("ralimi", [p.st("simpl", [], "( %s -> ( 1st ` ( %s KSp o ) ) = 3o )" % (ITM("o"), TRst("a")))],
                                                                                          "( A. o e. x1 %s -> A. o e. x1 ( 1st ` ( %s KSp o ) ) = 3o )" % (ITM("o"), TRst("a")))],
                    "A. o e. x1 ( 1st ` ( %s KSp o ) ) = 3o" % TRst("a"))
        # S3's spine: applications below N
        s3v = p.st("opex", [], "%s e. _V" % S3)
        s30 = p.st("ksp0", [s3v], "( %s KSp (/) ) = %s" % (S3, S3))
        ar2 = p.st("op2nd", [texl(p, "3o"), p.st("opex", [], "<. %s , %s >. e. _V" % (TRst("a"), TRst("b")))], "( 2nd ` %s ) = <. %s , %s >." % (S3, TRst("a"), TRst("b")))
        f13 = p.st("eqtri", [p.st("fveq2i", [ar2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (S3, TRst("a"), TRst("b"))),
                             p.st("op1st", [p.st("fvex", [], "%s e. _V" % TRst("a")), p.st("fvex", [], "%s e. _V" % TRst("b"))], "( 1st ` <. %s , %s >. ) = %s" % (TRst("a"), TRst("b"), TRst("a")))],
                    "( 1st ` ( 2nd ` %s ) ) = %s" % (S3, TRst("a")))
        t3s = p.st("op1st", [texl(p, "3o"), p.st("opex", [], "<. %s , %s >. e. _V" % (TRst("a"), TRst("b")))], "( 1st ` %s ) = 3o" % S3)
        SALL = lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (S3, o)

        def ps(c6):
            ch6 = [c5.H, c6.H]
            on_ = c6.get("v1 e. N")
            c7 = Ctx(p, (c6.t, "v1 = (/)"))
            z7 = c7.st("eqtrd", [c7.st("fveq2d", [c7.st("eqtrd", [c7.st("oveq2d", [c7.get("v1 = (/)")], "( %s KSp v1 ) = ( %s KSp (/) )" % (S3, S3)), c7.st("a1i", [s30], "( %s KSp (/) ) = %s" % (S3, S3))], "( %s KSp v1 ) = %s" % (S3, S3))],
                                                    "( 1st ` ( %s KSp v1 ) ) = ( 1st ` %s )" % (S3, S3)), c7.st("a1i", [t3s], "( 1st ` %s ) = 3o" % S3)], SALL("v1"))
            c8 = Ctx(p, (c6.t, "-. v1 = (/)"))
            ch8 = ch6 + [c8.H]
            n8 = up(p, L5(c.get("N e. _om"), "N e. _om"), "N e. _om", [c5.H, c6.H, c8.H])
            vo8 = c8.st("syl2anc", [up(p, on_, "v1 e. N", [c6.H, c8.H]), n8, p.st("elnn", [], "( ( v1 e. N /\\ N e. _om ) -> v1 e. _om )")], "v1 e. _om")
            ex8 = c8.st("syl2anc", [vo8, c8.st("neqned", [c8.get("-. v1 = (/)")], "v1 =/= (/)"), p.st("nnsuc", [], "( ( v1 e. _om /\\ v1 =/= (/) ) -> E. u1 e. _om v1 = suc u1 )")], "E. u1 e. _om v1 = suc u1")
            c9a = Ctx(p, (c8.t, "u1 e. _om"))
            c9 = Ctx(p, (c9a.t, "v1 = suc u1"))
            ch9 = [c5.H, c6.H, c8.H, c9a.H, c9.H]
            uo, vs = c9.get("u1 e. _om"), c9.get("v1 = suc u1")
            sn9 = c9.st("eqeltrrd", [vs, up(p, on_, "v1 e. N", [c6.H, c8.H, c9a.H, c9.H])], "suc u1 e. N")
            sx9 = c9.st("eleqtrd", [sn9, up(p, nx, "N = suc x1", ch9)], "suc u1 e. suc x1")
            ux = c9.st("mpbird", [sx9, c9.st("syl", [c9.st("syl", [up(p, xo, "x1 e. _om", ch9), p.st("nnord", [], "( x1 e. _om -> Ord x1 )")], "Ord x1"), p.st("ordsucelsuc", [], "( Ord x1 -> ( u1 e. x1 <-> suc u1 e. suc x1 ) )")], "( u1 e. x1 <-> suc u1 e. suc x1 )")], "u1 e. x1")
            ra = rsp_at(p, c9, "o", "u1", "x1", lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (TRst("a"), o), up(p, ral1, "A. o e. x1 ( 1st ` ( %s KSp o ) ) = 3o" % TRst("a"), ch9), ux)
            k9 = c9.st("syl", [uo, p.st("kspsuc", [s3v], "( u1 e. _om -> ( %s KSp suc u1 ) = ( ( 1st ` ( 2nd ` %s ) ) KSp u1 ) )" % (S3, S3))], "( %s KSp suc u1 ) = ( ( 1st ` ( 2nd ` %s ) ) KSp u1 )" % (S3, S3))
            k9b = c9.st("eqtrd", [k9, c9.st("a1i", [p.st("oveq1i", [f13], "( ( 1st ` ( 2nd ` %s ) ) KSp u1 ) = ( %s KSp u1 )" % (S3, TRst("a")))], "( ( 1st ` ( 2nd ` %s ) ) KSp u1 ) = ( %s KSp u1 )" % (S3, TRst("a")))], "( %s KSp suc u1 ) = ( %s KSp u1 )" % (S3, TRst("a")))
            g9 = c9.st("eqtrd", [c9.st("fveq2d", [k9b], "( 1st ` ( %s KSp suc u1 ) ) = ( 1st ` ( %s KSp u1 ) )" % (S3, TRst("a"))), ra], SALL("suc u1"))
            g9b = c9.st("syl", [vs, p.st("!cong", [], "( v1 = suc u1 -> ( %s <-> %s ) )" % (SALL("v1"), SALL("suc u1")))], "( %s <-> %s )" % (SALL("v1"), SALL("suc u1")))
            g9c = c9.st("mpbird", [g9, g9b], SALL("v1"))
            r9 = p.st("rexlimdva", [p.st("ex", [g9c], "( %s -> ( v1 = suc u1 -> %s ) )" % (c9a.H, SALL("v1")))], "( %s -> ( E. u1 e. _om v1 = suc u1 -> %s ) )" % (c8.H, SALL("v1")))
            z8 = c8.st("mpd", [ex8, r9], SALL("v1"))
            return p.st("pm2.61dan", [z7, z8], "( %s -> %s )" % (c6.H, SALL("v1")))
        sall = ral_intro(p, c5, "o", "v1", "N", SALL, ps)
        n5 = L5(c.get("N e. _om"), "N e. _om")
        s3k5 = L5(s3k, "%s e. KEx" % S3)
        sxp = c5.st("simprd", [c5.st("syl3anc", [s3k5, n5, sall, p.st("kspex", [], "( ( %s e. KEx /\\ N e. _om /\\ A. o e. N %s ) -> ( ( %s KSp N ) e. KEx /\\ A. o e. N ( %s KAg o ) e. KEx ) )" % (S3, SALL("o"), S3, S3))],
                                                "( ( %s KSp N ) e. KEx /\\ A. o e. N ( %s KAg o ) e. KEx )" % (S3, S3))], "A. o e. N ( %s KAg o ) e. KEx" % S3)
        # the instantiation chain stays among expressions
        STEP = lambda k, z: "( %s %s %s ) e. KEx" % (k, FM, z)

        def pst(c6):
            ch6 = [c5.H, c6.H]
            kn = c6.get("k e. N")
            c7 = Ctx(p, (c6.t, "z e. KEx"))
            ch7 = ch6 + [c7.H]
            kn7 = up(p, kn, "k e. N", [c6.H, c7.H])
            ko = c7.st("syl2anc", [kn7, up(p, n5, "N e. _om", ch7), p.st("elnn", [], "( ( k e. N /\\ N e. _om ) -> k e. _om )")], "k e. _om")
            ag = rsp_at(p, c7, "o", "k", "N", lambda o: "( %s KAg %s ) e. KEx" % (S3, o), up(p, sxp, "A. o e. N ( %s KAg o ) e. KEx" % S3, ch7), kn7)
            agv = c7.st("syl2anc", [c7.st("a1i", [s3v], "%s e. _V" % S3), ko, p.st("kagval", [], "( ( %s e. _V /\\ k e. _om ) -> ( %s KAg k ) = %s )" % (S3, S3, ARG("k")))], "( %s KAg k ) = %s" % (S3, ARG("k")))
            agk = c7.st("eqeltrrd", [agv, ag], "%s e. KEx" % ARG("k"))
            VALk = "( ( KInst ` z ) ` <. %s , (/) >. )" % ARG("k")
            ik = c7.st("syl3anc", [c7.get("z e. KEx"), agk, c7.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("kinstex", [], "( ( z e. KEx /\\ %s e. KEx /\\ (/) e. _om ) -> %s e. KEx )" % (ARG("k"), VALk))], "%s e. KEx" % VALk)
            R1 = "( ( KInst ` y ) ` <. %s , (/) >. )" % ARG("k")
            ov = p.st("ovmpog", [p.st("!cong", [], "( i = k -> ( ( KInst ` y ) ` <. %s , (/) >. ) = %s )" % (ARG("i"), R1)), p.st("!cong", [], "( y = z -> %s = %s )" % (R1, VALk)), p.st("eqid", [], "%s = %s" % (FM, FM))],
                      "( ( k e. _om /\\ z e. _V /\\ %s e. _V ) -> ( k %s z ) = %s )" % (VALk, FM, VALk))
            ov2 = c7.st("syl3anc", [ko, c7.st("elexd", [c7.get("z e. KEx")], "z e. _V"), c7.st("a1i", [p.st("fvex", [], "%s e. _V" % VALk)], "%s e. _V" % VALk), ov], "( k %s z ) = %s" % (FM, VALk))
            st7 = c7.st("eqeltrd", [ov2, ik], STEP("k", "z"))
            return p.st("ralrimiva", [st7], "( %s -> A. z e. KEx %s )" % (c6.H, STEP("k", "z")))
        alst = ral_intro(p, c5, "w", "k", "N", lambda k: "A. z e. KEx %s" % STEP(k, "z"), pst)
        SQX = "( N e. _om /\\ %s e. KEx /\\ A. w e. N A. z e. KEx %s )" % (IL, STEP("w", "z"))
        sqx = c5.st("3jca", [n5, L5(ilk, "%s e. KEx" % IL), alst], SQX)
        GK = lambda k: "( %s ` %s )" % (SEQ, k)
        sq = c5.st("syl", [sqx, p.st("kseqomex", [p.st("eqid", [], "%s = %s" % (SEQ, SEQ))], "( %s -> A. k e. suc N %s e. KEx )" % (SQX, GK("k")))], "A. k e. suc N %s e. KEx" % GK("k"))
        mik = rsp_at(p, c5, "k", "N", "suc N", lambda k: "%s e. KEx" % GK(k), sq, c5.st("syl", [n5, p.st("sucidg", [], "( N e. _om -> N e. suc N )")], "N e. suc N"))
        r5 = p.st("rexlimdva", [p.st("ex", [mik], "( %s -> ( N = suc x1 -> %s e. KEx ) )" % (c5a.H, MI))], "( %s -> ( E. x1 e. _om N = suc x1 -> %s e. KEx ) )" % (c3.H, MI))
        mi3 = c3.st("mpd", [exs, r5], "%s e. KEx" % MI)
        cnf = Ctx(p, (c.t, "-. %s" % FULL))
        s3n = up(p, s3k, "%s e. KEx" % S3, [c.H, cnf.H])
        ic = p.st("ifclda", [mi3, s3n], "( %s -> %s e. KEx )" % (c.H, IFR))
        return c.st("eqeltrd", [kr, ic], PH(w))
    p, r = cases("krstex", "The restoration maps expressions to expressions when the templates are expressions.", KA, PH, case)
    p.done()


def gen_kseqomex():
    p = P("kseqomex", "Closure of an index-aware recursive definition: if the start lies in ` C ` and each step below ` N ` maps ` C ` into itself, the values up to ` N ` lie in ` C ` .", hyps=["kseqomex.1 |- G = seqom ( F , I )"])
    H = "( N e. _om /\\ I e. C /\\ A. w e. N A. z e. C ( w F z ) e. C )"
    PSI = lambda m: "( %s -> ( %s e. suc N -> ( G ` %s ) e. C ) )" % (H, m, m)
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI("m"), PSI(v))) for v in ("(/)", "j", "suc j", "k")]
    cb = Ctx(p, (H, "(/) e. suc N"))
    i0 = cb.st("simp2d", [cb.get(H)], "I e. C")
    g0 = cb.st("eqeltrd", [cb.st("syl", [cb.st("elexd", [i0], "I e. _V"), p.st("seqom0g", ["kseqomex.1"], "( I e. _V -> ( G ` (/) ) = I )")], "( G ` (/) ) = I"), i0], "( G ` (/) ) e. C")
    base = p.st("ex", [g0], PSI("(/)"))
    cs = Ctx(p, ((("j e. _om", PSI("j")), H), "suc j e. suc N"))
    jo = cs.get("j e. _om")
    hh = cs.get(H)
    no = cs.st("simp1d", [hh], "N e. _om")
    ordn = cs.st("syl", [no, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
    jn = cs.st("mpbird", [cs.get("suc j e. suc N"), cs.st("syl", [ordn, p.st("ordsucelsuc", [], "( Ord N -> ( j e. N <-> suc j e. suc N ) )")], "( j e. N <-> suc j e. suc N )")], "j e. N")
    jsn = cs.st("syl", [jn, p.st("elelsuc", [], "( j e. N -> j e. suc N )")], "j e. suc N")
    gj = cs.st("mpd", [jsn, cs.st("mpd", [hh, cs.get(PSI("j"))], "( j e. suc N -> ( G ` j ) e. C )")], "( G ` j ) e. C")
    al = cs.st("simp3d", [hh], "A. w e. N A. z e. C ( w F z ) e. C")
    r2 = p.st("rspc2v", [p.st("!cong", [], "( w = j -> ( ( w F z ) e. C <-> ( j F z ) e. C ) )"), p.st("!cong", [], "( z = ( G ` j ) -> ( ( j F z ) e. C <-> ( j F ( G ` j ) ) e. C ) )")],
               "( ( j e. N /\\ ( G ` j ) e. C ) -> ( A. w e. N A. z e. C ( w F z ) e. C -> ( j F ( G ` j ) ) e. C ) )")
    st = cs.st("sylc", [cs.st("jca", [jn, gj], "( j e. N /\\ ( G ` j ) e. C )"), al, r2], "( j F ( G ` j ) ) e. C")
    gs = cs.st("eqeltrd", [cs.st("syl", [jo, p.st("seqomsuc", ["kseqomex.1"], "( j e. _om -> ( G ` suc j ) = ( j F ( G ` j ) ) )")], "( G ` suc j ) = ( j F ( G ` j ) )"), st], "( G ` suc j ) e. C")
    s1 = p.st("ex", [gs], "( ( ( j e. _om /\\ %s ) /\\ %s ) -> ( suc j e. suc N -> ( G ` suc j ) e. C ) )" % (PSI("j"), H))
    s2 = p.st("ex", [s1], "( ( j e. _om /\\ %s ) -> %s )" % (PSI("j"), PSI("suc j")))
    s3 = p.st("ex", [s2], "( j e. _om -> ( %s -> %s ) )" % (PSI("j"), PSI("suc j")))
    fin = p.st("finds", f + [base, s3], "( k e. _om -> %s )" % PSI("k"))
    cf = Ctx(p, (H, "k e. suc N"))
    ko = cf.st("syl2anc", [cf.get("k e. suc N"), cf.st("syl", [cf.st("simp1d", [cf.get(H)], "N e. _om"), p.st("peano2", [], "( N e. _om -> suc N e. _om )")], "suc N e. _om"),
                           p.st("elnn", [], "( ( k e. suc N /\\ suc N e. _om ) -> k e. _om )")], "k e. _om")
    gk = cf.st("mpd", [cf.get("k e. suc N"), cf.st("mpd", [cf.get(H), cf.st("syl", [ko, fin], PSI("k"))], "( k e. suc N -> ( G ` k ) e. C )")], "( G ` k ) e. C")
    p.st("ralrimiva", [gk], "( %s -> A. k e. suc N ( G ` k ) e. C )" % H)
    p.done()


if __name__ == "__main__":
    gen_krstsp()
    gen_kex2l()
    gen_kseqomex()
    gen_krstex()
    open("k61c.msrc", "w").write("\n".join(kh.L) + "\n")
