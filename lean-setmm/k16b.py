#!/usr/bin/env python3
"""Step 4a (k16, the recursor's value, second part): the shape of the
recursor type ` ( KRt ` D ) ` : the chain of minor premises ( kseq ), and
the binder types and body of the whole telescope.  Writes k16b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up
from k13c import XT, CU, AW, ral_intro, rsp_at
from k16a import BD, DM, LIFT, INSL, RC, UL, pi_parts, SPA, RS, ARGSw, PARt, SHv, exl
from k15b import R0
import k12tpl as T


def tp(node, **ren):
    s = trep(node.pr(), "d", "D")
    for a, b in ren.items():
        s = trep(s, a, b)
    return s


MNk = lambda k: trep(trep(tp(T.MN(T.V("KK"))), "i", "i'"), "KK", k)
PIN = lambda k: "<. 5o , <. %s , <. (/) , (/) >. >. >." % MNk(k)
SEQF = "seqom ( ( k' e. _om , y' e. _V |-> %s ) , <. (/) , (/) >. )" % RC("y'", "k'", PIN("k'"))
SQ = lambda m: "( %s ` %s )" % (SEQF, m)
B0 = "<. (/) , (/) >."


def gen_kseq():
    p = P("kseq", "The chain of minor premises of the recursor type: an expression whose first ` N ` binder types are the minor premises, with body the bound variable ` 0 ` .")
    MK = lambda m: "A. k e. %s %s e. KEx" % (m, MNk("k"))
    CON = lambda m: "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (SQ(m), KPS(SQ(m), m), m, DM(SQ(m), "k"), MNk("k"), BD(SQ(m), m), B0)
    PH = lambda m: "( %s -> %s )" % (MK(m), CON(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    sq0 = p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQF, SEQF))], "( %s e. _V -> %s = %s )" % (B0, SQ("(/)"), B0))
    sq0b = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % B0), sq0], "%s = %s" % (SQ("(/)"), B0))
    bk = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)
    s0k = p.st("eqeltri", [sq0b, bk], "%s e. KEx" % SQ("(/)"))
    bd0 = p.st("ax-mp", [s0k, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (SQ("(/)"), BD(SQ("(/)"), "(/)"), SQ("(/)")))], "%s = %s" % (BD(SQ("(/)"), "(/)"), SQ("(/)")))
    b0 = p.st("3pm3.2i", [s0k, p.st("ral0", [], KPS(SQ("(/)"), "(/)")), p.st("pm3.2i", [p.st("ral0", [], "A. k e. (/) %s = %s" % (DM(SQ("(/)"), "k"), MNk("k"))), p.st("eqtri", [bd0, sq0b], "%s = %s" % (BD(SQ("(/)"), "(/)"), B0))],
                                                                                  "( A. k e. (/) %s = %s /\\ %s = %s )" % (DM(SQ("(/)"), "k"), MNk("k"), BD(SQ("(/)"), "(/)"), B0))], CON("(/)"))
    base = p.st("a1i", [b0], PH("(/)"))
    # step
    c = Ctx(p, (("n e. _om", PH("n")), MK("suc n")))
    sn, mk1 = c.get("n e. _om"), c.get(MK("suc n"))
    on = c.st("syl", [sn, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
    mkn = c.st("mpd", [mk1, c.st("a1i", [p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (MK("suc n"), MK("n")))], "( %s -> %s )" % (MK("suc n"), MK("n")))],
                                           "( %s -> %s )" % (MK("suc n"), MK("n")))], MK("n"))
    ih = c.st("mpd", [mkn, c.get(PH("n"))], CON("n"))
    yK, kpy = c.st("simp1d", [ih], "%s e. KEx" % SQ("n")), c.st("simp2d", [ih], KPS(SQ("n"), "n"))
    dmy = c.st("simpld", [c.st("simp3d", [ih], "( A. k e. n %s = %s /\\ %s = %s )" % (DM(SQ("n"), "k"), MNk("k"), BD(SQ("n"), "n"), B0))], "A. k e. n %s = %s" % (DM(SQ("n"), "k"), MNk("k")))
    nsn = c.st("syl", [sn, p.st("sucidg", [], "( n e. _om -> n e. suc n )")], "n e. suc n")
    mnn = rsp_at(p, c, "k", "n", "suc n", lambda k: "%s e. KEx" % MNk(k), mk1, nsn)
    pin = c.st("simp3d", [c.st("syl2anc", [mnn, c.st("a1i", [bk], "%s e. KEx" % B0), p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> ( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx ) )" % (MNk("n"), B0, MNk("n"), B0, MNk("n"), B0, PIN("n")))],
                                          "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (MNk("n"), B0, MNk("n"), B0, PIN("n")))], "%s e. KEx" % PIN("n"))
    Y2 = RC(SQ("n"), "n", PIN("n"))
    G = "( k' e. _om , y' e. _V |-> %s )" % RC("y'", "k'", PIN("k'"))
    ss = c.st("syl", [sn, p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (SEQF, SEQF))], "( n e. _om -> %s = ( n %s %s ) )" % (SQ("suc n"), G, SQ("n")))], "%s = ( n %s %s )" % (SQ("suc n"), G, SQ("n")))
    G2 = "( a e. _om , b e. _V |-> %s )" % RC("b", "a", PIN("a"))
    cbg = p.st("cbvmpov", [p.st("!cong", [], "( k' = a -> %s = %s )" % (RC("y'", "k'", PIN("k'")), RC("y'", "a", PIN("a")))), p.st("!cong", [], "( y' = b -> %s = %s )" % (RC("y'", "a", PIN("a")), RC("b", "a", PIN("a"))))],
               "%s = %s" % (G, G2))
    ov1 = c.st("a1i", [p.st("oveqi", [cbg], "( n %s %s ) = ( n %s %s )" % (G, SQ("n"), G2, SQ("n")))], "( n %s %s ) = ( n %s %s )" % (G, SQ("n"), G2, SQ("n")))
    ov2 = c.st("syl2anc", [sn, c.st("elexd", [yK], "%s e. _V" % SQ("n")),
                           p.st("ovmpo", [p.st("!cong", [], "( a = n -> %s = %s )" % (RC("b", "a", PIN("a")), RC("b", "n", PIN("n")))), p.st("!cong", [], "( b = %s -> %s = %s )" % (SQ("n"), RC("b", "n", PIN("n")), Y2)),
                                          p.st("eqid", [], "%s = %s" % (G2, G2)), p.st("fvex", [], "%s e. _V" % Y2)], "( ( n e. _om /\\ %s e. _V ) -> ( n %s %s ) = %s )" % (SQ("n"), G2, SQ("n"), Y2))],
               "( n %s %s ) = %s" % (G2, SQ("n"), Y2))
    ov = c.st("eqtrd", [ov1, ov2], "( n %s %s ) = %s" % (G, SQ("n"), Y2))
    sy = c.st("eqtrd", [ss, ov], "%s = %s" % (SQ("suc n"), Y2))
    KD = "( %s e. KEx /\\ %s /\\ ( A. k e. n %s = %s /\\ %s = %s ) )" % (Y2, KPS(Y2, "n"), DM(Y2, "k"), DM(SQ("n"), "k"), BD(Y2, "n"), PIN("n"))
    kd = c.st("syl2anc", [c.st("3jca", [yK, sn, kpy], "( %s e. KEx /\\ n e. _om /\\ %s )" % (SQ("n"), KPS(SQ("n"), "n"))), pin,
                          p.st("kdmrc", [], "( ( ( %s e. KEx /\\ n e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (SQ("n"), KPS(SQ("n"), "n"), PIN("n"), KD))], KD)
    y2K, kp2 = c.st("simp1d", [kd], "%s e. KEx" % Y2), c.st("simp2d", [kd], KPS(Y2, "n"))
    kd3 = c.st("simp3d", [kd], "( A. k e. n %s = %s /\\ %s = %s )" % (DM(Y2, "k"), DM(SQ("n"), "k"), BD(Y2, "n"), PIN("n")))
    dm2, bdn = c.st("simpld", [kd3], "A. k e. n %s = %s" % (DM(Y2, "k"), DM(SQ("n"), "k"))), c.st("simprd", [kd3], "%s = %s" % (BD(Y2, "n"), PIN("n")))
    o1, o23 = pi_parts(p, c, PIN("n"), MNk("n"), B0)
    t5 = c.st("eqtrd", [c.st("fveq2d", [bdn], "( 1st ` %s ) = ( 1st ` %s )" % (BD(Y2, "n"), PIN("n"))), c.st("a1i", [o1], "( 1st ` %s ) = 5o" % PIN("n"))], "( 1st ` %s ) = 5o" % BD(Y2, "n"))
    tdm = c.st("eqtrd", [c.st("fveq2d", [c.st("fveq2d", [bdn], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(Y2, "n"), PIN("n")))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(Y2, "n"), PIN("n"))), c.st("a1i", [o23], "( 1st ` ( 2nd ` %s ) ) = %s" % (PIN("n"), MNk("n")))],
               "%s = %s" % (DM(Y2, "n"), MNk("n")))

    def pk(c2):
        ch2 = [c.H, c2.H]
        a = c2.get("a e. suc n")
        GG = "( ( 1st ` %s ) = 5o /\\ %s = %s )" % (BD(Y2, "a"), DM(Y2, "a"), MNk("a"))
        c3 = Ctx(p, (c2.t, "a e. n"))
        ch3 = ch2 + [c3.H]
        an = c3.get("a e. n")
        k5 = rsp_at(p, c3, "k", "a", "n", lambda k: "( 1st ` %s ) = 5o" % BD(Y2, k), up(p, kp2, KPS(Y2, "n"), ch3), an)
        d1 = rsp_at(p, c3, "k", "a", "n", lambda k: "%s = %s" % (DM(Y2, k), DM(SQ("n"), k)), up(p, dm2, "A. k e. n %s = %s" % (DM(Y2, "k"), DM(SQ("n"), "k")), ch3), an)
        d2 = rsp_at(p, c3, "k", "a", "n", lambda k: "%s = %s" % (DM(SQ("n"), k), MNk(k)), up(p, dmy, "A. k e. n %s = %s" % (DM(SQ("n"), "k"), MNk("k")), ch3), an)
        g1 = c3.st("jca", [k5, c3.st("eqtrd", [d1, d2], "%s = %s" % (DM(Y2, "a"), MNk("a")))], GG)
        c4 = Ctx(p, (c2.t, "a = n"))
        ch4 = ch2 + [c4.H]
        an4 = c4.get("a = n")
        g2a = c4.st("jca", [up(p, t5, "( 1st ` %s ) = 5o" % BD(Y2, "n"), ch4), up(p, tdm, "%s = %s" % (DM(Y2, "n"), MNk("n")), ch4)], "( ( 1st ` %s ) = 5o /\\ %s = %s )" % (BD(Y2, "n"), DM(Y2, "n"), MNk("n")))
        g2 = c4.st("mpbird", [g2a, c4.st("syl", [an4, p.st("!cong", [], "( a = n -> ( %s <-> ( ( 1st ` %s ) = 5o /\\ %s = %s ) ) )" % (GG, BD(Y2, "n"), DM(Y2, "n"), MNk("n")))],
                                          "( %s <-> ( ( 1st ` %s ) = 5o /\\ %s = %s ) )" % (GG, BD(Y2, "n"), DM(Y2, "n"), MNk("n")))], GG)
        return p.st("mpjaodan", [g1, g2, c2.st("syl", [a, p.st("elsuci", [], "( a e. suc n -> ( a e. n \\/ a = n ) )")], "( a e. n \\/ a = n )")], "( %s -> %s )" % (c2.H, GG))
    PK = lambda k: "( ( 1st ` %s ) = 5o /\\ %s = %s )" % (BD(Y2, k), DM(Y2, k), MNk(k))
    allk = ral_intro(p, c, "k", "a", "suc n", PK, pk)
    k5 = ral_intro(p, c, "k", "b", "suc n", lambda k: "( 1st ` %s ) = 5o" % BD(Y2, k),
                   lambda c2: c2.st("simpld", [rsp_at(p, c2, "k", "b", "suc n", PK, up(p, allk, "A. k e. suc n %s" % PK("k"), [c.H, c2.H]), c2.get("b e. suc n"))], "( 1st ` %s ) = 5o" % BD(Y2, "b")))
    dm = ral_intro(p, c, "k", "b", "suc n", lambda k: "%s = %s" % (DM(Y2, k), MNk(k)),
                   lambda c2: c2.st("simprd", [rsp_at(p, c2, "k", "b", "suc n", PK, up(p, allk, "A. k e. suc n %s" % PK("k"), [c.H, c2.H]), c2.get("b e. suc n"))], "%s = %s" % (DM(Y2, "b"), MNk("b"))))
    # body after suc n
    one = p.st("df-1o", [], "1o = suc (/)")
    o1o = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("peano2", [], "( (/) e. _om -> suc (/) e. _om )")], "suc (/) e. _om")
    ono = p.st("eqeltri", [one, o1o], "1o e. _om")
    bc = c.st("syl2anc", [c.st("jca", [y2K, kp2], "( %s e. KEx /\\ %s )" % (Y2, KPS(Y2, "n"))), c.st("jca", [sn, c.st("a1i", [ono], "1o e. _om")], "( n e. _om /\\ 1o e. _om )"),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( n e. _om /\\ 1o e. _om ) ) -> %s = %s )" % (Y2, KPS(Y2, "n"), BD(BD(Y2, "n"), "1o"), BD(Y2, "( n +o 1o )")))],
              "%s = %s" % (BD(BD(Y2, "n"), "1o"), BD(Y2, "( n +o 1o )")))
    n1 = c.st("eqtrd", [c.st("a1i", [p.st("oveq2i", [one], "( n +o 1o ) = ( n +o suc (/) )")], "( n +o 1o ) = ( n +o suc (/) )"),
                        c.st("eqtrd", [c.st("syl2anc", [sn, c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("nnasuc", [], "( ( n e. _om /\\ (/) e. _om ) -> ( n +o suc (/) ) = suc ( n +o (/) ) )")], "( n +o suc (/) ) = suc ( n +o (/) )"),
                                       c.st("suceqd", [c.st("syl", [sn, p.st("nna0", [], "( n e. _om -> ( n +o (/) ) = n )")], "( n +o (/) ) = n")], "suc ( n +o (/) ) = suc n")], "( n +o suc (/) ) = suc n")], "( n +o 1o ) = suc n")
    b1, b1t = rw(p, c, bc, "%s = %s" % (BD(BD(Y2, "n"), "1o"), BD(Y2, "( n +o 1o )")), n1, "( n +o 1o )", "suc n")
    b2 = c.st("fveq1d", [c.st("fveq2d", [bdn], "( KBd ` %s ) = ( KBd ` %s )" % (BD(Y2, "n"), PIN("n")))], "%s = %s" % (BD(BD(Y2, "n"), "1o"), BD(PIN("n"), "1o")))
    vM = p.st("fvex", [], "%s e. _V" % MNk("n"))
    vB = p.st("opex", [], "%s e. _V" % B0)
    b3a = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kbdsuc", [vM, vB], "( (/) e. _om -> %s = %s )" % (BD(PIN("n"), "suc (/)"), BD(B0, "(/)")))], "%s = %s" % (BD(PIN("n"), "suc (/)"), BD(B0, "(/)")))
    b3b = p.st("ax-mp", [bk, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (B0, BD(B0, "(/)"), B0))], "%s = %s" % (BD(B0, "(/)"), B0))
    b3 = c.st("a1i", [p.st("eqtri", [p.st("eqtri", [p.st("fveq2i", [one], "%s = %s" % (BD(PIN("n"), "1o"), BD(PIN("n"), "suc (/)"))), b3a], "%s = %s" % (BD(PIN("n"), "1o"), BD(B0, "(/)"))), b3b],
                                    "%s = %s" % (BD(PIN("n"), "1o"), B0))], "%s = %s" % (BD(PIN("n"), "1o"), B0))
    bs = c.st("eqtr3d", [b1, c.st("eqtrd", [b2, b3], "%s = %s" % (BD(BD(Y2, "n"), "1o"), B0))], "%s = %s" % (BD(Y2, "suc n"), B0))
    # transfer to SQ ( suc n )
    con2 = c.st("3jca", [y2K, k5, c.st("jca", [dm, bs], "( A. k e. suc n %s = %s /\\ %s = %s )" % (DM(Y2, "k"), MNk("k"), BD(Y2, "suc n"), B0))],
                "( %s e. KEx /\\ %s /\\ ( A. k e. suc n %s = %s /\\ %s = %s ) )" % (Y2, KPS(Y2, "suc n"), DM(Y2, "k"), MNk("k"), BD(Y2, "suc n"), B0))
    cg = c.st("syl", [sy, p.st("!cong", [], "( %s = %s -> ( %s <-> ( %s e. KEx /\\ %s /\\ ( A. k e. suc n %s = %s /\\ %s = %s ) ) ) )" % (SQ("suc n"), Y2, CON("suc n"), Y2, KPS(Y2, "suc n"), DM(Y2, "k"), MNk("k"), BD(Y2, "suc n"), B0))],
              "( %s <-> ( %s e. KEx /\\ %s /\\ ( A. k e. suc n %s = %s /\\ %s = %s ) ) )" % (CON("suc n"), Y2, KPS(Y2, "suc n"), DM(Y2, "k"), MNk("k"), BD(Y2, "suc n"), B0))
    g = c.st("mpbird", [con2, cg], CON("suc n"))
    s1 = p.st("ex", [g], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st = p.st("ex", [s1], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( N e. _om -> %s )" % PH("N"))
    cf = Ctx(p, ("N e. _om", MK("N")))
    cf.st("mpd", [cf.get(MK("N")), cf.st("syl", [cf.get("N e. _om"), fin], PH("N"))], CON("N"))
    p.done()


# ------------------------------------------------------------------ level list and spines of bound variables
LG = "( 1st ` ( 2nd ` ( 2nd ` D ) ) )"
US1 = "( i' e. _om |-> <. 4o , i' >. )"
US2 = "( i' e. _om |-> <. 4o , suc i' >. )"
USp = "if ( %s = (/) , %s , %s )" % (LG, US1, US2)
KLO = "( ( KLv ` _om ) ^m _om )"


def gen_kexus():
    p = P("kexus", "The level list of the recursor's use of the declaration is a list of levels.")
    omp = p.st("pwidg", [], "( _om e. _V -> _om e. ~P _om )")
    omp2 = p.st("ax-mp", [p.st("omex", [], "_om e. _V"), omp], "_om e. ~P _om")

    def fl(F, sucq):
        arg = "suc i'" if sucq else "i'"
        c = Ctx(p, "i' e. _om")
        io = c.get("i' e. _om")
        ao = c.st("syl", [io, p.st("peano2", [], "( i' e. _om -> suc i' e. _om )")], "suc i' e. _om") if sucq else io
        v = c.st("syl2anc", [c.st("a1i", [omp2], "_om e. ~P _om"), ao, p.st("kulvp", [], "( ( _om e. ~P _om /\\ %s e. _om ) -> <. 4o , %s >. e. ( KLv ` _om ) )" % (arg, arg))], "<. 4o , %s >. e. ( KLv ` _om )" % arg)
        f = p.st("fmpti", [p.st("eqid", [], "%s = %s" % (F, F)), v], "%s : _om --> ( KLv ` _om )" % F)
        m = p.st("elmapg", [], "( ( ( KLv ` _om ) e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> ( KLv ` _om ) ) )" % (F, KLO, F))
        m2 = p.st("mp2an", [p.st("fvex", [], "( KLv ` _om ) e. _V"), p.st("omex", [], "_om e. _V"), m], "( %s e. %s <-> %s : _om --> ( KLv ` _om ) )" % (F, KLO, F))
        return p.st("mpbir", [f, m2], "%s e. %s" % (F, KLO))
    p.st("ifcli", [fl(US1, False), fl(US2, True)], "%s e. %s" % (USp, KLO))
    p.done()


def gen_kbaex():
    p = P("kbaex", "An expression applied to a run of bound variables is an expression.")
    BA = lambda h, m, s_: "( ( KBa ` <. %s , %s >. ) ` %s )" % (h, m, s_)
    BOD = lambda m: "A. h e. KEx A. s e. _om %s e. KEx" % BA("h", m, "s")
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, BOD("m"), BOD(v))) for v in ("(/)", "n", "suc n", "C")]
    c0 = Ctx(p, ("h e. KEx", "s e. _om"))
    k0 = c0.st("syl", [c0.get("s e. _om"), p.st("kba0", [p.st("vex", [], "h e. _V")], "( s e. _om -> %s = h )" % BA("h", "(/)", "s"))], "%s = h" % BA("h", "(/)", "s"))
    b0 = c0.st("eqeltrd", [k0, c0.get("h e. KEx")], "%s e. KEx" % BA("h", "(/)", "s"))
    base = p.st("rgen2", [b0], BOD("(/)"))
    c = Ctx(p, (("n e. _om", BOD("n")), ("g e. KEx", "t e. _om")))
    sn, sg, st_ = c.get("n e. _om"), c.get("g e. KEx"), c.get("t e. _om")
    sto = c.st("syl", [st_, p.st("peano2", [], "( t e. _om -> suc t e. _om )")], "suc t e. _om")
    ih = c.get(BOD("n"))
    i1 = c.st("sylc", [c.st("jca", [sg, sto], "( g e. KEx /\\ suc t e. _om )"), ih,
                       p.st("rspc2v", [p.st("!cong", [], "( h = g -> ( %s e. KEx <-> %s e. KEx ) )" % (BA("h", "n", "s"), BA("g", "n", "s"))),
                                       p.st("!cong", [], "( s = suc t -> ( %s e. KEx <-> %s e. KEx ) )" % (BA("g", "n", "s"), BA("g", "n", "suc t")))],
                            "( ( g e. KEx /\\ suc t e. _om ) -> ( %s -> %s e. KEx ) )" % (BOD("n"), BA("g", "n", "suc t")))], "%s e. KEx" % BA("g", "n", "suc t"))
    bv = c.st("syl", [st_, p.st("kexbv", [], "( t e. _om -> <. (/) , t >. e. KEx )")], "<. (/) , t >. e. KEx")
    NODE = "<. 3o , <. %s , <. (/) , t >. >. >." % BA("g", "n", "suc t")
    kb = c.st("simp1d", [c.st("syl2anc", [i1, bv, p.st("kexbin", [], "( ( %s e. KEx /\\ <. (/) , t >. e. KEx ) -> ( %s e. KEx /\\ <. 4o , <. %s , <. (/) , t >. >. >. e. KEx /\\ <. 5o , <. %s , <. (/) , t >. >. >. e. KEx ) )" % (
        BA("g", "n", "suc t"), NODE, BA("g", "n", "suc t"), BA("g", "n", "suc t")))], "( %s e. KEx /\\ <. 4o , <. %s , <. (/) , t >. >. >. e. KEx /\\ <. 5o , <. %s , <. (/) , t >. >. >. e. KEx )" % (NODE, BA("g", "n", "suc t"), BA("g", "n", "suc t")))], "%s e. KEx" % NODE)
    ks = c.st("syl2anc", [sn, st_, p.st("kbas", [p.st("vex", [], "g e. _V")], "( ( n e. _om /\\ t e. _om ) -> %s = %s )" % (BA("g", "suc n", "t"), NODE))], "%s = %s" % (BA("g", "suc n", "t"), NODE))
    g1 = c.st("eqeltrd", [ks, kb], "%s e. KEx" % BA("g", "suc n", "t"))
    r = p.st("ralrimivva", [g1], "( ( n e. _om /\\ %s ) -> A. g e. KEx A. t e. _om %s e. KEx )" % (BOD("n"), BA("g", "suc n", "t")))
    cb = p.st("cbvral2vw", [p.st("!cong", [], "( g = h -> ( %s e. KEx <-> %s e. KEx ) )" % (BA("g", "suc n", "t"), BA("h", "suc n", "t"))), p.st("!cong", [], "( t = s -> ( %s e. KEx <-> %s e. KEx ) )" % (BA("h", "suc n", "t"), BA("h", "suc n", "s")))],
               "( A. g e. KEx A. t e. _om %s e. KEx <-> %s )" % (BA("g", "suc n", "t"), BOD("suc n")))
    r2 = p.st("sylib", [r, cb], "( ( n e. _om /\\ %s ) -> %s )" % (BOD("n"), BOD("suc n")))
    stp = p.st("ex", [r2], "( n e. _om -> ( %s -> %s ) )" % (BOD("n"), BOD("suc n")))
    fin = p.st("finds", f + [base, stp], "( C e. _om -> %s )" % BOD("C"))
    cf = Ctx(p, ("H e. KEx", "C e. _om", "S e. _om"))
    al = cf.st("syl", [cf.get("C e. _om"), fin], BOD("C"))
    r3 = p.st("rspc2v", [p.st("!cong", [], "( h = H -> ( %s e. KEx <-> %s e. KEx ) )" % (BA("h", "C", "s"), BA("H", "C", "s"))), p.st("!cong", [], "( s = S -> ( %s e. KEx <-> %s e. KEx ) )" % (BA("H", "C", "s"), BA("H", "C", "S")))],
               "( ( H e. KEx /\\ S e. _om ) -> ( %s -> %s e. KEx ) )" % (BOD("C"), BA("H", "C", "S")))
    cf.st("sylc", [cf.st("jca", [cf.get("H e. KEx"), cf.get("S e. _om")], "( H e. KEx /\\ S e. _om )"), al, r3], "%s e. KEx" % BA("H", "C", "S"))
    p.done()



# ------------------------------------------------------------------ the recursor type with primed bound variables
RTo = tp(T.RT)
A1p = trep(tp(T.A1), "i", "i'")
MTp = trep(tp(T.MT), "i", "i'")
IDXp = trep(tp(T.IDXTEL), "i", "i'")
Mm = "dom ( 2nd ` ( 2nd ` ( 2nd ` D ) ) )"
Pp, Qq = "( 1st ` ( 1st ` ( 2nd ` D ) ) )", "( 2nd ` ( 1st ` ( 2nd ` D ) ) )"
CH = RC(SQ(Mm), Mm, IDXp)
PIT = "<. 5o , <. %s , %s >. >." % (MTp, CH)
RTp = RC(A1p, Pp, PIT)


def gen_krtp():
    p = P("krtp", "The recursor type with its bound variables renamed.")
    ri = trep(RTo, "i", "i'")
    MPo = "( k e. _om , y e. _V |-> %s )" % trep(RC("y'", "k'", PIN("k'")), "k'", "k").replace("y'", "y")
    MPp = "( k' e. _om , y' e. _V |-> %s )" % RC("y'", "k'", PIN("k'"))
    assert MPo in ri, "mpo"
    assert ri.replace(MPo, MPp) == RTp, "rt"
    RTd = T.RT.pr()
    dk = p.st("df-krt", [], "KRt = ( d e. _V |-> %s )" % RTd)
    import re as _re
    MPd = "( k e. _om , y e. _V |-> %s )" % trep(trep(RC("y'", "k'", trep(PIN("k'"), "i'", "i")), "k'", "k"), "y'", "y").replace(" D ", " d ")
    MPD = MPd.replace(" d ", " D ")
    SQd, SQD = "seqom ( %s , <. (/) , (/) >. )" % MPd, "seqom ( %s , <. (/) , (/) >. )" % MPD
    assert SQd in RTd and SQD in RTo, "seq"
    g1 = p.st("!cong", [], "( d = D -> %s = %s )" % (MPd, MPD))
    sqe = p.st("seqomeq12", [], "( ( %s = %s /\\ <. (/) , (/) >. = <. (/) , (/) >. ) -> %s = %s )" % (MPd, MPD, SQd, SQD))
    g2 = p.st("sylancl", [g1, p.st("eqid", [], "<. (/) , (/) >. = <. (/) , (/) >."), sqe], "( d = D -> %s = %s )" % (SQd, SQD))
    RT1 = RTd.replace(SQd, SQD)
    g3 = p.st("syl", [g2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SQd, SQD, RTd, RT1))], "( d = D -> %s = %s )" % (RTd, RT1))
    g4 = p.st("!cong", [], "( d = D -> %s = %s )" % (RT1, RTo))
    g5 = p.st("eqtrd", [g3, g4], "( d = D -> %s = %s )" % (RTd, RTo))
    f1 = p.st("fvmpt", [g5, dk, p.st("fvex", [], "%s e. _V" % RTo)], "( D e. _V -> ( KRt ` D ) = %s )" % RTo)
    U1o, U2o = "( i e. _om |-> <. 4o , i >. )", "( i e. _om |-> <. 4o , suc i >. )"
    e1 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , i >. = <. 4o , i' >. )")], "%s = %s" % (U1o, US1))
    e2 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , suc i >. = <. 4o , suc i' >. )")], "%s = %s" % (U2o, US2))
    MPoo = MPo.replace(US1, U1o).replace(US2, U2o)
    assert MPoo in RTo
    SEQo = "seqom ( %s , <. (/) , (/) >. )" % MPoo
    SEQp = "seqom ( %s , <. (/) , (/) >. )" % MPp
    assert SEQo in RTo
    MPa = MPoo.replace(U1o, US1)
    m1 = p.st("ax-mp", [e1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (U1o, US1, MPoo, MPa))], "%s = %s" % (MPoo, MPa))
    m2 = p.st("ax-mp", [e2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (U2o, US2, MPa, MPo))], "%s = %s" % (MPa, MPo))
    Cb = lambda k_, y_: trep(trep(RC("y'", "k'", PIN("k'")), "k'", k_), "y'", y_)
    e3 = p.st("cbvmpov", [p.st("!cong", [], "( k = k' -> %s = %s )" % (Cb("k", "y"), Cb("k'", "y"))), p.st("!cong", [], "( y = y' -> %s = %s )" % (Cb("k'", "y"), Cb("k'", "y'")))], "%s = %s" % (MPo, MPp))
    mm = p.st("eqtri", [p.st("eqtri", [m1, m2], "%s = %s" % (MPoo, MPo)), e3], "%s = %s" % (MPoo, MPp))
    sq = p.st("seqomeq12", [], "( ( %s = %s /\\ <. (/) , (/) >. = <. (/) , (/) >. ) -> %s = %s )" % (MPoo, MPp, SEQo, SEQp))
    sq2 = p.st("mp2an", [mm, p.st("eqid", [], "<. (/) , (/) >. = <. (/) , (/) >."), sq], "%s = %s" % (SEQo, SEQp))
    RTs = RTo.replace(SEQo, SEQp)
    r0 = p.st("ax-mp", [sq2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SEQo, SEQp, RTo, RTs))], "%s = %s" % (RTo, RTs))
    RTa = RTs.replace(U1o, US1)
    RTb = RTa.replace(U2o, US2)
    assert RTb == RTp
    r1 = p.st("ax-mp", [e1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (U1o, US1, RTs, RTa))], "%s = %s" % (RTs, RTa))
    r2 = p.st("ax-mp", [e2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (U2o, US2, RTa, RTb))], "%s = %s" % (RTa, RTb))
    r = p.st("eqtri", [p.st("eqtri", [r0, r1], "%s = %s" % (RTo, RTa)), r2], "%s = %s" % (RTo, RTp))
    p.st("eqtrdi", [f1, r], "( D e. _V -> ( KRt ` D ) = %s )" % RTp)
    p.done()



# ------------------------------------------------------------------ the minor premise of constructor J
CSs = "( 2nd ` ( 2nd ` ( 2nd ` D ) ) )"
Cs = lambda j: "( 1st ` ( 2nd ` ( %s ` %s ) ) )" % (CSs, j)
Fs = lambda j: "( 2nd ` ( 2nd ` ( %s ` %s ) ) )" % (CSs, j)
Ks = lambda j: "( 1st ` ( %s ` %s ) )" % (CSs, j)
Bs = lambda j: BD(Cs(j), "( %s +o %s )" % (Pp, Fs(j)))
Cp = lambda j: INSL(Cs(j), USp)
Lj = lambda j: LIFT(BD(Cp(j), Pp), "suc %s" % j, "(/)")
CTs = lambda j: "( ( KBa ` <. ( ( KBa ` <. <. 2o , <. %s , %s >. >. , %s >. ) ` suc ( %s +o %s ) ) , %s >. ) ` (/) )" % (Ks(j), USp, Pp, Fs(j), j, Fs(j))
HDs = lambda j: "<. (/) , ( %s +o %s ) >." % (Fs(j), j)
RSs = lambda j: RS(BD(Lj(j), Fs(j)), Qq, HDs(j))
CODs = lambda j: "<. 3o , <. %s , %s >. >." % (RSs(j), CTs(j))
assert MNk("J") == RC(Lj("J"), Fs("J"), CODs("J")), "mn"
LB = lambda j: LIFT(INSL(Bs(j), USp), "suc %s" % j, Fs(j))


def gen_kmn():
    p = P("kmn", "The minor premise of constructor ` J ` in the recursor type: its binder types, its codomain spine, and that it is an expression.")
    J = "J"
    HJ_t = (("S e. %s" % D1, "T e. %s" % D3), ("D e. _V", "%s e. _om" % Pp, "%s e. _om" % Qq), (("J e. _om", "%s e. KEx" % Cs(J), "%s e. _om" % Fs(J)), ("%s e. _om" % Ks(J), KPS(Cs(J), "( %s +o %s )" % (Pp, Fs(J))), SPA(Bs(J), Qq))))
    c = Ctx(p, HJ_t)
    g = c.get
    sP, sQ, sJ, sC, sF, sK, kpC, spB = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("J e. _om"), g("%s e. KEx" % Cs(J)), g("%s e. _om" % Fs(J)), g("%s e. _om" % Ks(J)), g(KPS(Cs(J), "( %s +o %s )" % (Pp, Fs(J)))), g(SPA(Bs(J), Qq))
    NJ = "( %s +o %s )" % (Pp, Fs(J))
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    nj = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Fs(J), NJ))], "%s e. _om" % NJ)
    KI1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (Cp(J), KPS(Cp(J), NJ), NJ, DM(Cp(J), "k"), INSL(DM(Cs(J), "k"), USp), BD(Cp(J), NJ), INSL(Bs(J), USp))
    ki = c.st("syl2anc", [c.st("3jca", [sC, nj, kpC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Cs(J), NJ, KPS(Cs(J), NJ))), us,
                          p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (Cs(J), NJ, KPS(Cs(J), NJ), USp, KLO, KI1))], KI1)
    cpK, kpCp = c.st("simp1d", [ki], "%s e. KEx" % Cp(J)), c.st("simp2d", [ki], KPS(Cp(J), NJ))
    bdCp = c.st("simprd", [c.st("simp3d", [ki], "( A. k e. %s %s = %s /\\ %s = %s )" % (NJ, DM(Cp(J), "k"), INSL(DM(Cs(J), "k"), USp), BD(Cp(J), NJ), INSL(Bs(J), USp)))], "%s = %s" % (BD(Cp(J), NJ), INSL(Bs(J), USp)))
    ss = c.st("syl2anc", [sP, sF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs(J), Pp, NJ))], "%s C_ %s" % (Pp, NJ))
    kpP = c.st("mpd", [kpCp, c.st("syl", [ss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NJ, KPS(Cp(J), NJ), KPS(Cp(J), Pp)))], "( %s -> %s )" % (KPS(Cp(J), NJ), KPS(Cp(J), Pp)))], KPS(Cp(J), Pp))
    bK = c.st("syl3anc", [cpK, sP, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cp(J), Pp, KPS(Cp(J), Pp), BD(Cp(J), Pp)))], "%s e. KEx" % BD(Cp(J), Pp))
    kpb = c.st("syl2anc", [c.st("jca", [cpK, kpCp], "( %s e. KEx /\\ %s )" % (Cp(J), KPS(Cp(J), NJ))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, Fs(J))),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (Cp(J), KPS(Cp(J), NJ), Pp, Fs(J), KPS(BD(Cp(J), Pp), Fs(J))))], KPS(BD(Cp(J), Pp), Fs(J)))
    sj = c.st("syl", [sJ, p.st("peano2", [], "( J e. _om -> suc J e. _om )")], "suc J e. _om")
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (Lj(J), KPS(Lj(J), Fs(J)), Fs(J), DM(Lj(J), "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "suc J", "( (/) +o k )"), BD(Lj(J), Fs(J)), LIFT(BD(BD(Cp(J), Pp), Fs(J)), "suc J", "( (/) +o %s )" % Fs(J)))
    kl = c.st("syl2anc", [c.st("3jca", [bK, sF, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BD(Cp(J), Pp), Fs(J), KPS(BD(Cp(J), Pp), Fs(J)))), c.st("jca", [sj, z0], "( suc J e. _om /\\ (/) e. _om )"),
                          p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( suc J e. _om /\\ (/) e. _om ) ) -> %s )" % (BD(Cp(J), Pp), Fs(J), KPS(BD(Cp(J), Pp), Fs(J)), KL))], KL)
    lK, kpL = c.st("simp1d", [kl], "%s e. KEx" % Lj(J)), c.st("simp2d", [kl], KPS(Lj(J), Fs(J)))
    kl3 = c.st("simp3d", [kl], "( A. k e. %s %s = %s /\\ %s = %s )" % (Fs(J), DM(Lj(J), "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "suc J", "( (/) +o k )"), BD(Lj(J), Fs(J)), LIFT(BD(BD(Cp(J), Pp), Fs(J)), "suc J", "( (/) +o %s )" % Fs(J))))
    dmL = c.st("simpld", [kl3], "A. k e. %s %s = %s" % (Fs(J), DM(Lj(J), "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "suc J", "( (/) +o k )")))
    bL0 = c.st("simprd", [kl3], "%s = %s" % (BD(Lj(J), Fs(J)), LIFT(BD(BD(Cp(J), Pp), Fs(J)), "suc J", "( (/) +o %s )" % Fs(J))))
    bc = c.st("syl2anc", [c.st("jca", [cpK, kpP], "( %s e. KEx /\\ %s )" % (Cp(J), KPS(Cp(J), Pp))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, Fs(J))),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s = %s )" % (Cp(J), KPS(Cp(J), Pp), Pp, Fs(J), BD(BD(Cp(J), Pp), Fs(J)), BD(Cp(J), NJ)))], "%s = %s" % (BD(BD(Cp(J), Pp), Fs(J)), BD(Cp(J), NJ)))
    bc2 = c.st("eqtrd", [bc, bdCp], "%s = %s" % (BD(BD(Cp(J), Pp), Fs(J)), INSL(Bs(J), USp)))
    f0 = c.st("syl", [sF, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (Fs(J), Fs(J), Fs(J)))], "( (/) +o %s ) = %s" % (Fs(J), Fs(J)))
    t1 = c.st("syl", [bc2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BD(BD(Cp(J), Pp), Fs(J)), INSL(Bs(J), USp), LIFT(BD(BD(Cp(J), Pp), Fs(J)), "suc J", "( (/) +o %s )" % Fs(J)), LIFT(INSL(Bs(J), USp), "suc J", "( (/) +o %s )" % Fs(J))))],
              "%s = %s" % (LIFT(BD(BD(Cp(J), Pp), Fs(J)), "suc J", "( (/) +o %s )" % Fs(J)), LIFT(INSL(Bs(J), USp), "suc J", "( (/) +o %s )" % Fs(J))))
    t2 = c.st("syl", [f0, p.st("!cong", [], "( ( (/) +o %s ) = %s -> %s = %s )" % (Fs(J), Fs(J), LIFT(INSL(Bs(J), USp), "suc J", "( (/) +o %s )" % Fs(J)), LB(J)))], "%s = %s" % (LIFT(INSL(Bs(J), USp), "suc J", "( (/) +o %s )" % Fs(J)), LB(J)))
    bL = c.st("eqtrd", [c.st("eqtrd", [bL0, t1], "%s = %s" % (BD(Lj(J), Fs(J)), LIFT(INSL(Bs(J), USp), "suc J", "( (/) +o %s )" % Fs(J)))), t2], "%s = %s" % (BD(Lj(J), Fs(J)), LB(J)))
    # spines
    bjK = c.st("syl3anc", [sC, nj, kpC, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs(J), NJ, KPS(Cs(J), NJ), Bs(J)))], "%s e. KEx" % Bs(J))
    ITI = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (INSL(Bs(J), USp), o, INSL(Bs(J), USp), o, INSL("( %s KAg %s )" % (Bs(J), o), USp))
    SI = "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (Qq, ITI("o"), INSL(Bs(J), USp), Qq, INSL("( %s KSp %s )" % (Bs(J), Qq), USp))
    si = c.st("syl2anc", [us, c.st("3jca", [bjK, sQ, spB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Bs(J), Qq, SPA(Bs(J), Qq))), p.st("kspis", [], "( ( %s e. %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (USp, KLO, Bs(J), Qq, SPA(Bs(J), Qq), SI))], SI)
    sia = c.st("simpld", [si], "A. o e. %s %s" % (Qq, ITI("o")))
    spI = ral_intro(p, c, "o", "a", Qq, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (INSL(Bs(J), USp), o),
                    lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", "a", Qq, ITI, up(p, sia, "A. o e. %s %s" % (Qq, ITI("o")), [c.H, c2.H]), c2.get("a e. %s" % Qq))], "( 1st ` ( %s KSp a ) ) = 3o" % INSL(Bs(J), USp)))
    ibK = c.st("syl2anc", [bjK, us, p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (Bs(J), USp, KLO, INSL(Bs(J), USp)))], "%s e. KEx" % INSL(Bs(J), USp))
    ITL = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (LB(J), o, LB(J), o, LIFT("( %s KAg %s )" % (INSL(Bs(J), USp), o), "suc J", Fs(J)))
    SL = "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (Qq, ITL("o"), LB(J), Qq, LIFT("( %s KSp %s )" % (INSL(Bs(J), USp), Qq), "suc J", Fs(J)))
    sl = c.st("syl2anc", [c.st("jca", [sj, sF], "( suc J e. _om /\\ %s e. _om )" % Fs(J)), c.st("3jca", [ibK, sQ, spI], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (INSL(Bs(J), USp), Qq, SPA(INSL(Bs(J), USp), Qq))),
                          p.st("kspls", [], "( ( ( suc J e. _om /\\ %s e. _om ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (Fs(J), INSL(Bs(J), USp), Qq, SPA(INSL(Bs(J), USp), Qq), SL))], SL)
    sla = c.st("simpld", [sl], "A. o e. %s %s" % (Qq, ITL("o")))
    IT2 = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (BD(Lj(J), Fs(J)), o, BD(Lj(J), Fs(J)), o, LIFT(INSL("( %s KAg %s )" % (Bs(J), o), USp), "suc J", Fs(J)))

    def it2(c2):
        ch2 = [c.H, c2.H]
        aQ = c2.get("a e. %s" % Qq)
        l1 = rsp_at(p, c2, "o", "a", Qq, ITL, up(p, sla, "A. o e. %s %s" % (Qq, ITL("o")), ch2), aQ)
        i1 = rsp_at(p, c2, "o", "a", Qq, ITI, up(p, sia, "A. o e. %s %s" % (Qq, ITI("o")), ch2), aQ)
        bLu = up(p, bL, "%s = %s" % (BD(Lj(J), Fs(J)), LB(J)), ch2)
        x1 = c2.st("eqtrd", [c2.st("fveq2d", [c2.st("oveq1d", [bLu], "( %s KSp a ) = ( %s KSp a )" % (BD(Lj(J), Fs(J)), LB(J)))], "( 1st ` ( %s KSp a ) ) = ( 1st ` ( %s KSp a ) )" % (BD(Lj(J), Fs(J)), LB(J))),
                              c2.st("simpld", [l1], "( 1st ` ( %s KSp a ) ) = 3o" % LB(J))], "( 1st ` ( %s KSp a ) ) = 3o" % BD(Lj(J), Fs(J)))
        y1 = c2.st("eqtrd", [c2.st("oveq1d", [bLu], "( %s KAg a ) = ( %s KAg a )" % (BD(Lj(J), Fs(J)), LB(J))), c2.st("simprd", [l1], "( %s KAg a ) = %s" % (LB(J), LIFT("( %s KAg a )" % INSL(Bs(J), USp), "suc J", Fs(J))))],
                    "( %s KAg a ) = %s" % (BD(Lj(J), Fs(J)), LIFT("( %s KAg a )" % INSL(Bs(J), USp), "suc J", Fs(J))))
        y2 = c2.st("syl", [c2.st("simprd", [i1], "( %s KAg a ) = %s" % (INSL(Bs(J), USp), INSL("( %s KAg a )" % Bs(J), USp))),
                           p.st("!cong", [], "( ( %s KAg a ) = %s -> %s = %s )" % (INSL(Bs(J), USp), INSL("( %s KAg a )" % Bs(J), USp), LIFT("( %s KAg a )" % INSL(Bs(J), USp), "suc J", Fs(J)), LIFT(INSL("( %s KAg a )" % Bs(J), USp), "suc J", Fs(J))))],
                   "%s = %s" % (LIFT("( %s KAg a )" % INSL(Bs(J), USp), "suc J", Fs(J)), LIFT(INSL("( %s KAg a )" % Bs(J), USp), "suc J", Fs(J))))
        return c2.st("jca", [x1, c2.st("eqtrd", [y1, y2], "( %s KAg a ) = %s" % (BD(Lj(J), Fs(J)), LIFT(INSL("( %s KAg a )" % Bs(J), USp), "suc J", Fs(J))))], IT2("a"))
    sp2 = ral_intro(p, c, "o", "a", Qq, IT2, it2)
    sp2a = ral_intro(p, c, "o", "a", Qq, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (BD(Lj(J), Fs(J)), o),
                     lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", "a", Qq, IT2, up(p, sp2, "A. o e. %s %s" % (Qq, IT2("o")), [c.H, c2.H]), c2.get("a e. %s" % Qq))], "( 1st ` ( %s KSp a ) ) = 3o" % BD(Lj(J), Fs(J))))
    # expressions
    blK = c.st("syl3anc", [lK, sF, kpL, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Lj(J), Fs(J), KPS(Lj(J), Fs(J)), BD(Lj(J), Fs(J))))], "%s e. KEx" % BD(Lj(J), Fs(J)))
    fj = c.st("syl2anc", [sF, sJ, p.st("nnacl", [], "( ( %s e. _om /\\ J e. _om ) -> ( %s +o J ) e. _om )" % (Fs(J), Fs(J)))], "( %s +o J ) e. _om" % Fs(J))
    hK = c.st("syl", [fj, p.st("kexbv", [], "( ( %s +o J ) e. _om -> %s e. KEx )" % (Fs(J), HDs(J)))], "%s e. KEx" % HDs(J))
    KR = "( %s e. KEx /\\ %s = %s )" % (RSs(J), KI(RSs(J), W("S", R0, "T")), AW(KI(HDs(J), W("S", R0, "T")), Qq, ARGSw(BD(Lj(J), Fs(J)), R0)))
    kr = c.st("syl2anc", [c.st("jca", [c.st("3jca", [g("S e. %s" % D1), c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), g("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)), hK],
                                 "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ %s e. KEx )" % (D1, R0, D2, D3, HDs(J))),
                          c.st("3jca", [blK, sQ, sp2a], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BD(Lj(J), Fs(J)), Qq, SPA(BD(Lj(J), Fs(J)), Qq))),
                          p.st("kirs", [], "( ( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (D1, R0, D2, D3, HDs(J), BD(Lj(J), Fs(J)), Qq, SPA(BD(Lj(J), Fs(J)), Qq), KR))], KR)
    rsK = c.st("simpld", [kr], "%s e. KEx" % RSs(J))
    CJ = "<. 2o , <. %s , %s >. >." % (Ks(J), USp)
    cjK = c.st("syl2anc", [sK, us, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Ks(J), USp, KLO, CJ))], "%s e. KEx" % CJ)
    sfj = c.st("syl", [fj, p.st("peano2", [], "( ( %s +o J ) e. _om -> suc ( %s +o J ) e. _om )" % (Fs(J), Fs(J)))], "suc ( %s +o J ) e. _om" % Fs(J))
    IN1 = "( ( KBa ` <. %s , %s >. ) ` suc ( %s +o J ) )" % (CJ, Pp, Fs(J))
    b1 = c.st("syl3anc", [cjK, sP, sfj, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ suc ( %s +o J ) e. _om ) -> %s e. KEx )" % (CJ, Pp, Fs(J), IN1))], "%s e. KEx" % IN1)
    b2 = c.st("syl3anc", [b1, sF, z0, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (IN1, Fs(J), CTs(J)))], "%s e. KEx" % CTs(J))
    coK = c.st("simp1d", [c.st("syl2anc", [rsK, b2, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> ( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx ) )" % (RSs(J), CTs(J), CODs(J), RSs(J), CTs(J), RSs(J), CTs(J)))],
                                         "( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (CODs(J), RSs(J), CTs(J), RSs(J), CTs(J)))], "%s e. KEx" % CODs(J))
    mnK = c.st("syl2anc", [c.st("3jca", [lK, sF, kpL], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Lj(J), Fs(J), KPS(Lj(J), Fs(J)))), coK,
                           p.st("krcex", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s e. KEx )" % (Lj(J), Fs(J), KPS(Lj(J), Fs(J)), CODs(J), MNk(J)))], "%s e. KEx" % MNk(J))
    O1 = "( %s e. KEx /\\ %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (Lj(J), KPS(Lj(J), Fs(J)), MNk(J), CODs(J))
    O2 = "( %s = %s /\\ A. o e. %s %s )" % (BD(Lj(J), Fs(J)), LB(J), Qq, IT2("o"))
    O3 = "A. k e. %s %s = %s" % (Fs(J), DM(Lj(J), "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "suc J", "( (/) +o k )"))
    c.st("3jca", [c.st("3jca", [lK, kpL, c.st("jca", [mnK, coK], "( %s e. KEx /\\ %s e. KEx )" % (MNk(J), CODs(J)))], O1), c.st("jca", [bL, sp2], O2), dmL], "( %s /\\ %s /\\ %s )" % (O1, O2, O3))
    p.done()



# ------------------------------------------------------------------ binder types through two parts
def gen_kpscmp():
    p = P("kpscmp", "Binder types after ` N ` binders, then ` K ` more.")
    c = Ctx(p, (("E e. KEx", "N e. _om", KPS("E", "N")), ("K e. _om", KPS(BD("E", "N"), "K"))))
    sE, sN, kpN, sK, kpK = c.get("E e. KEx"), c.get("N e. _om"), c.get(KPS("E", "N")), c.get("K e. _om"), c.get(KPS(BD("E", "N"), "K"))
    kk = lambda e, k: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (e, k)

    def pa(c2):
        ch2 = [c.H, c2.H]
        aNK = c2.get("a e. ( N +o K )")
        nk = c2.st("syl2anc", [up(p, sN, "N e. _om", ch2), up(p, sK, "K e. _om", ch2), p.st("nnacl", [], "( ( N e. _om /\\ K e. _om ) -> ( N +o K ) e. _om )")], "( N +o K ) e. _om")
        ao = c2.st("syl2anc", [aNK, nk, p.st("elnn", [], "( ( a e. ( N +o K ) /\\ ( N +o K ) e. _om ) -> a e. _om )")], "a e. _om")
        c3 = Ctx(p, (c2.t, "a e. N"))
        g1 = rsp_at(p, c3, "k", "a", "N", lambda k: kk("E", k), up(p, kpN, KPS("E", "N"), [c.H, c2.H, c3.H]), c3.get("a e. N"))
        c4 = Ctx(p, (c2.t, "-. a e. N"))
        ch4 = ch2 + [c4.H]
        sN4, ao4 = up(p, sN, "N e. _om", ch4), up(p, ao, "a e. _om", [c2.H, c4.H])
        ss = c4.st("mpbird", [c4.get("-. a e. N"), c4.st("syl2anc", [c4.st("syl", [sN4, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), c4.st("syl", [ao4, p.st("nnord", [], "( a e. _om -> Ord a )")], "Ord a"),
                                                                   p.st("ordtri1", [], "( ( Ord N /\\ Ord a ) -> ( N C_ a <-> -. a e. N ) )")], "( N C_ a <-> -. a e. N )")], "N C_ a")
        ex = c4.st("mpbid", [ss, c4.st("syl2anc", [sN4, ao4, p.st("nnawordex", [], "( ( N e. _om /\\ a e. _om ) -> ( N C_ a <-> E. v e. _om ( N +o v ) = a ) )")], "( N C_ a <-> E. v e. _om ( N +o v ) = a )")], "E. v e. _om ( N +o v ) = a")
        c5 = Ctx(p, ((c4.t, "v e. _om"), "( N +o v ) = a"))
        ch5 = ch4 + [tstr((c4.t, "v e. _om")), c5.H]
        vo, nv = c5.get("v e. _om"), c5.get("( N +o v ) = a")
        nva = c5.st("eqeltrd", [nv, up(p, aNK, "a e. ( N +o K )", [c2.H, c4.H, tstr((c4.t, "v e. _om")), c5.H])], "( N +o v ) e. ( N +o K )")
        vK = c5.st("mpbird", [nva, c5.st("syl3anc", [vo, up(p, sK, "K e. _om", ch5), up(p, sN, "N e. _om", ch5), p.st("nnaord", [], "( ( v e. _om /\\ K e. _om /\\ N e. _om ) -> ( v e. K <-> ( N +o v ) e. ( N +o K ) ) )")],
                                         "( v e. K <-> ( N +o v ) e. ( N +o K ) )")], "v e. K")
        b1 = rsp_at(p, c5, "k", "v", "K", lambda k: kk(BD("E", "N"), k), up(p, kpK, KPS(BD("E", "N"), "K"), ch5), vK)
        bc = c5.st("syl2anc", [c5.st("jca", [up(p, sE, "E e. KEx", ch5), up(p, kpN, KPS("E", "N"), ch5)], "( E e. KEx /\\ %s )" % KPS("E", "N")), c5.st("jca", [up(p, sN, "N e. _om", ch5), vo], "( N e. _om /\\ v e. _om )"),
                               p.st("kbdcmp", [], "( ( ( E e. KEx /\\ %s ) /\\ ( N e. _om /\\ v e. _om ) ) -> %s = %s )" % (KPS("E", "N"), BD(BD("E", "N"), "v"), BD("E", "( N +o v )")))], "%s = %s" % (BD(BD("E", "N"), "v"), BD("E", "( N +o v )")))
        b2, _ = rw(p, c5, b1, kk(BD("E", "N"), "v"), bc, BD(BD("E", "N"), "v"), BD("E", "( N +o v )"))
        b3, _ = rw(p, c5, b2, kk("E", "( N +o v )"), nv, "( N +o v )", "a")
        r = p.st("rexlimdva", [p.st("ex", [b3], "( %s -> ( ( N +o v ) = a -> %s ) )" % (tstr((c4.t, "v e. _om")), kk("E", "a")))], "( %s -> ( E. v e. _om ( N +o v ) = a -> %s ) )" % (c4.H, kk("E", "a")))
        g2 = c4.st("mpd", [ex, r], kk("E", "a"))
        return p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (c2.H, kk("E", "a")))
    ral_intro(p, c, "k", "a", "( N +o K )", lambda k: kk("E", k), pa)
    p.done()



# ------------------------------------------------------------------ the index telescope, the motive type
Is = "( 1st ` ( 1st ` D ) )"
ICs = "<. 2o , <. %s , %s >. >." % (Is, USp)
KBA = BD(A1p, Pp)
LA = LIFT(KBA, "suc %s" % Mm, "(/)")
QM = "suc ( %s +o %s )" % (Qq, Mm)
MAJs = "( ( KBa ` <. ( ( KBa ` <. %s , %s >. ) ` %s ) , %s >. ) ` (/) )" % (ICs, Pp, QM, Qq)
BAQ = "( ( KBa ` <. <. (/) , %s >. , %s >. ) ` 1o )" % (QM, Qq)
BODYs = "<. 3o , <. %s , <. (/) , (/) >. >. >." % BAQ
PMB = "<. 5o , <. %s , %s >. >." % (MAJs, BODYs)
assert IDXp == RC(LA, Qq, PMB), "idx"
MAJ2s = "( ( KBa ` <. ( ( KBa ` <. %s , %s >. ) ` %s ) , %s >. ) ` (/) )" % (ICs, Pp, Qq, Qq)
VLs = "if ( %s = (/) , <. (/) , (/) >. , <. 4o , (/) >. )" % LG
SVL = "<. 1o , %s >." % VLs
assert MTp == RC(KBA, Qq, "<. 5o , <. %s , %s >. >." % (MAJ2s, SVL)), "mt"
NN = "( %s +o %s )" % (Pp, Qq)
As = "( 2nd ` ( 1st ` D ) )"


def gen_kidx():
    p = P("kidx", "The parameters, the motive type and the index telescope of the recursor type.")
    H_t = ("D e. _V", ("%s e. KEx" % As, "%s e. _om" % Pp, "%s e. _om" % Qq), ("%s e. _om" % Mm, KPS(As, NN), "%s e. _om" % Is))
    c = Ctx(p, H_t)
    g = c.get
    sA, sP, sQ, sM, kpA, sI = g("%s e. KEx" % As), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g(KPS(As, NN)), g("%s e. _om" % Is)
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    O1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (A1p, KPS(A1p, NN), NN, DM(A1p, "k"), INSL(DM(As, "k"), USp), BD(A1p, NN), INSL(BD(As, NN), USp))
    o1 = c.st("syl2anc", [c.st("3jca", [sA, nn, kpA], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, NN, KPS(As, NN))), us,
                          p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (As, NN, KPS(As, NN), USp, KLO, O1))], O1)
    a1K, kpA1 = c.st("simp1d", [o1], "%s e. KEx" % A1p), c.st("simp2d", [o1], KPS(A1p, NN))
    ss = c.st("syl2anc", [sP, sQ, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN))
    kpP = c.st("mpd", [kpA1, c.st("syl", [ss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NN, KPS(A1p, NN), KPS(A1p, Pp)))], "( %s -> %s )" % (KPS(A1p, NN), KPS(A1p, Pp)))], KPS(A1p, Pp))
    kbK = c.st("syl3anc", [a1K, sP, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (A1p, Pp, KPS(A1p, Pp), KBA))], "%s e. KEx" % KBA)
    kpKB = c.st("syl2anc", [c.st("jca", [a1K, kpA1], "( %s e. KEx /\\ %s )" % (A1p, KPS(A1p, NN))), c.st("jca", [sP, sQ], "( %s e. _om /\\ %s e. _om )" % (Pp, Qq)),
                            p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (A1p, KPS(A1p, NN), Pp, Qq, KPS(KBA, Qq)))], KPS(KBA, Qq))
    O2 = "( %s e. KEx /\\ %s /\\ %s )" % (KBA, KPS(KBA, Qq), KPS(A1p, Pp))
    o2 = c.st("3jca", [kbK, kpKB, kpP], O2)
    sM1 = c.st("syl", [sM, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    O3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LA, KPS(LA, Qq), Qq, DM(LA, "k"), LIFT(DM(KBA, "k"), "suc %s" % Mm, "( (/) +o k )"), BD(LA, Qq), LIFT(BD(KBA, Qq), "suc %s" % Mm, "( (/) +o %s )" % Qq))
    o3 = c.st("syl2anc", [c.st("3jca", [kbK, sQ, kpKB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (KBA, Qq, KPS(KBA, Qq))), c.st("jca", [sM1, z0], "( suc %s e. _om /\\ (/) e. _om )" % Mm),
                          p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( suc %s e. _om /\\ (/) e. _om ) ) -> %s )" % (KBA, Qq, KPS(KBA, Qq), Mm, O3))], O3)
    laK, kpLA = c.st("simp1d", [o3], "%s e. KEx" % LA), c.st("simp2d", [o3], KPS(LA, Qq))
    icK = c.st("syl2anc", [sI, us, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Is, USp, KLO, ICs))], "%s e. KEx" % ICs)
    qm = c.st("syl", [c.st("syl2anc", [sQ, sM, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) e. _om )" % (Qq, Mm, Qq, Mm))], "( %s +o %s ) e. _om" % (Qq, Mm)),
                      p.st("peano2", [], "( ( %s +o %s ) e. _om -> %s e. _om )" % (Qq, Mm, QM))], "%s e. _om" % QM)
    KB = lambda h, cc, s_: "( ( KBa ` <. %s , %s >. ) ` %s )" % (h, cc, s_)
    kbe = lambda hl, h, cl, cc, sl, s_: c.st("syl3anc", [hl, cl, sl, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (h, cc, s_, KB(h, cc, s_)))], "%s e. KEx" % KB(h, cc, s_))
    in1 = kbe(icK, ICs, sP, Pp, qm, QM)
    majK = kbe(in1, KB(ICs, Pp, QM), sQ, Qq, z0, "(/)")
    one = p.st("eqeltri", [p.st("df-1o", [], "1o = suc (/)"), p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("peano2", [], "( (/) e. _om -> suc (/) e. _om )")], "suc (/) e. _om")], "1o e. _om")
    bvK = c.st("syl", [qm, p.st("kexbv", [], "( %s e. _om -> <. (/) , %s >. e. KEx )" % (QM, QM))], "<. (/) , %s >. e. KEx" % QM)
    baqK = kbe(bvK, "<. (/) , %s >." % QM, sQ, Qq, c.st("a1i", [one], "1o e. _om"), "1o")
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> <. (/) , (/) >. e. KEx )")], "<. (/) , (/) >. e. KEx")], "<. (/) , (/) >. e. KEx")
    BIN = lambda a_, b_, t: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)
    kb3 = lambda al, a_, bl, b_: c.st("syl2anc", [al, bl, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (a_, b_, BIN(a_, b_, None)))], BIN(a_, b_, None))
    bodK = c.st("simp1d", [kb3(baqK, BAQ, b0K, "<. (/) , (/) >.")], "%s e. KEx" % BODYs)
    pmbK = c.st("simp3d", [kb3(majK, MAJs, bodK, BODYs)], "%s e. KEx" % PMB)
    O4 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (IDXp, KPS(IDXp, Qq), Qq, DM(IDXp, "k"), DM(LA, "k"), BD(IDXp, Qq), PMB)
    o4 = c.st("syl2anc", [c.st("3jca", [laK, sQ, kpLA], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LA, Qq, KPS(LA, Qq))), pmbK,
                          p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (LA, Qq, KPS(LA, Qq), PMB, O4))], O4)
    # motive type
    in2 = kbe(icK, ICs, sP, Pp, sQ, Qq)
    maj2K = kbe(in2, KB(ICs, Pp, Qq), sQ, Qq, z0, "(/)")
    omp = p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("pwidg", [], "( _om e. _V -> _om e. ~P _om )")], "_om e. ~P _om")
    vz = p.st("ax-mp", [omp, p.st("kulvz", [], "( _om e. ~P _om -> <. (/) , (/) >. e. ( KLv ` _om ) )")], "<. (/) , (/) >. e. ( KLv ` _om )")
    v4 = p.st("mp2an", [omp, p.st("peano1", [], "(/) e. _om"), p.st("kulvp", [], "( ( _om e. ~P _om /\\ (/) e. _om ) -> <. 4o , (/) >. e. ( KLv ` _om ) )")], "<. 4o , (/) >. e. ( KLv ` _om )")
    vl = p.st("ifcli", [vz, v4], "%s e. ( KLv ` _om )" % VLs)
    svK = c.st("a1i", [p.st("ax-mp", [vl, p.st("kexso", [], "( %s e. ( KLv ` _om ) -> %s e. KEx )" % (VLs, SVL))], "%s e. KEx" % SVL)], "%s e. KEx" % SVL)
    pmK = c.st("simp3d", [kb3(maj2K, MAJ2s, svK, SVL)], "<. 5o , <. %s , %s >. >. e. KEx" % (MAJ2s, SVL))
    mtK = c.st("syl2anc", [c.st("3jca", [kbK, sQ, kpKB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (KBA, Qq, KPS(KBA, Qq))), pmK,
                           p.st("krcex", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ <. 5o , <. %s , %s >. >. e. KEx ) -> %s e. KEx )" % (KBA, Qq, KPS(KBA, Qq), MAJ2s, SVL, MTp))], "%s e. KEx" % MTp)
    # KPS ( IDX , suc Q )
    idK, kpI = c.st("simp1d", [o4], "%s e. KEx" % IDXp), c.st("simp2d", [o4], KPS(IDXp, Qq))
    bI = c.st("simprd", [c.st("simp3d", [o4], "( A. k e. %s %s = %s /\\ %s = %s )" % (Qq, DM(IDXp, "k"), DM(LA, "k"), BD(IDXp, Qq), PMB))], "%s = %s" % (BD(IDXp, Qq), PMB))
    o1p, _ = pi_parts(p, c, PMB, MAJs, BODYs)
    bIK = c.st("eqeltrd", [bI, pmbK], "%s e. KEx" % BD(IDXp, Qq))

    def k1a(c2):
        a1 = c2.st("syl", [c2.get("a e. 1o"), p.st("biimpi", [p.st("el1o", [], "( a e. 1o <-> a = (/) )")], "( a e. 1o -> a = (/) )")], "a = (/)")
        e1 = c2.st("fveq2d", [a1], "%s = %s" % (BD(BD(IDXp, Qq), "a"), BD(BD(IDXp, Qq), "(/)")))
        e2 = c2.st("syl", [up(p, bIK, "%s e. KEx" % BD(IDXp, Qq), [c.H, c2.H]), p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (BD(IDXp, Qq), BD(BD(IDXp, Qq), "(/)"), BD(IDXp, Qq)))], "%s = %s" % (BD(BD(IDXp, Qq), "(/)"), BD(IDXp, Qq)))
        e3 = c2.st("eqtrd", [c2.st("eqtrd", [e1, e2], "%s = %s" % (BD(BD(IDXp, Qq), "a"), BD(IDXp, Qq))), up(p, bI, "%s = %s" % (BD(IDXp, Qq), PMB), [c.H, c2.H])], "%s = %s" % (BD(BD(IDXp, Qq), "a"), PMB))
        return c2.st("eqtrd", [c2.st("fveq2d", [e3], "( 1st ` %s ) = ( 1st ` %s )" % (BD(BD(IDXp, Qq), "a"), PMB)), c2.st("a1i", [o1p], "( 1st ` %s ) = 5o" % PMB)], "( 1st ` %s ) = 5o" % BD(BD(IDXp, Qq), "a"))
    kp1 = ral_intro(p, c, "k", "a", "1o", lambda k: "( 1st ` %s ) = 5o" % BD(BD(IDXp, Qq), k), k1a)
    kq1 = c.st("syl2anc", [c.st("3jca", [idK, sQ, kpI], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (IDXp, Qq, KPS(IDXp, Qq))), c.st("jca", [c.st("a1i", [one], "1o e. _om"), kp1], "( 1o e. _om /\\ %s )" % KPS(BD(IDXp, Qq), "1o")),
                           p.st("kpscmp", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( 1o e. _om /\\ %s ) ) -> %s )" % (IDXp, Qq, KPS(IDXp, Qq), KPS(BD(IDXp, Qq), "1o"), KPS(IDXp, "( %s +o 1o )" % Qq)))], KPS(IDXp, "( %s +o 1o )" % Qq))
    q1 = c.st("eqtrd", [c.st("a1i", [p.st("oveq2i", [p.st("df-1o", [], "1o = suc (/)")], "( %s +o 1o ) = ( %s +o suc (/) )" % (Qq, Qq))], "( %s +o 1o ) = ( %s +o suc (/) )" % (Qq, Qq)),
                        c.st("eqtrd", [c.st("syl2anc", [sQ, z0, p.st("nnasuc", [], "( ( %s e. _om /\\ (/) e. _om ) -> ( %s +o suc (/) ) = suc ( %s +o (/) ) )" % (Qq, Qq, Qq))], "( %s +o suc (/) ) = suc ( %s +o (/) )" % (Qq, Qq)),
                                       c.st("suceqd", [c.st("syl", [sQ, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Qq, Qq, Qq))], "( %s +o (/) ) = %s" % (Qq, Qq))], "suc ( %s +o (/) ) = suc %s" % (Qq, Qq))], "( %s +o suc (/) ) = suc %s" % (Qq, Qq))],
              "( %s +o 1o ) = suc %s" % (Qq, Qq))
    kqs, _ = rw(p, c, kq1, KPS(IDXp, "( %s +o 1o )" % Qq), q1, "( %s +o 1o )" % Qq, "suc %s" % Qq)
    O5 = "( %s e. KEx /\\ %s /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (MTp, KPS(IDXp, "suc %s" % Qq), MAJ2s, SVL)
    c.st("jca", [c.st("3jca", [o1, o2, o3], "( %s /\\ %s /\\ %s )" % (O1, O2, O3)), c.st("jca", [o4, c.st("3jca", [mtK, kqs, pmK], O5)], "( %s /\\ %s )" % (O4, O5))],
         "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5))
    p.done()



# ------------------------------------------------------------------ the whole recursor type
NR = "( %s +o suc ( %s +o suc %s ) )" % (Pp, Mm, Qq)
GCo = lambda o: "( ( %s e. KEx /\\ %s e. _om ) /\\ ( %s e. _om /\\ %s /\\ %s ) )" % (Cs(o), Fs(o), Ks(o), KPS(Cs(o), "( %s +o %s )" % (Pp, Fs(o))), SPA(Bs(o), Qq))
GC = "A. j' e. %s %s" % (Mm, GCo("j'"))
HD_t = (("D e. _V", ("%s e. KEx" % As, "%s e. _om" % Pp, "%s e. _om" % Qq), ("%s e. _om" % Mm, KPS(As, NN), "%s e. _om" % Is)), (("S e. %s" % D1, "T e. %s" % D3), GC))
KIDX = None


def kidx_out():
    O1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (A1p, KPS(A1p, NN), NN, DM(A1p, "k"), INSL(DM(As, "k"), USp), BD(A1p, NN), INSL(BD(As, NN), USp))
    O2 = "( %s e. KEx /\\ %s /\\ %s )" % (KBA, KPS(KBA, Qq), KPS(A1p, Pp))
    O3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LA, KPS(LA, Qq), Qq, DM(LA, "k"), LIFT(DM(KBA, "k"), "suc %s" % Mm, "( (/) +o k )"), BD(LA, Qq), LIFT(BD(KBA, Qq), "suc %s" % Mm, "( (/) +o %s )" % Qq))
    O4 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (IDXp, KPS(IDXp, Qq), Qq, DM(IDXp, "k"), DM(LA, "k"), BD(IDXp, Qq), PMB)
    O5 = "( %s e. KEx /\\ %s /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (MTp, KPS(IDXp, "suc %s" % Qq), MAJ2s, SVL)
    return O1, O2, O3, O4, O5


def kmn_out(J):
    IT2 = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (BD(Lj(J), Fs(J)), o, BD(Lj(J), Fs(J)), o, LIFT(INSL("( %s KAg %s )" % (Bs(J), o), USp), "suc %s" % J, Fs(J)))
    O1 = "( %s e. KEx /\\ %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (Lj(J), KPS(Lj(J), Fs(J)), MNk(J), CODs(J))
    O2 = "( %s = %s /\\ A. o e. %s %s )" % (BD(Lj(J), Fs(J)), LB(J), Qq, IT2("o"))
    O3 = "A. k e. %s %s = %s" % (Fs(J), DM(Lj(J), "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "suc %s" % J, "( (/) +o k )"))
    return "( %s /\\ %s /\\ %s )" % (O1, O2, O3)


def kmn_hyp(J):
    return (("S e. %s" % D1, "T e. %s" % D3), ("D e. _V", "%s e. _om" % Pp, "%s e. _om" % Qq), (("%s e. _om" % J, "%s e. KEx" % Cs(J), "%s e. _om" % Fs(J)), ("%s e. _om" % Ks(J), KPS(Cs(J), "( %s +o %s )" % (Pp, Fs(J))), SPA(Bs(J), Qq))))


def kmn_at(p, c, J, Jl_om, gcj):
    """( H -> kmn_out(J) ) from J e. _om and GCo(J) labels; needs S, T, D, P, Q in context"""
    t = kmn_hyp(J)
    a1 = c.st("jca", [c.get("S e. %s" % D1), c.get("T e. %s" % D3)], tstr(t[0]))
    a2 = c.st("3jca", [c.get("D e. _V"), c.get("%s e. _om" % Pp), c.get("%s e. _om" % Qq)], tstr(t[1]))
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), Fs(J)))
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), "( %s +o %s )" % (Pp, Fs(J))), SPA(Bs(J), Qq)))
    a3 = c.st("jca", [c.st("3jca", [Jl_om, c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % Fs(J))], tstr(t[2][0])), g2], tstr(t[2]))
    return c.st("syl3anc", [a1, a2, a3, p.st("kmn", [], "( %s -> %s )" % (tstr(t), kmn_out(J)))], kmn_out(J))


def gen_krtsh():
    p = P("krtsh", "The shape of the recursor type: an expression with ` P + 1 + M + Q + 1 ` binder types, the parameters, the motive, the minor premises, the indices and the major premise.")
    c = Ctx(p, HD_t)
    g = c.get
    sP, sQ, sM, gc = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g(GC)
    O1, O2, O3, O4, O5 = kidx_out()
    KO = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5)
    ki = c.st("syl", [g(tstr(HD_t[0])), p.st("kidx", [], "( %s -> %s )" % (tstr(HD_t[0]), KO))], KO)
    o123, o45 = c.st("simpld", [ki], "( %s /\\ %s /\\ %s )" % (O1, O2, O3)), c.st("simprd", [ki], "( %s /\\ %s )" % (O4, O5))
    o1, o4, o5 = c.st("simp1d", [o123], O1), c.st("simpld", [o45], O4), c.st("simprd", [o45], O5)
    a1K, kpA1 = c.st("simp1d", [o1], "%s e. KEx" % A1p), c.st("simp2d", [o1], KPS(A1p, NN))
    kpAP = c.st("simp3d", [c.st("simp2d", [o123], O2)], KPS(A1p, Pp))
    idK, kpI = c.st("simp1d", [o4], "%s e. KEx" % IDXp), c.st("simp2d", [o4], KPS(IDXp, Qq))
    mtK, kpIs = c.st("simp1d", [o5], "%s e. KEx" % MTp), c.st("simp2d", [o5], KPS(IDXp, "suc %s" % Qq))

    def mnk(c2):
        ch2 = [c.H, c2.H]
        aM = c2.get("a e. %s" % Mm)
        ao = c2.st("syl2anc", [aM, up(p, sM, "%s e. _om" % Mm, ch2), p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (Mm, Mm))], "a e. _om")
        gca = rsp_at(p, c2, "j'", "a", Mm, GCo, up(p, gc, GC, ch2), aM)
        km = kmn_at(p, c2, "a", ao, gca)
        return c2.st("simpld", [c2.st("simp3d", [c2.st("simp1d", [km], "( %s e. KEx /\\ %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (Lj("a"), KPS(Lj("a"), Fs("a")), MNk("a"), CODs("a")))], "( %s e. KEx /\\ %s e. KEx )" % (MNk("a"), CODs("a")))], "%s e. KEx" % MNk("a"))
    allmn = ral_intro(p, c, "k", "a", Mm, lambda k: "%s e. KEx" % MNk(k), mnk)
    SQO = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (SQ(Mm), KPS(SQ(Mm), Mm), Mm, DM(SQ(Mm), "k"), MNk("k"), BD(SQ(Mm), Mm), B0)
    sqo = c.st("syl2anc", [sM, allmn, p.st("kseq", [], "( ( %s e. _om /\\ A. k e. %s %s e. KEx ) -> %s )" % (Mm, Mm, MNk("k"), SQO))], SQO)
    sqK, kpS = c.st("simp1d", [sqo], "%s e. KEx" % SQ(Mm)), c.st("simp2d", [sqo], KPS(SQ(Mm), Mm))
    dmS = c.st("simpld", [c.st("simp3d", [sqo], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(SQ(Mm), "k"), MNk("k"), BD(SQ(Mm), Mm), B0))], "A. k e. %s %s = %s" % (Mm, DM(SQ(Mm), "k"), MNk("k")))
    CHO = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (CH, KPS(CH, Mm), Mm, DM(CH, "k"), DM(SQ(Mm), "k"), BD(CH, Mm), IDXp)
    cho = c.st("syl2anc", [c.st("3jca", [sqK, sM, kpS], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (SQ(Mm), Mm, KPS(SQ(Mm), Mm))), idK,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (SQ(Mm), Mm, KPS(SQ(Mm), Mm), IDXp, CHO))], CHO)
    chK, kpC = c.st("simp1d", [cho], "%s e. KEx" % CH), c.st("simp2d", [cho], KPS(CH, Mm))
    cho3 = c.st("simp3d", [cho], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(CH, "k"), DM(SQ(Mm), "k"), BD(CH, Mm), IDXp))
    dmC0, bdC = c.st("simpld", [cho3], "A. k e. %s %s = %s" % (Mm, DM(CH, "k"), DM(SQ(Mm), "k"))), c.st("simprd", [cho3], "%s = %s" % (BD(CH, Mm), IDXp))
    dmC = ral_intro(p, c, "k", "a", Mm, lambda k: "%s = %s" % (DM(CH, k), MNk(k)),
                    lambda c2: c2.st("eqtrd", [rsp_at(p, c2, "k", "a", Mm, lambda k: "%s = %s" % (DM(CH, k), DM(SQ(Mm), k)), up(p, dmC0, "A. k e. %s %s = %s" % (Mm, DM(CH, "k"), DM(SQ(Mm), "k")), [c.H, c2.H]), c2.get("a e. %s" % Mm)),
                                               rsp_at(p, c2, "k", "a", Mm, lambda k: "%s = %s" % (DM(SQ(Mm), k), MNk(k)), up(p, dmS, "A. k e. %s %s = %s" % (Mm, DM(SQ(Mm), "k"), MNk("k")), [c.H, c2.H]), c2.get("a e. %s" % Mm))],
                                         "%s = %s" % (DM(CH, "a"), MNk("a"))))
    sQ1 = c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)
    kpIs2, _ = rw(p, c, kpIs, KPS(IDXp, "suc %s" % Qq), c.st("eqcomd", [bdC], "%s = %s" % (IDXp, BD(CH, Mm))), IDXp, BD(CH, Mm))
    MQ = "( %s +o suc %s )" % (Mm, Qq)
    kpCH = c.st("syl2anc", [c.st("3jca", [chK, sM, kpC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CH, Mm, KPS(CH, Mm))), c.st("jca", [sQ1, kpIs2], "( suc %s e. _om /\\ %s )" % (Qq, KPS(BD(CH, Mm), "suc %s" % Qq))),
                            p.st("kpscmp", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( suc %s e. _om /\\ %s ) ) -> %s )" % (CH, Mm, KPS(CH, Mm), Qq, KPS(BD(CH, Mm), "suc %s" % Qq), KPS(CH, MQ)))], KPS(CH, MQ))
    # the Pi node of motive and chain
    BIN = lambda a_, b_: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)
    pitK = c.st("simp3d", [c.st("syl2anc", [mtK, chK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (MTp, CH, BIN(MTp, CH)))], BIN(MTp, CH))], "%s e. KEx" % PIT)
    o1p, _ = pi_parts(p, c, PIT, MTp, CH)
    one = p.st("eqeltri", [p.st("df-1o", [], "1o = suc (/)"), p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("peano2", [], "( (/) e. _om -> suc (/) e. _om )")], "suc (/) e. _om")], "1o e. _om")

    def k1a(c2):
        a1 = c2.st("syl", [c2.get("a e. 1o"), p.st("biimpi", [p.st("el1o", [], "( a e. 1o <-> a = (/) )")], "( a e. 1o -> a = (/) )")], "a = (/)")
        e1 = c2.st("eqtrd", [c2.st("fveq2d", [a1], "%s = %s" % (BD(PIT, "a"), BD(PIT, "(/)"))), c2.st("syl", [up(p, pitK, "%s e. KEx" % PIT, [c.H, c2.H]), p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (PIT, BD(PIT, "(/)"), PIT))], "%s = %s" % (BD(PIT, "(/)"), PIT))],
                     "%s = %s" % (BD(PIT, "a"), PIT))
        return c2.st("eqtrd", [c2.st("fveq2d", [e1], "( 1st ` %s ) = ( 1st ` %s )" % (BD(PIT, "a"), PIT)), c2.st("a1i", [o1p], "( 1st ` %s ) = 5o" % PIT)], "( 1st ` %s ) = 5o" % BD(PIT, "a"))
    kp1 = ral_intro(p, c, "k", "a", "1o", lambda k: "( 1st ` %s ) = 5o" % BD(PIT, k), k1a)
    vM, vC = exl(p, MTp), exl(p, CH)
    bp1 = p.st("eqtri", [p.st("fveq2i", [p.st("df-1o", [], "1o = suc (/)")], "%s = %s" % (BD(PIT, "1o"), BD(PIT, "suc (/)"))),
                         p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kbdsuc", [vM, vC], "( (/) e. _om -> %s = %s )" % (BD(PIT, "suc (/)"), BD(CH, "(/)")))], "%s = %s" % (BD(PIT, "suc (/)"), BD(CH, "(/)")))],
               "%s = %s" % (BD(PIT, "1o"), BD(CH, "(/)")))
    bp2 = c.st("eqtrd", [c.st("a1i", [bp1], "%s = %s" % (BD(PIT, "1o"), BD(CH, "(/)"))), c.st("syl", [chK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (CH, BD(CH, "(/)"), CH))], "%s = %s" % (BD(CH, "(/)"), CH))], "%s = %s" % (BD(PIT, "1o"), CH))
    kpCH2, _ = rw(p, c, kpCH, KPS(CH, MQ), c.st("eqcomd", [bp2], "%s = %s" % (CH, BD(PIT, "1o"))), CH, BD(PIT, "1o"))
    mq = c.st("syl2anc", [sM, sQ1, p.st("nnacl", [], "( ( %s e. _om /\\ suc %s e. _om ) -> %s e. _om )" % (Mm, Qq, MQ))], "%s e. _om" % MQ)
    kpP1 = c.st("syl2anc", [c.st("3jca", [pitK, c.st("a1i", [one], "1o e. _om"), kp1], "( %s e. KEx /\\ 1o e. _om /\\ %s )" % (PIT, KPS(PIT, "1o"))), c.st("jca", [mq, kpCH2], "( %s e. _om /\\ %s )" % (MQ, KPS(BD(PIT, "1o"), MQ))),
                            p.st("kpscmp", [], "( ( ( %s e. KEx /\\ 1o e. _om /\\ %s ) /\\ ( %s e. _om /\\ %s ) ) -> %s )" % (PIT, KPS(PIT, "1o"), MQ, KPS(BD(PIT, "1o"), MQ), KPS(PIT, "( 1o +o %s )" % MQ)))], KPS(PIT, "( 1o +o %s )" % MQ))
    cm = c.st("syl2anc", [c.st("a1i", [one], "1o e. _om"), mq, p.st("nnacom", [], "( ( 1o e. _om /\\ %s e. _om ) -> ( 1o +o %s ) = ( %s +o 1o ) )" % (MQ, MQ, MQ))], "( 1o +o %s ) = ( %s +o 1o )" % (MQ, MQ))
    s1 = c.st("eqtrd", [c.st("a1i", [p.st("oveq2i", [p.st("df-1o", [], "1o = suc (/)")], "( %s +o 1o ) = ( %s +o suc (/) )" % (MQ, MQ))], "( %s +o 1o ) = ( %s +o suc (/) )" % (MQ, MQ)),
                        c.st("eqtrd", [c.st("syl2anc", [mq, c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("nnasuc", [], "( ( %s e. _om /\\ (/) e. _om ) -> ( %s +o suc (/) ) = suc ( %s +o (/) ) )" % (MQ, MQ, MQ))], "( %s +o suc (/) ) = suc ( %s +o (/) )" % (MQ, MQ)),
                                       c.st("suceqd", [c.st("syl", [mq, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (MQ, MQ, MQ))], "( %s +o (/) ) = %s" % (MQ, MQ))], "suc ( %s +o (/) ) = suc %s" % (MQ, MQ))], "( %s +o suc (/) ) = suc %s" % (MQ, MQ))],
              "( %s +o 1o ) = suc %s" % (MQ, MQ))
    kpP2, _ = rw(p, c, kpP1, KPS(PIT, "( 1o +o %s )" % MQ), c.st("eqtrd", [cm, s1], "( 1o +o %s ) = suc %s" % (MQ, MQ)), "( 1o +o %s )" % MQ, "suc %s" % MQ)
    RTO = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (RTp, KPS(RTp, Pp), Pp, DM(RTp, "k"), DM(A1p, "k"), BD(RTp, Pp), PIT)
    rto = c.st("syl2anc", [c.st("3jca", [a1K, sP, kpAP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (A1p, Pp, KPS(A1p, Pp))), pitK,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (A1p, Pp, KPS(A1p, Pp), PIT, RTO))], RTO)
    rtK, kpR = c.st("simp1d", [rto], "%s e. KEx" % RTp), c.st("simp2d", [rto], KPS(RTp, Pp))
    rto3 = c.st("simp3d", [rto], "( A. k e. %s %s = %s /\\ %s = %s )" % (Pp, DM(RTp, "k"), DM(A1p, "k"), BD(RTp, Pp), PIT))
    bdR = c.st("simprd", [rto3], "%s = %s" % (BD(RTp, Pp), PIT))
    kpP3, _ = rw(p, c, kpP2, KPS(PIT, "suc %s" % MQ), c.st("eqcomd", [bdR], "%s = %s" % (PIT, BD(RTp, Pp))), PIT, BD(RTp, Pp))
    smq = c.st("syl", [mq, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (MQ, MQ))], "suc %s e. _om" % MQ)
    kpRT = c.st("syl2anc", [c.st("3jca", [rtK, sP, kpR], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (RTp, Pp, KPS(RTp, Pp))), c.st("jca", [smq, kpP3], "( suc %s e. _om /\\ %s )" % (MQ, KPS(BD(RTp, Pp), "suc %s" % MQ))),
                            p.st("kpscmp", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( suc %s e. _om /\\ %s ) ) -> %s )" % (RTp, Pp, KPS(RTp, Pp), MQ, KPS(BD(RTp, Pp), "suc %s" % MQ), KPS(RTp, NR)))], KPS(RTp, NR))
    R1 = "( %s e. KEx /\\ %s )" % (RTp, KPS(RTp, NR))
    R3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (CH, KPS(CH, MQ), Mm, DM(CH, "k"), MNk("k"), BD(CH, Mm), IDXp)
    c.st("3jca", [c.st("jca", [rtK, kpRT], R1), rto3, c.st("3jca", [chK, kpCH, c.st("jca", [dmC, bdC], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(CH, "k"), MNk("k"), BD(CH, Mm), IDXp))], R3)],
         "( %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) /\\ %s )" % (R1, Pp, DM(RTp, "k"), DM(A1p, "k"), BD(RTp, Pp), PIT, R3))
    p.done()


if __name__ == "__main__":
    gen_kseq()
    gen_kexus()
    gen_kbaex()
    gen_krtp()
    gen_kmn()
    gen_kpscmp()
    gen_kidx()
    gen_krtsh()
    open("k16b.msrc", "w").write("\n".join(kh.L) + "\n")
