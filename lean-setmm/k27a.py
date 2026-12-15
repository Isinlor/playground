#!/usr/bin/env python3
"""Step 4b (k27, the recursor's value), first part: the chain of induction
hypotheses in the minor premise of constructor ` J ` ( df-krtr ).  The
inner ` seqom ` over the fields: one step ( kseqfs ) and, after ` N `
fields, a pair of a count and an expression whose first ` count ` binder
types are Pis ( kseqf ).  Writes k27a.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import KPS, up, rw
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC
from k27h import (SQF, SEQF, MPF, MPF2, STEPF, S0, B0, PIN, RR, CHF, IHm, NOREC, BK)

XK = "( _om X. KEx )"


def gen_kmpfm():
    p = P("kmpfm", "The step of the chain of induction hypotheses with the bound variable of the "
          "binder count renamed.")
    J = "J"
    RABn = "{ n' e. _om | -. ( 1st ` ( ( KBd ` %s ) ` n' ) ) = 5o }" % BK(J, "e'", "( 1st ` w' )")
    RABm = "{ m' e. _om | -. ( 1st ` ( ( KBd ` %s ) ` m' ) ) = 5o }" % BK(J, "e'", "( 1st ` w' )")
    cb = p.st("cbvrabv", [p.st("!cong", [], "( n' = m' -> ( -. ( 1st ` ( ( KBd ` %s ) ` n' ) ) = 5o <-> -. ( 1st ` ( ( KBd ` %s ) ` m' ) ) = 5o ) )" % (
        BK(J, "e'", "( 1st ` w' )"), BK(J, "e'", "( 1st ` w' )")))], "%s = %s" % (RABn, RABm))
    bn, bm = STEPF(J, "e'", "w'"), STEPF(J, "e'", "w'", "m'")
    be = p.st("ax-mp", [cb, p.st("!cong", [], "( %s = %s -> %s = %s )" % (RABn, RABm, bn, bm))], "%s = %s" % (bn, bm))
    b2 = p.st("a1i", [be], "( ( e' e. _om /\\ w' e. _V ) -> %s = %s )" % (bn, bm))
    m1 = p.st("mpoeq3ia", [b2], "%s = %s" % (MPF(J), MPF(J, "m'")))
    h1 = p.st("!cong", [], "( e' = f' -> %s = %s )" % (bm, STEPF(J, "f'", "w'", "m'")))
    h2 = p.st("!cong", [], "( w' = g' -> %s = %s )" % (STEPF(J, "f'", "w'", "m'"), STEPF(J, "f'", "g'", "m'")))
    m2 = p.st("cbvmpov", [h1, h2], "%s = %s" % (MPF(J, "m'"), MPF2(J)))
    p.st("eqtri", [m1, m2], "%s = %s" % (MPF(J), MPF2(J)))
    p.done()


def gen_kseqfs():
    p = P("kseqfs", "One step of the chain of induction hypotheses of a minor premise: a field "
          "that mentions the type former adds its induction hypothesis as a binder type after "
          "the earlier ones.")
    J, n = "J", "n"
    Sn = SQF(J, n)
    G, Gm = MPF(J), MPF2(J)
    St = STEPF(J, n, Sn, "m'")
    ss = p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (SEQF(J), SEQF(J)))],
              "( n e. _om -> %s = ( n %s %s ) )" % (SQF(J, "suc n"), G, Sn))
    om = p.st("oveqi", [p.st("kmpfm", [], "%s = %s" % (G, Gm))], "( n %s %s ) = ( n %s %s )" % (G, Sn, Gm, Sn))
    h1 = p.st("!cong", [], "( f' = n -> %s = %s )" % (STEPF(J, "f'", "g'", "m'"), STEPF(J, n, "g'", "m'")))
    h2 = p.st("!cong", [], "( g' = %s -> %s = %s )" % (Sn, STEPF(J, n, "g'", "m'"), St))
    NEW = "<. suc ( 1st ` %s ) , %s >." % (Sn, RC("( 2nd ` %s )" % Sn, "( 1st ` %s )" % Sn, PIN(IHm(J, n, "( 1st ` %s )" % Sn))))
    sx = p.st("ifex", [p.st("fvex", [], "%s e. _V" % Sn), p.st("opex", [], "%s e. _V" % NEW)], "%s e. _V" % St)
    ov = p.st("ovmpo", [h1, h2, p.st("eqid", [], "%s = %s" % (Gm, Gm)), sx],
              "( ( n e. _om /\\ %s e. _V ) -> ( n %s %s ) = %s )" % (Sn, Gm, Sn, St))
    c = Ctx(p, "n e. _om")
    sn = c.get("n e. _om")
    o = c.st("sylancl", [sn, p.st("fvex", [], "%s e. _V" % Sn), ov], "( n %s %s ) = %s" % (Gm, Sn, St))
    o2 = c.st("eqtrd", [c.st("a1i", [om], "( n %s %s ) = ( n %s %s )" % (G, Sn, Gm, Sn)), o], "( n %s %s ) = %s" % (G, Sn, St))
    c.st("eqtrd", [c.st("syl", [sn, ss], "%s = ( n %s %s )" % (SQF(J, "suc n"), G, Sn)), o2], "%s = %s" % (SQF(J, "suc n"), St))
    p.done()


def gen_kseqfp():
    p = P("kseqfp", "Adding a binder type after the first ` R ` Pis of an expression whose body there is replaced: ` R + 1 ` Pis.")
    X = "X"
    PX = PIN(X)
    CH2 = RC("C", "R", PX)
    NEW = "<. suc R , %s >." % CH2
    c = Ctx(p, (("R e. _om", "C e. KEx", KPS("C", "R")), "X e. KEx"))
    g = c.get
    sR, sC, kp, sX = g("R e. _om"), g("C e. KEx"), g(KPS("C", "R")), g("X e. KEx")
    bk = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)
    BIN = "( <. 3o , <. X , %s >. >. e. KEx /\\ <. 4o , <. X , %s >. >. e. KEx /\\ %s e. KEx )" % (B0, B0, PX)
    pxK = c.st("simp3d", [c.st("syl2anc", [sX, c.st("a1i", [bk], "%s e. KEx" % B0), p.st("kexbin", [], "( ( X e. KEx /\\ %s e. KEx ) -> %s )" % (B0, BIN))], BIN)], "%s e. KEx" % PX)
    KD = "( %s e. KEx /\\ %s /\\ ( A. k e. R %s = %s /\\ %s = %s ) )" % (CH2, KPS(CH2, "R"), DM(CH2, "k"), DM("C", "k"), BD(CH2, "R"), PX)
    kd = c.st("syl2anc", [c.st("3jca", [sC, sR, kp], "( C e. KEx /\\ R e. _om /\\ %s )" % KPS("C", "R")), pxK,
                          p.st("kdmrc", [], "( ( ( C e. KEx /\\ R e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (KPS("C", "R"), PX, KD))], KD)
    ch2K = c.st("simp1d", [kd], "%s e. KEx" % CH2)
    kp2 = c.st("simp2d", [kd], KPS(CH2, "R"))
    bd2 = c.st("simprd", [c.st("simp3d", [kd], "( A. k e. R %s = %s /\\ %s = %s )" % (DM(CH2, "k"), DM("C", "k"), BD(CH2, "R"), PX))], "%s = %s" % (BD(CH2, "R"), PX))
    o5 = p.st("op1st", [p.st("elexi", [p.st("kpnn5", [], "5o e. _om")], "5o e. _V"), p.st("opex", [], "<. X , %s >. e. _V" % B0)], "( 1st ` %s ) = 5o" % PX)
    t5 = c.st("eqtrd", [c.st("fveq2d", [bd2], "( 1st ` %s ) = ( 1st ` %s )" % (BD(CH2, "R"), PX)), c.st("a1i", [o5], "( 1st ` %s ) = 5o" % PX)], "( 1st ` %s ) = 5o" % BD(CH2, "R"))
    K5 = lambda k: "( 1st ` %s ) = 5o" % BD(CH2, k)

    def pk(c3):
        ch3 = [c.H, c3.H]
        a = c3.get("a e. suc R")
        c4 = Ctx(p, (c3.t, "a e. R"))
        g4 = rsp_at(p, c4, "k", "a", "R", K5, up(p, kp2, KPS(CH2, "R"), ch3 + [c4.H]), c4.get("a e. R"))
        c5 = Ctx(p, (c3.t, "a = R"))
        g5 = c5.st("mpbird", [up(p, t5, K5("R"), ch3 + [c5.H]), c5.st("syl", [c5.get("a = R"), p.st("!cong", [], "( a = R -> ( %s <-> %s ) )" % (K5("a"), K5("R")))], "( %s <-> %s )" % (K5("a"), K5("R")))], K5("a"))
        return p.st("mpjaodan", [g4, g5, c3.st("syl", [a, p.st("elsuci", [], "( a e. suc R -> ( a e. R \\/ a = R ) )")], "( a e. R \\/ a = R )")], "( %s -> %s )" % (c3.H, K5("a")))
    kps2 = ral_intro(p, c, "k", "a", "suc R", K5, pk)
    sro = c.st("syl", [sR, p.st("peano2", [], "( R e. _om -> suc R e. _om )")], "suc R e. _om")
    inx = c.st("mpbird", [c.st("jca", [sro, ch2K], "( suc R e. _om /\\ %s e. KEx )" % CH2),
                          c.st("a1i", [p.st("opelxp", [], "( %s e. %s <-> ( suc R e. _om /\\ %s e. KEx ) )" % (NEW, XK, CH2))],
                               "( %s e. %s <-> ( suc R e. _om /\\ %s e. KEx ) )" % (NEW, XK, CH2))], "%s e. %s" % (NEW, XK))
    vR = c.st("elexd", [sro], "suc R e. _V")
    vC = c.st("a1i", [p.st("fvex", [], "%s e. _V" % CH2)], "%s e. _V" % CH2)
    q1 = c.st("syl2anc", [vR, vC, p.st("op1stg", [], "( ( suc R e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = suc R )" % (CH2, NEW))], "( 1st ` %s ) = suc R" % NEW)
    q2 = c.st("syl2anc", [vR, vC, p.st("op2ndg", [], "( ( suc R e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (CH2, NEW, CH2))], "( 2nd ` %s ) = %s" % (NEW, CH2))
    K11, K12, K22 = KPS("( 2nd ` %s )" % NEW, "( 1st ` %s )" % NEW), KPS("( 2nd ` %s )" % NEW, "suc R"), KPS(CH2, "suc R")
    b1 = c.st("syl", [q1, p.st("!cong", [], "( ( 1st ` %s ) = suc R -> ( %s <-> %s ) )" % (NEW, K11, K12))], "( %s <-> %s )" % (K11, K12))
    b2 = c.st("syl", [q2, p.st("!cong", [], "( ( 2nd ` %s ) = %s -> ( %s <-> %s ) )" % (NEW, CH2, K12, K22))], "( %s <-> %s )" % (K12, K22))
    k2 = c.st("mpbird", [c.st("mpbird", [kps2, b2], K12), b1], K11)
    c.st("jca", [inx, k2], "( %s e. %s /\\ %s )" % (NEW, XK, KPS("( 2nd ` %s )" % NEW, "( 1st ` %s )" % NEW)))
    p.done()


def CLAIM(m):
    return "( %s e. %s /\\ %s )" % (SQF("J", m), XK, KPS(CHF("J", m), RR("J", m)))


def MK(m):
    return "A. e e. %s A. r e. _om ( -. %s -> %s e. KEx )" % (m, NOREC("J", "e"), IHm("J", "e", "r"))


def PH(m):
    return "( %s -> %s )" % (MK(m), CLAIM(m))


def gen_kseqf():
    p = P("kseqf", "The chain of induction hypotheses of a minor premise after ` N ` fields: a "
          "count and an expression whose first ` count ` binder types are Pis.")
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    # base
    s0 = p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQF("J"), SEQF("J")))], "( %s e. _V -> %s = %s )" % (S0, SQF("J", "(/)"), S0))
    s0b = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % S0), s0], "%s = %s" % (SQF("J", "(/)"), S0))
    bk = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)
    i0 = p.st("mpbir", [p.st("pm3.2i", [p.st("peano1", [], "(/) e. _om"), bk], "( (/) e. _om /\\ %s e. KEx )" % B0),
                        p.st("opelxp", [], "( %s e. %s <-> ( (/) e. _om /\\ %s e. KEx ) )" % (S0, XK, B0))], "%s e. %s" % (S0, XK))
    o1 = p.st("op1st", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "%s e. _V" % B0)], "( 1st ` %s ) = (/)" % S0)
    r0 = p.st("ral0", [], KPS("( 2nd ` %s )" % S0, "(/)"))
    r1 = p.st("mpbi", [r0, p.st("raleqi", [p.st("eqcomi", [o1], "(/) = ( 1st ` %s )" % S0)],
                                "( %s <-> %s )" % (KPS("( 2nd ` %s )" % S0, "(/)"), KPS("( 2nd ` %s )" % S0, "( 1st ` %s )" % S0)))],
              KPS("( 2nd ` %s )" % S0, "( 1st ` %s )" % S0))
    CL0 = "( %s e. %s /\\ %s )" % (S0, XK, KPS("( 2nd ` %s )" % S0, "( 1st ` %s )" % S0))
    cl0 = p.st("pm3.2i", [i0, r1], CL0)
    cg0 = p.st("ax-mp", [s0b, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (SQF("J", "(/)"), S0, CLAIM("(/)"), CL0))], "( %s <-> %s )" % (CLAIM("(/)"), CL0))
    base = p.st("a1i", [p.st("mpbir", [cl0, cg0], CLAIM("(/)"))], PH("(/)"))
    # step
    c = Ctx(p, (("n e. _om", PH("n")), MK("suc n")))
    sn, mk1 = c.get("n e. _om"), c.get(MK("suc n"))
    mkn = c.st("mpd", [mk1, c.st("a1i", [p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (MK("suc n"), MK("n")))],
                                                    "( %s -> %s )" % (MK("suc n"), MK("n")))], "( %s -> %s )" % (MK("suc n"), MK("n")))], MK("n"))
    ih = c.st("mpd", [mkn, c.get(PH("n"))], CLAIM("n"))
    Sn = SQF("J", "n")
    RRn, CHn = RR("J", "n"), CHF("J", "n")
    sx = c.st("simpld", [ih], "%s e. %s" % (Sn, XK))
    kpn = c.st("simprd", [ih], KPS(CHn, RRn))
    rro = c.st("syl", [sx, p.st("xp1st", [], "( %s e. %s -> %s e. _om )" % (Sn, XK, RRn))], "%s e. _om" % RRn)
    chK = c.st("syl", [sx, p.st("xp2nd", [], "( %s e. %s -> %s e. KEx )" % (Sn, XK, CHn))], "%s e. KEx" % CHn)
    St = STEPF("J", "n", Sn, "m'")
    fs = c.st("syl", [sn, p.st("kseqfs", [], "( n e. _om -> %s = %s )" % (SQF("J", "suc n"), St))], "%s = %s" % (SQF("J", "suc n"), St))
    # case: no induction hypothesis
    c1 = Ctx(p, (c.t, NOREC("J", "n")))
    ch1 = [c.H, c1.H]
    t1 = c1.st("syl", [c1.get(NOREC("J", "n")), p.st("iftrue", [], "( %s -> %s = %s )" % (NOREC("J", "n"), St, Sn))], "%s = %s" % (St, Sn))
    e1 = c1.st("eqtrd", [up(p, fs, "%s = %s" % (SQF("J", "suc n"), St), ch1), t1], "%s = %s" % (SQF("J", "suc n"), Sn))
    cg1 = c1.st("syl", [e1, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (SQF("J", "suc n"), Sn, CLAIM("suc n"), CLAIM("n")))], "( %s <-> %s )" % (CLAIM("suc n"), CLAIM("n")))
    g1 = c1.st("mpbird", [up(p, ih, CLAIM("n"), ch1), cg1], CLAIM("suc n"))
    # case: an induction hypothesis
    c2 = Ctx(p, (c.t, "-. %s" % NOREC("J", "n")))
    ch2 = [c.H, c2.H]
    nr = c2.get("-. %s" % NOREC("J", "n"))
    IHn = IHm("J", "n", RRn)
    CH2 = RC(CHn, RRn, PIN(IHn))
    NEW = "<. suc %s , %s >." % (RRn, CH2)
    t2 = c2.st("syl", [nr, p.st("iffalse", [], "( -. %s -> %s = %s )" % (NOREC("J", "n"), St, NEW))], "%s = %s" % (St, NEW))
    e2 = c2.st("eqtrd", [up(p, fs, "%s = %s" % (SQF("J", "suc n"), St), ch2), t2], "%s = %s" % (SQF("J", "suc n"), NEW))
    nsn = c2.st("syl", [up(p, sn, "n e. _om", ch2), p.st("sucidg", [], "( n e. _om -> n e. suc n )")], "n e. suc n")
    BODY = lambda e: "A. r e. _om ( -. %s -> %s e. KEx )" % (NOREC("J", e), IHm("J", e, "r"))
    al = rsp_at(p, c2, "e", "n", "suc n", BODY, up(p, mk1, MK("suc n"), ch2), nsn)
    al2 = rsp_at(p, c2, "r", RRn, "_om", lambda r: "( -. %s -> %s e. KEx )" % (NOREC("J", "n"), IHm("J", "n", r)), al, up(p, rro, "%s e. _om" % RRn, ch2))
    ihK = c2.st("mpd", [nr, al2], "%s e. KEx" % IHn)
    CLN = "( %s e. %s /\\ %s )" % (NEW, XK, KPS("( 2nd ` %s )" % NEW, "( 1st ` %s )" % NEW))
    cln = c2.st("syl2anc", [c2.st("3jca", [up(p, rro, "%s e. _om" % RRn, ch2), up(p, chK, "%s e. KEx" % CHn, ch2), up(p, kpn, KPS(CHn, RRn), ch2)],
                                   "( %s e. _om /\\ %s e. KEx /\\ %s )" % (RRn, CHn, KPS(CHn, RRn))), ihK,
                            p.st("kseqfp", [], "( ( ( %s e. _om /\\ %s e. KEx /\\ %s ) /\\ %s e. KEx ) -> %s )" % (RRn, CHn, KPS(CHn, RRn), IHn, CLN))], CLN)
    cg2 = c2.st("syl", [e2, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (SQF("J", "suc n"), NEW, CLAIM("suc n"), CLN))], "( %s <-> %s )" % (CLAIM("suc n"), CLN))
    g2 = c2.st("mpbird", [cln, cg2], CLAIM("suc n"))
    g = p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (c.H, CLAIM("suc n")))
    s1 = p.st("ex", [g], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    stp = p.st("ex", [s1], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, stp], "( N e. _om -> %s )" % PH("N"))
    cf = Ctx(p, ("N e. _om", MK("N")))
    cf.st("mpd", [cf.get(MK("N")), cf.st("syl", [cf.get("N e. _om"), fin], PH("N"))], CLAIM("N"))
    p.done()


if __name__ == "__main__":
    gen_kmpfm()
    gen_kseqfs()
    gen_kseqfp()
    gen_kseqf()
    open("k27a.msrc", "w").write("\n".join(kh.L) + "\n")
