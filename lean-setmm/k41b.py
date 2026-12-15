#!/usr/bin/env python3
"""Step 4c, M4 (k41, second part), ported from k27a: the chain of induction
hypotheses in the minor premise of constructor ` J ` of a mutual block
( df-kmrt , terms of k41h.py): one step ( kmseqfs ) and after ` N ` fields
a count and an expression whose first ` count ` binder types are Pis
( kmseqf ).  Writes k41b.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import KPS, up, rw
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC
from k41h import (SQF, SEQF, MPF, MPF2, STEPF, S0, B0, PIN, RR, CHF, IHm, NOREC, BK, NPI)


XK = "( _om X. KEx )"


def gen_kmmpfm():
    p = P("kmmpfm", "The step of the chain of induction hypotheses with the bound variable of the "
          "binder count renamed.")
    J = "J"
    RABn = "{ n' e. _om | -. ( 1st ` ( ( KBd ` %s ) ` n' ) ) = 5o }" % BK(J, "e'", "( 1st ` w' )")
    RABm = "{ m' e. _om | -. ( 1st ` ( ( KBd ` %s ) ` m' ) ) = 5o }" % BK(J, "e'", "( 1st ` w' )")
    cb = p.st("cbvrabv", [p.st("!cong", [], "( n' = m' -> ( -. ( 1st ` ( ( KBd ` %s ) ` n' ) ) = 5o <-> -. ( 1st ` ( ( KBd ` %s ) ` m' ) ) = 5o ) )" % (
        BK(J, "e'", "( 1st ` w' )"), BK(J, "e'", "( 1st ` w' )")))], "%s = %s" % (RABn, RABm))
    bn, bm = STEPF(J, "e'", "w'"), STEPF(J, "e'", "w'", "m'")
    bx = STEPF(J, "e'", "w'", "m'", "q1")
    be1 = p.st("ax-mp", [cb, p.st("!cong", [], "( %s = %s -> %s = %s )" % (RABn, RABm, bn, bx))], "%s = %s" % (bn, bx))
    Bm = BD(BK(J, "e'", "( 1st ` w' )"), NPI(BK(J, "e'", "( 1st ` w' )"), "m'"))
    NAq = "{ q1 e. _om | -. ( 1st ` ( %s KSp q1 ) ) = 3o }" % Bm
    NAm = "{ m1 e. _om | -. ( 1st ` ( %s KSp m1 ) ) = 3o }" % Bm
    cb2 = p.st("cbvrabv", [p.st("!cong", [], "( q1 = m1 -> ( -. ( 1st ` ( %s KSp q1 ) ) = 3o <-> -. ( 1st ` ( %s KSp m1 ) ) = 3o ) )" % (Bm, Bm))], "%s = %s" % (NAq, NAm))
    be2 = p.st("ax-mp", [cb2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (NAq, NAm, bx, bm))], "%s = %s" % (bx, bm))
    be = p.st("eqtri", [be1, be2], "%s = %s" % (bn, bm))
    b2 = p.st("a1i", [be], "( ( e' e. _om /\\ w' e. _V ) -> %s = %s )" % (bn, bm))
    m1 = p.st("mpoeq3ia", [b2], "%s = %s" % (MPF(J), MPF(J, "m'")))
    h1 = p.st("!cong", [], "( e' = f' -> %s = %s )" % (bm, STEPF(J, "f'", "w'", "m'")))
    h2 = p.st("!cong", [], "( w' = g' -> %s = %s )" % (STEPF(J, "f'", "w'", "m'"), STEPF(J, "f'", "g'", "m'")))
    m2 = p.st("cbvmpov", [h1, h2], "%s = %s" % (MPF(J, "m'"), MPF2(J)))
    p.st("eqtri", [m1, m2], "%s = %s" % (MPF(J), MPF2(J)))
    p.done()


def gen_kmseqfs():
    p = P("kmseqfs", "One step of the chain of induction hypotheses of a minor premise: a field "
          "that mentions the type former adds its induction hypothesis as a binder type after "
          "the earlier ones.")
    J, n = "J", "n"
    Sn = SQF(J, n)
    G, Gm = MPF(J), MPF2(J)
    St = STEPF(J, n, Sn, "m'")
    ss = p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (SEQF(J), SEQF(J)))],
              "( n e. _om -> %s = ( n %s %s ) )" % (SQF(J, "suc n"), G, Sn))
    om = p.st("oveqi", [p.st("kmmpfm", [], "%s = %s" % (G, Gm))], "( n %s %s ) = ( n %s %s )" % (G, Sn, Gm, Sn))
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


def CLAIM(m):
    return "( %s e. %s /\\ %s )" % (SQF("J", m), XK, KPS(CHF("J", m), RR("J", m)))


def MK(m):
    return "A. e e. %s A. r e. _om ( -. %s -> %s e. KEx )" % (m, NOREC("J", "e"), IHm("J", "e", "r"))


def PH(m):
    return "( %s -> %s )" % (MK(m), CLAIM(m))


def gen_kmseqf():
    p = P("kmseqf", "The chain of induction hypotheses of a minor premise after ` N ` fields: a "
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
    fs = c.st("syl", [sn, p.st("kmseqfs", [], "( n e. _om -> %s = %s )" % (SQF("J", "suc n"), St))], "%s = %s" % (SQF("J", "suc n"), St))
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
    gen_kmmpfm()
    gen_kmseqfs()
    gen_kmseqf()
    open("k41b.msrc", "w").write("\n".join(kh.L) + "\n")
