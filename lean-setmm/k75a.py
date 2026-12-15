#!/usr/bin/env python3
"""Step 4d (k75, first part): the chain of induction hypotheses of a
constructor's minor premise when its recursive fields come last ( v1 ).
kmch0: while the fields do not mention a former of the block the chain is
still its start ` S0 ` .  kmch1: from there, after ` M ` recursive fields
at ` A ` , ` A +o 1o ` , ... the count is ` M ` and the chain's binder ` r `
is the induction hypothesis of field ` A +o r ` at count ` r ` ( kmseqfs ,
kmseqf , kdmrc ).  Writes k75a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import KPS, up, eq_sub, rw
from k13c import rsp_at, ral_intro
from k16a import DM, BD, RC
from k41h import SQF, SEQF, STEPF, S0, B0, PIN, RR, CHF, IHm, NOREC
from k41b import MK, CLAIM, XK
del kh.L[:]

J = "J"
KMCH0_H = ("A e. _om", "A. e e. A %s" % NOREC(J, "e"))
KMCH0_C = "%s = %s" % (SQF(J, "A"), S0)
AM = lambda m: "( A +o %s )" % m
RECs = lambda m: "A. e e. %s -. %s" % (m, NOREC(J, AM("e")))
HYP_t = (("A e. _om", "N e. _om"), ("%s = %s" % (SQF(J, "A"), S0), MK("N")))
HYP = tstr(HYP_t)
ANT = lambda m: "( %s C_ N /\\ %s )" % (AM(m), RECs(m))
DMr = lambda m, r: "%s = %s" % (DM(CHF(J, AM(m)), r), IHm(J, AM(r), r))
CONS = lambda m: "( %s = %s /\\ A. r e. %s %s )" % (RR(J, AM(m)), m, m, DMr(m, "r"))
KMCH1_H = (HYP_t, ("M e. _om", "%s C_ N" % AM("M"), RECs("M")))
KMCH1_C = CONS("M")


def gen_kmch0():
    p = P("kmch0", "While the fields of constructor ` J ` mention no former of the block, the chain of induction hypotheses of its minor premise is still its start.")
    PH = lambda m: "( A. e e. %s %s -> %s = %s )" % (m, NOREC(J, "e"), SQF(J, m), S0)
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "A")]
    s0 = p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQF(J), SEQF(J)))], "( %s e. _V -> %s = %s )" % (S0, SQF(J, "(/)"), S0))
    s0b = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % S0), s0], "%s = %s" % (SQF(J, "(/)"), S0))
    base = p.st("a1i", [s0b], PH("(/)"))
    c = Ctx(p, (("n e. _om", PH("n")), "A. e e. suc n %s" % NOREC(J, "e")))
    sn, al = c.get("n e. _om"), c.get("A. e e. suc n %s" % NOREC(J, "e"))
    aln = c.st("mpd", [al, c.st("a1i", [p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> ( A. e e. suc n %s -> A. e e. n %s ) )" % (NOREC(J, "e"), NOREC(J, "e")))],
                                              "( A. e e. suc n %s -> A. e e. n %s )" % (NOREC(J, "e"), NOREC(J, "e")))], "( A. e e. suc n %s -> A. e e. n %s )" % (NOREC(J, "e"), NOREC(J, "e")))],
                "A. e e. n %s" % NOREC(J, "e"))
    sqn = c.st("mpd", [aln, c.get(PH("n"))], "%s = %s" % (SQF(J, "n"), S0))
    nsn = c.st("syl", [sn, p.st("sucidg", [], "( n e. _om -> n e. suc n )")], "n e. suc n")
    nrn = rsp_at(p, c, "e", "n", "suc n", lambda e: NOREC(J, e), al, nsn)
    St = STEPF(J, "n", SQF(J, "n"), "m'")
    fs = c.st("syl", [sn, p.st("kmseqfs", [], "( n e. _om -> %s = %s )" % (SQF(J, "suc n"), St))], "%s = %s" % (SQF(J, "suc n"), St))
    t1 = c.st("iftrued", [nrn], "%s = %s" % (St, SQF(J, "n")))
    g = c.st("3eqtrd", [fs, t1, sqn], "%s = %s" % (SQF(J, "suc n"), S0))
    s1 = p.st("ex", [g], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    stp = p.st("ex", [s1], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, stp], "( A e. _om -> %s )" % PH("A"))
    cf = Ctx(p, KMCH0_H)
    cf.st("mpd", [cf.get(KMCH0_H[1]), cf.st("syl", [cf.get("A e. _om"), fin], PH("A"))], KMCH0_C)
    p.done()


def gen_kmch1():
    p = P("kmch1", "From the start of the chain at field ` A ` , after ` M ` recursive fields the chain of induction hypotheses of constructor ` J ` 's minor premise has count ` M ` and the induction hypothesis of field ` A +o r ` at count ` r ` as its binder ` r ` .")
    om = lambda x: "%s e. _om" % x
    PH = lambda m: "( ( %s /\\ %s ) -> %s )" % (HYP, ANT(m), CONS(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "M")]
    # base
    cb = Ctx(p, (HYP_t, ("%s C_ N" % AM("(/)"), RECs("(/)"))))
    a0 = cb.st("syl", [cb.get("A e. _om"), p.st("nna0", [], "( A e. _om -> %s = A )" % AM("(/)"))], "%s = A" % AM("(/)"))
    q0, _ = eq_sub(p, cb, a0, AM("(/)"), "A", RR(J, AM("(/)")))
    q1 = cb.st("fveq2d", [cb.get("%s = %s" % (SQF(J, "A"), S0))], "%s = ( 1st ` %s )" % (RR(J, "A"), S0))
    q2 = cb.st("a1i", [p.st("op1st", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "%s e. _V" % B0)], "( 1st ` %s ) = (/)" % S0)], "( 1st ` %s ) = (/)" % S0)
    r0 = cb.st("3eqtrd", [q0, q1, q2], "%s = (/)" % RR(J, AM("(/)")))
    assert cb.H == "( %s /\\ %s )" % (HYP, ANT("(/)"))
    base = cb.st("jca", [r0, cb.st("a1i", [p.st("ral0", [], "A. r e. (/) %s" % DMr("(/)", "r"))], "A. r e. (/) %s" % DMr("(/)", "r"))], CONS("(/)"))
    # step
    c = Ctx(p, (("n e. _om", PH("n")), (HYP_t, ("%s C_ N" % AM("suc n"), RECs("suc n")))))
    g = c.get
    nO, aO, NO = g("n e. _om"), g("A e. _om"), g("N e. _om")
    an, asn = AM("n"), AM("suc n")
    anO = c.st("syl2anc", [aO, nO, p.st("nnacl", [], "( ( A e. _om /\\ n e. _om ) -> %s e. _om )" % an)], om(an))
    es = c.st("syl2anc", [aO, nO, p.st("nnasuc", [], "( ( A e. _om /\\ n e. _om ) -> %s = suc %s )" % (asn, an))], "%s = suc %s" % (asn, an))
    sN = c.st("eqsstrrd", [es, g("%s C_ N" % asn)], "suc %s C_ N" % an)
    anN = c.st("sstrd", [c.st("a1i", [p.st("sssucid", [], "%s C_ suc %s" % (an, an))], "%s C_ suc %s" % (an, an)), sN], "%s C_ N" % an)
    anI = c.st("sseldd", [sN, c.st("syl", [anO, p.st("sucidg", [], "( %s e. _om -> %s e. suc %s )" % (an, an, an))], "%s e. suc %s" % (an, an))], "%s e. N" % an)
    SR = "( A. e e. suc n -. %s -> A. e e. n -. %s )" % (NOREC(J, AM("e")), NOREC(J, AM("e")))
    recn = c.st("mpd", [g(RECs("suc n")), c.st("a1i", [p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> %s )" % SR)], SR)], SR)], RECs("n"))
    ih = c.st("mpd", [c.st("jca", [g(HYP), c.st("jca", [anN, recn], ANT("n"))], "( %s /\\ %s )" % (HYP, ANT("n"))), g(PH("n"))], CONS("n"))
    rr = c.st("simpld", [ih], "%s = n" % RR(J, an))
    dmi = c.st("simprd", [ih], "A. r e. n %s" % DMr("n", "r"))
    MKs = lambda m: "( %s -> %s )" % (MK("N"), MK(m))
    mkn = c.st("mpd", [g(MK("N")), c.st("syl", [anN, p.st("ssralv", [], "( %s C_ N -> %s )" % (an, MKs(an)))], MKs(an))], MK(an))
    cl = c.st("syl2anc", [anO, mkn, p.st("kmseqf", [], "( ( %s e. _om /\\ %s ) -> %s )" % (an, MK(an), CLAIM(an)))], CLAIM(an))
    San, RRa, CHa = SQF(J, an), RR(J, an), CHF(J, an)
    sx = c.st("simpld", [cl], "%s e. %s" % (San, XK))
    kpa = c.st("simprd", [cl], KPS(CHa, RRa))
    chK = c.st("syl", [sx, p.st("xp2nd", [], "( %s e. %s -> %s e. KEx )" % (San, XK, CHa))], "%s e. KEx" % CHa)
    kpn, _ = rw(p, c, kpa, KPS(CHa, RRa), rr, RRa, "n")
    St = STEPF(J, an, San, "m'")
    STf = lambda v: "%s = %s" % (SQF(J, "suc %s" % v), STEPF(J, v, SQF(J, v), "m'"))
    sal = p.st("rgen", [p.st("kmseqfs", [], "( t0 e. _om -> %s )" % STf("t0"))], "A. t0 e. _om %s" % STf("t0"))
    fs = rsp_at(p, c, "t0", an, "_om", STf, c.st("a1i", [sal], "A. t0 e. _om %s" % STf("t0")), anO)
    assert STf(an) == "%s = %s" % (SQF(J, "suc %s" % an), St)
    nsn = c.st("syl", [nO, p.st("sucidg", [], "( n e. _om -> n e. suc n )")], "n e. suc n")
    nr = rsp_at(p, c, "e", "n", "suc n", lambda e: "-. %s" % NOREC(J, AM(e)), g(RECs("suc n")), nsn)
    IHa = IHm(J, an, RRa)
    NEW = "<. suc %s , %s >." % (RRa, RC(CHa, RRa, PIN(IHa)))
    t2 = c.st("iffalsed", [nr], "%s = %s" % (St, NEW))
    nw, NEW2 = eq_sub(p, c, rr, RRa, "n", NEW)
    IHn = IHm(J, an, "n")
    CH2 = RC(CHa, "n", PIN(IHn))
    assert NEW2 == "<. suc n , %s >." % CH2
    sq = c.st("3eqtrd", [fs, t2, nw], "%s = %s" % (SQF(J, "suc %s" % an), NEW2))
    sq2 = c.st("eqtrd", [c.st("fveq2d", [es], "%s = %s" % (SQF(J, asn), SQF(J, "suc %s" % an))), sq], "%s = %s" % (SQF(J, asn), NEW2))
    snV = c.st("elexd", [c.st("syl", [nO, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")], "suc n e. _V")
    chV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % CH2)], "%s e. _V" % CH2)
    rr2 = c.st("eqtrd", [c.st("fveq2d", [sq2], "%s = ( 1st ` %s )" % (RR(J, asn), NEW2)), c.st("syl2anc", [snV, chV, p.st("op1stg", [], "( ( suc n e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = suc n )" % (CH2, NEW2))], "( 1st ` %s ) = suc n" % NEW2)],
                "%s = suc n" % RR(J, asn))
    ch2 = c.st("eqtrd", [c.st("fveq2d", [sq2], "%s = ( 2nd ` %s )" % (CHF(J, asn), NEW2)), c.st("syl2anc", [snV, chV, p.st("op2ndg", [], "( ( suc n e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (CH2, NEW2, CH2))], "( 2nd ` %s ) = %s" % (NEW2, CH2))],
                "%s = %s" % (CHF(J, asn), CH2))
    # the induction hypothesis of field A +o n is an expression
    MKb = lambda e: "A. r e. _om ( -. %s -> %s e. KEx )" % (NOREC(J, e), IHm(J, e, "r"))
    m1 = rsp_at(p, c, "e", an, "N", MKb, g(MK("N")), anI)
    m2 = rsp_at(p, c, "r", "n", "_om", lambda r: "( -. %s -> %s e. KEx )" % (NOREC(J, an), IHm(J, an, r)), m1, nO)
    ihK = c.st("mpd", [nr, m2], "%s e. KEx" % IHn)
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (IHn, B0, IHn, B0, PIN(IHn))
    piK = c.st("simp3d", [c.st("syl2anc", [ihK, b0K, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (IHn, B0, BIN))], BIN)], "%s e. KEx" % PIN(IHn))
    KD = "( %s e. KEx /\\ %s /\\ ( A. k e. n %s = %s /\\ %s = %s ) )" % (CH2, KPS(CH2, "n"), DM(CH2, "k"), DM(CHa, "k"), BD(CH2, "n"), PIN(IHn))
    kd = c.st("syl2anc", [c.st("3jca", [chK, nO, kpn], "( %s e. KEx /\\ n e. _om /\\ %s )" % (CHa, KPS(CHa, "n"))), piK,
                          p.st("kdmrc", [], "( ( ( %s e. KEx /\\ n e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (CHa, KPS(CHa, "n"), PIN(IHn), KD))], KD)
    kd3 = c.st("simp3d", [kd], "( A. k e. n %s = %s /\\ %s = %s )" % (DM(CH2, "k"), DM(CHa, "k"), BD(CH2, "n"), PIN(IHn)))
    kdl = c.st("simpld", [kd3], "A. k e. n %s = %s" % (DM(CH2, "k"), DM(CHa, "k")))
    kdb = c.st("simprd", [kd3], "%s = %s" % (BD(CH2, "n"), PIN(IHn)))
    ch2r = c.st("eqcomd", [ch2], "%s = %s" % (CH2, CHF(J, asn)))

    def pr(c2):
        t1 = c2.get("t1 e. suc n")
        DMT = DMr("suc n", "t1")
        C2E = "%s = %s" % (CHF(J, asn), CH2)
        # t1 e. n : the binder is the earlier chain's
        c3 = Ctx(p, (c2.t, "t1 e. n"))
        L3 = lambda lab, st: up(p, lab, st, [c.H, c2.H, c3.H])
        tn = c3.get("t1 e. n")
        u0, _ = eq_sub(p, c3, L3(ch2, C2E), CHF(J, asn), CH2, DM(CHF(J, asn), "t1"))
        u1 = rsp_at(p, c3, "k", "t1", "n", lambda k: "%s = %s" % (DM(CH2, k), DM(CHa, k)), L3(kdl, "A. k e. n %s = %s" % (DM(CH2, "k"), DM(CHa, "k"))), tn)
        u2 = rsp_at(p, c3, "r", "t1", "n", lambda r: DMr("n", r), L3(dmi, "A. r e. n %s" % DMr("n", "r")), tn)
        r1 = c3.st("3eqtrd", [u0, u1, u2], DMT)
        # t1 = n : the new induction hypothesis
        c4 = Ctx(p, (c2.t, "t1 = n"))
        L4 = lambda lab, st: up(p, lab, st, [c.H, c2.H, c4.H])
        te = c4.get("t1 = n")
        v0, _ = eq_sub(p, c4, L4(ch2, C2E), CHF(J, asn), CH2, DM(CHF(J, asn), "t1"))
        v1, _ = eq_sub(p, c4, te, "t1", "n", DM(CH2, "t1"))
        assert DM(CH2, "n") == "( 1st ` ( 2nd ` %s ) )" % BD(CH2, "n")
        P2 = "<. %s , %s >." % (IHn, B0)
        v2 = c4.st("fveq2d", [c4.st("fveq2d", [L4(kdb, "%s = %s" % (BD(CH2, "n"), PIN(IHn)))], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(CH2, "n"), PIN(IHn)))],
                   "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(CH2, "n"), PIN(IHn)))
        v5 = p.st("elexi", [p.st("5on", [], "5o e. On")], "5o e. _V")
        o2 = p.st("op2nd", [v5, p.st("opex", [], "%s e. _V" % P2)], "( 2nd ` %s ) = %s" % (PIN(IHn), P2))
        v3 = c4.st("a1i", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` %s )" % (PIN(IHn), P2))], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` %s )" % (PIN(IHn), P2))
        ihV = c4.st("elexd", [L4(ihK, "%s e. KEx" % IHn)], "%s e. _V" % IHn)
        v4 = c4.st("syl2anc", [ihV, c4.st("a1i", [p.st("opex", [], "%s e. _V" % B0)], "%s e. _V" % B0), p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = %s )" % (IHn, B0, P2, IHn))],
                   "( 1st ` %s ) = %s" % (P2, IHn))
        w1, _ = eq_sub(p, c4, te, "t1", "n", IHm(J, AM("t1"), "t1"))
        lhs = c4.st("eqtrd", [c4.st("3eqtrd", [v0, v1, v2], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(CHF(J, asn), "t1"), PIN(IHn))), c4.st("eqtrd", [v3, v4], "( 1st ` ( 2nd ` %s ) ) = %s" % (PIN(IHn), IHn))],
                    "%s = %s" % (DM(CHF(J, asn), "t1"), IHn))
        r2 = c4.st("eqtr4d", [lhs, w1], DMT)
        ts = c2.st("syl", [t1, p.st("elsuci", [], "( t1 e. suc n -> ( t1 e. n \\/ t1 = n ) )")], "( t1 e. n \\/ t1 = n )")
        return c2.st("mpjaodan", [r1, r2, ts], DMT)

    ral = ral_intro(p, c, "r", "t1", "suc n", lambda r: DMr("suc n", r), pr)
    cons = c.st("jca", [rr2, ral], CONS("suc n"))
    s1 = p.st("ex", [cons], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    stp = p.st("ex", [s1], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, stp], "( M e. _om -> %s )" % PH("M"))
    cf = Ctx(p, KMCH1_H)
    ant = cf.st("jca", [cf.get(HYP), cf.st("jca", [cf.get("%s C_ N" % AM("M")), cf.get(RECs("M"))], ANT("M"))], "( %s /\\ %s )" % (HYP, ANT("M")))
    cf.st("mpd", [ant, cf.st("syl", [cf.get("M e. _om"), fin], PH("M"))], KMCH1_C)
    p.done()


if __name__ == "__main__":
    gen_kmch0()
    gen_kmch1()
    open("k75a.msrc", "w").write("\n".join(kh.L) + "\n")
