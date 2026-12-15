#!/usr/bin/env python3
"""Step 4b (k27, the recursor's value), sixth part: the recursor type with
induction hypotheses ( ` KRtr ` ) with primed bound variables ( krtrp ),
the chain and shape of a recursor type whose minor premises are given by a
map ` G ` ( kseqg , krtgsh : the k16 lemmas kseq and krtsh with
` ( G ` k ) ` for the minor premises), and ` KRtr ` as such a type ( krtrg ).  Writes k27f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D3, KPS, trep, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC, pi_parts, exl
import k16b
from k16b import (Pp, Qq, Mm, Is, As, NN, A1p, MTp, IDXp, Cs, Fs, Ks, Bs, Lj, CODs, US1, US2, GCo, kidx_out, kmn_at, kmn_hyp, kmn_out)
import k12tpl as T
import k23tpl as TR
import k27h as H
from k27a import MK

B0 = "<. (/) , (/) >."
MNR = lambda k: H.MNRk(k)
PINR = lambda k: "<. 5o , <. %s , %s >. >." % (MNR(k), B0)
SEQFR = "seqom ( ( k' e. _om , y' e. _V |-> %s ) , %s )" % (RC("y'", "k'", PINR("k'")), B0)
SQR = lambda m: "( %s ` %s )" % (SEQFR, m)
CHR = RC(SQR(Mm), Mm, IDXp)
PITR = "<. 5o , <. %s , %s >. >." % (MTp, CHR)
RTRp = RC(A1p, Pp, PITR)
assert RTRp == H.tpr(TR.RTR), "rtr"
NR = "( %s +o suc ( %s +o suc %s ) )" % (Pp, Mm, Qq)
MKo = lambda o: trep(MK(Fs("J")), "J", o)
GCRo = lambda o: "( %s /\\ %s )" % (GCo(o), MKo(o))
GCR = "A. j' e. %s %s" % (Mm, GCRo("j'"))
HDR_t = (k16b.HD_t[0], (("S e. %s" % D1, "T e. %s" % D3), GCR))


def gen_krtrp():
    p = P("krtrp", "The recursor type with induction hypotheses with its bound variables renamed.")
    RTRd = TR.RTR.pr()
    RTRD = trep(RTRd, "d", "D")
    dk = p.st("df-krtr", [], TR.DF_KRTR)
    h = p.st("!cong", [], "( d = D -> %s = %s )" % (RTRd, RTRD))
    f1 = p.st("fvmpt", [h, dk, p.st("fvex", [], "%s e. _V" % RTRD)], "( D e. _V -> ( KRtr ` D ) = %s )" % RTRD)
    U1o, U2o = "( i e. _om |-> <. 4o , i >. )", "( i e. _om |-> <. 4o , suc i >. )"
    e1 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , i >. = <. 4o , i' >. )")], "%s = %s" % (U1o, US1))
    e2 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , suc i >. = <. 4o , suc i' >. )")], "%s = %s" % (U2o, US2))
    A1 = trep(RTRD, U1o, US1)
    r1 = p.st("ax-mp", [e1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (U1o, US1, RTRD, A1))], "%s = %s" % (RTRD, A1))
    A2 = trep(A1, U2o, US2)
    r2 = p.st("ax-mp", [e2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (U2o, US2, A1, A2))], "%s = %s" % (A1, A2))
    ivu, ivp = ("n", "e", "w"), ("n'", "e'", "w'")
    bn, bnp = H.STEPF("k", "e", "w", "n"), H.STEPF("k", "e", "w", "n'")
    BKk = H.BK("k", "e", "( 1st ` w )")
    F5 = lambda v: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (BKk, v)
    RABn, RABp = "{ n e. _om | -. %s }" % F5("n"), "{ n' e. _om | -. %s }" % F5("n'")
    cb = p.st("cbvrabv", [p.st("!cong", [], "( n = n' -> ( -. %s <-> -. %s ) )" % (F5("n"), F5("n'")))], "%s = %s" % (RABn, RABp))
    be = p.st("ax-mp", [cb, p.st("!cong", [], "( %s = %s -> %s = %s )" % (RABn, RABp, bn, bnp))], "%s = %s" % (bn, bnp))
    m1 = p.st("mpoeq3ia", [p.st("a1i", [be], "( ( e e. _om /\\ w e. _V ) -> %s = %s )" % (bn, bnp))], "%s = %s" % (H.MPF("k", "n", "e", "w"), H.MPF("k", "n'", "e", "w")))
    b1 = H.STEPF("k", "e'", "w", "n'")
    m2 = p.st("cbvmpov", [p.st("!cong", [], "( e = e' -> %s = %s )" % (bnp, b1)), p.st("!cong", [], "( w = w' -> %s = %s )" % (b1, H.STEPF("k", "e'", "w'", "n'")))],
              "%s = %s" % (H.MPF("k", "n'", "e", "w"), H.MPF("k", *ivp)))
    mm = p.st("eqtri", [m1, m2], "%s = %s" % (H.MPF("k", *ivu), H.MPF("k", *ivp)))
    S0 = H.S0
    sq = p.st("mp2an", [mm, p.st("eqid", [], "%s = %s" % (S0, S0)),
                        p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (H.MPF("k", *ivu), H.MPF("k", *ivp), S0, S0, H.SEQF("k", ivu), H.SEQF("k", ivp)))],
              "%s = %s" % (H.SEQF("k", ivu), H.SEQF("k", ivp)))
    OB0 = RC("y", "k", "<. 5o , <. %s , %s >. >." % (H.MNRk("k", ivu), B0))
    OB0p = RC("y", "k", "<. 5o , <. %s , %s >. >." % (H.MNRk("k", ivp), B0))
    assert trep(OB0, H.SEQF("k", ivu), H.SEQF("k", ivp)) == OB0p
    ob = p.st("ax-mp", [sq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (H.SEQF("k", ivu), H.SEQF("k", ivp), OB0, OB0p))], "%s = %s" % (OB0, OB0p))
    MP0 = "( k e. _om , y e. _V |-> %s )" % OB0
    MP0p = "( k e. _om , y e. _V |-> %s )" % OB0p
    OB1k = trep(OB0p, "k", "k'")
    OB1 = trep(OB1k, "y", "y'")
    assert OB1 == RC("y'", "k'", PINR("k'"))
    MP1 = "( k' e. _om , y' e. _V |-> %s )" % OB1
    o1 = p.st("mpoeq3ia", [p.st("a1i", [ob], "( ( k e. _om /\\ y e. _V ) -> %s = %s )" % (OB0, OB0p))], "%s = %s" % (MP0, MP0p))
    o2 = p.st("cbvmpov", [p.st("!cong", [], "( k = k' -> %s = %s )" % (OB0p, OB1k)), p.st("!cong", [], "( y = y' -> %s = %s )" % (OB1k, OB1))], "%s = %s" % (MP0p, MP1))
    om = p.st("eqtri", [o1, o2], "%s = %s" % (MP0, MP1))
    SO0, SO1 = "seqom ( %s , %s )" % (MP0, B0), "seqom ( %s , %s )" % (MP1, B0)
    sqo = p.st("mp2an", [om, p.st("eqid", [], "%s = %s" % (B0, B0)), p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (MP0, MP1, B0, B0, SO0, SO1))], "%s = %s" % (SO0, SO1))
    assert SO0 in A2
    A3 = trep(A2, SO0, SO1)
    assert A3 == RTRp, "a3"
    r3 = p.st("ax-mp", [sqo, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SO0, SO1, A2, A3))], "%s = %s" % (A2, A3))
    r = p.st("eqtri", [p.st("eqtri", [r1, r2], "%s = %s" % (RTRD, A2)), r3], "%s = %s" % (RTRD, RTRp))
    p.st("eqtrdi", [f1, r], "( D e. _V -> ( KRtr ` D ) = %s )" % RTRp)
    p.done()


GM = lambda k: "( G ` %s )" % k
PING = lambda k: "<. 5o , <. %s , %s >. >." % (GM(k), B0)
SEQFG = "seqom ( ( k' e. _om , y' e. _V |-> %s ) , %s )" % (RC("y'", "k'", PING("k'")), B0)
SQG = lambda m: "( %s ` %s )" % (SEQFG, m)
CHG = RC(SQG(Mm), Mm, IDXp)
PITG = "<. 5o , <. %s , %s >. >." % (MTp, CHG)
RTG = RC(A1p, Pp, PITG)
GG = "A. k e. %s %s e. KEx" % (Mm, GM("k"))
HDG_t = (k16b.HD_t[0], (("S e. %s" % D1, "T e. %s" % D3), GG))
KRTGSH_C = "( ( %s e. KEx /\\ %s ) /\\ ( A. k e. %s %s = %s /\\ %s = %s ) /\\ ( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) ) )" % (
    RTG, KPS(RTG, NR), Pp, DM(RTG, "k"), DM(A1p, "k"), BD(RTG, Pp), PITG, CHG, KPS(CHG, "( %s +o suc %s )" % (Mm, Qq)), Mm, DM(CHG, "k"), GM("k"), BD(CHG, Mm), IDXp)


class _RenP(P):
    REN = {"kseq": "kseqg"}

    def __init__(self, name, desc, hyps=()):
        P.__init__(self, self.REN.get(name, name), desc, hyps)


def gen_kseqg():
    saved = {k: getattr(k16b, k) for k in ("P", "MNk", "PIN", "SEQF", "SQ")}
    k16b.P, k16b.MNk, k16b.PIN, k16b.SEQF, k16b.SQ = _RenP, GM, PING, SEQFG, SQG
    try:
        k16b.gen_kseq()
    finally:
        for k, v in saved.items():
            setattr(k16b, k, v)


def gen_krtgsh():
    p = P("krtgsh", "The shape of a recursor type with minor premises ` ( G ` k ) ` : an "
          "expression with ` P + 1 + M + Q + 1 ` binder types, the parameters, the motive, the "
          "minor premises, the indices and the major premise.")
    c = Ctx(p, HDG_t)
    g = c.get
    sP, sQ, sM, gg = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g(GG)
    O1, O2, O3, O4, O5 = kidx_out()
    KO = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5)
    ki = c.st("syl", [g(tstr(HDG_t[0])), p.st("kidx", [], "( %s -> %s )" % (tstr(HDG_t[0]), KO))], KO)
    o123, o45 = c.st("simpld", [ki], "( %s /\\ %s /\\ %s )" % (O1, O2, O3)), c.st("simprd", [ki], "( %s /\\ %s )" % (O4, O5))
    o1, o4, o5 = c.st("simp1d", [o123], O1), c.st("simpld", [o45], O4), c.st("simprd", [o45], O5)
    a1K = c.st("simp1d", [o1], "%s e. KEx" % A1p)
    kpAP = c.st("simp3d", [c.st("simp2d", [o123], O2)], KPS(A1p, Pp))
    idK = c.st("simp1d", [o4], "%s e. KEx" % IDXp)
    mtK, kpIs = c.st("simp1d", [o5], "%s e. KEx" % MTp), c.st("simp2d", [o5], KPS(IDXp, "suc %s" % Qq))
    SQO = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (SQG(Mm), KPS(SQG(Mm), Mm), Mm, DM(SQG(Mm), "k"), GM("k"), BD(SQG(Mm), Mm), B0)
    sqo = c.st("syl2anc", [sM, gg, p.st("kseqg", [], "( ( %s e. _om /\\ %s ) -> %s )" % (Mm, GG, SQO))], SQO)
    sqK, kpS = c.st("simp1d", [sqo], "%s e. KEx" % SQG(Mm)), c.st("simp2d", [sqo], KPS(SQG(Mm), Mm))
    dmS = c.st("simpld", [c.st("simp3d", [sqo], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(SQG(Mm), "k"), GM("k"), BD(SQG(Mm), Mm), B0))], "A. k e. %s %s = %s" % (Mm, DM(SQG(Mm), "k"), GM("k")))
    CHO = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (CHG, KPS(CHG, Mm), Mm, DM(CHG, "k"), DM(SQG(Mm), "k"), BD(CHG, Mm), IDXp)
    cho = c.st("syl2anc", [c.st("3jca", [sqK, sM, kpS], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (SQG(Mm), Mm, KPS(SQG(Mm), Mm))), idK,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (SQG(Mm), Mm, KPS(SQG(Mm), Mm), IDXp, CHO))], CHO)
    chK, kpC = c.st("simp1d", [cho], "%s e. KEx" % CHG), c.st("simp2d", [cho], KPS(CHG, Mm))
    cho3 = c.st("simp3d", [cho], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(CHG, "k"), DM(SQG(Mm), "k"), BD(CHG, Mm), IDXp))
    dmC0, bdC = c.st("simpld", [cho3], "A. k e. %s %s = %s" % (Mm, DM(CHG, "k"), DM(SQG(Mm), "k"))), c.st("simprd", [cho3], "%s = %s" % (BD(CHG, Mm), IDXp))
    dmC = ral_intro(p, c, "k", "a", Mm, lambda k: "%s = %s" % (DM(CHG, k), GM(k)),
                    lambda c2: c2.st("eqtrd", [rsp_at(p, c2, "k", "a", Mm, lambda k: "%s = %s" % (DM(CHG, k), DM(SQG(Mm), k)), up(p, dmC0, "A. k e. %s %s = %s" % (Mm, DM(CHG, "k"), DM(SQG(Mm), "k")), [c.H, c2.H]), c2.get("a e. %s" % Mm)),
                                               rsp_at(p, c2, "k", "a", Mm, lambda k: "%s = %s" % (DM(SQG(Mm), k), GM(k)), up(p, dmS, "A. k e. %s %s = %s" % (Mm, DM(SQG(Mm), "k"), GM("k")), [c.H, c2.H]), c2.get("a e. %s" % Mm))],
                                         "%s = %s" % (DM(CHG, "a"), GM("a"))))
    sQ1 = c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)
    kpIs2, _ = rw(p, c, kpIs, KPS(IDXp, "suc %s" % Qq), c.st("eqcomd", [bdC], "%s = %s" % (IDXp, BD(CHG, Mm))), IDXp, BD(CHG, Mm))
    MQ = "( %s +o suc %s )" % (Mm, Qq)
    kpCH = c.st("syl2anc", [c.st("3jca", [chK, sM, kpC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CHG, Mm, KPS(CHG, Mm))), c.st("jca", [sQ1, kpIs2], "( suc %s e. _om /\\ %s )" % (Qq, KPS(BD(CHG, Mm), "suc %s" % Qq))),
                            p.st("kpscmp", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( suc %s e. _om /\\ %s ) ) -> %s )" % (CHG, Mm, KPS(CHG, Mm), Qq, KPS(BD(CHG, Mm), "suc %s" % Qq), KPS(CHG, MQ)))], KPS(CHG, MQ))
    BIN = lambda a_, b_: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)
    pitK = c.st("simp3d", [c.st("syl2anc", [mtK, chK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (MTp, CHG, BIN(MTp, CHG)))], BIN(MTp, CHG))], "%s e. KEx" % PITG)
    o1p, _ = pi_parts(p, c, PITG, MTp, CHG)
    one = p.st("eqeltri", [p.st("df-1o", [], "1o = suc (/)"), p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("peano2", [], "( (/) e. _om -> suc (/) e. _om )")], "suc (/) e. _om")], "1o e. _om")

    def k1a(c2):
        a1 = c2.st("syl", [c2.get("a e. 1o"), p.st("biimpi", [p.st("el1o", [], "( a e. 1o <-> a = (/) )")], "( a e. 1o -> a = (/) )")], "a = (/)")
        e1 = c2.st("eqtrd", [c2.st("fveq2d", [a1], "%s = %s" % (BD(PITG, "a"), BD(PITG, "(/)"))), c2.st("syl", [up(p, pitK, "%s e. KEx" % PITG, [c.H, c2.H]), p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (PITG, BD(PITG, "(/)"), PITG))], "%s = %s" % (BD(PITG, "(/)"), PITG))],
                     "%s = %s" % (BD(PITG, "a"), PITG))
        return c2.st("eqtrd", [c2.st("fveq2d", [e1], "( 1st ` %s ) = ( 1st ` %s )" % (BD(PITG, "a"), PITG)), c2.st("a1i", [o1p], "( 1st ` %s ) = 5o" % PITG)], "( 1st ` %s ) = 5o" % BD(PITG, "a"))
    kp1 = ral_intro(p, c, "k", "a", "1o", lambda k: "( 1st ` %s ) = 5o" % BD(PITG, k), k1a)
    vM, vC = exl(p, MTp), exl(p, CHG)
    bp1 = p.st("eqtri", [p.st("fveq2i", [p.st("df-1o", [], "1o = suc (/)")], "%s = %s" % (BD(PITG, "1o"), BD(PITG, "suc (/)"))),
                         p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kbdsuc", [vM, vC], "( (/) e. _om -> %s = %s )" % (BD(PITG, "suc (/)"), BD(CHG, "(/)")))], "%s = %s" % (BD(PITG, "suc (/)"), BD(CHG, "(/)")))],
               "%s = %s" % (BD(PITG, "1o"), BD(CHG, "(/)")))
    bp2 = c.st("eqtrd", [c.st("a1i", [bp1], "%s = %s" % (BD(PITG, "1o"), BD(CHG, "(/)"))), c.st("syl", [chK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (CHG, BD(CHG, "(/)"), CHG))], "%s = %s" % (BD(CHG, "(/)"), CHG))], "%s = %s" % (BD(PITG, "1o"), CHG))
    kpCH2, _ = rw(p, c, kpCH, KPS(CHG, MQ), c.st("eqcomd", [bp2], "%s = %s" % (CHG, BD(PITG, "1o"))), CHG, BD(PITG, "1o"))
    mq = c.st("syl2anc", [sM, sQ1, p.st("nnacl", [], "( ( %s e. _om /\\ suc %s e. _om ) -> %s e. _om )" % (Mm, Qq, MQ))], "%s e. _om" % MQ)
    kpP1 = c.st("syl2anc", [c.st("3jca", [pitK, c.st("a1i", [one], "1o e. _om"), kp1], "( %s e. KEx /\\ 1o e. _om /\\ %s )" % (PITG, KPS(PITG, "1o"))), c.st("jca", [mq, kpCH2], "( %s e. _om /\\ %s )" % (MQ, KPS(BD(PITG, "1o"), MQ))),
                            p.st("kpscmp", [], "( ( ( %s e. KEx /\\ 1o e. _om /\\ %s ) /\\ ( %s e. _om /\\ %s ) ) -> %s )" % (PITG, KPS(PITG, "1o"), MQ, KPS(BD(PITG, "1o"), MQ), KPS(PITG, "( 1o +o %s )" % MQ)))], KPS(PITG, "( 1o +o %s )" % MQ))
    cm = c.st("syl2anc", [c.st("a1i", [one], "1o e. _om"), mq, p.st("nnacom", [], "( ( 1o e. _om /\\ %s e. _om ) -> ( 1o +o %s ) = ( %s +o 1o ) )" % (MQ, MQ, MQ))], "( 1o +o %s ) = ( %s +o 1o )" % (MQ, MQ))
    s1 = c.st("eqtrd", [c.st("a1i", [p.st("oveq2i", [p.st("df-1o", [], "1o = suc (/)")], "( %s +o 1o ) = ( %s +o suc (/) )" % (MQ, MQ))], "( %s +o 1o ) = ( %s +o suc (/) )" % (MQ, MQ)),
                        c.st("eqtrd", [c.st("syl2anc", [mq, c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("nnasuc", [], "( ( %s e. _om /\\ (/) e. _om ) -> ( %s +o suc (/) ) = suc ( %s +o (/) ) )" % (MQ, MQ, MQ))], "( %s +o suc (/) ) = suc ( %s +o (/) )" % (MQ, MQ)),
                                       c.st("suceqd", [c.st("syl", [mq, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (MQ, MQ, MQ))], "( %s +o (/) ) = %s" % (MQ, MQ))], "suc ( %s +o (/) ) = suc %s" % (MQ, MQ))], "( %s +o suc (/) ) = suc %s" % (MQ, MQ))],
              "( %s +o 1o ) = suc %s" % (MQ, MQ))
    kpP2, _ = rw(p, c, kpP1, KPS(PITG, "( 1o +o %s )" % MQ), c.st("eqtrd", [cm, s1], "( 1o +o %s ) = suc %s" % (MQ, MQ)), "( 1o +o %s )" % MQ, "suc %s" % MQ)
    RTO = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (RTG, KPS(RTG, Pp), Pp, DM(RTG, "k"), DM(A1p, "k"), BD(RTG, Pp), PITG)
    rto = c.st("syl2anc", [c.st("3jca", [a1K, sP, kpAP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (A1p, Pp, KPS(A1p, Pp))), pitK,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (A1p, Pp, KPS(A1p, Pp), PITG, RTO))], RTO)
    rtK, kpR = c.st("simp1d", [rto], "%s e. KEx" % RTG), c.st("simp2d", [rto], KPS(RTG, Pp))
    rto3 = c.st("simp3d", [rto], "( A. k e. %s %s = %s /\\ %s = %s )" % (Pp, DM(RTG, "k"), DM(A1p, "k"), BD(RTG, Pp), PITG))
    bdR = c.st("simprd", [rto3], "%s = %s" % (BD(RTG, Pp), PITG))
    kpP3, _ = rw(p, c, kpP2, KPS(PITG, "suc %s" % MQ), c.st("eqcomd", [bdR], "%s = %s" % (PITG, BD(RTG, Pp))), PITG, BD(RTG, Pp))
    smq = c.st("syl", [mq, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (MQ, MQ))], "suc %s e. _om" % MQ)
    kpRT = c.st("syl2anc", [c.st("3jca", [rtK, sP, kpR], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (RTG, Pp, KPS(RTG, Pp))), c.st("jca", [smq, kpP3], "( suc %s e. _om /\\ %s )" % (MQ, KPS(BD(RTG, Pp), "suc %s" % MQ))),
                            p.st("kpscmp", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( suc %s e. _om /\\ %s ) ) -> %s )" % (RTG, Pp, KPS(RTG, Pp), MQ, KPS(BD(RTG, Pp), "suc %s" % MQ), KPS(RTG, NR)))], KPS(RTG, NR))
    R1 = "( %s e. KEx /\\ %s )" % (RTG, KPS(RTG, NR))
    R3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (CHG, KPS(CHG, MQ), Mm, DM(CHG, "k"), GM("k"), BD(CHG, Mm), IDXp)
    c.st("3jca", [c.st("jca", [rtK, kpRT], R1), rto3, c.st("3jca", [chK, kpCH, c.st("jca", [dmC, bdC], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(CHG, "k"), GM("k"), BD(CHG, Mm), IDXp))], R3)], KRTGSH_C)
    p.done()


MNRF = "( a' e. _om |-> %s )" % MNR("a'")


def gen_krtrg():
    p = P("krtrg", "The recursor type with induction hypotheses is the recursor type with minor "
          "premises ` ( G ` k ) ` at the map ` G ` of the minor premises of ` df-krtr ` .")
    RTG2 = trep(RTG, "G", MNRF)
    OBp = RC("y'", "k'", PINR("k'"))
    OBg = RC("y'", "k'", "<. 5o , <. ( %s ` k' ) , %s >. >." % (MNRF, B0))
    h = p.st("!cong", [], "( a' = k' -> %s = %s )" % (MNR("a'"), MNR("k'")))
    fv = p.st("fvmpt", [h, p.st("eqid", [], "%s = %s" % (MNRF, MNRF)), p.st("fvex", [], "%s e. _V" % MNR("k'"))], "( k' e. _om -> ( %s ` k' ) = %s )" % (MNRF, MNR("k'")))
    c = Ctx(p, ("k' e. _om", "y' e. _V"))
    e1 = c.st("syl", [c.get("k' e. _om"), fv], "( %s ` k' ) = %s" % (MNRF, MNR("k'")))
    e2 = c.st("syl", [e1, p.st("!cong", [], "( ( %s ` k' ) = %s -> %s = %s )" % (MNRF, MNR("k'"), OBg, OBp))], "%s = %s" % (OBg, OBp))
    MPg, MPp = "( k' e. _om , y' e. _V |-> %s )" % OBg, "( k' e. _om , y' e. _V |-> %s )" % OBp
    m = p.st("mpoeq3ia", [e2], "%s = %s" % (MPg, MPp))
    SOg, SOp = "seqom ( %s , %s )" % (MPg, B0), "seqom ( %s , %s )" % (MPp, B0)
    sq = p.st("mp2an", [m, p.st("eqid", [], "%s = %s" % (B0, B0)), p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (MPg, MPp, B0, B0, SOg, SOp))], "%s = %s" % (SOg, SOp))
    assert trep(RTG2, SOg, SOp) == RTRp
    r = p.st("ax-mp", [sq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SOg, SOp, RTG2, RTRp))], "%s = %s" % (RTG2, RTRp))
    p.st("eqtr4di", [p.st("krtrp", [], "( D e. _V -> ( KRtr ` D ) = %s )" % RTRp), r], "( D e. _V -> ( KRtr ` D ) = %s )" % RTG2)
    p.done()


if __name__ == "__main__":
    gen_krtrp()
    gen_kseqg()
    gen_krtgsh()
    gen_krtrg()
    open("k27f.msrc", "w").write("\n".join(kh.L) + "\n")
