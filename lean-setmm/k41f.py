#!/usr/bin/env python3
"""Step 4c, M4 (k41, sixth part): the shape of a mutual block's recursor
type with motive types ` ( H ` e ) ` and minor premises ` ( G ` k ) `
( kmrtgsh , the analogue of k27f's krtgsh): an expression whose binder
types are the parameters (from former ` (/) ` 's type), the ` n ` motives,
the ` m ` minor premises, then former ` E ` 's indices and the major
premise.  Writes k41f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import KPS, rw, up
from k13c import ral_intro, rsp_at
from k16a import BD, DM, LIFT, INSL, RC
from k41h import Pp, NF, Mm, Ae, Qe, USp, B0
from k41e import KMIDX_H, kmidx_out, IDXp, Qq

A1z = INSL(Ae("(/)"), USp)
GM = lambda k: "( G ` %s )" % k
HM = lambda k: "( H ` %s )" % k
PING = lambda x: "<. 5o , <. %s , %s >. >." % (x, B0)
SEQF = lambda F: "seqom ( ( k' e. _om , y' e. _V |-> %s ) , %s )" % (RC("y'", "k'", PING(F("k'"))), B0)
SQ = lambda F, m: "( %s ` %s )" % (SEQF(F), m)
CHG = RC(SQ(GM, Mm), Mm, IDXp)
MOTH = RC(SQ(HM, NF), NF, CHG)
RTGm = RC(A1z, Pp, MOTH)
MQ = "( %s +o suc %s )" % (Mm, Qq)
NQ = "( %s +o %s )" % (NF, MQ)
NRm = "( %s +o %s )" % (Pp, NQ)
GG = "A. k e. %s %s e. KEx" % (Mm, GM("k"))
GH = "A. k e. %s %s e. KEx" % (NF, HM("k"))
KMRTGSH_H = (KMIDX_H, (GG, GH), ("%s e. KEx" % A1z, KPS(A1z, Pp)))
R1 = "( %s e. KEx /\\ %s )" % (RTGm, KPS(RTGm, NRm))
R2 = "( A. k e. %s %s = %s /\\ %s = %s )" % (Pp, DM(RTGm, "k"), DM(A1z, "k"), BD(RTGm, Pp), MOTH)
R3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (MOTH, KPS(MOTH, NQ), NF, DM(MOTH, "k"), HM("k"), BD(MOTH, NF), CHG)
R4 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (CHG, KPS(CHG, MQ), Mm, DM(CHG, "k"), GM("k"), BD(CHG, Mm), IDXp)
KMRTGSH_C = "( %s /\\ %s /\\ ( %s /\\ %s ) )" % (R1, R2, R3, R4)


def chain(p, c, F, N, Nl, allK):
    """kseqg: the chain of binder types ( F ` k ) for k e. N"""
    S = SQ(F, N)
    SQO = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (S, KPS(S, N), N, DM(S, "k"), F("k"), BD(S, N), B0)
    G_ = "A. k e. %s %s e. KEx" % (N, F("k"))
    sqo = c.st("syl2anc", [Nl, allK, p.st("kseqg", [], "( ( %s e. _om /\\ %s ) -> %s )" % (N, G_, SQO))], SQO)
    sK, kpS = c.st("simp1d", [sqo], "%s e. KEx" % S), c.st("simp2d", [sqo], KPS(S, N))
    dmS = c.st("simpld", [c.st("simp3d", [sqo], "( A. k e. %s %s = %s /\\ %s = %s )" % (N, DM(S, "k"), F("k"), BD(S, N), B0))], "A. k e. %s %s = %s" % (N, DM(S, "k"), F("k")))
    return S, sK, kpS, dmS


def wrap(p, c, F, N, Nl, S, sK, kpS, dmS, X, xK):
    """RC ( S , N , X ): an expression, its first N binder types ( F ` k ) , body X"""
    Y = RC(S, N, X)
    YO = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (Y, KPS(Y, N), N, DM(Y, "k"), DM(S, "k"), BD(Y, N), X)
    yo = c.st("syl2anc", [c.st("3jca", [sK, Nl, kpS], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (S, N, KPS(S, N))), xK,
                          p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (S, N, KPS(S, N), X, YO))], YO)
    yK, kpY = c.st("simp1d", [yo], "%s e. KEx" % Y), c.st("simp2d", [yo], KPS(Y, N))
    y3 = c.st("simp3d", [yo], "( A. k e. %s %s = %s /\\ %s = %s )" % (N, DM(Y, "k"), DM(S, "k"), BD(Y, N), X))
    dm0, bd = c.st("simpld", [y3], "A. k e. %s %s = %s" % (N, DM(Y, "k"), DM(S, "k"))), c.st("simprd", [y3], "%s = %s" % (BD(Y, N), X))
    if dmS is None:
        return Y, yK, kpY, dm0, bd
    dm = ral_intro(p, c, "k", "a", N, lambda k: "%s = %s" % (DM(Y, k), F(k)),
                   lambda c2: c2.st("eqtrd", [rsp_at(p, c2, "k", "a", N, lambda k: "%s = %s" % (DM(Y, k), DM(S, k)), up(p, dm0, "A. k e. %s %s = %s" % (N, DM(Y, "k"), DM(S, "k")), [c.H, c2.H]), c2.get("a e. %s" % N)),
                                              rsp_at(p, c2, "k", "a", N, lambda k: "%s = %s" % (DM(S, k), F(k)), up(p, dmS, "A. k e. %s %s = %s" % (N, DM(S, "k"), F("k")), [c.H, c2.H]), c2.get("a e. %s" % N))],
                                        "%s = %s" % (DM(Y, "a"), F("a"))))
    return Y, yK, kpY, dm, bd


def extend(p, c, Y, yK, N, Nl, kpY, bd, X, K, Kl, kpX):
    """KPS ( Y , N +o K ) from KPS ( Y , N ) , BD ( Y , N ) = X , KPS ( X , K )"""
    kpX2, _ = rw(p, c, kpX, KPS(X, K), c.st("eqcomd", [bd], "%s = %s" % (X, BD(Y, N))), X, BD(Y, N))
    NK = "( %s +o %s )" % (N, K)
    return c.st("syl2anc", [c.st("3jca", [yK, Nl, kpY], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Y, N, KPS(Y, N))), c.st("jca", [Kl, kpX2], "( %s e. _om /\\ %s )" % (K, KPS(BD(Y, N), K))),
                            p.st("kpscmp", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ %s ) ) -> %s )" % (Y, N, KPS(Y, N), K, KPS(BD(Y, N), K), KPS(Y, NK)))], KPS(Y, NK))


def gen_kmrtgsh():
    p = P("kmrtgsh", "The shape of a mutual block's recursor type with motive types ` ( H ` e ) ` and minor premises ` ( G ` k ) ` : "
          "an expression with ` P + n + M + Q + 1 ` binder types, the parameters, the motives, the minor premises, the indices of former ` E ` and the major premise.")
    c = Ctx(p, KMRTGSH_H)
    g = c.get
    sP, sQ, sM, sN = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("%s e. _om" % NF)
    O1, O2, O3, O4, O5 = kmidx_out()
    KO = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5)
    ki = c.st("syl", [g(tstr(KMIDX_H)), p.st("kmidx", [], "( %s -> %s )" % (tstr(KMIDX_H), KO))], KO)
    o45 = c.st("simprd", [ki], "( %s /\\ %s )" % (O4, O5))
    o4, o5 = c.st("simpld", [o45], O4), c.st("simprd", [o45], O5)
    idK = c.st("simp1d", [o4], "%s e. KEx" % IDXp)
    kpIs = c.st("simp2d", [o5], KPS(IDXp, "suc %s" % Qq))
    sQ1 = c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)
    # the minor premises
    S, sK, kpS, dmS = chain(p, c, GM, Mm, sM, g(GG))
    Y, chK, kpC, dmC, bdC = wrap(p, c, GM, Mm, sM, S, sK, kpS, dmS, IDXp, idK)
    assert Y == CHG
    mq = c.st("syl2anc", [sM, sQ1, p.st("nnacl", [], "( ( %s e. _om /\\ suc %s e. _om ) -> %s e. _om )" % (Mm, Qq, MQ))], "%s e. _om" % MQ)
    kpCH = extend(p, c, CHG, chK, Mm, sM, kpC, bdC, IDXp, "suc %s" % Qq, sQ1, kpIs)
    # the motives
    SH, shK, kpSH, dmSH = chain(p, c, HM, NF, sN, g(GH))
    Y2, mK, kpM, dmM, bdM = wrap(p, c, HM, NF, sN, SH, shK, kpSH, dmSH, CHG, chK)
    assert Y2 == MOTH
    nq = c.st("syl2anc", [sN, mq, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (NF, MQ, NQ))], "%s e. _om" % NQ)
    kpMQ = extend(p, c, MOTH, mK, NF, sN, kpM, bdM, CHG, MQ, mq, kpCH)
    # the parameters
    Y3, rtK, kpR, dmR, bdR = wrap(p, c, None, Pp, sP, A1z, g("%s e. KEx" % A1z), g(KPS(A1z, Pp)), None, MOTH, mK)
    assert Y3 == RTGm
    kpRT = extend(p, c, RTGm, rtK, Pp, sP, kpR, bdR, MOTH, NQ, nq, kpMQ)
    c.st("3jca", [c.st("jca", [rtK, kpRT], R1), c.st("jca", [dmR, bdR], R2),
                  c.st("jca", [c.st("3jca", [mK, kpMQ, c.st("jca", [dmM, bdM], "( A. k e. %s %s = %s /\\ %s = %s )" % (NF, DM(MOTH, "k"), HM("k"), BD(MOTH, NF), CHG))], R3),
                               c.st("3jca", [chK, kpCH, c.st("jca", [dmC, bdC], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(CHG, "k"), GM("k"), BD(CHG, Mm), IDXp))], R4)],
                       "( %s /\\ %s )" % (R3, R4))], KMRTGSH_C)
    p.done()


if __name__ == "__main__":
    gen_kmrtgsh()
    open("k41f.msrc", "w").write("\n".join(kh.L) + "\n")
