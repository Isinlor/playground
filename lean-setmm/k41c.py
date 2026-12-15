#!/usr/bin/env python3
"""Step 4c, M4 (k41, third part), ported from k27d and k27e: an induction
hypothesis in a minor premise of ` df-kmrt ` is an expression whose body
applies the motive of its field's target former ( kmihex ), and the minor
premise of constructor ` J ` : the lifted field domains, the chain of
induction hypotheses, the motive of its owner at the constructor
( kmmnr ).  The offsets of the motives ( ` KSb ` <. n , suc e >. ` ) are
hypotheses here, discharged where the targets are known to be formers.
Writes k41c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, up, rw
from k13c import rsp_at
from k15b import R0
from k16a import BD, DM, LIFT, INSL, RC, RS, SPA
from k27b import FIVE, NPIv
import k41h as H
from k41h import (Pp, NF, Cs, Fs, Ks, Os, Qe, USp, Cp, Lj, DML, BK, NY, CODIH, IHm, SB, BA, CHJ, NRJ, RESJ, MNRk, NOREC, SQF, MOFF)
from k41a import kmmn_hyp, kmmn_out, Bs, LB
from k41b import CLAIM, MK, XK

BIN = lambda a, b: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a, b, a, b, a, b)
KLO = "( ( KLv ` _om ) ^m _om )"


BIN = lambda a, b: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a, b, a, b, a, b)


J, E, R, N = "J", "E", "R", "N"


LJ, F = Lj(J), Fs(J)


DMLE = DML(J, E)


LS = "( %s +o %s )" % (SB(F, E), R)


BKE = BK(J, E, R)


NYE = NY(J, E, R, "m'")


COD = CODIH(J, E, R, "m'")


IHE = IHm(J, E, R)
TGN = H.TG(J, E, R, "m'").replace(NYE, "N")
Qq = Qe(TGN)
MO = MOFF(TGN)


KIHEX_H = (("S e. %s" % D1, "T e. %s" % D3, "J e. _om"), ("%s e. KEx" % LJ, "%s e. _om" % F, KPS(LJ, F)),
           (("E e. %s" % F, "R e. _om", ("%s e. _om" % Qq, "%s e. _om" % MO)), ("N e. _om", KPS(DMLE, N), "-. %s" % FIVE(DMLE, N)), SPA(BD(DMLE, N), Qq)))


KIHEX_C = "( ( %s e. KEx /\\ %s e. KEx /\\ %s = N ) /\\ ( %s /\\ %s /\\ %s = %s ) /\\ A. k e. %s %s = %s )" % (
    IHE, BKE, NYE, KPS(BKE, NYE), KPS(IHE, NYE), BD(IHE, NYE), COD, NYE, DM(IHE, "k"), DM(BKE, "k"))


def gen_kmihex():
    p = P("kmihex", "The induction hypothesis of a recursive field in a minor premise of ` df-krtr ` "
          "is an expression, with the binder types of the lifted field domain and, after them, "
          "the motive applied to the codomain's arguments and to the field at the binders.")
    c = Ctx(p, KIHEX_H)
    g = c.get
    sJ, lK, sF, kpL = g("J e. _om"), g("%s e. KEx" % LJ), g("%s e. _om" % F), g(KPS(LJ, F))
    eF, sR, sQ = g("E e. %s" % F), g("R e. _om"), g("%s e. _om" % Qq)
    sN, kpD, nfD, spD = g("N e. _om"), g(KPS(DMLE, N)), g("-. %s" % FIVE(DMLE, N)), g(SPA(BD(DMLE, N), Qq))
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    sE = c.st("syl2anc", [eF, sF, p.st("elnn", [], "( ( E e. %s /\\ %s e. _om ) -> E e. _om )" % (F, F))], "E e. _om")
    ss = c.st("syl2anc", [c.st("syl", [sF, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (F, F))], "Ord %s" % F), eF,
                          p.st("ordelss", [], "( ( Ord %s /\\ E e. %s ) -> E C_ %s )" % (F, F, F))], "E C_ %s" % F)
    kpE = c.st("mpd", [kpL, c.st("syl", [ss, p.st("ssralv", [], "( E C_ %s -> ( %s -> %s ) )" % (F, KPS(LJ, F), KPS(LJ, "E")))], "( %s -> %s )" % (KPS(LJ, F), KPS(LJ, "E")))], KPS(LJ, "E"))
    bE = c.st("syl3anc", [lK, sE, kpE, p.st("kbdex", [], "( ( %s e. KEx /\\ E e. _om /\\ %s ) -> %s e. KEx )" % (LJ, KPS(LJ, "E"), BD(LJ, "E")))], "%s e. KEx" % BD(LJ, "E"))
    f5 = rsp_at(p, c, "k", "E", F, lambda k: FIVE(LJ, k), kpL, eF)
    X = BD(LJ, "E")
    K5 = "( %s = <. 5o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >. /\\ ( ( 1st ` ( 2nd ` %s ) ) e. KEx /\\ ( 2nd ` ( 2nd ` %s ) ) e. KEx ) )" % (X, X, X, X, X)
    k5 = c.st("sylc", [bE, f5, p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> %s ) )" % (X, X, K5))], K5)
    dK = c.st("simpld", [c.st("simprd", [k5], "( ( 1st ` ( 2nd ` %s ) ) e. KEx /\\ ( 2nd ` ( 2nd ` %s ) ) e. KEx )" % (X, X))], "%s e. KEx" % DMLE)
    sb = c.st("simpld", [c.st("syl2anc", [sF, eF, p.st("ksbkg", [], "( ( %s e. _om /\\ E e. %s ) -> ( %s e. _om /\\ ( E +o %s ) = %s ) )" % (F, F, SB(F, "E"), SB(F, "E"), F))],
                              "( %s e. _om /\\ ( E +o %s ) = %s )" % (SB(F, "E"), SB(F, "E"), F))], "%s e. _om" % SB(F, "E"))
    lso = c.st("syl2anc", [sb, sR, p.st("nnacl", [], "( ( %s e. _om /\\ R e. _om ) -> %s e. _om )" % (SB(F, "E"), LS))], "%s e. _om" % LS)
    bkK = c.st("syl3anc", [dK, lso, z0, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (DMLE, LS, BKE))], "%s e. KEx" % BKE)
    LYN = LIFT(BD(DMLE, N), LS, "( (/) +o N )")
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. N ( 1st ` ( 2nd ` %s ) ) = %s /\\ %s = %s ) )" % (
        BKE, KPS(BKE, N), BD(BKE, "k"), LIFT("( 1st ` ( 2nd ` %s ) )" % BD(DMLE, "k"), LS, "( (/) +o k )"), BD(BKE, N), LYN)
    kl = c.st("syl2anc", [c.st("3jca", [dK, sN, kpD], "( %s e. KEx /\\ N e. _om /\\ %s )" % (DMLE, KPS(DMLE, N))), c.st("jca", [lso, z0], "( %s e. _om /\\ (/) e. _om )" % LS),
                          p.st("kdmlift", [], "( ( ( %s e. KEx /\\ N e. _om /\\ %s ) /\\ ( %s e. _om /\\ (/) e. _om ) ) -> %s )" % (DMLE, KPS(DMLE, N), LS, KL))], KL)
    kpB = c.st("simp2d", [kl], KPS(BKE, N))
    bdB = c.st("simprd", [c.st("simp3d", [kl], "( A. k e. N ( 1st ` ( 2nd ` %s ) ) = %s /\\ %s = %s )" % (BD(BKE, "k"), LIFT("( 1st ` ( 2nd ` %s ) )" % BD(DMLE, "k"), LS, "( (/) +o k )"), BD(BKE, N), LYN))],
                   "%s = %s" % (BD(BKE, N), LYN))
    Y = BD(DMLE, N)
    yK = c.st("syl3anc", [dK, sN, kpD, p.st("kbdex", [], "( ( %s e. KEx /\\ N e. _om /\\ %s ) -> %s e. KEx )" % (DMLE, KPS(DMLE, N), Y))], "%s e. KEx" % Y)
    n0 = c.st("syl2anc", [z0, sN, p.st("nnacl", [], "( ( (/) e. _om /\\ N e. _om ) -> ( (/) +o N ) e. _om )")], "( (/) +o N ) e. _om")
    fst = c.st("syl2anc", [c.st("jca", [lso, n0], "( %s e. _om /\\ ( (/) +o N ) e. _om )" % LS), yK,
                           p.st("kliftfst", [], "( ( ( %s e. _om /\\ ( (/) +o N ) e. _om ) /\\ %s e. KEx ) -> ( 1st ` %s ) = ( 1st ` %s ) )" % (LS, Y, LYN, Y))],
               "( 1st ` %s ) = ( 1st ` %s )" % (LYN, Y))
    t1 = c.st("eqtrd", [c.st("fveq2d", [bdB], "( 1st ` %s ) = ( 1st ` %s )" % (BD(BKE, N), LYN)), fst], "( 1st ` %s ) = ( 1st ` %s )" % (BD(BKE, N), Y))
    bi = c.st("syl", [t1, p.st("!cong", [], "( ( 1st ` %s ) = ( 1st ` %s ) -> ( %s <-> %s ) )" % (BD(BKE, N), Y, FIVE(BKE, N), FIVE(DMLE, N)))], "( %s <-> %s )" % (FIVE(BKE, N), FIVE(DMLE, N)))
    nfB = c.st("mtbird", [nfD, bi], "-. %s" % FIVE(BKE, N))
    nv = c.st("syl3anc", [sN, nfB, kpB, p.st("knpival", [], "( ( N e. _om /\\ -. %s /\\ %s ) -> %s = N )" % (FIVE(BKE, N), KPS(BKE, N), NPIv(BKE, "n")))], "%s = N" % NPIv(BKE, "n"))
    nye = c.st("eqtrd", [c.st("a1i", [p.st("knpicbv", [], "%s = %s" % (NYE, NPIv(BKE, "n")))], "%s = %s" % (NYE, NPIv(BKE, "n"))), nv], "%s = N" % NYE)
    # the codomain at N
    CODN = CODIH(J, E, R, "m'").replace(NYE, "N")
    assert NYE not in CODN
    sp = c.st("simpld", [c.st("syl2anc", [c.st("jca", [lso, n0], "( %s e. _om /\\ ( (/) +o N ) e. _om )" % LS), c.st("3jca", [yK, sQ, spD], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Y, Qq, SPA(Y, Qq))),
                                              p.st("kspls", [], "( ( ( %s e. _om /\\ ( (/) +o N ) e. _om ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> ( A. o e. %s ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s ) /\\ ( %s KSp %s ) = %s ) )" % (
                                                  LS, Y, Qq, SPA(Y, Qq), Qq, LYN, LYN, LIFT("( %s KAg o )" % Y, LS, "( (/) +o N )"), LYN, Qq, LIFT("( %s KSp %s )" % (Y, Qq), LS, "( (/) +o N )")))],
                                  "( A. o e. %s ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s ) /\\ ( %s KSp %s ) = %s )" % (
                                      Qq, LYN, LYN, LIFT("( %s KAg o )" % Y, LS, "( (/) +o N )"), LYN, Qq, LIFT("( %s KSp %s )" % (Y, Qq), LS, "( (/) +o N )")))],
                  "A. o e. %s ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s )" % (Qq, LYN, LYN, LIFT("( %s KAg o )" % Y, LS, "( (/) +o N )")))
    A3 = "( 1st ` ( %s KSp o ) ) = 3o" % LYN
    AG = "( %s KAg o ) = %s" % (LYN, LIFT("( %s KAg o )" % Y, LS, "( (/) +o N )"))
    rl = p.st("ralimi", [p.st("simpl", [], "( ( %s /\\ %s ) -> %s )" % (A3, AG, A3))], "( A. o e. %s ( %s /\\ %s ) -> %s )" % (Qq, A3, AG, SPA(LYN, Qq)))
    spL = c.st("syl", [sp, rl], SPA(LYN, Qq))
    spB, _ = rw(p, c, spL, SPA(LYN, Qq), c.st("eqcomd", [bdB], "%s = %s" % (LYN, BD(BKE, N))), LYN, BD(BKE, N))
    bdK = c.st("syl3anc", [bkK, sN, kpB, p.st("kbdex", [], "( ( %s e. KEx /\\ N e. _om /\\ %s ) -> %s e. KEx )" % (BKE, KPS(BKE, N), BD(BKE, N)))], "%s e. KEx" % BD(BKE, N))
    nr = c.st("syl2anc", [sN, sR, p.st("nnacl", [], "( ( N e. _om /\\ R e. _om ) -> ( N +o R ) e. _om )")], "( N +o R ) e. _om")
    nrf = c.st("syl2anc", [nr, sF, p.st("nnacl", [], "( ( ( N +o R ) e. _om /\\ %s e. _om ) -> ( ( N +o R ) +o %s ) e. _om )" % (F, F))], "( ( N +o R ) +o %s ) e. _om" % F)
    HD0 = "( ( ( N +o R ) +o %s ) +o J )" % F
    nrfj0 = c.st("syl2anc", [nrf, sJ, p.st("nnacl", [], "( ( ( ( N +o R ) +o %s ) e. _om /\\ J e. _om ) -> %s e. _om )" % (F, HD0))], "%s e. _om" % HD0)
    HD = "( %s +o %s )" % (HD0, MO)
    nrfj = c.st("syl2anc", [nrfj0, g("%s e. _om" % MO), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (HD0, MO, HD))], "%s e. _om" % HD)
    hdK = c.st("syl", [nrfj, p.st("kexbv", [], "( %s e. _om -> <. (/) , %s >. e. KEx )" % (HD, HD))], "<. (/) , %s >. e. KEx" % HD)
    RSN = RS(BD(BKE, N), Qq, "<. (/) , %s >." % HD)
    W0 = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)
    w0 = c.st("3jca", [g("S e. %s" % D1), c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), g("T e. %s" % D3)], W0)
    KIRS = "( %s e. KEx /\\ ( ( KI ` %s ) ` <. S , <. %s , T >. >. ) = ( KAw ` <. ( ( KI ` <. (/) , %s >. ) ` <. S , <. %s , T >. >. ) , <. %s , ( w e. _om |-> if ( ( %s KAg w ) e. KEx , ( ( KI ` ( %s KAg w ) ) ` <. S , <. %s , T >. >. ) , (/) ) ) >. >. ) )" % (
        RSN, RSN, R0, HD, R0, Qq, BD(BKE, N), BD(BKE, N), R0)
    rsK = c.st("simpld", [c.st("syl2anc", [c.st("jca", [w0, hdK], "( %s /\\ <. (/) , %s >. e. KEx )" % (W0, HD)), c.st("3jca", [bdK, sQ, spB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BD(BKE, N), Qq, SPA(BD(BKE, N), Qq))),
                                          p.st("kirs", [], "( ( ( %s /\\ <. (/) , %s >. e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (W0, HD, BD(BKE, N), Qq, SPA(BD(BKE, N), Qq), KIRS))], KIRS)],
                 "%s e. KEx" % RSN)
    sbs = c.st("simpld", [c.st("syl2anc", [sF, eF, p.st("ksbreg", [], "( ( %s e. _om /\\ E e. %s ) -> ( %s e. %s /\\ %s = E ) )" % (F, F, SB(F, "suc E"), F, SB(F, "suc %s" % SB(F, "suc E"))))],
                               "( %s e. %s /\\ %s = E )" % (SB(F, "suc E"), F, SB(F, "suc %s" % SB(F, "suc E"))))], "%s e. %s" % (SB(F, "suc E"), F))
    sbo = c.st("syl2anc", [sbs, sF, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (SB(F, "suc E"), F, F, SB(F, "suc E")))], "%s e. _om" % SB(F, "suc E"))
    FL = "( ( N +o R ) +o %s )" % SB(F, "suc E")
    flo = c.st("syl2anc", [nr, sbo, p.st("nnacl", [], "( ( ( N +o R ) e. _om /\\ %s e. _om ) -> %s e. _om )" % (SB(F, "suc E"), FL))], "%s e. _om" % FL)
    flK = c.st("syl", [flo, p.st("kexbv", [], "( %s e. _om -> <. (/) , %s >. e. KEx )" % (FL, FL))], "<. (/) , %s >. e. KEx" % FL)
    BAN = BA("<. (/) , %s >." % FL, "(/)", N)
    baK = c.st("syl3anc", [flK, sN, z0, p.st("kbaex", [], "( ( <. (/) , %s >. e. KEx /\\ N e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (FL, BAN))], "%s e. KEx" % BAN)
    assert CODN == "<. 3o , <. %s , %s >. >." % (RSN, BAN), CODN
    codN = c.st("simp1d", [c.st("syl2anc", [rsK, baK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (RSN, BAN, BIN(RSN, BAN)))], BIN(RSN, BAN))], "%s e. KEx" % CODN)
    cg = c.st("syl", [nye, p.st("!cong", [], "( %s = N -> ( %s e. KEx <-> %s e. KEx ) )" % (NYE, COD, CODN))], "( %s e. KEx <-> %s e. KEx )" % (COD, CODN))
    codK = c.st("mpbird", [codN, cg], "%s e. KEx" % COD)
    kpB2, _ = rw(p, c, kpB, KPS(BKE, N), c.st("eqcomd", [nye], "N = %s" % NYE), "N", NYE)
    nyo = c.st("eqeltrd", [nye, sN], "%s e. _om" % NYE)
    KD = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (IHE, KPS(IHE, NYE), NYE, DM(IHE, "k"), DM(BKE, "k"), BD(IHE, NYE), COD)
    kd = c.st("syl2anc", [c.st("3jca", [bkK, nyo, kpB2], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BKE, NYE, KPS(BKE, NYE))), codK,
                          p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (BKE, NYE, KPS(BKE, NYE), COD, KD))], KD)
    ihK, kpI = c.st("simp1d", [kd], "%s e. KEx" % IHE), c.st("simp2d", [kd], KPS(IHE, NYE))
    kd3 = c.st("simp3d", [kd], "( A. k e. %s %s = %s /\\ %s = %s )" % (NYE, DM(IHE, "k"), DM(BKE, "k"), BD(IHE, NYE), COD))
    c.st("3jca", [c.st("3jca", [ihK, bkK, nye], "( %s e. KEx /\\ %s e. KEx /\\ %s = N )" % (IHE, BKE, NYE)),
                  c.st("3jca", [kpB2, kpI, c.st("simprd", [kd3], "%s = %s" % (BD(IHE, NYE), COD))], "( %s /\\ %s /\\ %s = %s )" % (KPS(BKE, NYE), KPS(IHE, NYE), BD(IHE, NYE), COD)),
                  c.st("simpld", [kd3], "A. k e. %s %s = %s" % (NYE, DM(IHE, "k"), DM(BKE, "k")))], KIHEX_C)
    p.done()


if __name__ == "__main__":
    gen_kmihex()
    open("k41c.msrc", "w").write("\n".join(kh.L) + "\n")
