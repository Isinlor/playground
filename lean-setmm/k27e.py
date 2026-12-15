#!/usr/bin/env python3
"""Step 4b (k27, the recursor's value), fifth part: the minor premise of
constructor ` J ` in the recursor with induction hypotheses ( kmnr ): an
expression whose first ` f_J ` binder types are the lifted field domains,
followed by the chain of induction hypotheses and the motive at the
constructor's index arguments and at the constructor applied to the fields.
Writes k27e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, up
from k15b import R0
from k16a import BD, DM, LIFT, INSL, RC, RS, SPA
from k16b import Pp, Qq, Cs, Fs, Ks, Bs, Cp, Lj, LB, USp, MNk, CODs, kmn_hyp, kmn_out
from k27h import CHJ, NRJ, RESJ, MNRk, BA, IHm, NOREC, SQF
from k27a import CLAIM, MK, XK

BIN = lambda a, b: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a, b, a, b, a, b)
KLO = "( ( KLv ` _om ) ^m _om )"
J = "J"
LJ, F = Lj(J), Fs(J)
MKJ = MK(F)
RC1 = RC(CHJ(J), NRJ(J), RESJ(J))
KMNR_H = (kmn_hyp(J), MKJ)
KMNR_C = "( ( %s e. _om /\\ %s e. KEx /\\ %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx ) /\\ ( ( %s /\\ A. k e. %s %s = %s /\\ %s = %s ) /\\ ( %s /\\ A. k e. %s %s = %s /\\ %s = %s ) ) )" % (
    NRJ(J), CHJ(J), KPS(CHJ(J), NRJ(J)), RESJ(J), RC1, MNRk(J),
    KPS(MNRk(J), F), F, DM(MNRk(J), "k"), DM(LJ, "k"), BD(MNRk(J), F), RC1,
    KPS(RC1, NRJ(J)), NRJ(J), DM(RC1, "k"), DM(CHJ(J), "k"), BD(RC1, NRJ(J)), RESJ(J))


def gen_kmnr():
    p = P("kmnr", "The minor premise of constructor ` J ` in the recursor with induction "
          "hypotheses: an expression with the lifted field domains as its first binder types, "
          "then the chain of induction hypotheses, then the motive at the constructor's index "
          "arguments and at the constructor applied to the fields.")
    c = Ctx(p, KMNR_H)
    g = c.get
    hm = tstr(kmn_hyp(J))
    ko = kmn_out(J)
    km = c.st("syl", [g(hm), p.st("kmn", [], "( %s -> %s )" % (hm, ko))], ko)
    sS, sT, sP, sQ = g("S e. %s" % D1), g("T e. %s" % D3), g("%s e. _om" % Pp), g("%s e. _om" % Qq)
    sJ, sF, sK = g("J e. _om"), g("%s e. _om" % F), g("%s e. _om" % Ks(J))
    # parts of kmn_out
    BL = BD(LJ, F)
    A3 = "( 1st ` ( %s KSp o ) ) = 3o" % BL
    AG = "( %s KAg o ) = %s" % (BL, LIFT(INSL("( %s KAg o )" % Bs(J), USp), "suc %s" % J, F))
    IT = "( %s /\\ %s )" % (A3, AG)
    O1 = "( %s e. KEx /\\ %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (LJ, KPS(LJ, F), MNk(J), CODs(J))
    O2 = "( %s = %s /\\ A. o e. %s %s )" % (BL, LB(J), Qq, IT)
    O3 = "A. k e. %s %s = %s" % (F, DM(LJ, "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "suc %s" % J, "( (/) +o k )"))
    assert "( %s /\\ %s /\\ %s )" % (O1, O2, O3) == ko
    o1 = c.st("simp1d", [km], O1)
    lK = c.st("simp1d", [o1], "%s e. KEx" % LJ)
    kpL = c.st("simp2d", [o1], KPS(LJ, F))
    o2 = c.st("simp2d", [km], O2)
    sp_all = c.st("simprd", [o2], "A. o e. %s %s" % (Qq, IT))
    rl = p.st("ralimi", [p.st("simpl", [], "( ( %s /\\ %s ) -> %s )" % (A3, AG, A3))], "( A. o e. %s %s -> %s )" % (Qq, IT, SPA(BL, Qq)))
    spBL = c.st("syl", [sp_all, rl], SPA(BL, Qq))
    # the chain
    kq = c.st("syl2anc", [sF, g(MKJ), p.st("kseqf", [], "( ( %s e. _om /\\ %s ) -> %s )" % (F, MKJ, CLAIM(F)))], CLAIM(F))
    sqf = SQF(J, F)
    sx = c.st("simpld", [kq], "%s e. %s" % (sqf, XK))
    nro = c.st("syl", [sx, p.st("xp1st", [], "( %s e. %s -> %s e. _om )" % (sqf, XK, NRJ(J)))], "%s e. _om" % NRJ(J))
    chK = c.st("syl", [sx, p.st("xp2nd", [], "( %s e. %s -> %s e. KEx )" % (sqf, XK, CHJ(J)))], "%s e. KEx" % CHJ(J))
    kpC = c.st("simprd", [kq], KPS(CHJ(J), NRJ(J)))
    NR = NRJ(J)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    blK = c.st("syl3anc", [lK, sF, kpL, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (LJ, F, KPS(LJ, F), BL))], "%s e. KEx" % BL)
    LBL = LIFT(BL, NR, "(/)")
    SPL = "( A. o e. %s ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s ) /\\ ( %s KSp %s ) = %s )" % (Qq, LBL, LBL, LIFT("( %s KAg o )" % BL, NR, "(/)"), LBL, Qq, LIFT("( %s KSp %s )" % (BL, Qq), NR, "(/)"))
    spl = c.st("syl2anc", [c.st("jca", [nro, z0], "( %s e. _om /\\ (/) e. _om )" % NR), c.st("3jca", [blK, sQ, spBL], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BL, Qq, SPA(BL, Qq))),
                           p.st("kspls", [], "( ( ( %s e. _om /\\ (/) e. _om ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (NR, BL, Qq, SPA(BL, Qq), SPL))], SPL)
    A3L = "( 1st ` ( %s KSp o ) ) = 3o" % LBL
    AGL = "( %s KAg o ) = %s" % (LBL, LIFT("( %s KAg o )" % BL, NR, "(/)"))
    rl2 = p.st("ralimi", [p.st("simpl", [], "( ( %s /\\ %s ) -> %s )" % (A3L, AGL, A3L))], "( A. o e. %s ( %s /\\ %s ) -> %s )" % (Qq, A3L, AGL, SPA(LBL, Qq)))
    spLB = c.st("syl", [c.st("simpld", [spl], "A. o e. %s ( %s /\\ %s )" % (Qq, A3L, AGL)), rl2], SPA(LBL, Qq))
    lblK = c.st("syl3anc", [blK, nro, z0, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (BL, NR, LBL))], "%s e. KEx" % LBL)
    FJ = "( %s +o J )" % F
    HDN = "( %s +o %s )" % (FJ, NR)
    fjo = c.st("syl2anc", [sF, sJ, p.st("nnacl", [], "( ( %s e. _om /\\ J e. _om ) -> %s e. _om )" % (F, FJ))], "%s e. _om" % FJ)
    hdo = c.st("syl2anc", [fjo, nro, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (FJ, NR, HDN))], "%s e. _om" % HDN)
    HD = "<. (/) , %s >." % HDN
    hdK = c.st("syl", [hdo, p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (HDN, HD))], "%s e. KEx" % HD)
    RSJ = RS(LBL, Qq, HD)
    W0 = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)
    w0 = c.st("3jca", [sS, c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), sT], W0)
    KIRS = "( %s e. KEx /\\ ( ( KI ` %s ) ` <. S , <. %s , T >. >. ) = ( KAw ` <. ( ( KI ` %s ) ` <. S , <. %s , T >. >. ) , <. %s , ( w e. _om |-> if ( ( %s KAg w ) e. KEx , ( ( KI ` ( %s KAg w ) ) ` <. S , <. %s , T >. >. ) , (/) ) ) >. >. ) )" % (
        RSJ, RSJ, R0, HD, R0, Qq, LBL, LBL, R0)
    rsK = c.st("simpld", [c.st("syl2anc", [c.st("jca", [w0, hdK], "( %s /\\ %s e. KEx )" % (W0, HD)), c.st("3jca", [lblK, sQ, spLB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LBL, Qq, SPA(LBL, Qq))),
                                          p.st("kirs", [], "( ( ( %s /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (W0, HD, LBL, Qq, SPA(LBL, Qq), KIRS))], KIRS)], "%s e. KEx" % RSJ)
    ICp = "<. 2o , <. %s , %s >. >." % (Ks(J), USp)
    icK = c.st("syl2anc", [sK, c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO)),
                           p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Ks(J), USp, KLO, ICp))], "%s e. KEx" % ICp)
    SU = "suc %s" % HDN
    suo = c.st("syl", [hdo, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (HDN, SU))], "%s e. _om" % SU)
    IN1 = BA(ICp, SU, Pp)
    in1 = c.st("syl3anc", [icK, sP, suo, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (ICp, Pp, SU, IN1))], "%s e. KEx" % IN1)
    MAJ = BA(IN1, NR, F)
    maj = c.st("syl3anc", [in1, sF, nro, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (IN1, F, NR, MAJ))], "%s e. KEx" % MAJ)
    RESs = "<. 3o , <. %s , %s >. >." % (RSJ, MAJ)
    assert RESs == RESJ(J), (RESs[:300], RESJ(J)[:300])
    reK = c.st("simp1d", [c.st("syl2anc", [rsK, maj, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (RSJ, MAJ, BIN(RSJ, MAJ)))], BIN(RSJ, MAJ))], "%s e. KEx" % RESs)
    KD1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (RC1, KPS(RC1, NR), NR, DM(RC1, "k"), DM(CHJ(J), "k"), BD(RC1, NR), RESs)
    kd1 = c.st("syl2anc", [c.st("3jca", [chK, nro, kpC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CHJ(J), NR, KPS(CHJ(J), NR))), reK,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (CHJ(J), NR, KPS(CHJ(J), NR), RESs, KD1))], KD1)
    rc1K = c.st("simp1d", [kd1], "%s e. KEx" % RC1)
    MN = MNRk(J)
    KD2 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (MN, KPS(MN, F), F, DM(MN, "k"), DM(LJ, "k"), BD(MN, F), RC1)
    kd2 = c.st("syl2anc", [c.st("3jca", [lK, sF, kpL], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LJ, F, KPS(LJ, F))), rc1K,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (LJ, F, KPS(LJ, F), RC1, KD2))], KD2)
    k23 = c.st("simp3d", [kd2], "( A. k e. %s %s = %s /\\ %s = %s )" % (F, DM(MN, "k"), DM(LJ, "k"), BD(MN, F), RC1))
    k13 = c.st("simp3d", [kd1], "( A. k e. %s %s = %s /\\ %s = %s )" % (NR, DM(RC1, "k"), DM(CHJ(J), "k"), BD(RC1, NR), RESs))
    c.st("3jca", [c.st("3jca", [nro, chK, kpC], "( %s e. _om /\\ %s e. KEx /\\ %s )" % (NR, CHJ(J), KPS(CHJ(J), NR))),
                  c.st("3jca", [reK, rc1K, c.st("simp1d", [kd2], "%s e. KEx" % MN)], "( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx )" % (RESs, RC1, MN)),
                  c.st("jca", [c.st("3jca", [c.st("simp2d", [kd2], KPS(MN, F)), c.st("simpld", [k23], "A. k e. %s %s = %s" % (F, DM(MN, "k"), DM(LJ, "k"))), c.st("simprd", [k23], "%s = %s" % (BD(MN, F), RC1))],
                                       "( %s /\\ A. k e. %s %s = %s /\\ %s = %s )" % (KPS(MN, F), F, DM(MN, "k"), DM(LJ, "k"), BD(MN, F), RC1)),
                               c.st("3jca", [c.st("simp2d", [kd1], KPS(RC1, NR)), c.st("simpld", [k13], "A. k e. %s %s = %s" % (NR, DM(RC1, "k"), DM(CHJ(J), "k"))), c.st("simprd", [k13], "%s = %s" % (BD(RC1, NR), RESs))],
                                       "( %s /\\ A. k e. %s %s = %s /\\ %s = %s )" % (KPS(RC1, NR), NR, DM(RC1, "k"), DM(CHJ(J), "k"), BD(RC1, NR), RESs))],
                         "( ( %s /\\ A. k e. %s %s = %s /\\ %s = %s ) /\\ ( %s /\\ A. k e. %s %s = %s /\\ %s = %s ) )" % (KPS(MN, F), F, DM(MN, "k"), DM(LJ, "k"), BD(MN, F), RC1, KPS(RC1, NR), NR, DM(RC1, "k"), DM(CHJ(J), "k"), BD(RC1, NR), RESs))],
         KMNR_C)
    p.done()


if __name__ == "__main__":
    gen_kmnr()
    open("k27e.msrc", "w").write("\n".join(kh.L) + "\n")
