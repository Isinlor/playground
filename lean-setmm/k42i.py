#!/usr/bin/env python3
"""Step 4c, M4 (k42, eighth part): the target former of an induction
hypothesis ( kmtgih ).  The induction hypothesis of recursive field ` K `
of constructor ` J ` applies the motive of the former named by its
codomain's head ( ` TG ` of k41h, read off the lifted and instantiated
domain ` BK ` ); that name is the name heading the field domain's codomain
at the recursor's levels, since the spine of the codomain is kept by
` KInsL ` and ` KLift ` ( kspis , kspls ) and a constant's name by both
( kinslcv , kliftcp ).  So the induction hypothesis's target is the field's
target ` TGk ( K ) ` .  Writes k42i.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from k13b import D2, KPS
from k15d import LL as LLs
from k16a import BD, LIFT, INSL
from k16b import KLO
from k24a import KSB
from k41h import Pp, NF, USp
import k41h as H
from k42c import fJ
from k42h import SPKb, NNk, Qk, Ik, ICk, TGk
from k42g import (KBKD_H, KBKD_C, DMK, NYKK, B1, BKK, NYm, BDBK, SBK, LL)

NFJ = "( %s +o J )" % NF
KN = "( K +o %s )" % NYKK
NN, Qq, I_, IC = NNk("K"), Qk("K"), Ik("K"), ICk("K")
TGIH = H.TG("J", "K", "R", "m'")
KMTG_H = (KBKD_H, SPKb("K"), "%s e. _om" % Qq)
KMTG_C = "%s = %s" % (TGIH, TGk("K"))
PH = lambda X, o: "( 1st ` ( %s KSp %s ) ) = 3o" % (X, o)
SPQ = lambda X, O: "A. o e. %s %s" % (O, PH(X, "o"))
NAPq = lambda X, q: "|^| { %s e. _om | -. %s }" % (q, PH(X, q))
NAMEq = lambda X, q: "( 1st ` ( 2nd ` ( %s KSp %s ) ) )" % (X, NAPq(X, q))


def nap_eq(p, c, X, xl, spl, ne3, q):
    """( c.H -> NAPq ( X , q ) = NN ) from ( c.H -> NN e. _om ), SPQ ( X , NN ) and -. PH ( X , NN )"""
    spk = c.st("sylib", [spl, p.st("cbvralvw", [p.st("!cong", [], "( o = k -> ( %s <-> %s ) )" % (PH(X, "o"), PH(X, "k")))],
                                     "( %s <-> A. k e. %s %s )" % (SPQ(X, NN), NN, PH(X, "k")))], "A. k e. %s %s" % (NN, PH(X, "k")))
    kv = c.st("syl3anc", [xl, ne3, spk, p.st("knapval", [], "( ( %s e. _om /\\ -. %s /\\ A. k e. %s %s ) -> %s = %s )" % (NN, PH(X, NN), NN, PH(X, "k"), NAPq(X, "q"), NN))],
              "%s = %s" % (NAPq(X, "q"), NN))
    cb = p.st("cbvrabv", [p.st("!cong", [], "( q = %s -> ( -. %s <-> -. %s ) )" % (q, PH(X, "q"), PH(X, q)))],
              "{ q e. _om | -. %s } = { %s e. _om | -. %s }" % (PH(X, "q"), q, PH(X, q)))
    ci = c.st("a1i", [p.st("inteqi", [cb], "%s = %s" % (NAPq(X, "q"), NAPq(X, q)))], "%s = %s" % (NAPq(X, "q"), NAPq(X, q)))
    return c.st("eqtr3d", [ci, kv], "%s = %s" % (NAPq(X, q), NN))


def gen_kmtgih():
    p = P("kmtgih", "The target former of the induction hypothesis of a recursive field (the former "
          "named by the head of its lifted and instantiated domain's codomain) is the field's target former.")
    c = Ctx(p, KMTG_H)
    g = c.get
    sP, sN, sJ, sF, kF = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("J e. _om"), g("%s e. _om" % fJ), g("K e. %s" % fJ)
    sR, dK, nY, kpd, spk, sQ = g("R e. _om"), g("%s e. KEx" % DMK), g("%s e. _om" % NYKK), g(KPS(DMK, NYKK)), g(SPKb("K")), g("%s e. _om" % Qq)
    kb = kasm.apply(p, c, "kmbkdom", KBKD_H, KBKD_C, {})
    kb1 = c.st("simp1d", [kb], "( %s = %s /\\ %s = %s )" % (H.DML("J", "K"), LIFT(INSL(DMK, USp), NFJ, "K"), NYm, NYKK))
    ny = c.st("simprd", [kb1], "%s = %s" % (NYm, NYKK))
    kb2 = c.st("simp2d", [kb], "( %s = %s /\\ %s e. KEx /\\ %s )" % (BD(BKK, NYKK), BDBK, BKK, KPS(BKK, NYKK)))
    bdb = c.st("simp1d", [kb2], "%s = %s" % (BD(BKK, NYKK), BDBK))
    bK = c.st("syl3anc", [dK, nY, kpd, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (DMK, NYKK, KPS(DMK, NYKK), B1))], "%s e. KEx" % B1)
    sph = c.st("simplld", [spk], SPQ(B1, NN))
    spe = c.st("simplrd", [spk], "( %s KSp %s ) = %s" % (B1, NN, IC))
    nO = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    sj = c.st("syl2anc", [sN, sJ, p.st("nnacl", [], "( ( %s e. _om /\\ J e. _om ) -> %s e. _om )" % (NF, NFJ))], "%s e. _om" % NFJ)
    sK = c.st("syl2anc", [kF, sF, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    knO = c.st("syl2anc", [sK, nY, p.st("nnacl", [], "( ( K e. _om /\\ %s e. _om ) -> %s e. _om )" % (NYKK, KN))], "%s e. _om" % KN)
    sB = c.st("simpld", [c.st("syl2anc", [sF, kF, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, SBK, SBK, fJ))],
                              "( %s e. _om /\\ ( K +o %s ) = %s )" % (SBK, SBK, fJ))], "%s e. _om" % SBK)
    lO = c.st("syl2anc", [sB, sR, p.st("nnacl", [], "( ( %s e. _om /\\ R e. _om ) -> %s e. _om )" % (SBK, LL))], "%s e. _om" % LL)

    def spstep(lemma, pre, X0, Xn, f, x0K, sp0):
        """kspis / kspls at NN: the spine of Xn over NN and ( Xn KSp NN ) = f ( X0 KSp NN )"""
        BOD = lambda o: "( %s /\\ ( %s KAg %s ) = %s )" % (PH(Xn, o), Xn, o, f("( %s KAg %s )" % (X0, o)))
        CON = "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (NN, BOD("o"), Xn, NN, f("( %s KSp %s )" % (X0, NN)))
        HYP = "( %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (pre[0], X0, NN, SPQ(X0, NN))
        k = c.st("syl2anc", [pre[1], c.st("3jca", [x0K, nO, sp0], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (X0, NN, SPQ(X0, NN))), p.st(lemma, [], "( %s -> %s )" % (HYP, CON))], CON)
        al = c.st("simpld", [k], "A. o e. %s %s" % (NN, BOD("o")))
        r = c.st("sylib", [al, p.st("r19.26", [], "( A. o e. %s %s <-> ( %s /\\ A. o e. %s ( %s KAg o ) = %s ) )" % (NN, BOD("o"), SPQ(Xn, NN), NN, Xn, f("( %s KAg o )" % X0)))],
                 "( %s /\\ A. o e. %s ( %s KAg o ) = %s )" % (SPQ(Xn, NN), NN, Xn, f("( %s KAg o )" % X0)))
        return c.st("simpld", [r], SPQ(Xn, NN)), c.st("simprd", [k], "( %s KSp %s ) = %s" % (Xn, NN, f("( %s KSp %s )" % (X0, NN))))
    fI = lambda x: INSL(x, USp)
    fL1 = lambda x: LIFT(x, NFJ, KN)
    fL2 = lambda x: LIFT(x, LL, NYKK)
    X1 = fI(B1)
    X2 = fL1(X1)
    X3 = fL2(X2)
    assert X3 == BDBK
    sp1, e1 = spstep("kspis", ("%s e. %s" % (USp, KLO), us), B1, X1, fI, bK, sph)
    x1K = c.st("syl2anc", [bK, us, p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (B1, USp, KLO, X1))], "%s e. KEx" % X1)
    sp2, e2 = spstep("kspls", ("( %s e. _om /\\ %s e. _om )" % (NFJ, KN), c.st("jca", [sj, knO], "( %s e. _om /\\ %s e. _om )" % (NFJ, KN))), X1, X2, fL1, x1K, sp1)
    x2K = c.st("syl3anc", [x1K, sj, knO, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (X1, NFJ, KN, X2))], "%s e. KEx" % X2)
    sp3, e3 = spstep("kspls", ("( %s e. _om /\\ %s e. _om )" % (LL, NYKK), c.st("jca", [lO, nY], "( %s e. _om /\\ %s e. _om )" % (LL, NYKK))), X2, X3, fL2, x2K, sp2)
    # the head through the instantiation and the lifts
    S1 = "( %s KSp %s )" % (B1, NN)
    h1 = c.st("syl", [spe, p.st("!cong", [], "( %s = %s -> %s = %s )" % (S1, IC, fL2(fL1(fI(S1))), fL2(fL1(fI(IC)))))], "%s = %s" % (fL2(fL1(fI(S1))), fL2(fL1(fI(IC)))))
    hX = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [e3, c.st("syl", [e2, p.st("!cong", [], "( ( %s KSp %s ) = %s -> %s = %s )" % (X2, NN, fL1("( %s KSp %s )" % (X1, NN)), fL2("( %s KSp %s )" % (X2, NN)), fL2(fL1("( %s KSp %s )" % (X1, NN)))))],
                                                            "%s = %s" % (fL2("( %s KSp %s )" % (X2, NN)), fL2(fL1("( %s KSp %s )" % (X1, NN)))))],
                                            "( %s KSp %s ) = %s" % (X3, NN, fL2(fL1("( %s KSp %s )" % (X1, NN))))),
                                 c.st("syl", [e1, p.st("!cong", [], "( ( %s KSp %s ) = %s -> %s = %s )" % (X1, NN, fI(S1), fL2(fL1("( %s KSp %s )" % (X1, NN))), fL2(fL1(fI(S1)))))],
                                      "%s = %s" % (fL2(fL1("( %s KSp %s )" % (X1, NN))), fL2(fL1(fI(S1)))))],
                       "( %s KSp %s ) = %s" % (X3, NN, fL2(fL1(fI(S1))))), h1], "( %s KSp %s ) = %s" % (X3, NN, fL2(fL1(fI(IC)))))
    # KInsL and KLift keep a constant's name
    assert IC == "<. 2o , <. %s , %s >. >." % (I_, LLs)
    LLI = "( j e. _om |-> ( ( KInL ` ( %s ` j ) ) ` %s ) )" % (LLs, USp)
    C2 = "<. 2o , <. %s , %s >. >." % (I_, LLI)
    klw = p.st("ax-mp", [p.st("pwid", [p.st("omex", [], "_om e. _V")], "_om e. ~P _om"), p.st("kulvss", [], "( _om e. ~P _om -> ( KLv ` _om ) C_ LW )")], "( KLv ` _om ) C_ LW")
    mss = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), klw, p.st("mapss", [], "( ( LW e. _V /\\ ( KLv ` _om ) C_ LW ) -> %s C_ %s )" % (KLO, D2))], "%s C_ %s" % (KLO, D2))
    uD = c.st("sseldd", [c.st("a1i", [mss], "%s C_ %s" % (KLO, D2)), us], "%s e. %s" % (USp, D2))
    llV = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % LLs)
    iV = p.st("fvex", [], "%s e. _V" % I_)
    lwV = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % LLI)
    ki = c.st("syl", [uD, p.st("kinslcv", [iV, llV], "( %s e. %s -> %s = %s )" % (USp, D2, fI(IC), C2))], "%s = %s" % (fI(IC), C2))
    kl1 = c.st("syl2anc", [sj, knO, p.st("kliftcp", [iV, lwV], "( ( %s e. _om /\\ %s e. _om ) -> %s = %s )" % (NFJ, KN, fL1(C2), C2))], "%s = %s" % (fL1(C2), C2))
    kl2 = c.st("syl2anc", [lO, nY, p.st("kliftcp", [iV, lwV], "( ( %s e. _om /\\ %s e. _om ) -> %s = %s )" % (LL, NYKK, fL2(C2), C2))], "%s = %s" % (fL2(C2), C2))
    k12 = c.st("eqtrd", [c.st("syl", [ki, p.st("!cong", [], "( %s = %s -> %s = %s )" % (fI(IC), C2, fL2(fL1(fI(IC))), fL2(fL1(C2))))], "%s = %s" % (fL2(fL1(fI(IC))), fL2(fL1(C2)))),
                         c.st("eqtrd", [c.st("syl", [kl1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (fL1(C2), C2, fL2(fL1(C2)), fL2(C2)))], "%s = %s" % (fL2(fL1(C2)), fL2(C2))), kl2],
                              "%s = %s" % (fL2(fL1(C2)), C2))], "%s = %s" % (fL2(fL1(fI(IC))), C2))
    hX2 = c.st("eqtrd", [hX, k12], "( %s KSp %s ) = %s" % (X3, NN, C2))
    # 2o is not 3o
    t23 = p.st("eleqtri", [p.st("sucid", [p.st("2oex", [], "2o e. _V")], "2o e. suc 2o"), p.st("eqcomi", [p.st("df-3o", [], "3o = suc 2o")], "suc 2o = 3o")], "2o e. 3o")
    n23 = p.st("neii", [p.st("ax-mp", [t23, p.st("elneq", [], "( 2o e. 3o -> 2o =/= 3o )")], "2o =/= 3o")], "-. 2o = 3o")

    def head_not_app(X, eq, C, BV):
        """( c.H -> -. ( 1st ` ( X KSp NN ) ) = 3o ) from ( c.H -> ( X KSp NN ) = C ), C = <. 2o , <. I_ , BV >. >."""
        f1 = p.st("op1st", [p.st("2oex", [], "2o e. _V"), p.st("opex", [], "<. %s , %s >. e. _V" % (I_, BV))], "( 1st ` %s ) = 2o" % C)
        e = c.st("eqtrd", [c.st("fveq2d", [eq], "( 1st ` ( %s KSp %s ) ) = ( 1st ` %s )" % (X, NN, C)), c.st("a1i", [f1], "( 1st ` %s ) = 2o" % C)], "( 1st ` ( %s KSp %s ) ) = 2o" % (X, NN))
        return c.st("syl", [e, p.st("!cong", [], "( ( 1st ` ( %s KSp %s ) ) = 2o -> ( -. %s <-> -. 2o = 3o ) )" % (X, NN, PH(X, NN)))], "( -. %s <-> -. 2o = 3o )" % PH(X, NN))

    def name_of(X, eq, C, BV, sp, q, vl):
        """( c.H -> NAMEq ( X , q ) = I_ )"""
        nb = head_not_app(X, eq, C, BV)
        ne3 = c.st("mpbird", [c.st("a1i", [n23], "-. 2o = 3o"), nb], "-. %s" % PH(X, NN))
        na = nap_eq(p, c, X, nO, sp, ne3, q)
        s1 = c.st("eqtrd", [c.st("oveq2d", [na], "( %s KSp %s ) = ( %s KSp %s )" % (X, NAPq(X, q), X, NN)), eq], "( %s KSp %s ) = %s" % (X, NAPq(X, q), C))
        o2 = p.st("op2nd", [p.st("2oex", [], "2o e. _V"), p.st("opex", [], "<. %s , %s >. e. _V" % (I_, BV))], "( 2nd ` %s ) = <. %s , %s >." % (C, I_, BV))
        o1 = p.st("op1st", [iV, vl], "( 1st ` <. %s , %s >. ) = %s" % (I_, BV, I_))
        f = p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (C, I_, BV)), o1], "( 1st ` ( 2nd ` %s ) ) = %s" % (C, I_))
        return c.st("eqtrd", [c.st("fveq2d", [c.st("fveq2d", [s1], "( 2nd ` ( %s KSp %s ) ) = ( 2nd ` %s )" % (X, NAPq(X, q), C))],
                                          "%s = ( 1st ` ( 2nd ` %s ) )" % (NAMEq(X, q), C)), c.st("a1i", [f], "( 1st ` ( 2nd ` %s ) ) = %s" % (C, I_))], "%s = %s" % (NAMEq(X, q), I_))
    n3 = name_of(X3, hX2, C2, LLI, sp3, "m1", lwV)
    n1 = name_of(B1, spe, IC, LLs, sph, "q1", llV)
    # the induction hypothesis's codomain is X3 at NN
    BDm = BD(BKK, NYm)
    bm = c.st("eqtrd", [c.st("syl", [ny, p.st("!cong", [], "( %s = %s -> %s = %s )" % (NYm, NYKK, BDm, BD(BKK, NYKK)))], "%s = %s" % (BDm, BD(BKK, NYKK))), bdb], "%s = %s" % (BDm, X3))
    nm = c.st("syl", [bm, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BDm, X3, NAMEq(BDm, "m1"), NAMEq(X3, "m1")))], "%s = %s" % (NAMEq(BDm, "m1"), NAMEq(X3, "m1")))
    assert TGIH == "( KTg ` <. D , %s >. )" % NAMEq(BDm, "m1"), TGIH
    assert TGk("K") == "( KTg ` <. D , %s >. )" % NAMEq(B1, "q1"), TGk("K")
    na = c.st("eqtr4d", [c.st("eqtrd", [nm, n3], "%s = %s" % (NAMEq(BDm, "m1"), I_)), n1], "%s = %s" % (NAMEq(BDm, "m1"), NAMEq(B1, "q1")))
    c.st("syl", [na, p.st("!cong", [], "( %s = %s -> %s = %s )" % (NAMEq(BDm, "m1"), NAMEq(B1, "q1"), TGIH, TGk("K")))], KMTG_C)
    p.done()


if __name__ == "__main__":
    gen_kmtgih()
    open("k42i.msrc", "w").write("\n".join(kh.L) + "\n")
