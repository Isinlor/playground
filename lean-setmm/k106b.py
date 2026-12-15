#!/usr/bin/env python3
"""v3 (k106, second part): kmnrzp, the minor premise of constructor ` J `
of a mutual block with parameters (k75b's ` kmnrz ` without ` P = 0 ` ):
no indices at the owner and at the recursive fields' targets, the ` M `
recursive fields last (from ` A ` on), each the constant of its target's
name applied to the parameters' bound variables ( ` KBa ` ).  The minor
premise has the fields' domains after the parameters lifted over the
motives and the earlier minor premises, then for each recursive field the
motive of its target applied to the field (as in v1: the field's spine has
` P ` arguments, kbasp, kliftba, ` knapval ` ), and its body applies the
owner's motive to the constructor applied to the parameters and the
fields.  Writes k106b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, up, eq_sub, rw
from k13c import rsp_at, ral_intro
from k16a import DM, BD, RC, LIFT, INSL, RS
import k41h as H
from k41h import Pp, NF, Cs, Fs, Ks, Os, Qe, USp, Cp, Lj, MNRk, RESJ, NRJ, CHJ, MOFF, SB, BA, IHm, BK, NY, CHF, RR, S0
from k41a import kmmn_hyp, kmmn_out
from k106a import KB
from k41b import MK
from k41d import KMNR_H, KMNR_C, RC1
from k75a import KMCH0_H, KMCH0_C, KMCH1_H, KMCH1_C, AM, RECs, HYP_t
import ksmoke as SM
del kh.L[:]

J = "J"
F = Fs(J)
KLO = "( ( KLv ` _om ) ^m _om )"
CK = lambda e: "<. 2o , <. ( B ` %s ) , %s >. >." % (e, USp)
TGr = lambda e: "( KTg ` <. D , ( B ` %s ) >. )" % e
CpP = BD(Cp(J), Pp)
RFTb = lambda e: "( ( B ` %s ) e. _om /\\ %s = %s /\\ ( %s e. %s /\\ %s = (/) ) )" % (e, DM(CpP, AM(e)), KB(CK(e), Pp, AM(e)), TGr(e), NF, Qe(TGr(e)))
RFT = "A. e e. M %s" % RFTb("e")
NRA = "A. e e. A %s" % H.NOREC(J, "e")
HH = "( %s +o M )" % F
KMNRZ_H = (kmmn_hyp(J), ((MK(F), "%s e. _om" % MOFF(Os(J))), "%s = (/)" % Qe(Os(J))), (("A e. _om", "M e. _om", "( A +o M ) = %s" % F), (NRA, RECs("M"), RFT)))
ICp = "<. 2o , <. %s , %s >. >." % (Ks(J), USp)
IHz = lambda r: "<. 3o , <. <. (/) , ( ( ( %s +o %s ) +o J ) +o %s ) >. , <. (/) , ( %s +o %s ) >. >. >." % (r, F, MOFF(TGr(r)), r, SB(F, "suc %s" % AM(r)))
RESz = "<. 3o , <. <. (/) , ( ( ( %s +o J ) +o M ) +o %s ) >. , %s >. >." % (F, MOFF(Os(J)), BA(BA(ICp, "( ( ( %s +o J ) +o %s ) +o M )" % (F, NF), Pp), "M", F))
ZN1 = "( %s e. KEx /\\ %s )" % (MNRk(J), KPS(MNRk(J), HH))
ZN2 = "A. k e. %s %s = %s" % (F, DM(MNRk(J), "k"), LIFT(DM(CpP, "k"), "( %s +o J )" % NF, "k"))
ZN3 = "A. r e. M %s = %s" % (DM(MNRk(J), "( %s +o r )" % F), IHz("r"))
ZN4 = "%s = %s" % (BD(MNRk(J), HH), RESz)
KMNRZ_C = "( %s /\\ ( %s /\\ %s ) /\\ %s )" % (ZN1, ZN2, ZN3, ZN4)


def gen_kmnrzp():
    p = P("kmnrzp", "v1: the minor premise of constructor ` J ` : its fields' domains lifted, the induction hypotheses of its last ` M ` fields applying their targets' motives to the fields, and its body applying the owner's motive to the constructor at the fields.")
    c = Ctx(p, KMNRZ_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    assert "t1" not in c.H.split()
    sJ, sF, sN, aO, mO = g("J e. _om"), g(om(F)), g(om(NF)), g("A e. _om"), g("M e. _om")
    q0 = g("%s = (/)" % Qe(Os(J)))
    pO = g("%s e. _om" % Pp)
    amF = g("( A +o M ) = %s" % F)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    nacl = lambda la, a, lb, b: c.st("syl2anc", [la, lb, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) e. _om )" % (a, b, a, b))], "( %s +o %s ) e. _om" % (a, b))
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    usV = p.st("elexi", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. _V" % USp)
    exss = c.st("a1i", [p.st("kexss", [], "KEx C_ LW")], "KEx C_ LW")
    # kmmnr and kmmn
    km = kasm.apply(p, c, "kmmnr", KMNR_H, KMNR_C, {})
    kn = kasm.apply(p, c, "kmmn", kmmn_hyp(J), kmmn_out(J), {})
    NJ, CH, RS_ = NRJ(J), CHJ(J), RESJ(J)
    k1 = c.st("simp1d", [km], "( %s e. _om /\\ %s e. KEx /\\ %s )" % (NJ, CH, KPS(CH, NJ)))
    k2 = c.st("simp2d", [km], "( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx )" % (RS_, RC1, MNRk(J)))
    k3 = c.st("simp3d", [km], KMNR_C.split(" /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx ) /\\ " % (RS_, RC1, MNRk(J)))[1][:-2])
    A3 = "( %s /\\ A. k e. %s %s = %s /\\ %s = %s )" % (KPS(MNRk(J), F), F, DM(MNRk(J), "k"), DM(Lj(J), "k"), BD(MNRk(J), F), RC1)
    B3 = "( %s /\\ A. k e. %s %s = %s /\\ %s = %s )" % (KPS(RC1, NJ), NJ, DM(RC1, "k"), DM(CH, "k"), BD(RC1, NJ), RS_)
    a3, b3 = c.st("simpld", [k3], A3), c.st("simprd", [k3], B3)
    mK = c.st("simp3d", [k2], "%s e. KEx" % MNRk(J))
    kpM = c.st("simp1d", [a3], KPS(MNRk(J), F))
    dmM = c.st("simp2d", [a3], "A. k e. %s %s = %s" % (F, DM(MNRk(J), "k"), DM(Lj(J), "k")))
    bdM = c.st("simp3d", [a3], "%s = %s" % (BD(MNRk(J), F), RC1))
    kpR = c.st("simp1d", [b3], KPS(RC1, NJ))
    dmR = c.st("simp2d", [b3], "A. k e. %s %s = %s" % (NJ, DM(RC1, "k"), DM(CH, "k")))
    bdR = c.st("simp3d", [b3], "%s = %s" % (BD(RC1, NJ), RS_))
    O3 = "A. k e. %s %s = %s" % (F, DM(Lj(J), "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "( %s +o J )" % NF, "( (/) +o k )"))
    dmL = c.st("simp3d", [kn], O3)
    # the chain
    ch0 = kasm.apply(p, c, "kmch0", KMCH0_H, KMCH0_C, {})
    m1 = {"N": F}
    H1, C1 = tinst(KMCH1_H, m1), tinst(KMCH1_C, m1)
    ch1 = kasm.apply(p, c, "kmch1", H1, C1, {"%s C_ %s" % ("( A +o M )", F): c.st("eqimssd", [amF], "( A +o M ) C_ %s" % F), KMCH0_C: ch0})
    nr1 = c.st("simpld", [ch1], "%s = M" % RR(J, "( A +o M )"))
    DMC = "A. r e. M %s = %s" % (DM(CHF(J, "( A +o M )"), "r"), IHm(J, AM("r"), "r"))
    dc1 = c.st("simprd", [ch1], DMC)
    nrj, _ = rw(p, c, nr1, "%s = M" % RR(J, "( A +o M )"), amF, "( A +o M )", F)
    assert _ == "%s = M" % NJ
    dcj, DMJ = rw(p, c, dc1, DMC, amF, "( A +o M )", F)
    assert DMJ == "A. r e. M %s = %s" % (DM(CH, "r"), IHm(J, AM("r"), "r"))
    # ZN1
    kpB0, _ = rw(p, c, kpR, KPS(RC1, NJ), c.st("eqcomd", [bdM], "%s = %s" % (RC1, BD(MNRk(J), F))), RC1, BD(MNRk(J), F))
    assert _ == KPS(BD(MNRk(J), F), NJ)
    kpB = c.st("mpbid", [kpB0, c.st("syl", [nrj, p.st("raleq", [], "( %s = M -> ( %s <-> %s ) )" % (NJ, KPS(BD(MNRk(J), F), NJ), KPS(BD(MNRk(J), F), "M")))],
                                     "( %s <-> %s )" % (KPS(BD(MNRk(J), F), NJ), KPS(BD(MNRk(J), F), "M")))], KPS(BD(MNRk(J), F), "M"))
    kpH = c.st("syl2anc", [c.st("3jca", [mK, sF, kpM], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (MNRk(J), F, KPS(MNRk(J), F))), c.st("jca", [mO, kpB], "( M e. _om /\\ %s )" % KPS(BD(MNRk(J), F), "M")),
                           p.st("kpscmp", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( M e. _om /\\ %s ) ) -> %s )" % (MNRk(J), F, KPS(MNRk(J), F), KPS(BD(MNRk(J), F), "M"), KPS(MNRk(J), HH)))], KPS(MNRk(J), HH))
    zn1 = c.st("jca", [mK, kpH], ZN1)
    nfj = nacl(sN, NF, sJ, "J")

    # ZN2
    def p2(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        kF = c2.get("t1 e. %s" % F)
        kO = c2.st("syl2anc", [kF, L(sF, om(F)), p.st("elnn", [], "( ( t1 e. %s /\\ %s e. _om ) -> t1 e. _om )" % (F, F))], "t1 e. _om")
        d1 = rsp_at(p, c2, "k", "t1", F, lambda k: "%s = %s" % (DM(MNRk(J), k), DM(Lj(J), k)), L(dmM, "A. k e. %s %s = %s" % (F, DM(MNRk(J), "k"), DM(Lj(J), "k"))), kF)
        d2 = rsp_at(p, c2, "k", "t1", F, lambda k: "%s = %s" % (DM(Lj(J), k), LIFT(DM(BD(Cp(J), Pp), k), "( %s +o J )" % NF, "( (/) +o %s )" % k)), L(dmL, O3), kF)
        L1 = LIFT(DM(BD(Cp(J), Pp), "t1"), "( %s +o J )" % NF, "( (/) +o t1 )")
        d4, L2 = eq_sub(p, c2, c2.st("syl", [kO, p.st("nna0r", [], "( t1 e. _om -> ( (/) +o t1 ) = t1 )")], "( (/) +o t1 ) = t1"), "( (/) +o t1 )", "t1", L1)
        return c2.st("3eqtrd", [d1, d2, d4], "%s = %s" % (DM(MNRk(J), "t1"), L2))
    zn2 = ral_intro(p, c, "k", "t1", F, lambda k: "%s = %s" % (DM(MNRk(J), k), LIFT(DM(CpP, k), "( %s +o J )" % NF, k)), p2)

    # ZN3
    v5 = p.st("elexi", [p.st("5on", [], "5o e. On")], "5o e. _V")
    ev = SM.Ev(p, None, None)
    n25 = ev.neq(2, 5)
    n23 = ev.neq(2, 3)
    n35 = ev.neq(3, 5)

    def p3(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        tM = c2.get("t1 e. M")
        mO2 = L(mO, "M e. _om")
        tO = c2.st("syl2anc", [tM, mO2, p.st("elnn", [], "( ( t1 e. M /\\ M e. _om ) -> t1 e. _om )")], "t1 e. _om")
        fO2 = L(sF, om(F))
        E_ = AM("t1")
        eO = c2.st("syl2anc", [L(aO, "A e. _om"), tO, p.st("nnacl", [], "( ( A e. _om /\\ t1 e. _om ) -> %s e. _om )" % E_)], om(E_))
        eF = c2.st("eleqtrd", [c2.st("mpbid", [tM, c2.st("syl3anc", [tO, mO2, L(aO, "A e. _om"), p.st("nnaord", [], "( ( t1 e. _om /\\ M e. _om /\\ A e. _om ) -> ( t1 e. M <-> ( A +o t1 ) e. ( A +o M ) ) )")],
                                                                    "( t1 e. M <-> ( A +o t1 ) e. ( A +o M ) )")], "( A +o t1 ) e. ( A +o M )"), L(amF, "( A +o M ) = %s" % F)], "%s e. %s" % (E_, F))
        rf = rsp_at(p, c2, "e", "t1", "M", RFTb, L(g(RFT), RFT), tM)
        bO = c2.st("simp1d", [rf], "( B ` t1 ) e. _om")
        dce = c2.st("simp2d", [rf], "%s = %s" % (DM(CpP, E_), KB(CK("t1"), Pp, E_)))
        rf3 = c2.st("simp3d", [rf], "( %s e. %s /\\ %s = (/) )" % (TGr("t1"), NF, Qe(TGr("t1"))))
        tgN, qt = c2.st("simpld", [rf3], "%s e. %s" % (TGr("t1"), NF)), c2.st("simprd", [rf3], "%s = (/)" % Qe(TGr("t1")))
        ckK = c2.st("syl2anc", [bO, L(us, "%s e. %s" % (USp, KLO)), p.st("kexco", [], "( ( ( B ` t1 ) e. _om /\\ %s e. %s ) -> %s e. KEx )" % (USp, KLO, CK("t1")))], "%s e. KEx" % CK("t1"))
        bV = p.st("fvex", [], "( B ` t1 ) e. _V")
        # DM ( MNRk , F +o t1 ) = IHm ( J , A +o t1 , t1 )
        tN = c2.st("eleqtrrd", [tM, L(nrj, "%s = M" % NJ)], "t1 e. %s" % NJ)
        BDF = BD(MNRk(J), "( %s +o t1 )" % F)
        bc = c2.st("syl2anc", [c2.st("jca", [L(mK, "%s e. KEx" % MNRk(J)), L(kpM, KPS(MNRk(J), F))], "( %s e. KEx /\\ %s )" % (MNRk(J), KPS(MNRk(J), F))), c2.st("jca", [fO2, tO], "( %s e. _om /\\ t1 e. _om )" % F),
                                p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ t1 e. _om ) ) -> %s = %s )" % (MNRk(J), KPS(MNRk(J), F), F, BD(BD(MNRk(J), F), "t1"), BDF))],
                     "%s = %s" % (BD(BD(MNRk(J), F), "t1"), BDF))
        assert DM(MNRk(J), "( %s +o t1 )" % F) == "( 1st ` ( 2nd ` %s ) )" % BDF
        e1 = c2.st("fveq2d", [c2.st("fveq2d", [c2.st("eqcomd", [bc], "%s = %s" % (BDF, BD(BD(MNRk(J), F), "t1")))], "( 2nd ` %s ) = ( 2nd ` %s )" % (BDF, BD(BD(MNRk(J), F), "t1")))],
                   "%s = %s" % (DM(MNRk(J), "( %s +o t1 )" % F), DM(BD(MNRk(J), F), "t1")))
        e2, _ = eq_sub(p, c2, L(bdM, "%s = %s" % (BD(MNRk(J), F), RC1)), BD(MNRk(J), F), RC1, DM(BD(MNRk(J), F), "t1"))
        e3 = rsp_at(p, c2, "k", "t1", NJ, lambda k: "%s = %s" % (DM(RC1, k), DM(CH, k)), L(dmR, "A. k e. %s %s = %s" % (NJ, DM(RC1, "k"), DM(CH, "k"))), tN)
        e4 = rsp_at(p, c2, "r", "t1", "M", lambda r: "%s = %s" % (DM(CH, r), IHm(J, AM(r), r)), L(dcj, DMJ), tM)
        IH0 = IHm(J, E_, "t1")
        DMT = DM(MNRk(J), "( %s +o t1 )" % F)
        dmi = c2.st("eqtrd", [c2.st("3eqtrd", [e1, e2, e3], "%s = %s" % (DMT, DM(CH, "t1"))), e4], "%s = %s" % (DMT, IH0))
        # the field's domain among the minor premise's binders is the target's constant applied to the parameters
        d2 = rsp_at(p, c2, "k", E_, F, lambda k: "%s = %s" % (DM(Lj(J), k), LIFT(DM(CpP, k), "( %s +o J )" % NF, "( (/) +o %s )" % k)), L(dmL, O3), eF)
        Le0 = LIFT(DM(CpP, E_), "( %s +o J )" % NF, "( (/) +o %s )" % E_)
        KBE = KB(CK("t1"), Pp, E_)
        d4, Le1 = eq_sub(p, c2, dce, DM(CpP, E_), KBE, Le0)
        z0e = c2.st("syl", [eO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (E_, E_, E_))], "( (/) +o %s ) = %s" % (E_, E_))
        d4b, Le2 = eq_sub(p, c2, z0e, "( (/) +o %s )" % E_, E_, Le1)
        NJ_ = "( %s +o J )" % NF
        NJE = "( %s +o %s )" % (NJ_, E_)
        pO2 = L(pO, om(Pp))
        ckV = p.st("opex", [], "%s e. _V" % CK("t1"))

        def lift_spine(cc, N, Nl, K, Kl, s_, sl, ks, ch_):
            """( cc.H -> LIFT ( KB ( CK , P , s_ ) , N , K ) = KB ( CK , P , N +o s_ ) ) from K C_ s_"""
            LH = "( ( KLift ` %s ) ` <. %s , %s >. ) = %s" % (CK("t1"), N, K, CK("t1"))
            lh = cc.st("syl2anc", [Nl, Kl, p.st("kliftcp", [bV, usV], "( ( %s e. _om /\\ %s e. _om ) -> %s )" % (N, K, LH))], LH)
            HY = "( %s e. _om /\\ %s e. _om /\\ %s )" % (N, K, LH)
            LB_ = lambda s2: "( %s C_ %s -> ( ( KLift ` %s ) ` <. %s , %s >. ) = %s )" % (K, s2, KB(CK("t1"), Pp, s2), N, K, KB(CK("t1"), Pp, "( %s +o %s )" % (N, s2)))
            ALL = "A. s e. _om %s" % LB_("s")
            al = cc.st("mpd", [cc.st("3jca", [Nl, Kl, lh], HY), cc.st("syl", [up(p, pO2, om(Pp), ch_), p.st("kliftba", [ckV], "( %s e. _om -> ( %s -> %s ) )" % (Pp, HY, ALL))], "( %s -> %s )" % (HY, ALL))], ALL)
            r = rsp_at(p, cc, "s", s_, "_om", LB_, al, sl)
            return cc.st("mpd", [ks, r], "( ( KLift ` %s ) ` <. %s , %s >. ) = %s" % (KB(CK("t1"), Pp, s_), N, K, KB(CK("t1"), Pp, "( %s +o %s )" % (N, s_))))
        d5 = lift_spine(c2, NJ_, L(nfj, om(NJ_)), E_, eO, E_, eO, c2.st("a1i", [p.st("ssid", [], "%s C_ %s" % (E_, E_))], "%s C_ %s" % (E_, E_)), ch)
        dml = c2.st("3eqtrd", [d2, c2.st("eqtrd", [d4, d4b], "%s = %s" % (Le0, Le2)), d5], "%s = %s" % (DM(Lj(J), E_), KB(CK("t1"), Pp, NJE)))
        BKe = BK(J, E_, "t1")
        b1, BK1 = eq_sub(p, c2, dml, DM(Lj(J), E_), KB(CK("t1"), Pp, NJE), BKe)
        SBt = "( %s +o t1 )" % SB(F, E_)
        kg = c2.st("syl2anc", [fO2, eF, p.st("ksbkg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (F, E_, F, SB(F, E_), E_, SB(F, E_), F))], "( %s e. _om /\\ ( %s +o %s ) = %s )" % (SB(F, E_), E_, SB(F, E_), F))
        sbO = c2.st("simpld", [kg], om(SB(F, E_)))
        sbtO = c2.st("syl2anc", [sbO, tO, p.st("nnacl", [], "( ( %s e. _om /\\ t1 e. _om ) -> %s e. _om )" % (SB(F, E_), SBt))], om(SBt))
        njeO = c2.st("syl2anc", [L(nfj, om(NJ_)), eO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (NJ_, E_, NJE))], om(NJE))
        b2 = lift_spine(c2, SBt, sbtO, "(/)", L(z0, "(/) e. _om"), NJE, njeO, c2.st("a1i", [p.st("0ss", [], "(/) C_ %s" % NJE)], "(/) C_ %s" % NJE), ch)
        SB0 = "( %s +o %s )" % (SBt, NJE)
        BKc = KB(CK("t1"), Pp, SB0)
        bk = c2.st("eqtrd", [b1, b2], "%s = %s" % (BKe, BKc))
        sb0O = c2.st("syl2anc", [sbtO, njeO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (SBt, NJE, SB0))], om(SB0))
        bkK = c2.st("syl3anc", [ckK, pO2, sb0O, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (CK("t1"), Pp, SB0, BKc))], "%s e. KEx" % BKc)
        # the spine: an application at each of its first P positions, the constant after P steps
        SPA = "A. s e. _om ( A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KSp %s ) = %s )" % (Pp, KB(CK("t1"), Pp, "s"), KB(CK("t1"), Pp, "s"), Pp, CK("t1"))
        spa = c2.st("syl", [pO2, p.st("kbasp", [ckV], "( %s e. _om -> %s )" % (Pp, SPA))], SPA)
        SPB = lambda s_: "( A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KSp %s ) = %s )" % (Pp, KB(CK("t1"), Pp, s_), KB(CK("t1"), Pp, s_), Pp, CK("t1"))
        spb = rsp_at(p, c2, "s", SB0, "_om", SPB, spa, sb0O)
        spa1 = c2.st("simpld", [spb], "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Pp, BKc))
        spa2 = c2.st("simprd", [spb], "( %s KSp %s ) = %s" % (BKc, Pp, CK("t1")))
        CKt = CK("t1")
        PB = "<. ( B ` t1 ) , %s >." % USp
        o1 = p.st("op1st", [p.st("elexi", [p.st("2on", [], "2o e. On")], "2o e. _V"), p.st("opex", [], "%s e. _V" % PB)], "( 1st ` %s ) = 2o" % CKt)
        # no binders: the count is (/)
        bd0 = c2.st("syl", [bkK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (BKc, BD(BKc, "(/)"), BKc))], "%s = %s" % (BD(BKc, "(/)"), BKc))
        NF5 = "-. ( 1st ` %s ) = 5o" % BKc
        cz = Ctx(p, (c2.t, "%s = (/)" % Pp))
        Lz = lambda lab, st: up(p, lab, st, [c2.H, cz.H])
        pz = cz.get("%s = (/)" % Pp)
        zb1, ZB = eq_sub(p, cz, pz, Pp, "(/)", BKc)
        zb2 = cz.st("syl", [Lz(sb0O, om(SB0)), p.st("kba0", [ckV], "( %s e. _om -> %s = %s )" % (SB0, ZB, CKt))], "%s = %s" % (ZB, CKt))
        zf = cz.st("eqtrd", [cz.st("fveq2d", [cz.st("eqtrd", [zb1, zb2], "%s = %s" % (BKc, CKt))], "( 1st ` %s ) = ( 1st ` %s )" % (BKc, CKt)), cz.st("a1i", [o1], "( 1st ` %s ) = 2o" % CKt)], "( 1st ` %s ) = 2o" % BKc)
        g1 = cz.st("mtbird", [cz.st("a1i", [n25], "-. 2o = 5o"), cz.st("eqeq1d", [zf], "( ( 1st ` %s ) = 5o <-> 2o = 5o )" % BKc)], NF5)
        i1 = p.st("ex", [g1], "( %s -> ( %s = (/) -> %s ) )" % (c2.H, Pp, NF5))
        cn = Ctx(p, (c2.t, "(/) e. %s" % Pp))
        Ln = lambda lab, st: up(p, lab, st, [c2.H, cn.H])
        sp0b = p.st("ksp0", [p.st("fvex", [], "%s e. _V" % BKc)], "( %s KSp (/) ) = %s" % (BKc, BKc))
        nb1 = rsp_at(p, cn, "o", "(/)", Pp, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (BKc, o), Ln(spa1, "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Pp, BKc)), cn.get("(/) e. %s" % Pp))
        nb2 = cn.st("eqtr3d", [cn.st("a1i", [p.st("fveq2i", [sp0b], "( 1st ` ( %s KSp (/) ) ) = ( 1st ` %s )" % (BKc, BKc))], "( 1st ` ( %s KSp (/) ) ) = ( 1st ` %s )" % (BKc, BKc)), nb1], "( 1st ` %s ) = 3o" % BKc)
        g2 = cn.st("mtbird", [cn.st("a1i", [n35], "-. 3o = 5o"), cn.st("eqeq1d", [nb2], "( ( 1st ` %s ) = 5o <-> 3o = 5o )" % BKc)], NF5)
        i2 = p.st("ex", [g2], "( %s -> ( (/) e. %s -> %s ) )" % (c2.H, Pp, NF5))
        pOn = c2.st("syl", [pO2, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Pp, Pp))], "%s e. On" % Pp)
        el = c2.st("syl", [pOn, p.st("on0eqel", [], "( %s e. On -> ( %s = (/) \\/ (/) e. %s ) )" % (Pp, Pp, Pp))], "( %s = (/) \\/ (/) e. %s )" % (Pp, Pp))
        nf5b = c2.st("mpd", [el, c2.st("jaod", [i1, i2], "( ( %s = (/) \\/ (/) e. %s ) -> %s )" % (Pp, Pp, NF5))], NF5)
        nf5 = c2.st("mtbird", [nf5b, c2.st("eqeq1d", [c2.st("fveq2d", [bd0], "( 1st ` %s ) = ( 1st ` %s )" % (BD(BKc, "(/)"), BKc))], "( ( 1st ` %s ) = 5o <-> ( 1st ` %s ) = 5o )" % (BD(BKc, "(/)"), BKc))], "-. ( 1st ` %s ) = 5o" % BD(BKc, "(/)"))
        NYc = H.NPI(BKc, "m'")
        ny2 = c2.st("syl3anc", [L(z0, "(/) e. _om"), nf5, c2.st("a1i", [p.st("ral0", [], "A. k e. (/) ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o" % BKc)], "A. k e. (/) ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o" % BKc),
                                p.st("knpival", [], "( ( (/) e. _om /\\ -. ( 1st ` %s ) = 5o /\\ A. k e. (/) ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) -> %s = (/) )" % (BD(BKc, "(/)"), BKc, NYc))], "%s = (/)" % NYc)
        # the name heading the spine
        SPP = "( %s KSp %s )" % (BKc, Pp)
        f3 = c2.st("eqtrd", [c2.st("fveq2d", [spa2], "( 1st ` %s ) = ( 1st ` %s )" % (SPP, CKt)), c2.st("a1i", [o1], "( 1st ` %s ) = 2o" % CKt)], "( 1st ` %s ) = 2o" % SPP)
        nf3 = c2.st("mtbird", [c2.st("a1i", [n23], "-. 2o = 3o"), c2.st("eqeq1d", [f3], "( ( 1st ` %s ) = 3o <-> 2o = 3o )" % SPP)], "-. ( 1st ` %s ) = 3o" % SPP)
        NAPc = "|^| { m1 e. _om | -. ( 1st ` ( %s KSp m1 ) ) = 3o }" % BKc
        nap = c2.st("syl3anc", [pO2, nf3, spa1, p.st("knapval", [], "( ( %s e. _om /\\ -. ( 1st ` %s ) = 3o /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o ) -> %s = %s )" % (Pp, SPP, Pp, BKc, NAPc, Pp))], "%s = %s" % (NAPc, Pp))
        o2 = p.st("op2nd", [p.st("elexi", [p.st("2on", [], "2o e. On")], "2o e. _V"), p.st("opex", [], "%s e. _V" % PB)], "( 2nd ` %s ) = %s" % (CKt, PB))
        o3 = p.st("op1st", [bV, usV], "( 1st ` %s ) = ( B ` t1 )" % PB)
        nm = c2.st("a1i", [p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` %s )" % (CKt, PB)), o3], "( 1st ` ( 2nd ` %s ) ) = ( B ` t1 )" % CKt)], "( 1st ` ( 2nd ` %s ) ) = ( B ` t1 )" % CKt)
        z0t = c2.st("syl", [tO, p.st("nna0r", [], "( t1 e. _om -> ( (/) +o t1 ) = t1 )")], "( (/) +o t1 ) = t1")
        # the simplified pieces are in LW
        TG1 = TGr("t1")
        KRG = "( ( KSb ` <. %s , suc %s >. ) e. %s /\\ ( KSb ` <. %s , suc ( KSb ` <. %s , suc %s >. ) >. ) = %s )" % (NF, TG1, NF, NF, NF, TG1, TG1)
        krg = c2.st("syl2anc", [L(sN, om(NF)), tgN, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (NF, TG1, NF, KRG))], KRG)
        mfN = c2.st("simpld", [krg], "%s e. %s" % (MOFF(TG1), NF))
        mfO = c2.st("syl2anc", [mfN, L(sN, om(NF)), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (MOFF(TG1), NF, NF, MOFF(TG1)))], om(MOFF(TG1)))
        SE = "suc %s" % E_
        KRE = "( ( KSb ` <. %s , %s >. ) e. %s /\\ ( KSb ` <. %s , suc ( KSb ` <. %s , %s >. ) >. ) = %s )" % (F, SE, F, F, F, SE, E_)
        kre = c2.st("syl2anc", [fO2, eF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (F, E_, F, KRE))], KRE)
        sfO = c2.st("syl2anc", [c2.st("simpld", [kre], "%s e. %s" % (SB(F, SE), F)), fO2, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (SB(F, SE), F, F, SB(F, SE)))], om(SB(F, SE)))
        IA = "( ( ( t1 +o %s ) +o J ) +o %s )" % (F, MOFF(TG1))
        IB = "( t1 +o %s )" % SB(F, SE)
        ar = lambda la, a, lb, b: c2.st("syl2anc", [la, lb, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) e. _om )" % (a, b, a, b))], "( %s +o %s ) e. _om" % (a, b))
        tfO = ar(tO, "t1", fO2, F)
        tfjO = ar(tfO, "( t1 +o %s )" % F, L(sJ, "J e. _om"), "J")
        iaO = ar(tfjO, "( ( t1 +o %s ) +o J )" % F, mfO, MOFF(TG1))
        ibO = ar(tO, "t1", sfO, SB(F, SE))
        HDa, FLb = "<. (/) , %s >." % IA, "<. (/) , %s >." % IB
        kbv = lambda x, xl: c2.st("syl", [xl, p.st("kexbv", [], "( %s e. _om -> <. (/) , %s >. e. KEx )" % (x, x))], "<. (/) , %s >. e. KEx" % x)
        haK, fbK = kbv(IA, iaO), kbv(IB, ibO)
        BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (HDa, FLb, HDa, FLb, "<. 5o , <. %s , %s >. >." % (HDa, FLb))
        izK = c2.st("simp1d", [c2.st("syl2anc", [haK, fbK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (HDa, FLb, BIN))], BIN)], "%s e. KEx" % IHz("t1"))
        lw = lambda x, xl: c2.st("sseldd", [L(exss, "KEx C_ LW"), xl], "%s e. LW" % x)
        # the rewriting of IHm ( J , A +o t1 , t1 )
        lab, cur = dmi, IH0

        def step(eqlab, old, new):
            nonlocal lab, cur
            assert (" %s " % old) in (" %s " % cur), old[:200]
            e, nxt = eq_sub(p, c2, eqlab, old, new, cur)
            lab = c2.st("eqtrd", [lab, e], "%s = %s" % (DMT, nxt))
            cur = nxt
        step(bk, BKe, BKc)
        step(ny2, NYc, "(/)")
        step(bd0, BD(BKc, "(/)"), BKc)
        step(nap, NAPc, Pp)
        step(spa2, SPP, CKt)
        step(nm, "( 1st ` ( 2nd ` %s ) )" % CKt, "( B ` t1 )")
        step(qt, Qe(TG1), "(/)")
        step(z0t, "( (/) +o t1 )", "t1")
        RSc = RS(BKc, "(/)", HDa)
        rs = c2.st("syl2anc", [lw(HDa, haK), bkK, p.st("krs0", [], "( ( %s e. LW /\\ %s e. KEx ) -> %s = %s )" % (HDa, BKc, RSc, HDa))], "%s = %s" % (RSc, HDa))
        step(rs, RSc, HDa)
        BAc = BA(FLb, "(/)", "(/)")
        ba = c2.st("syl", [L(z0, "(/) e. _om"), p.st("kba0", [p.st("opex", [], "%s e. _V" % FLb)], "( (/) e. _om -> %s = %s )" % (BAc, FLb))], "%s = %s" % (BAc, FLb))
        step(ba, BAc, FLb)
        RCc = RC(BKc, "(/)", IHz("t1"))
        assert cur == RCc, cur[:400]
        rc = c2.st("syl2anc", [lw(IHz("t1"), izK), bkK, p.st("krc0", [], "( ( %s e. LW /\\ %s e. KEx ) -> %s = %s )" % (IHz("t1"), BKc, RCc, IHz("t1")))], "%s = %s" % (RCc, IHz("t1")))
        return c2.st("eqtrd", [lab, rc], "%s = %s" % (DMT, IHz("t1")))
    zn3 = ral_intro(p, c, "r", "t1", "M", lambda r: "%s = %s" % (DM(MNRk(J), "( %s +o %s )" % (F, r)), IHz(r)), p3)

    # ZN4: the body
    BDH = BD(MNRk(J), HH)
    bh = c.st("syl2anc", [c.st("jca", [mK, kpM], "( %s e. KEx /\\ %s )" % (MNRk(J), KPS(MNRk(J), F))), c.st("jca", [sF, mO], "( %s e. _om /\\ M e. _om )" % F),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ M e. _om ) ) -> %s = %s )" % (MNRk(J), KPS(MNRk(J), F), F, BD(BD(MNRk(J), F), "M"), BDH))],
              "%s = %s" % (BD(BD(MNRk(J), F), "M"), BDH))
    h1, _ = eq_sub(p, c, bdM, BD(MNRk(J), F), RC1, BD(BD(MNRk(J), F), "M"))
    h2, _ = eq_sub(p, c, c.st("eqcomd", [nrj], "M = %s" % NJ), "M", NJ, BD(RC1, "M"))
    lab = c.st("3eqtrd", [c.st("eqcomd", [bh], "%s = %s" % (BDH, BD(BD(MNRk(J), F), "M"))), h1, c.st("eqtrd", [h2, bdR], "%s = %s" % (BD(RC1, "M"), RS_))], "%s = %s" % (BDH, RS_))
    cur = RS_

    e, cur = eq_sub(p, c, nrj, NJ, "M", cur)
    lab = c.st("eqtrd", [lab, e], "%s = %s" % (BDH, cur))
    fjO = nacl(sF, F, sJ, "J")
    e, cur = eq_sub(p, c, q0, Qe(Os(J)), "(/)", cur)
    lab = c.st("eqtrd", [lab, e], "%s = %s" % (BDH, cur))
    HD4 = "<. (/) , ( ( ( %s +o J ) +o M ) +o %s ) >." % (F, MOFF(Os(J)))
    fjmO = nacl(fjO, "( %s +o J )" % F, mO, "M")
    i4O = nacl(fjmO, "( ( %s +o J ) +o M )" % F, g("%s e. _om" % MOFF(Os(J))), MOFF(Os(J)))
    hdK = c.st("syl", [i4O, p.st("kexbv", [], "( ( ( ( %s +o J ) +o M ) +o %s ) e. _om -> %s e. KEx )" % (F, MOFF(Os(J)), HD4))], "%s e. KEx" % HD4)
    hdL = c.st("sseldd", [exss, hdK], "%s e. LW" % HD4)
    O1 = "( %s e. KEx /\\ %s )" % (Lj(J), KPS(Lj(J), F))
    o1 = c.st("simp1d", [kn], O1)
    bdL = c.st("syl3anc", [c.st("simpld", [o1], "%s e. KEx" % Lj(J)), sF, c.st("simprd", [o1], KPS(Lj(J), F)), p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Lj(J), F, KPS(Lj(J), F), BD(Lj(J), F)))], "%s e. KEx" % BD(Lj(J), F))
    LF = LIFT(BD(Lj(J), F), "M", "(/)")
    lfK = c.st("syl3anc", [bdL, mO, z0, p.st("kliftex", [], "( ( %s e. KEx /\\ M e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (BD(Lj(J), F), LF))], "%s e. KEx" % LF)
    RS4 = RS(LF, "(/)", HD4)
    r4 = c.st("syl2anc", [hdL, lfK, p.st("krs0", [], "( ( %s e. LW /\\ %s e. KEx ) -> %s = %s )" % (HD4, LF, RS4, HD4))], "%s = %s" % (RS4, HD4))
    e, cur = eq_sub(p, c, r4, RS4, HD4, cur)
    lab = c.st("eqtrd", [lab, e], "%s = %s" % (BDH, cur))
    assert cur == RESz, (cur[:500], RESz[:500])
    c.st("3jca", [zn1, c.st("jca", [zn2, zn3], "( %s /\\ %s )" % (ZN2, ZN3)), lab], KMNRZ_C)
    p.done()


if __name__ == "__main__":
    gen_kmnrzp()
    open("k106b.msrc", "w").write("\n".join(kh.L) + "\n")
