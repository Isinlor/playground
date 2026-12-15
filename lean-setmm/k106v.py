#!/usr/bin/env python3
"""v3 copy of k96s: kihtyallwp, the induction hypotheses' values of a rule at
the auxiliary model on a valuation ` K1 ` reached through the rule's
binders from ` Z ` lie in the target's motive (read off ` K1 ` ) applied to
the field's value: for every recursive field ` ( A +o r ) ` , ` kiht0 ` ,
` kbdy0 ` , ` kfldtgp ` , the former family ` FAM ` at the target,
` kfldvp ` at ` U ` (by ` vtoclg ` ), ` kzvx ` (the major premise's type at
the target is the former's value applied to ` Z ` : ` kfapz ` ) and
` kihtyp ` .  Writes k106v.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from karith import Arith
from k13b import KPS, up, rw, eq_sub
from k13c import AW, rsp_at, ral_intro
from k16a import DM, BD
from k24a import KXT
from k63a import D1, D2, D3
from k72a import NFM, NS
from k106g import NLr
from k41h import NF, Mm, Pp, Fs
from k44b import LFJ, USp
from k44i import IHT
from k105b import SGs, AXA, SH
from k105e import B0, KFAPZ_H, KFAPZ_C
from k79a import TG0, M0, C0, K0, BODY0, KIHT0_H, KIHT0_C, KBDY0_H, KBDY0_C
from k79b import KZVX_H, KZVX_C
from k106q import KFLDTGP_H as KFLDTG_H, KFLDTGP_C as KFLDTG_C, KFLDVP_H as KFLDV_H, KFLDVP_C as KFLDV_C
from k79i import KM0V_H, KM0V_C
from k106r import FAM, FAMb, KRt, HVt, QQt, RTt, DMAGF, DMAGb, PFH, PFb, FTe, XNe, LLe, BNe, TDe, TGKe, CSTe, IAe, KPe, RT1t, extract
from k106a import KB
from k106u import KIHTY_H, KIHTY_C
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
KIw = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
XTU = KXT("E", NLr, "s", B0, "U")
KIHTYA_H = ((("s e. %s" % D1, "S = %s" % SGs, "U e. %s" % D3), (om(NF), om(Mm), om(fJ)), (om(Pp), "%s e. %s" % (B0, D2), "V e. %s" % D3)),
            (("A e. _om", "G e. _om", "( A +o G ) = %s" % fJ), ("E e. KEx", "%s e. KEx" % BD("E", NFM), KPS("E", NLr)), ("K1 e. %s" % XTU, FAM, DMAGF)), PFH)
KSE = lambda t: "( KSb ` <. %s , suc %s >. )" % (NF, t)
KS1 = lambda i: "( KSb ` <. %s , suc %s >. )" % (fJ, i)
MOTb = lambda r: "( ( K1 ` ( %s +o ( %s +o %s ) ) ) \" { ( K1 ` %s ) } )" % (fJ, Mm, KSE(TGKe(r)), KS1(IAe(r)))
TYb = lambda r: "%s e. %s" % (KIw(IHT(IAe(r)), "K1", "U"), MOTb(r))
KIHTYA_C = "A. r e. G %s" % TYb("r")


def gen_kihtyallw():
    p = P("kihtyallwp", "v3: the induction hypotheses' values of a rule at the auxiliary model lie in the targets' motives applied to the fields' values.")
    c = Ctx(p, KIHTYA_H)
    g = c.get
    sS, uD, nfO, mmO, fO = g("s e. %s" % D1), g("U e. %s" % D3), g(om(NF)), g(om(Mm)), g(om(fJ))
    eK, kpE, kX = g("E e. KEx"), g(KPS("E", NLr)), g("K1 e. %s" % XTU)
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO, nfmO = A.mem(NLr), A.mem(NFM)
    b0D = g("%s e. %s" % (B0, D2))
    CTX = "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, B0, D2, D3)
    EK3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPS("E", NLr))
    SHR = "( K1 e. %s /\\ A. v e. _om ( K1 ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NLr, B0)
    shr = c.st("syl21anc", [c.st("3jca", [sS, b0D, uD], CTX), c.st("3jca", [eK, nlO, kpE], EK3), kX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ K1 e. %s ) -> %s )" % (CTX, EK3, XTU, SHR))], SHR)
    kD = c.st("simpld", [shr], "K1 e. %s" % D2)
    PFw = "( w e. _om |-> ( K1 ` ( %s +o w ) ) )" % fJ
    pfwD = c.st("syl2anc", [kD, fO, p.st("kshncl", [], "( ( K1 e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, PFw, D2))], "%s e. %s" % (PFw, D2))
    WSHv = "A. v e. _om ( K1 ` ( %s +o v ) ) = ( %s ` v )" % (NLr, B0)
    WSH = "A. w e. _om ( K1 ` ( %s +o w ) ) = ( %s ` w )" % (NLr, B0)
    wsh = c.st("sylib", [c.st("simprd", [shr], WSHv), p.st("cbvralvw", [p.st("!cong", [], "( v = w -> ( ( K1 ` ( %s +o v ) ) = ( %s ` v ) <-> ( K1 ` ( %s +o w ) ) = ( %s ` w ) ) )" % (NLr, B0, NLr, B0))],
                                                          "( %s <-> %s )" % (WSHv, WSH))], WSH)
    PFv = "( v e. _om |-> ( K1 ` ( %s +o v ) ) )" % fJ
    cbm = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( K1 ` ( %s +o w ) ) = ( K1 ` ( %s +o v ) ) )" % (fJ, fJ))], "%s = %s" % (PFw, PFv))], "%s = %s" % (PFw, PFv))
    pfvD = c.st("eqeltrd", [c.st("eqcomd", [cbm], "%s = %s" % (PFv, PFw)), pfwD], "%s e. %s" % (PFv, D2))
    PSH = SH(PFv, NFM)

    def ppsh(cv):
        Lv = lambda lab, st: up(p, lab, st, [c.H, cv.H])
        vO = cv.get("v1 e. _om")
        Av = Arith(p, cv, {NF: Lv(nfO, om(NF)), Mm: Lv(mmO, om(Mm)), fJ: Lv(fO, om(fJ)), "v1": vO})
        NV = "( %s +o v1 )" % NFM
        e1 = cv.st("syl", [Av.mem(NV), p.st("fvmpt", [p.st("!cong", [], "( v = %s -> ( K1 ` ( %s +o v ) ) = ( K1 ` ( %s +o %s ) ) )" % (NV, fJ, fJ, NV)), p.st("eqid", [], "%s = %s" % (PFv, PFv)),
                                                     p.st("fvex", [], "( K1 ` ( %s +o %s ) ) e. _V" % (fJ, NV))], "( %s e. _om -> ( %s ` %s ) = ( K1 ` ( %s +o %s ) ) )" % (NV, PFv, NV, fJ, NV))],
                   "( %s ` %s ) = ( K1 ` ( %s +o %s ) )" % (PFv, NV, fJ, NV))
        e2 = cv.st("fveq2d", [Av.eq("( %s +o %s )" % (fJ, NV), "( %s +o v1 )" % NLr)], "( K1 ` ( %s +o %s ) ) = ( K1 ` ( %s +o v1 ) )" % (fJ, NV, NLr))
        e3 = rsp_at(p, cv, "w", "v1", "_om", lambda w: "( K1 ` ( %s +o %s ) ) = ( %s ` %s )" % (NLr, w, B0, w), Lv(wsh, WSH), vO)
        return cv.st("3eqtrd", [e1, e2, e3], "( %s ` %s ) = ( %s ` v1 )" % (PFv, NV, B0))
    psh = ral_intro(p, c, "w", "v1", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (PFv, NFM, w, B0, w), ppsh)
    kV = c.st("elexd", [kD], "K1 e. _V")

    def pr(c2):
        ch = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch)
        hG = c2.get("h0 e. G")
        hO = c2.st("syl2anc", [hG, c2.get("G e. _om"), p.st("elnn", [], "( ( h0 e. G /\\ G e. _om ) -> h0 e. _om )")], "h0 e. _om")
        IA = IAe("h0")
        iaG = c2.st("mpbid", [hG, c2.st("syl3anc", [hO, c2.get("G e. _om"), c2.get("A e. _om"), p.st("nnaord", [], "( ( h0 e. _om /\\ G e. _om /\\ A e. _om ) -> ( h0 e. G <-> %s e. ( A +o G ) ) )" % IA)],
                                         "( h0 e. G <-> %s e. ( A +o G ) )" % IA)], "%s e. ( A +o G )" % IA)
        iaF = c2.st("eleqtrd", [iaG, c2.get("( A +o G ) = %s" % fJ)], "%s e. %s" % (IA, fJ))
        pf = rsp_at(p, c2, "e", "h0", "G", PFb, c2.get(PFH), hG)
        ft = c2.st("simp1d", [pf], FTe("h0"))
        bt = c2.st("simp3d", [pf], "( %s /\\ %s )" % (BNe("h0"), TDe("h0")))
        dmL = c2.st("simp1d", [ft], "%s = %s" % (DM(LFJ, IA), KB(CSTe("h0"), Pp, KPe("h0"))))
        dmE = c2.st("simp2d", [ft], "%s = %s" % (DM("E", KPe("h0")), KB(CSTe("h0"), Pp, KPe("h0"))))
        bO = c2.st("simp3d", [ft], "( B ` h0 ) e. _om")
        bn, td = c2.st("simpld", [bt], BNe("h0")), c2.st("simprd", [bt], TDe("h0"))
        TGK = TGKe("h0")
        mt = {"I": IA, "K": "h0"}
        kt = kasm.apply(p, c2, "kfldtgp", tinst(KFLDTG_H, mt), tinst(KFLDTG_C, mt), {"%s = %s" % (DM(LFJ, IA), KB(CSTe("h0"), Pp, KPe("h0"))): dmL, "( B ` h0 ) e. _om": bO, "%s e. %s" % (IA, fJ): iaF})
        TGI = tinst(TG0, {"E": IA})
        KTC = tinst(KFLDTG_C, mt)
        NYI = KTC.split(" = (/) /\\ ")[0][2:]
        LTk = KTC.split(" /\\ ")[1]
        tge = c2.st("simp3d", [kt], "%s = %s" % (TGI, TGK))
        fam = rsp_at(p, c2, "t1", TGK, "dom ( 1st ` D )", FAMb, c2.get(FAM), td)
        fam2, F2 = rw(p, c2, fam, FAMb(TGK), c2.st("eqcomd", [tge], "%s = %s" % (TGK, TGI)), TGK, TGI)
        kri = c2.st("simpld", [fam2], tstr(KRt(TGI)))
        rst = c2.st("simprd", [fam2], "( %s /\\ %s /\\ %s )" % (HVt(TGI), QQt(TGI), RTt(TGI)))
        qq, rt = c2.st("simp2d", [rst], QQt(TGI)), c2.st("simp3d", [rst], RTt(TGI))
        dg = rsp_at(p, c2, "t1", TGK, "dom ( 1st ` D )", DMAGb, c2.get(DMAGF), td)
        dg2, _ = rw(p, c2, dg, DMAGb(TGK), c2.st("eqcomd", [tge], "%s = %s" % (TGK, TGI)), TGK, TGI)
        tdI, _ = rw(p, c2, td, TDe("h0"), c2.st("eqcomd", [tge], "%s = %s" % (TGK, TGI)), TGK, TGI)
        # the body of the induction hypothesis term
        MI = {"E": IA}
        C0A, M0A, K0A, B0A = [tinst(x, MI) for x in (C0, M0, K0, BODY0)]
        by = kasm.apply(p, c2, "kbdy0", tinst(KBDY0_H, MI), tinst(KBDY0_C, MI), {LTk: c2.st("simp2d", [kt], LTk), QQt(TGI): qq, RTt(TGI): rt, "%s e. %s" % (IA, fJ): iaF})
        c0K, m0K, bK = c2.st("simp1d", [by], "%s e. KEx" % C0A), c2.st("simp2d", [by], "%s e. KEx" % M0A), c2.st("simp3d", [by], "%s e. KEx" % B0A)
        ih = kasm.apply(p, c2, "kiht0", tinst(KIHT0_H, MI), tinst(KIHT0_C, MI), {NYI + " = (/)": c2.st("simp1d", [kt], NYI + " = (/)"), LTk: c2.st("simp2d", [kt], LTk), "%s e. KEx" % B0A: bK})
        k0 = c2.st("syl", [c2.get(om(fJ)), p.st("nna0r", [], "( %s e. _om -> %s = %s )" % (fJ, K0A, fJ))], "%s = %s" % (K0A, fJ))
        b1, B1 = eq_sub(p, c2, k0, K0A, fJ, B0A)
        iht = c2.st("eqtrd", [ih, b1], "%s = %s" % (IHT(IA), B1))
        # the field's value at U ( kfldv by vtoclg )
        mv = {"I": IA, "K": "h0", "V": "U"}
        Hf, Cf = tinst(KFLDV_H, mv), tinst(KFLDV_C, mv)
        HfK, CfK = tinst(Hf, {"w0": "K1"}), tinst(Cf, {"w0": "K1"})
        vt = p.st("vtoclg", [p.st("!cong", [], "( w0 = K1 -> ( ( %s -> %s ) <-> ( %s -> %s ) ) )" % (tstr(Hf), Cf, tstr(HfK), CfK)), p.st("kfldvp", [], "( %s -> %s )" % (tstr(Hf), Cf))],
                   "( K1 e. _V -> ( %s -> %s ) )" % (tstr(HfK), CfK))
        kfu = c2.st("mpd", [kasm.build(p, c2, HfK, {"%s = %s" % (DM("E", KPe("h0")), KB(CSTe("h0"), Pp, KPe("h0"))): dmE, "%s e. %s" % (IA, fJ): iaF}),
                            c2.st("syl", [L2(kV, "K1 e. _V"), vt], "( %s -> %s )" % (tstr(HfK), CfK))], CfK)
        PU = KIw(M0A, "K1", "U")
        VSU = "( ( KAw ` <. ( ( U ` ( B ` h0 ) ) ` S ) , <. %s , Z >. >. ) i^i LW )" % Pp
        assert CfK == "%s e. %s" % (PU, VSU)
        KRl = leaves(KRt(TGI))
        NM = "( 1st ` ( ( 1st ` D ) ` %s ) )" % TGI
        CNM = "<. 2o , <. %s , %s >. >." % (NM, USp)
        RTs = RT1t(TGI)
        KBM = KB(CNM, Pp, NFM)
        DMN = "%s = %s" % (DM(RTs, NFM), KBM)
        assert DMN in KRl, DMN[:300]
        dmn = extract(c2, kri, KRt(TGI), DMN)
        TY = KIw(DM(RTs, NFM), PFw, "U")
        t1, T1 = eq_sub(p, c2, dmn, DM(RTs, NFM), KBM, TY)
        INMl = [l for l in KRl if l.startswith("A. e e. dom ( 1st ` D ) ( 1st ` ( ( 1st ` D ) ` e ) ) e. _om")]
        assert len(INMl) == 1
        nmO = rsp_at(p, c2, "e", TGI, "dom ( 1st ` D )", lambda e: "( 1st ` ( ( 1st ` D ) ` %s ) ) e. _om" % e, extract(c2, kri, KRt(TGI), INMl[0]), tdI)
        mfz = {"C": TGI, "R": PFv, "X": "U", "K": NFM}
        Hz, Cz = tinst(KFAPZ_H, mfz), tinst(KFAPZ_C, mfz)
        t1v, T1V = eq_sub(p, c2, L2(cbm, "%s = %s" % (PFw, PFv)), PFw, PFv, T1)
        assert Cz == "%s = %s" % (T1V, AXA("U", TGI)), Cz[:300]
        kfz0 = kasm.apply(p, c2, "kfapz", Hz, Cz, {"%s e. _om" % NM: nmO, "%s e. %s" % (PFv, D2): L2(pfvD, "%s e. %s" % (PFv, D2)), om(NFM): L2(nfmO, om(NFM)), PSH: L2(psh, PSH)})
        bn2, _ = rw(p, c2, bn, BNe("h0"), c2.st("eqcomd", [tge], "%s = %s" % (TGK, TGI)), TGK, TGI)
        nm, NMB = eq_sub(p, c2, c2.st("eqcomd", [bn2], "%s = ( B ` h0 )" % NM), NM, "( B ` h0 )", AXA("U", TGI))
        tyv = c2.st("3eqtrd", [t1, c2.st("eqtrd", [t1v, kfz0], "%s = %s" % (T1, AXA("U", TGI))), nm], "%s = %s" % (TY, NMB))
        assert "( %s i^i LW )" % NMB == VSU
        puT = c2.st("eleqtrrd", [kfu, c2.st("ineq1d", [tyv], "( %s i^i LW ) = ( %s i^i LW )" % (TY, NMB))], "%s e. ( %s i^i LW )" % (PU, TY))
        Z1l = [l for l in KRl if l.startswith("( %s e. KEx /\\ " % RTs)]
        assert len(Z1l) == 1
        z1 = extract(c2, kri, KRt(TGI), Z1l[0])
        mz = {"E": "E", "H": RTs, "N": NFM, "K": fJ, "W": "K1", "M": PU, "S": "s", "R": B0, "T": "U"}
        zf = {"%s e. %s" % (B0, D2): L2(b0D, "%s e. %s" % (B0, D2)), "%s e. _om" % NFM: L2(nfmO, om(NFM)), "%s e. KEx" % RTs: c2.st("simpld", [z1], "%s e. KEx" % RTs),
              KPS(RTs, NS): c2.st("simprd", [z1], KPS(RTs, NS)), DMAGb(TGI): dg2, "%s e. ( %s i^i LW )" % (PU, TY): puT}
        zvx = kasm.apply(p, c2, "kzvx", tinst(KZVX_H, mz), tinst(KZVX_C, mz), zf)
        # kihty at the target
        RTI = "( R ` %s )" % TGI
        my = {"E": TGI, "R": RTI, "C": C0A, "O": M0A, "W": "K1"}
        GTl = [l for l in KRl if l.startswith("%s e. " % AW("( ( U ` %s ) ` s )" % RTI, Pp, "Z"))]
        assert len(GTl) == 1
        gt = extract(c2, kri, KRt(TGI), GTl[0])
        BDl = [l for l in KRl if l.startswith("( ( KBd ` %s ) ` %s ) = " % (RTs, NS))]
        assert len(BDl) == 1
        bdn = extract(c2, kri, KRt(TGI), BDl[0])
        HY, CY = tinst(KIHTY_H, my), tinst(KIHTY_C, my)
        yf = {"K1 e. %s" % D2: L2(kD, "K1 e. %s" % D2), "%s e. %s" % (B0, D2): L2(b0D, "%s e. %s" % (B0, D2)), "%s e. dom ( 1st ` D )" % TGI: tdI, RTt(TGI): rt, QQt(TGI): qq, "%s e. KEx" % C0A: c0K, "%s e. KEx" % M0A: m0K,
              GTl[0]: gt, Z1l[0]: z1, BDl[0]: bdn, tinst(KZVX_C, mz): zvx}
        ty = kasm.apply(p, c2, "kihtyp", HY, CY, yf)
        MOT = "( K1 ` ( %s +o ( %s +o %s ) ) )" % (fJ, Mm, KSE(TGI))
        assert CY == "%s e. ( %s \" { %s } )" % (KIw(B1, "K1", "U"), MOT, PU), (CY[:300], KIw(B1, "K1", "U")[:300])
        r1, R1 = rw(p, c2, ty, CY, c2.st("eqcomd", [iht], "%s = %s" % (B1, IHT(IA))), B1, IHT(IA))
        vU = kasm.apply(p, c2, "km0v", tinst(KM0V_H, {"W": "K1", "X": "U", "I": IA}), tinst(KM0V_C, {"W": "K1", "X": "U", "I": IA}), {"K1 e. %s" % D2: L2(kD, "K1 e. %s" % D2), "%s e. %s" % (IA, fJ): iaF})
        r2, R2 = rw(p, c2, r1, R1, vU, PU, "( K1 ` %s )" % KS1(IA))
        r3, R3 = rw(p, c2, r2, R2, tge, TGI, TGK)
        assert R3 == TYb("h0"), (R3[:300], TYb("h0")[:300])
        return r3
    ral_intro(p, c, "r", "h0", "G", TYb, pr)
    p.done()


if __name__ == "__main__":
    gen_kihtyallw()
    open("k106v.msrc", "w").write("\n".join(kh.L) + "\n")
