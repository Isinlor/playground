#!/usr/bin/env python3
"""v3 copy of k96p: krihallwp, the induction hypotheses' values of a rule agree
at the restored constant values on a rule valuation ` w0 ` and at the
auxiliary model on the converted valuation, with parameters: for every
recursive field ` ( A +o r ) ` , whose type is its target's constant applied
to the parameters, ` kihtrwp ` with ` kfldtgp ` , the former family ` FAM `
at the target (krectywp's facts, the restored and auxiliary recursors'
values applied to ` Z ` ), ` kzvx ` with ` kfldvp ` (the major premise's
type at the target is the former's value applied to ` Z ` : ` kfapz ` ) and
` kfldjqwp ` with ` km0v ` at both sides.  Writes k106r.msrc."""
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
from k106g import NLr, CNV
from k41h import NF, Mm, Pp, Fs
from k41e import Qq
from k44b import LFJ, USp
from k44i import IHT
from k105a import RT1
from k105b import SGs, AXA, SH
from k105e import KRECTY_H, KCUR, B0, KFAPZ_H, KFAPZ_C
from k106h import KCNVVAL_H
from k79a import TG0, M0
from k79b import KZVX_H, KZVX_C
from k106l import KCNVD2_C
from k106p import KIHTR_H, KIHTR_C
from k106q import KFLDTGP_H as KFLDTG_H, KFLDTGP_C as KFLDTG_C, KFLDVP_H as KFLDV_H, KFLDVP_C as KFLDV_C
from k106o import KFLDJQ_H, KFLDJQ_C
from k79i import KM0V_H, KM0V_C
from k106a import KB
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
CN = CNV("w0")
MF = lambda t: {"E": t, "G": AW("( ( U ` ( R ` %s ) ) ` s )" % t, Pp, "Z"), "L": "( L' ` %s )" % t}
KRt = lambda t: tinst(KRECTY_H, MF(t))
HVt = lambda t: "%s = %s" % (AW("( ( V ` ( R ` %s ) ) ` s )" % t, Pp, "Z"), tinst(KCUR, MF(t)))
QQt = lambda t: "%s = (/)" % tinst(Qq, {"E": t})
RTt = lambda t: "( R ` %s ) e. _om" % t
FAMb = lambda t: "( %s /\\ ( %s /\\ %s /\\ %s ) )" % (tstr(KRt(t)), HVt(t), QQt(t), RTt(t))
FAM = "A. t1 e. dom ( 1st ` D ) %s" % FAMb("t1")
RT1t = lambda t: tinst(RT1, {"E": t})
DMAGb = lambda t: "A. k e. %s %s = %s" % (NFM, DM("E", "k"), DM(RT1t(t), "k"))
DMAGF = "A. t1 e. dom ( 1st ` D ) %s" % DMAGb("t1")
TGKe = lambda e: "( KTg ` <. D , ( B ` %s ) >. )" % e
CSTe = lambda e: "<. 2o , <. ( B ` %s ) , %s >. >." % (e, USp)
IAe = lambda e: "( A +o %s )" % e
KPe = lambda e: "( %s +o %s )" % (NFM, IAe(e))
FTe = lambda e: "( %s = %s /\\ %s = %s /\\ ( B ` %s ) e. _om )" % (DM(LFJ, IAe(e)), KB(CSTe(e), Pp, KPe(e)), DM("E", KPe(e)), KB(CSTe(e), Pp, KPe(e)), e)
XNe = lambda e: "( %s e. X <-> -. %s e. N )" % (IAe(e), TGKe(e))
VSe = lambda e, X: "( ( KAw ` <. ( ( %s ` ( B ` %s ) ) ` S ) , <. %s , Z >. >. ) i^i LW )" % (X, e, Pp)
LLe = lambda e: "( -. %s e. N -> A. y' e. %s ( ( L' ` %s ) ` y' ) e. %s )" % (TGKe(e), VSe(e, "V"), TGKe(e), VSe(e, "U"))
BNe = lambda e: "( B ` %s ) = ( 1st ` ( ( 1st ` D ) ` %s ) )" % (e, TGKe(e))
TDe = lambda e: "%s e. dom ( 1st ` D )" % TGKe(e)
PFb = lambda e: "( %s /\\ ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (FTe(e), XNe(e), LLe(e), BNe(e), TDe(e))
PFH = "A. e e. G %s" % PFb("e")
XTw = KXT("E", NLr, "s", B0, "V")
KIHALL_H = ((("s e. %s" % D1, "S = %s" % SGs, "U e. %s" % D3), ("V e. %s" % D3, om(NF), om(Mm)), (om(fJ), om(Pp), "%s e. %s" % (B0, D2))),
            (("A e. _om", "G e. _om", "( A +o G ) = %s" % fJ), ("E e. KEx", "%s e. KEx" % BD("E", NFM), KPS("E", NLr)), ("w0 e. %s" % XTw, FAM, DMAGF)), PFH)
KIw = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
IHb = lambda r: "%s = %s" % (KIw(IHT(IAe(r)), "w0", "V"), KIw(IHT(IAe(r)), CN, "U"))
KIHALL_C = "A. r e. G %s" % IHb("r")


def _find(t, leaf):
    if isinstance(t, str):
        return [] if t == leaf else None
    for i, x in enumerate(t):
        r = _find(x, leaf)
        if r is not None:
            return [i] + r
    return None


def extract(c, lab, tup, leaf):
    path = _find(tup, leaf)
    assert path is not None, leaf[:200]
    cur, t = lab, tup
    for i in path:
        rule = ("simpld", "simprd")[i] if len(t) == 2 else ("simp1d", "simp2d", "simp3d")[i]
        t = t[i]
        cur = c.st(rule, [cur], tstr(t))
    return cur


def gen_krihallw():
    p = P("krihallwp", "v3: the induction hypotheses' values of a rule agree at the restored constant values on a rule valuation and at the auxiliary model on the converted valuation.")
    c = Ctx(p, KIHALL_H)
    g = c.get
    sS, sE, uD, vD, nfO, mmO, fO = g("s e. %s" % D1), g("S = %s" % SGs), g("U e. %s" % D3), g("V e. %s" % D3), g(om(NF)), g(om(Mm)), g(om(fJ))
    aO, gO, agF, eK, kpE, wX = g("A e. _om"), g("G e. _om"), g("( A +o G ) = %s" % fJ), g("E e. KEx"), g(KPS("E", NLr)), g("w0 e. %s" % XTw)
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO, nfmO = A.mem(NLr), A.mem(NFM)
    b0D = g("%s e. %s" % (B0, D2))
    CTX = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, B0, D2, D3)
    EK3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPS("E", NLr))
    SHR = "( w0 e. %s /\\ A. v e. _om ( w0 ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NLr, B0)
    shr = c.st("syl21anc", [c.st("3jca", [sS, b0D, vD], CTX), c.st("3jca", [eK, nlO, kpE], EK3), wX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ w0 e. %s ) -> %s )" % (CTX, EK3, XTw, SHR))], SHR)
    w0D = c.st("simpld", [shr], "w0 e. %s" % D2)
    cnD = kasm.apply(p, c, "kcnvd2wp", KCNVVAL_H, KCNVD2_C, {"w0 e. %s" % D2: w0D})
    PFw = "( w e. _om |-> ( w0 ` ( %s +o w ) ) )" % fJ
    pfwD = c.st("syl2anc", [w0D, fO, p.st("kshncl", [], "( ( w0 e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, PFw, D2))], "%s e. %s" % (PFw, D2))
    WSHv = "A. v e. _om ( w0 ` ( %s +o v ) ) = ( %s ` v )" % (NLr, B0)
    WSH = "A. w e. _om ( w0 ` ( %s +o w ) ) = ( %s ` w )" % (NLr, B0)
    wsh = c.st("sylib", [c.st("simprd", [shr], WSHv), p.st("cbvralvw", [p.st("!cong", [], "( v = w -> ( ( w0 ` ( %s +o v ) ) = ( %s ` v ) <-> ( w0 ` ( %s +o w ) ) = ( %s ` w ) ) )" % (NLr, B0, NLr, B0))],
                                                          "( %s <-> %s )" % (WSHv, WSH))], WSH)
    # the shifted valuation's tail past the motives and minor premises is Z
    PFv = "( v e. _om |-> ( w0 ` ( %s +o v ) ) )" % fJ
    cbm = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( w0 ` ( %s +o w ) ) = ( w0 ` ( %s +o v ) ) )" % (fJ, fJ))], "%s = %s" % (PFw, PFv))], "%s = %s" % (PFw, PFv))
    pfvD = c.st("eqeltrd", [c.st("eqcomd", [cbm], "%s = %s" % (PFv, PFw)), pfwD], "%s e. %s" % (PFv, D2))
    PSH = SH(PFv, NFM)

    def ppsh(cv):
        Lv = lambda lab, st: up(p, lab, st, [c.H, cv.H])
        vO = cv.get("v1 e. _om")
        Av = Arith(p, cv, {NF: Lv(nfO, om(NF)), Mm: Lv(mmO, om(Mm)), fJ: Lv(fO, om(fJ)), "v1": vO})
        NV = "( %s +o v1 )" % NFM
        e1 = cv.st("syl", [Av.mem(NV), p.st("fvmpt", [p.st("!cong", [], "( v = %s -> ( w0 ` ( %s +o v ) ) = ( w0 ` ( %s +o %s ) ) )" % (NV, fJ, fJ, NV)), p.st("eqid", [], "%s = %s" % (PFv, PFv)),
                                                     p.st("fvex", [], "( w0 ` ( %s +o %s ) ) e. _V" % (fJ, NV))], "( %s e. _om -> ( %s ` %s ) = ( w0 ` ( %s +o %s ) ) )" % (NV, PFv, NV, fJ, NV))],
                   "( %s ` %s ) = ( w0 ` ( %s +o %s ) )" % (PFv, NV, fJ, NV))
        e2 = cv.st("fveq2d", [Av.eq("( %s +o %s )" % (fJ, NV), "( %s +o v1 )" % NLr)], "( w0 ` ( %s +o %s ) ) = ( w0 ` ( %s +o v1 ) )" % (fJ, NV, NLr))
        e3 = rsp_at(p, cv, "w", "v1", "_om", lambda w: "( w0 ` ( %s +o %s ) ) = ( %s ` %s )" % (NLr, w, B0, w), Lv(wsh, WSH), vO)
        return cv.st("3eqtrd", [e1, e2, e3], "( %s ` %s ) = ( %s ` v1 )" % (PFv, NV, B0))
    psh = ral_intro(p, c, "w", "v1", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (PFv, NFM, w, B0, w), ppsh)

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
        xl = c2.st("simp2d", [pf], "( %s /\\ %s )" % (XNe("h0"), LLe("h0")))
        bt = c2.st("simp3d", [pf], "( %s /\\ %s )" % (BNe("h0"), TDe("h0")))
        dmL = c2.st("simp1d", [ft], "%s = %s" % (DM(LFJ, IA), KB(CSTe("h0"), Pp, KPe("h0"))))
        dmE = c2.st("simp2d", [ft], "%s = %s" % (DM("E", KPe("h0")), KB(CSTe("h0"), Pp, KPe("h0"))))
        bO = c2.st("simp3d", [ft], "( B ` h0 ) e. _om")
        xn, ll = c2.st("simpld", [xl], XNe("h0")), c2.st("simprd", [xl], LLe("h0"))
        bn, td = c2.st("simpld", [bt], BNe("h0")), c2.st("simprd", [bt], TDe("h0"))
        TGK = TGKe("h0")
        mt = {"I": IA, "K": "h0"}
        kt = kasm.apply(p, c2, "kfldtgp", tinst(KFLDTG_H, mt), tinst(KFLDTG_C, mt), {"%s = %s" % (DM(LFJ, IA), KB(CSTe("h0"), Pp, KPe("h0"))): dmL, "( B ` h0 ) e. _om": bO, "%s e. %s" % (IA, fJ): iaF})
        TGI = tinst(TG0, {"E": IA})
        NYI = tinst(KFLDTG_C, mt).split(" = (/) /\\ ")[0][2:]
        LTI = tinst(KFLDTG_C, mt)
        tge = c2.st("simp3d", [kt], "%s = %s" % (TGI, TGK))
        assert tinst(KFLDTG_C, mt).endswith(" /\\ %s = %s )" % (TGI, TGK))
        # the former facts at the target
        fam = rsp_at(p, c2, "t1", TGK, "dom ( 1st ` D )", FAMb, c2.get(FAM), td)
        fam2, F2 = rw(p, c2, fam, FAMb(TGK), c2.st("eqcomd", [tge], "%s = %s" % (TGK, TGI)), TGK, TGI)
        assert F2 == FAMb(TGI)
        kri = c2.st("simpld", [fam2], tstr(KRt(TGI)))
        rst = c2.st("simprd", [fam2], "( %s /\\ %s /\\ %s )" % (HVt(TGI), QQt(TGI), RTt(TGI)))
        hv, qq, rt = c2.st("simp1d", [rst], HVt(TGI)), c2.st("simp2d", [rst], QQt(TGI)), c2.st("simp3d", [rst], RTt(TGI))
        dg = rsp_at(p, c2, "t1", TGK, "dom ( 1st ` D )", DMAGb, c2.get(DMAGF), td)
        dg2, DG2 = rw(p, c2, dg, DMAGb(TGK), c2.st("eqcomd", [tge], "%s = %s" % (TGK, TGI)), TGK, TGI)
        # the field's value at V and its type
        mv = {"I": IA, "K": "h0"}
        kfv = kasm.apply(p, c2, "kfldvp", tinst(KFLDV_H, mv), tinst(KFLDV_C, mv), {"%s = %s" % (DM("E", KPe("h0")), KB(CSTe("h0"), Pp, KPe("h0"))): dmE, "%s e. %s" % (IA, fJ): iaF})
        M0A = tinst(M0, {"E": IA})
        PVI = KIw(M0A, "w0", "V")
        KRl = leaves(KRt(TGI))
        RT1I = RT1t(TGI)
        Z4l = "%s = %s" % (DM(RT1I, NFM), KB(tinst("<. 2o , <. ( 1st ` ( ( 1st ` D ) ` E ) ) , %s >. >." % USp, {"E": TGI}), Pp, NFM))
        assert Z4l in KRl, Z4l[:300]
        dmn = extract(c2, kri, KRt(TGI), Z4l)
        NM = "( 1st ` ( ( 1st ` D ) ` %s ) )" % TGI
        CNM = "<. 2o , <. %s , %s >. >." % (NM, USp)
        KBM = KB(CNM, Pp, NFM)
        TY = KIw(DM(RT1I, NFM), PFw, "V")
        t1, T1 = eq_sub(p, c2, dmn, DM(RT1I, NFM), KBM, TY)
        INMl = [l for l in KRl if l.startswith("A. e e. dom ( 1st ` D ) ( 1st ` ( ( 1st ` D ) ` e ) ) e. _om")]
        assert len(INMl) == 1
        tdI, _ = rw(p, c2, td, TDe("h0"), c2.st("eqcomd", [tge], "%s = %s" % (TGK, TGI)), TGK, TGI)
        nmO = rsp_at(p, c2, "e", TGI, "dom ( 1st ` D )", lambda e: "( 1st ` ( ( 1st ` D ) ` %s ) ) e. _om" % e, extract(c2, kri, KRt(TGI), INMl[0]), tdI)
        mfz = {"C": TGI, "R": PFv, "X": "V", "K": NFM}
        Hz, Cz = tinst(KFAPZ_H, mfz), tinst(KFAPZ_C, mfz)
        t1v, T1V = eq_sub(p, c2, L2(cbm, "%s = %s" % (PFw, PFv)), PFw, PFv, T1)
        assert Cz == "%s = %s" % (T1V, AXA("V", TGI)), Cz[:300]
        kfz0 = kasm.apply(p, c2, "kfapz", Hz, Cz, {"%s e. _om" % NM: nmO, "%s e. %s" % (PFv, D2): L2(pfvD, "%s e. %s" % (PFv, D2)), om(NFM): L2(nfmO, om(NFM)), PSH: L2(psh, PSH)})
        kfz = c2.st("eqtrd", [t1v, kfz0], "%s = %s" % (T1, AXA("V", TGI)))
        bn2, BN2 = rw(p, c2, bn, BNe("h0"), c2.st("eqcomd", [tge], "%s = %s" % (TGK, TGI)), TGK, TGI)
        nm, NMB = eq_sub(p, c2, c2.st("eqcomd", [bn2], "%s = ( B ` h0 )" % NM), NM, "( B ` h0 )", AXA("V", TGI))
        tyv = c2.st("3eqtrd", [t1, kfz, nm], "%s = %s" % (TY, NMB))
        assert "( %s i^i LW )" % NMB == VSe("h0", "V")
        pvT = c2.st("eleqtrrd", [kfv, c2.st("ineq1d", [tyv], "( %s i^i LW ) = ( %s i^i LW )" % (TY, NMB))], "%s e. ( %s i^i LW )" % (PVI, TY))
        # the argument valuation is reached ( kzvx )
        RTs = RT1I
        mz = {"E": "E", "H": RTs, "N": NFM, "K": fJ, "W": "w0", "M": PVI, "S": "s", "R": B0, "T": "V"}
        Z1l = [l for l in KRl if l.startswith("( %s e. KEx /\\ " % RTs)]
        assert len(Z1l) == 1
        z1 = extract(c2, kri, KRt(TGI), Z1l[0])
        rK = c2.st("simpld", [z1], "%s e. KEx" % RTs)
        kpR = c2.st("simprd", [z1], KPS(RTs, NS))
        assert KPS(RTs, NS) == tinst(KPS("H", "suc N"), mz)
        zf = {"%s e. %s" % (B0, D2): L2(b0D, "%s e. %s" % (B0, D2)), "%s e. _om" % NFM: L2(nfmO, om(NFM)), "%s e. KEx" % RTs: rK, KPS(RTs, NS): kpR, DMAGb(TGI): dg2,
              "%s e. ( %s i^i LW )" % (PVI, TY): pvT}
        zvx = kasm.apply(p, c2, "kzvx", tinst(KZVX_H, mz), tinst(KZVX_C, mz), zf)
        # the field's conversion ( kfldjq ) through the values of the variable at both sides
        mm = lambda W, X: {"W": W, "X": X, "I": IA}
        vV = kasm.apply(p, c2, "km0v", tinst(KM0V_H, mm("w0", "V")), tinst(KM0V_C, mm("w0", "V")), {"w0 e. %s" % D2: L2(w0D, "w0 e. %s" % D2), "%s e. %s" % (IA, fJ): iaF})
        vU = kasm.apply(p, c2, "km0v", tinst(KM0V_H, mm(CN, "U")), tinst(KM0V_C, mm(CN, "U")), {"%s e. %s" % (CN, D2): L2(cnD, "%s e. %s" % (CN, D2)), "%s e. %s" % (IA, fJ): iaF})
        KS1 = "( KSb ` <. %s , suc %s >. )" % (fJ, IA)
        Y = "( w0 ` %s )" % KS1
        assert tinst(KM0V_C, mm("w0", "V")) == "%s = %s" % (PVI, Y)
        yV = c2.st("eqeltrrd", [vV, kfv], "%s e. %s" % (Y, VSe("h0", "V")))
        c3 = Ctx(p, (c2.t, "-. %s e. N" % TGK))
        LY = "( ( L' ` %s ) ` %s )" % (TGK, Y)
        l3 = c3.st("mpd", [c3.get("-. %s e. N" % TGK), up(p, ll, LLe("h0"), [c2.H, c3.H])], "A. y' e. %s ( ( L' ` %s ) ` y' ) e. %s" % (VSe("h0", "V"), TGK, VSe("h0", "U")))
        l4 = rsp_at(p, c3, "y'", Y, VSe("h0", "V"), lambda y: "( ( L' ` %s ) ` %s ) e. %s" % (TGK, y, VSe("h0", "U")), l3, up(p, yV, "%s e. %s" % (Y, VSe("h0", "V")), [c2.H, c3.H]))
        l5 = c3.st("elin2d", [l4], "%s e. LW" % LY)
        lyl = p.st("ex", [l5], "( %s -> ( -. %s e. N -> %s e. LW ) )" % (c2.H, TGK, LY))
        mj = {"K1": "h0"}
        jq0 = kasm.apply(p, c2, "kfldjqwp", tinst(KFLDJQ_H, mj), tinst(KFLDJQ_C, mj), {"w0 e. %s" % D2: L2(w0D, "w0 e. %s" % D2), "h0 e. _om": hO, "%s e. %s" % (IA, fJ): iaF, XNe("h0"): xn,
                                                                                "( -. %s e. N -> %s e. LW )" % (TGK, LY): lyl})
        QUI = KIw(M0A, CN, "U")
        JQL = "if ( %s e. N , %s , ( ( L' ` %s ) ` %s ) )" % (TGI, PVI, TGI, PVI)
        j1, J1 = eq_sub(p, c2, tge, TGI, TGK, JQL)
        j2, J2 = eq_sub(p, c2, vV, PVI, Y, J1)
        assert tinst(KFLDJQ_C, mj) == "%s = ( %s ` %s )" % (J2, CN, KS1)
        jq = c2.st("eqtr4d", [c2.st("3eqtrd", [j1, j2, jq0], "%s = ( %s ` %s )" % (JQL, CN, KS1)), vU], "%s = %s" % (JQL, QUI))
        # kihtr
        mi = {"I": IA}
        HI = tinst(KIHTR_H, mi)
        KRIt = HI[0]
        assert tstr(KRIt) == tstr(KRt(TGI))
        facts = {tstr(KRIt): kri, NYI + " = (/)": c2.st("simp1d", [kt], NYI + " = (/)"), "w0 e. %s" % D2: L2(w0D, "w0 e. %s" % D2), "%s e. %s" % (IA, fJ): iaF,
                 QQt(TGI): qq, RTt(TGI): rt, HVt(TGI): hv, tinst(KZVX_C, mz): zvx, "%s = %s" % (JQL, QUI): jq}
        LTk = LTI.split(" /\\ ")[1]
        facts[LTk] = c2.st("simp2d", [kt], LTk)
        facts[WSH] = L2(wsh, WSH)
        return kasm.apply(p, c2, "kihtrwp", HI, tinst(KIHTR_C, mi), facts)
    ral_intro(p, c, "r", "h0", "G", IHb, pr)
    p.done()


if __name__ == "__main__":
    gen_krihallw()
    open("k106r.msrc", "w").write("\n".join(kh.L) + "\n")
