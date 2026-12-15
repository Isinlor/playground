#!/usr/bin/env python3
"""v2 copy of Step 4d (k79, tenth part): krihallw, the induction hypotheses' values of a
rule in v1 agree at the restored constant values on a rule valuation
` w0 ` and at the auxiliary model on the converted valuation: for every
recursive field ` ( A +o r ) ` , ` kihtrw ` with ` kfldtg ` (no binders, the
target ` TGK ` named by the field's constant), the former family ` FAM ` at
the target (krecty's facts, the restored recursor's value, no indices),
` kzvx ` with ` kfldv ` (the field's typing at ` V ` , ` kict ` ) and
` kfldjqw ` with ` km0v ` at both sides.  Writes k96p.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from karith import Arith
from k13b import KPS, up, rw, eq_sub
from k13c import rsp_at, ral_intro
from k16a import DM, BD
from k24a import KXT
from k63a import D1, D2, D3
from k72a import NFM, NS
from k96f import NLr, CNV
from k41h import NF, Mm, Pp, Fs
from k41e import Qq
from k44b import LFJ, USp
from k44i import IHT
from k96a import KRECTY_H, KCUR, B0
from k96g import KCNVVAL_H
from k79a import TG0, M0
from k79b import KZVX_H, KZVX_C
from k96l import KCNVD2_C
from k96n import KIHTR_H, KIHTR_C
from k79f import KFLDTG_H, KFLDTG_C
from k79g import KFLDV_H, KFLDV_C, SGs
from k96o import KFLDJQ_H, KFLDJQ_C
from k79i import KM0V_H, KM0V_C
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
CN = CNV("w0")
MF = lambda t: {"E": t, "G": "( ( U ` ( R ` %s ) ) ` s )" % t, "L": "( L' ` %s )" % t}
KRt = lambda t: tinst(KRECTY_H, MF(t))
HVt = lambda t: "( ( V ` ( R ` %s ) ) ` s ) = %s" % (t, tinst(KCUR, MF(t)))
QQt = lambda t: "%s = (/)" % tinst(Qq, {"E": t})
RTt = lambda t: "( R ` %s ) e. _om" % t
FAMb = lambda t: "( %s /\\ ( %s /\\ %s /\\ %s ) )" % (tstr(KRt(t)), HVt(t), QQt(t), RTt(t))
FAM = "A. t1 e. dom ( 1st ` D ) %s" % FAMb("t1")
DMAGb = lambda t: "A. k e. %s %s = %s" % (NFM, DM("E", "k"), DM("( D KMrt %s )" % t, "k"))
DMAGF = "A. t1 e. dom ( 1st ` D ) %s" % DMAGb("t1")
TGKe = lambda e: "( KTg ` <. D , ( B ` %s ) >. )" % e
CSTe = lambda e: "<. 2o , <. ( B ` %s ) , %s >. >." % (e, USp)
IAe = lambda e: "( A +o %s )" % e
FTe = lambda e: "( %s = %s /\\ %s = %s /\\ ( B ` %s ) e. _om )" % (DM(LFJ, IAe(e)), CSTe(e), DM("E", "( %s +o %s )" % (NFM, IAe(e))), CSTe(e), e)
XNe = lambda e: "( %s e. X <-> -. %s e. N )" % (IAe(e), TGKe(e))
VSe = lambda e, X: "( ( ( %s ` ( B ` %s ) ) ` S ) i^i LW )" % (X, e)
LLe = lambda e: "( -. %s e. N -> A. y' e. %s ( ( L' ` %s ) ` y' ) e. %s )" % (TGKe(e), VSe(e, "V"), TGKe(e), VSe(e, "U"))
BNe = lambda e: "( B ` %s ) = ( 1st ` ( ( 1st ` D ) ` %s ) )" % (e, TGKe(e))
TDe = lambda e: "%s e. dom ( 1st ` D )" % TGKe(e)
PFb = lambda e: "( %s /\\ ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (FTe(e), XNe(e), LLe(e), BNe(e), TDe(e))
PFH = "A. e e. G %s" % PFb("e")
XTw = KXT("E", NLr, "s", B0, "V")
KIHALL_H = ((("s e. %s" % D1, "S = %s" % SGs, "U e. %s" % D3), ("V e. %s" % D3, om(NF), om(Mm)), (om(fJ), om(Pp), "%s = (/)" % Pp)),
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
    p = P("krihallw", "v2: the induction hypotheses' values of a rule agree at the restored constant values on a rule valuation and at the auxiliary model on the converted valuation.")
    c = Ctx(p, KIHALL_H)
    g = c.get
    sS, sE, uD, vD, nfO, mmO, fO = g("s e. %s" % D1), g("S = %s" % SGs), g("U e. %s" % D3), g("V e. %s" % D3), g(om(NF)), g(om(Mm)), g(om(fJ))
    aO, gO, agF, eK, kpE, wX = g("A e. _om"), g("G e. _om"), g("( A +o G ) = %s" % fJ), g("E e. KEx"), g(KPS("E", NLr)), g("w0 e. %s" % XTw)
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO, nfmO = A.mem(NLr), A.mem(NFM)
    b0D = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (B0, D2))], "%s e. %s" % (B0, D2))
    CTX = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, B0, D2, D3)
    EK3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPS("E", NLr))
    SHR = "( w0 e. %s /\\ A. v e. _om ( w0 ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NLr, B0)
    shr = c.st("syl21anc", [c.st("3jca", [sS, b0D, vD], CTX), c.st("3jca", [eK, nlO, kpE], EK3), wX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ w0 e. %s ) -> %s )" % (CTX, EK3, XTw, SHR))], SHR)
    w0D = c.st("simpld", [shr], "w0 e. %s" % D2)
    cnD = kasm.apply(p, c, "kcnvd2w", KCNVVAL_H, KCNVD2_C, {"w0 e. %s" % D2: w0D})
    PFw = "( w e. _om |-> ( w0 ` ( %s +o w ) ) )" % fJ
    pfwD = c.st("syl2anc", [w0D, fO, p.st("kshncl", [], "( ( w0 e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, PFw, D2))], "%s e. %s" % (PFw, D2))
    usV = p.st("ifex", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , i' >. ) e. _V"), p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , suc i' >. ) e. _V")], "%s e. _V" % USp)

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
        dmL = c2.st("simp1d", [ft], "%s = %s" % (DM(LFJ, IA), CSTe("h0")))
        dmE = c2.st("simp2d", [ft], "%s = %s" % (DM("E", "( %s +o %s )" % (NFM, IA)), CSTe("h0")))
        bO = c2.st("simp3d", [ft], "( B ` h0 ) e. _om")
        xn, ll = c2.st("simpld", [xl], XNe("h0")), c2.st("simprd", [xl], LLe("h0"))
        bn, td = c2.st("simpld", [bt], BNe("h0")), c2.st("simprd", [bt], TDe("h0"))
        TGK = TGKe("h0")
        mt = {"I": IA, "K": "h0"}
        kt = kasm.apply(p, c2, "kfldtg", tinst(KFLDTG_H, mt), tinst(KFLDTG_C, mt), {"%s = %s" % (DM(LFJ, IA), CSTe("h0")): dmL, "( B ` h0 ) e. _om": bO, "%s e. %s" % (IA, fJ): iaF})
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
        kfv = kasm.apply(p, c2, "kfldv", tinst(KFLDV_H, mv), tinst(KFLDV_C, mv), {"%s = %s" % (DM("E", "( %s +o %s )" % (NFM, IA)), CSTe("h0")): dmE, "%s e. %s" % (IA, fJ): iaF})
        M0A = tinst(M0, {"E": IA})
        PVI = KIw(M0A, "w0", "V")
        KRl = leaves(KRt(TGI))
        DMN = [l for l in KRl if l.startswith("( 1st ` ( 2nd ` ( ( KBd ` ( D KMrt %s ) ) ` %s ) ) ) = <. 2o" % (TGI, NFM))]
        assert len(DMN) == 1
        dmn = extract(c2, kri, KRt(TGI), DMN[0])
        NM = "( 1st ` ( ( 1st ` D ) ` %s ) )" % TGI
        CNM = "<. 2o , <. %s , %s >. >." % (NM, USp)
        assert DMN[0] == "%s = %s" % (DM("( D KMrt %s )" % TGI, NFM), CNM)
        TY = KIw(DM("( D KMrt %s )" % TGI, NFM), PFw, "V")
        t1, T1 = eq_sub(p, c2, dmn, DM("( D KMrt %s )" % TGI, NFM), CNM, TY)
        S3 = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, PFw, D2, D3)
        VS0 = "( ( V ` %s ) ` %s )" % (NM, SGs)
        kc = c2.st("syl", [c2.st("3jca", [L2(sS, "s e. %s" % D1), L2(pfwD, "%s e. %s" % (PFw, D2)), L2(vD, "V e. %s" % D3)], S3),
                           p.st("kict", [p.st("fvex", [], "%s e. _V" % NM), usV], "( %s -> %s = %s )" % (S3, T1, VS0))], "%s = %s" % (T1, VS0))
        sv, SV = eq_sub(p, c2, c2.st("eqcomd", [c2.get("S = %s" % SGs)], "%s = S" % SGs), SGs, "S", VS0)
        bn2, BN2 = rw(p, c2, bn, BNe("h0"), c2.st("eqcomd", [tge], "%s = %s" % (TGK, TGI)), TGK, TGI)
        nm, NMB = eq_sub(p, c2, c2.st("eqcomd", [bn2], "%s = ( B ` h0 )" % NM), NM, "( B ` h0 )", SV)
        tyv = c2.st("eqtrd", [c2.st("3eqtrd", [t1, kc, sv], "%s = %s" % (TY, SV)), nm], "%s = %s" % (TY, NMB))
        assert "( %s i^i LW )" % NMB == VSe("h0", "V")
        pvT = c2.st("eleqtrrd", [kfv, c2.st("ineq1d", [tyv], "( %s i^i LW ) = ( %s i^i LW )" % (TY, NMB))], "%s e. ( %s i^i LW )" % (PVI, TY))
        # the argument valuation is reached ( kzvx )
        RTs = "( D KMrt %s )" % TGI
        mz = {"E": "E", "H": RTs, "N": NFM, "K": fJ, "W": "w0", "M": PVI, "S": "s", "R": B0, "T": "V"}
        Z1l = [l for l in KRl if l.startswith("( ( D KMrt %s ) e. KEx /\\ " % TGI)]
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
        jq0 = kasm.apply(p, c2, "kfldjqw", tinst(KFLDJQ_H, mj), tinst(KFLDJQ_C, mj), {"w0 e. %s" % D2: L2(w0D, "w0 e. %s" % D2), "h0 e. _om": hO, "%s e. %s" % (IA, fJ): iaF, XNe("h0"): xn,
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
        return kasm.apply(p, c2, "kihtrw", HI, tinst(KIHTR_C, mi), facts)
    ral_intro(p, c, "r", "h0", "G", IHb, pr)
    p.done()


if __name__ == "__main__":
    gen_krihallw()
    open("k96p.msrc", "w").write("\n".join(kh.L) + "\n")
