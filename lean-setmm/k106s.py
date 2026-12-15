#!/usr/bin/env python3
"""v3 copy of k96q: krlhswp, the left side of rule ` J ` (k44t's ` LBr ` ,
the recursor of the owner ` OJ ` applied to the parameters, motives, minor
premises and the major premise ` MAJm ` ) takes at the restored constant
values on a rule valuation ` w0 ` the value it takes at the auxiliary model
on the converted valuation: ` klhstrwp ` at ` OJ ` with the former family
` FAM ` at ` OJ ` and ` kzvx ` (the major premise's type is the owner's value
applied to ` Z ` : ` kfapz ` ), given the major premise's typing at ` V `
( ` HMAJ ` ) and its conversion ( ` HJQ ` ).  Writes k106s.msrc."""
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
from k44b import OJ, USp
import k44t
from k105b import SGs, AX, AXA, SH
from k105e import B0, KFAPZ_H, KFAPZ_C
from k79b import KZVX_H, KZVX_C
from k106a import KB
from k106n import KLHSTR_H, KLHSTR_C, E1
from k106r import FAM, FAMb, KRt, HVt, QQt, RTt, DMAGF, DMAGb, RT1t, extract
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
CN = CNV("w0")
CODm, MAJm, LBr = k44t.CODt, k44t.MAJt, k44t.LBr
RO = "( R ` %s )" % OJ
KIw = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
PVJ, QUJ = KIw(MAJm, "w0", "V"), KIw(MAJm, CN, "U")
NMJ = "( 1st ` ( ( 1st ` D ) ` %s ) )" % OJ
HMAJ = "%s e. %s" % (PVJ, AX("V", OJ))
assert AX("V", OJ) == "( ( KAw ` <. ( ( V ` %s ) ` S ) , <. %s , Z >. >. ) i^i LW )" % (NMJ, Pp)
HJQ = "if ( %s e. N , %s , ( ( L' ` %s ) ` %s ) ) = %s" % (OJ, PVJ, OJ, PVJ, QUJ)
XTw = KXT("E", NLr, "s", B0, "V")
KRLHS_H = ((("s e. %s" % D1, "S = %s" % SGs, "U e. %s" % D3), ("V e. %s" % D3, om(NF), om(Mm)), (om(fJ), om(Pp), "%s e. %s" % (B0, D2))),
           (("E e. KEx", "%s e. KEx" % BD("E", NFM), KPS("E", NLr)), ("w0 e. %s" % XTw, FAM, DMAGF), ("%s e. dom ( 1st ` D )" % OJ, "%s e. KEx" % CODm, "%s e. KEx" % MAJm)),
           (HMAJ, HJQ))
KRLHS_C = "%s = %s" % (KIw(LBr, "w0", "V"), KIw(LBr, CN, "U"))


def gen_krlhsw():
    p = P("krlhswp", "v3: the left side of a rule takes at the restored constant values on a rule valuation the value it takes at the auxiliary model on the converted valuation.")
    c = Ctx(p, KRLHS_H)
    g = c.get
    sS, uD, vD, nfO, mmO, fO = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3), g(om(NF)), g(om(Mm)), g(om(fJ))
    eK, kpE, wX, oj = g("E e. KEx"), g(KPS("E", NLr)), g("w0 e. %s" % XTw), g("%s e. dom ( 1st ` D )" % OJ)
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO, nfmO = A.mem(NLr), A.mem(NFM)
    b0D = g("%s e. %s" % (B0, D2))
    CTX = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, B0, D2, D3)
    EK3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPS("E", NLr))
    SHR = "( w0 e. %s /\\ A. v e. _om ( w0 ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NLr, B0)
    shr = c.st("syl21anc", [c.st("3jca", [sS, b0D, vD], CTX), c.st("3jca", [eK, nlO, kpE], EK3), wX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ w0 e. %s ) -> %s )" % (CTX, EK3, XTw, SHR))], SHR)
    w0D = c.st("simpld", [shr], "w0 e. %s" % D2)
    PFw = "( w e. _om |-> ( w0 ` ( %s +o w ) ) )" % fJ
    pfwD = c.st("syl2anc", [w0D, fO, p.st("kshncl", [], "( ( w0 e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, PFw, D2))], "%s e. %s" % (PFw, D2))
    WSHv = "A. v e. _om ( w0 ` ( %s +o v ) ) = ( %s ` v )" % (NLr, B0)
    WSH = "A. w e. _om ( w0 ` ( %s +o w ) ) = ( %s ` w )" % (NLr, B0)
    wsh = c.st("sylib", [c.st("simprd", [shr], WSHv), p.st("cbvralvw", [p.st("!cong", [], "( v = w -> ( ( w0 ` ( %s +o v ) ) = ( %s ` v ) <-> ( w0 ` ( %s +o w ) ) = ( %s ` w ) ) )" % (NLr, B0, NLr, B0))],
                                                          "( %s <-> %s )" % (WSHv, WSH))], WSH)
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
    fam = rsp_at(p, c, "t1", OJ, "dom ( 1st ` D )", FAMb, g(FAM), oj)
    kri = c.st("simpld", [fam], tstr(KRt(OJ)))
    rst = c.st("simprd", [fam], "( %s /\\ %s /\\ %s )" % (HVt(OJ), QQt(OJ), RTt(OJ)))
    hv, qq, rt = c.st("simp1d", [rst], HVt(OJ)), c.st("simp2d", [rst], QQt(OJ)), c.st("simp3d", [rst], RTt(OJ))
    dg = rsp_at(p, c, "t1", OJ, "dom ( 1st ` D )", DMAGb, g(DMAGF), oj)
    KRl = leaves(KRt(OJ))
    CNM = "<. 2o , <. %s , %s >. >." % (NMJ, USp)
    RTs = RT1t(OJ)
    KBM = KB(CNM, Pp, NFM)
    DMN = "%s = %s" % (DM(RTs, NFM), KBM)
    assert DMN in KRl, DMN[:300]
    dmn = extract(c, kri, KRt(OJ), DMN)
    TY = KIw(DM(RTs, NFM), PFw, "V")
    t1, T1 = eq_sub(p, c, dmn, DM(RTs, NFM), KBM, TY)
    INMl = [l for l in KRl if l.startswith("A. e e. dom ( 1st ` D ) ( 1st ` ( ( 1st ` D ) ` e ) ) e. _om")]
    assert len(INMl) == 1
    nmO = rsp_at(p, c, "e", OJ, "dom ( 1st ` D )", lambda e: "( 1st ` ( ( 1st ` D ) ` %s ) ) e. _om" % e, extract(c, kri, KRt(OJ), INMl[0]), oj)
    mfz = {"C": OJ, "R": PFv, "X": "V", "K": NFM}
    Hz, Cz = tinst(KFAPZ_H, mfz), tinst(KFAPZ_C, mfz)
    t1v, T1V = eq_sub(p, c, cbm, PFw, PFv, T1)
    assert Cz == "%s = %s" % (T1V, AXA("V", OJ)), Cz[:300]
    tyv = c.st("eqtrd", [t1v, kasm.apply(p, c, "kfapz", Hz, Cz, {"%s e. _om" % NMJ: nmO, "%s e. %s" % (PFv, D2): pfvD, om(NFM): nfmO, PSH: psh})], "%s = %s" % (T1, AXA("V", OJ)))
    tyv2 = c.st("eqtrd", [t1, tyv], "%s = %s" % (TY, AXA("V", OJ)))
    pvT = c.st("eleqtrrd", [g(HMAJ), c.st("ineq1d", [tyv2], "( %s i^i LW ) = %s" % (TY, AX("V", OJ)))], "%s e. ( %s i^i LW )" % (PVJ, TY))
    Z1l = [l for l in KRl if l.startswith("( %s e. KEx /\\ " % RTs)]
    assert len(Z1l) == 1
    z1 = extract(c, kri, KRt(OJ), Z1l[0])
    mz = {"E": "E", "H": RTs, "N": NFM, "K": fJ, "W": "w0", "M": PVJ, "S": "s", "R": B0, "T": "V"}
    zf = {"%s e. %s" % (B0, D2): b0D, "%s e. _om" % NFM: nfmO, "%s e. KEx" % RTs: c.st("simpld", [z1], "%s e. KEx" % RTs), KPS(RTs, NS): c.st("simprd", [z1], KPS(RTs, NS)),
          DMAGb(OJ): dg, "%s e. ( %s i^i LW )" % (PVJ, TY): pvT}
    zvx = kasm.apply(p, c, "kzvx", tinst(KZVX_H, mz), tinst(KZVX_C, mz), zf)
    GU = AW("( ( U ` %s ) ` s )" % RO, Pp, "Z")
    MKL = {"E": OJ, "R": RO, "C": CODm, "O": MAJm, "G": GU, "L": "( L' ` %s )" % OJ}
    HL = tinst(KLHSTR_H, MKL)
    assert tstr(HL[0]) == tstr(KRt(OJ))
    assert tinst(E1[1], MKL) == "%s = %s" % (GU, GU)
    facts = {tstr(HL[0]): kri, tinst(E1[1], MKL): c.st("eqidd", [], "%s = %s" % (GU, GU)), HVt(OJ): hv, QQt(OJ): qq, RTt(OJ): rt, "w0 e. %s" % D2: w0D,
             tinst(KZVX_C, mz): zvx, WSH: wsh}
    LC = tinst(KLHSTR_C, MKL)
    assert LC == KRLHS_C, (LC[:300], KRLHS_C[:300])
    kasm.apply(p, c, "klhstrwp", HL, LC, facts)
    p.done()


if __name__ == "__main__":
    gen_krlhsw()
    open("k106s.msrc", "w").write("\n".join(kh.L) + "\n")
