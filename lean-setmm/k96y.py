#!/usr/bin/env python3
"""v2 copy of Step 4d (k79, twenty-first part): kriow, the per-valuation step of the
restored iota rule ` J ` : at a rule valuation ` w0 ` reached through the
rule telescope ` E ` at the restored constant values ` V ` , the left side
and the right side have the same value, which lies in the type's value,
given that the rule holds at the auxiliary model ` U ` at every valuation
reached through ` E ` there ( ` UALL ` , Step 4c's ` kmiov ` ).  The rule
valuation converts to one at ` U ` ( ` krcnvw ` ); the left side
( ` krlhsw ` ), the right side ( ` krrhsw ` ) and the type ( ` ktytrw ` , its
` HMO ` by ` kcnvmotw ` , ` HJO ` from the owner's former facts ) transfer
back.  Writes k96y.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from karith import Arith
from k13b import KPS, eq_sub, rw
from k13c import rsp_at
from k16a import BD
from k24a import KXT
from k63a import D1, D2, D3
from k72a import NFM
from k95a import MCV, AX
from k41h import NF, Mm, Pp, Fs
from k44b import OJ, QJ as QO
import k44t
from k44i import XRm
from k96a import B0, HJ
from k96f import KRCNV_H, KRCNV_C, NLr, CNV
from k96g import KCNVVAL_H
from k96i import KTYTR_H, KTYTR_C
from k96l import KCNVD2_C
from k96p import FAM, FAMb, KRt, HVt, QQt, RTt, MF, extract
from k96q import KRLHS_H, KRLHS_C, HMAJ, HJQ, PVJ, QUJ
from k96w import KRRHS_H, KRRHS_C, XTU
from k96x import KCNVMOT_H, KCNVMOT_C
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
CN = CNV("w0")
LBr, YBr, CODm, MAJm, FMm, KSB = k44t.LBr, k44t.YBr, k44t.CODt, k44t.MAJt, k44t.FMm, k44t.KSB
KIw = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
XTw = KXT("E", NLr, "s", B0, "V")
UVb = lambda r: "( %s = %s /\\ %s e. %s )" % (KIw(LBr, r, "U"), KIw(XRm, r, "U"), KIw(LBr, r, "U"), KIw(YBr, r, "U"))
UALL = "A. r e. %s %s" % (XTU, UVb("r"))
G2 = KRRHS_H[2]
CNX = "%s e. %s" % (CN, XTU)
assert G2[0][0][2] == CNX
OJD = "%s e. dom ( 1st ` D )" % OJ
G2i = (((G2[0][0][0], G2[0][0][1], OJD), G2[0][1], G2[0][2]), G2[1])
KRIO_H = (KRRHS_H[0], KRRHS_H[1], (G2i, (("%s e. KEx" % CODm, "%s e. KEx" % MAJm), (HMAJ, HJQ), UALL)))
KRIO_C = "( %s = %s /\\ %s e. %s )" % (KIw(LBr, "w0", "V"), KIw(XRm, "w0", "V"), KIw(LBr, "w0", "V"), KIw(YBr, "w0", "V"))
assert tinst(KRCNV_C, {"R": "G"}) == CNX
assert NF == "dom ( 1st ` D )"
assert "r" not in set(CN.split()) | set(XTU.split()) | set(LBr.split()) | set(XRm.split()) | set(YBr.split())


def gen_kriow():
    p = P("kriow", "v2: at a rule valuation at the restored constant values the left side and the right side of a rule have the same value, which lies in the type's value.")
    c = Ctx(p, KRIO_H)
    g = c.get
    sS, vD, nfO, mmO, fO = g("s e. %s" % D1), g("V e. %s" % D3), g(om(NF)), g(om(Mm)), g(om(fJ))
    eK, kpE, wX, oj = g("E e. KEx"), g(KPS("E", NLr)), g("w0 e. %s" % XTw), g(OJD)
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO = A.mem(NLr)
    b0D = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (B0, D2))], "%s e. %s" % (B0, D2))
    CTXV = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, B0, D2, D3)
    EK3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPS("E", NLr))
    SHR = "( w0 e. %s /\\ A. v e. _om ( w0 ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NLr, B0)
    shr = c.st("syl21anc", [c.st("3jca", [sS, b0D, vD], CTXV), c.st("3jca", [eK, nlO, kpE], EK3), wX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ w0 e. %s ) -> %s )" % (CTXV, EK3, XTw, SHR))], SHR)
    w0D = c.st("simpld", [shr], "w0 e. %s" % D2)
    # the converted valuation and the rule at U there
    cnX = kasm.apply(p, c, "krcnvw", tinst(KRCNV_H, {"R": "G"}), CNX, {})
    uv = rsp_at(p, c, "r", CN, XTU, UVb, g(UALL), cnX)
    uv1 = c.st("simpld", [uv], "%s = %s" % (KIw(LBr, CN, "U"), KIw(XRm, CN, "U")))
    uv2 = c.st("simprd", [uv], "%s e. %s" % (KIw(LBr, CN, "U"), KIw(YBr, CN, "U")))
    # the left side and the right side transfer
    lhs = kasm.apply(p, c, "krlhsw", KRLHS_H, KRLHS_C, {})
    rhs = kasm.apply(p, c, "krrhsw", KRRHS_H, KRRHS_C, {CNX: cnX})
    assert KRLHS_C == "%s = %s" % (KIw(LBr, "w0", "V"), KIw(LBr, CN, "U")) and KRRHS_C == "%s = %s" % (KIw(XRm, "w0", "V"), KIw(XRm, CN, "U"))
    kv1 = c.st("eqtr4d", [c.st("eqtrd", [lhs, uv1], "%s = %s" % (KIw(LBr, "w0", "V"), KIw(XRm, CN, "U"))), rhs], "%s = %s" % (KIw(LBr, "w0", "V"), KIw(XRm, "w0", "V")))
    # the type transfers ( ktytr )
    fam = rsp_at(p, c, "t1", OJ, NF, FAMb, g(FAM), oj)
    kri = c.st("simpld", [fam], tstr(KRt(OJ)))
    rst = c.st("simprd", [fam], "( %s /\\ %s /\\ %s )" % (HVt(OJ), QQt(OJ), RTt(OJ)))
    qq = c.st("simp2d", [rst], QQt(OJ))
    assert QQt(OJ) == "%s = (/)" % QO
    cnD = kasm.apply(p, c, "kcnvd2w", KCNVVAL_H, KCNVD2_C, {"w0 e. %s" % D2: w0D})
    # HMO: the owner's motive converts by MCV
    kcm = kasm.apply(p, c, "kcnvmotw", tinst(KCNVMOT_H, {"I": OJ}), tinst(KCNVMOT_C, {"I": OJ}), {"%s e. %s" % (OJ, NF): oj})
    KO = "( KSb ` <. %s , suc %s >. )" % (NLr, OJ)
    assert KSB == "( KSb ` <. %s , suc %s >. )" % (NF, OJ) and FMm == "( ( %s +o %s ) +o %s )" % (fJ, Mm, KSB)
    kr = c.st("syl2anc", [nfO, oj, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (NF, OJ, NF, KSB, NF, NF, KSB, OJ))],
              "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (KSB, NF, NF, KSB, OJ))
    ksO = c.st("syl2anc", [c.st("simpld", [kr], "%s e. %s" % (KSB, NF)), nfO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KSB, NF, NF, KSB))], om(KSB))
    ojO = c.st("syl2anc", [oj, nfO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (OJ, NF, NF, OJ))], om(OJ))
    inv = c.st("syl2anc", [nfO, oj, p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( suc %s +o %s ) = %s )" % (NF, OJ, NF, OJ, KSB, NF))], "( suc %s +o %s ) = %s" % (OJ, KSB, NF))
    A2 = Arith(p, c, {OJ: ojO, KSB: ksO, Mm: mmO, fJ: fO})
    SK = "( ( ( suc %s +o %s ) +o %s ) +o %s )" % (OJ, KSB, Mm, fJ)
    SF = "( suc %s +o %s )" % (OJ, FMm)
    assert NLr == "( ( %s +o %s ) +o %s )" % (NF, Mm, fJ)
    n1 = c.st("oveq1d", [c.st("oveq1d", [c.st("eqcomd", [inv], "%s = ( suc %s +o %s )" % (NF, OJ, KSB))], "( %s +o %s ) = ( ( suc %s +o %s ) +o %s )" % (NF, Mm, OJ, KSB, Mm))], "%s = %s" % (NLr, SK))
    n2 = c.st("eqtrd", [n1, A2.eq(SK, SF)], "%s = %s" % (NLr, SF))
    k1, K1 = eq_sub(p, c, n2, NLr, SF, KO)
    k2 = c.st("syl2anc", [A2.mem("suc %s" % OJ), A2.mem(FMm), p.st("ksbadd", [], "( ( suc %s e. _om /\\ %s e. _om ) -> %s = %s )" % (OJ, FMm, K1, FMm))], "%s = %s" % (K1, FMm))
    kof = c.st("eqtrd", [k1, k2], "%s = %s" % (KO, FMm))
    KCM = tinst(KCNVMOT_C, {"I": OJ})
    assert KCM == "( %s ` %s ) = %s" % (CN, KO, MCV(OJ, "( w0 ` %s )" % KO))
    hmo, HMOs = rw(p, c, kcm, KCM, kof, KO, FMm)
    # HMJ, HJO
    MV, MU = KIw(MAJm, "w0", "V"), KIw(MAJm, CN, "U")
    assert PVJ == MV and QUJ == MU
    JCV = "if ( %s e. N , %s , ( ( L' ` %s ) ` %s ) )" % (OJ, MV, OJ, MV)
    assert HJQ == "%s = %s" % (JCV, MU)
    hmj = c.st("eqcomd", [g(HJQ)], "%s = %s" % (MU, JCV))
    HJm = tinst(HJ, MF(OJ))
    hjm = extract(c, kri, KRt(OJ), HJm)
    AV, AU = AX("V", OJ), AX("U", OJ)
    LOY = lambda y: "( ( L' ` %s ) ` %s )" % (OJ, y)
    PHI = lambda y: "( %s e. %s /\\ %s = %s )" % (LOY(y), AU, KTW(LOY(y)), y)
    assert HJm == "( -. %s e. N -> A. y' e. %s %s )" % (OJ, AV, PHI("y'"))
    assert HMAJ == "%s e. %s" % (MV, AV)
    r1 = p.st("rspcv", [p.st("!cong", [], "( y' = %s -> ( %s <-> %s ) )" % (MV, PHI("y'"), PHI(MV)))], "( %s e. %s -> ( A. y' e. %s %s -> %s ) )" % (MV, AV, AV, PHI("y'"), PHI(MV)))
    r2 = c.st("syl", [g(HMAJ), r1], "( A. y' e. %s %s -> %s )" % (AV, PHI("y'"), PHI(MV)))
    hjo = c.st("syld", [hjm, r2], "( -. %s e. N -> %s )" % (OJ, PHI(MV)))
    mT = {"W": "w0", "W'": CN}
    HT, CT_ = tinst(KTYTR_H, mT), tinst(KTYTR_C, mT)
    LT = leaves(HT)
    assert CT_ == "%s = %s" % (KIw(YBr, "w0", "V"), KIw(YBr, CN, "U"))
    assert HMOs in LT and "%s = %s" % (MU, JCV) in LT and "( -. %s e. N -> %s )" % (OJ, PHI(MV)) in LT
    ty = kasm.apply(p, c, "ktytrw", HT, CT_, {"w0 e. %s" % D2: w0D, "%s e. %s" % (CN, D2): cnD, QQt(OJ): qq, om(FMm): A2.mem(FMm), HMOs: hmo,
                                            "%s = %s" % (MU, JCV): hmj, "( -. %s e. N -> %s )" % (OJ, PHI(MV)): hjo})
    kv2 = c.st("eleqtrrd", [c.st("eqeltrd", [lhs, uv2], "%s e. %s" % (KIw(LBr, "w0", "V"), KIw(YBr, CN, "U"))), ty], "%s e. %s" % (KIw(LBr, "w0", "V"), KIw(YBr, "w0", "V")))
    c.st("jca", [kv1, kv2], KRIO_C)
    p.done()


if __name__ == "__main__":
    gen_kriow()
    open("k96y.msrc", "w").write("\n".join(kh.L) + "\n")
