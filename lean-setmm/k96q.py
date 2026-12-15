#!/usr/bin/env python3
"""v2 copy of Step 4d (k79, eleventh part): krlhsw, the left side of rule ` J ` (k44t's
` LBr ` , the recursor of the owner ` OJ ` applied to the motives, minor
premises and the major premise ` MAJm ` ) takes at the restored constant
values on a rule valuation ` w0 ` the value it takes at the auxiliary model
on the converted valuation: ` klhstrw ` at ` OJ ` with the former family
` FAM ` at ` OJ ` and ` kzvx ` , given the major premise's typing at ` V `
( ` HMAJ ` ) and its conversion ( ` HJQ ` ), facts about the original
constructor's value.  Writes k96q.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from karith import Arith
from k13b import KPS, up, rw, eq_sub
from k13c import rsp_at
from k16a import DM, BD
from k24a import KXT
from k63a import D1, D2, D3
from k72a import NFM, NS
from k96f import NLr, CNV
from k41h import NF, Mm, Pp, Fs
from k44b import OJ, USp
import k44t
from k96a import B0
from k96g import KCNVVAL_H
from k79b import KZVX_H, KZVX_C
from k96m import KLHSTR_H, KLHSTR_C
from k79g import SGs
from k96p import FAM, FAMb, KRt, HVt, QQt, RTt, DMAGF, DMAGb, extract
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
HMAJ = "%s e. ( ( ( V ` %s ) ` S ) i^i LW )" % (PVJ, NMJ)
HJQ = "if ( %s e. N , %s , ( ( L' ` %s ) ` %s ) ) = %s" % (OJ, PVJ, OJ, PVJ, QUJ)
XTw = KXT("E", NLr, "s", B0, "V")
KRLHS_H = ((("s e. %s" % D1, "S = %s" % SGs, "U e. %s" % D3), ("V e. %s" % D3, om(NF), om(Mm)), (om(fJ), om(Pp), "%s = (/)" % Pp)),
           (("E e. KEx", "%s e. KEx" % BD("E", NFM), KPS("E", NLr)), ("w0 e. %s" % XTw, FAM, DMAGF), ("%s e. dom ( 1st ` D )" % OJ, "%s e. KEx" % CODm, "%s e. KEx" % MAJm)),
           (HMAJ, HJQ))
KRLHS_C = "%s = %s" % (KIw(LBr, "w0", "V"), KIw(LBr, CN, "U"))


def gen_krlhsw():
    p = P("krlhsw", "The left side of a rule takes at the restored constant values on a rule valuation the value it takes at the auxiliary model on the converted valuation.")
    c = Ctx(p, KRLHS_H)
    g = c.get
    sS, uD, vD, nfO, mmO, fO = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3), g(om(NF)), g(om(Mm)), g(om(fJ))
    eK, kpE, wX, oj = g("E e. KEx"), g(KPS("E", NLr)), g("w0 e. %s" % XTw), g("%s e. dom ( 1st ` D )" % OJ)
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO, nfmO = A.mem(NLr), A.mem(NFM)
    b0D = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (B0, D2))], "%s e. %s" % (B0, D2))
    CTX = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, B0, D2, D3)
    EK3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPS("E", NLr))
    SHR = "( w0 e. %s /\\ A. v e. _om ( w0 ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NLr, B0)
    shr = c.st("syl21anc", [c.st("3jca", [sS, b0D, vD], CTX), c.st("3jca", [eK, nlO, kpE], EK3), wX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ w0 e. %s ) -> %s )" % (CTX, EK3, XTw, SHR))], SHR)
    w0D = c.st("simpld", [shr], "w0 e. %s" % D2)
    PFw = "( w e. _om |-> ( w0 ` ( %s +o w ) ) )" % fJ
    pfwD = c.st("syl2anc", [w0D, fO, p.st("kshncl", [], "( ( w0 e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, PFw, D2))], "%s e. %s" % (PFw, D2))
    usV = p.st("ifex", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , i' >. ) e. _V"), p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , suc i' >. ) e. _V")], "%s e. _V" % USp)
    fam = rsp_at(p, c, "t1", OJ, "dom ( 1st ` D )", FAMb, g(FAM), oj)
    kri = c.st("simpld", [fam], tstr(KRt(OJ)))
    rst = c.st("simprd", [fam], "( %s /\\ %s /\\ %s )" % (HVt(OJ), QQt(OJ), RTt(OJ)))
    hv, qq, rt = c.st("simp1d", [rst], HVt(OJ)), c.st("simp2d", [rst], QQt(OJ)), c.st("simp3d", [rst], RTt(OJ))
    dg = rsp_at(p, c, "t1", OJ, "dom ( 1st ` D )", DMAGb, g(DMAGF), oj)
    KRl = leaves(KRt(OJ))
    CNM = "<. 2o , <. %s , %s >. >." % (NMJ, USp)
    RTs = "( D KMrt %s )" % OJ
    DMN = "%s = %s" % (DM(RTs, NFM), CNM)
    assert DMN in KRl
    dmn = extract(c, kri, KRt(OJ), DMN)
    TY = KIw(DM(RTs, NFM), PFw, "V")
    t1, T1 = eq_sub(p, c, dmn, DM(RTs, NFM), CNM, TY)
    S3 = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, PFw, D2, D3)
    VS0 = "( ( V ` %s ) ` %s )" % (NMJ, SGs)
    kc = c.st("syl", [c.st("3jca", [sS, pfwD, vD], S3), p.st("kict", [p.st("fvex", [], "%s e. _V" % NMJ), usV], "( %s -> %s = %s )" % (S3, T1, VS0))], "%s = %s" % (T1, VS0))
    sv, SV = eq_sub(p, c, c.st("eqcomd", [g("S = %s" % SGs)], "%s = S" % SGs), SGs, "S", VS0)
    tyv = c.st("3eqtrd", [t1, kc, sv], "%s = %s" % (TY, SV))
    pvT = c.st("eleqtrrd", [g(HMAJ), c.st("ineq1d", [tyv], "( %s i^i LW ) = ( %s i^i LW )" % (TY, SV))], "%s e. ( %s i^i LW )" % (PVJ, TY))
    Z1l = [l for l in KRl if l.startswith("( %s e. KEx /\\ " % RTs)]
    assert len(Z1l) == 1
    z1 = extract(c, kri, KRt(OJ), Z1l[0])
    mz = {"E": "E", "H": RTs, "N": NFM, "K": fJ, "W": "w0", "M": PVJ, "S": "s", "R": B0, "T": "V"}
    zf = {"%s e. %s" % (B0, D2): b0D, "%s e. _om" % NFM: nfmO, "%s e. KEx" % RTs: c.st("simpld", [z1], "%s e. KEx" % RTs), KPS(RTs, NS): c.st("simprd", [z1], KPS(RTs, NS)),
          DMAGb(OJ): dg, "%s e. ( %s i^i LW )" % (PVJ, TY): pvT}
    zvx = kasm.apply(p, c, "kzvx", tinst(KZVX_H, mz), tinst(KZVX_C, mz), zf)
    GU = "( ( U ` %s ) ` s )" % RO
    MKL = {"E": OJ, "R": RO, "C": CODm, "O": MAJm, "G": GU, "L": "( L' ` %s )" % OJ}
    HL = tinst(KLHSTR_H, MKL)
    assert tstr(HL[0]) == tstr(KRt(OJ))
    facts = {tstr(HL[0]): kri, "( ( U ` %s ) ` s ) = %s" % (RO, GU): c.st("eqidd", [], "%s = %s" % (GU, GU)), HVt(OJ): hv, QQt(OJ): qq, RTt(OJ): rt, "w0 e. %s" % D2: w0D,
             tinst(KZVX_C, mz): zvx}
    LC = tinst(KLHSTR_C, MKL)
    assert LC == KRLHS_C, (LC[:300], KRLHS_C[:300])
    kasm.apply(p, c, "klhstrw", HL, LC, facts)
    p.done()


if __name__ == "__main__":
    gen_krlhsw()
    open("k96q.msrc", "w").write("\n".join(kh.L) + "\n")
