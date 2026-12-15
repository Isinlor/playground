#!/usr/bin/env python3
"""v3 copy of k96x (base ` Z ` , ` MOTp ` , ` krcvmwp ` ): kcnvmotwp, the entry of a rule's converted
valuation ` CNV ( w0 ) ` at the motive of a former ` I ` (de Bruijn index
` KSb <. NLr , suc I >. ` ) is the motive's conversion ( k72c's ` MCV ` ) of
the rule valuation's entry ( ` kcnvvalw ` , the guard from ` krcvmw ` with the
entry's typing at ` V ` by ` kxtfld ` ).  This is ` ktytrw ` 's ` HMO ` at the
owner.  Writes k107c.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from karith import Arith
from k13b import KPS, eq_sub, rw
from k13c import rsp_at
from k16a import DM
from k24a import KXT
from k63a import D1, D2, D3
from k105a import MOTp as MOTz
from k105b import MCV, HM1, HM2, SGs, SH, ZP, KRCVM_H, KRCVM_C
from k41h import NF, Mm, Fs, Ie
from k43e import INM
from k105e import B0, KIa, HMb, HMT
from k106g import NLr, CNV, CVSr, PFr, GRL, GRq, Z2E
from k106h import KCNVVAL_H, KCNVVAL_C
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
CN = CNV("w0")
KO = "( KSb ` <. %s , suc I >. )" % NLr
XKI = "( w0 ` %s )" % KO
XTw = KXT("E", NLr, "s", B0, "V")
KCNVMOT_H = ((("s e. %s" % D1, "S = %s" % SGs, "U e. %s" % D3), ("V e. %s" % D3, om(NF), om(Mm)), (INM, om(fJ), "E e. KEx")),
             ((KPS("E", NLr), Z2E, HMT), ("w0 e. %s" % XTw, "I e. %s" % NF, ZP)))
KCNVMOT_C = "( %s ` %s ) = %s" % (CN, KO, MCV("I", XKI))


def gen_kcnvmotw():
    p = P("kcnvmotwp", "The entry of a rule's converted valuation at the motive of a former is the motive's conversion of the rule valuation's entry.")
    c = Ctx(p, KCNVMOT_H)
    g = c.get
    sS, vD, nfO, mmO, fO = g("s e. %s" % D1), g("V e. %s" % D3), g(om(NF)), g(om(Mm)), g(om(fJ))
    eK, kpE, wX, iN = g("E e. KEx"), g(KPS("E", NLr)), g("w0 e. %s" % XTw), g("I e. %s" % NF)
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO = A.mem(NLr)
    iNL = c.st("sseldd", [A.le(NF, NLr), iN], "I e. %s" % NLr)
    b0D = g("%s e. %s" % (B0, D2))
    CTXV = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, B0, D2, D3)
    ctxv = c.st("3jca", [sS, b0D, vD], CTXV)
    EK3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPS("E", NLr))
    WSHv = "A. v e. _om ( w0 ` ( %s +o v ) ) = ( %s ` v )" % (NLr, B0)
    WSHw = "A. w e. _om ( w0 ` ( %s +o w ) ) = ( %s ` w )" % (NLr, B0)
    SHR = "( w0 e. %s /\\ %s )" % (D2, WSHv)
    shr = c.st("syl21anc", [ctxv, c.st("3jca", [eK, nlO, kpE], EK3), wX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ w0 e. %s ) -> %s )" % (CTXV, EK3, XTw, SHR))], SHR)
    w0D = c.st("simpld", [shr], "w0 e. %s" % D2)
    wsw = c.st("sylib", [c.st("simprd", [shr], WSHv), p.st("cbvralvw", [p.st("!cong", [], "( v = w -> ( ( w0 ` ( %s +o v ) ) = ( %s ` v ) <-> ( w0 ` ( %s +o w ) ) = ( %s ` w ) ) )" % (NLr, B0, NLr, B0))],
                                                               "( %s <-> %s )" % (WSHv, WSHw))], WSHw)
    # the position of the motive in telescope order
    kr = c.st("syl2anc", [nlO, iNL, p.st("ksbreg", [], "( ( %s e. _om /\\ I e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = I ) )" % (NLr, NLr, KO, NLr, NLr, KO))],
              "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = I )" % (KO, NLr, NLr, KO))
    koN, kk = c.st("simpld", [kr], "%s e. %s" % (KO, NLr)), c.st("simprd", [kr], "( KSb ` <. %s , suc %s >. ) = I" % (NLr, KO))
    # kcnvval at the motive's index
    cnv = kasm.apply(p, c, "kcnvvalwp", KCNVVAL_H, KCNVVAL_C, {"w0 e. %s" % D2: w0D})
    KSr = lambda o: "( KSb ` <. %s , suc %s >. )" % (NLr, o)
    POSr = lambda o: "( %s ` %s ) = %s" % (CN, o, GRL("w0", KSr(o), CVSr("w0", KSr(o)), "( w0 ` %s )" % o))
    por = c.st("simp1d", [cnv], "A. o e. %s %s" % (NLr, POSr("o")))
    pos = rsp_at(p, c, "o", KO, NLr, POSr, por, koN)
    G0 = GRL("w0", KSr(KO), CVSr("w0", KSr(KO)), XKI)
    e1, G1 = eq_sub(p, c, kk, KSr(KO), "I", G0)
    GQ = GRq("w0", "I", CVSr("w0", "I"), XKI)
    assert G1 == "if ( %s e. LW , %s , (/) )" % (GQ, GQ)
    gq = c.st("iftrued", [iN], "%s = %s" % (GQ, MCV("I", XKI)))
    # the guard: the converted motive lies in LW ( krcvm )
    KPSo = "A. o e. %s ( 1st ` ( ( KBd ` E ) ` o ) ) = 5o" % NLr
    kpo = c.st("sylib", [kpE, p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( ( 1st ` ( ( KBd ` E ) ` k ) ) = 5o <-> ( 1st ` ( ( KBd ` E ) ` o ) ) = 5o ) )")], "( %s <-> %s )" % (KPS("E", NLr), KPSo))], KPSo)
    E3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPSo)
    PFI = PFr("w0", "I")
    XI = "%s e. %s" % (XKI, KIa(DM("E", "I"), PFI, "V"))
    xi = c.st("syl3anc", [ctxv, c.st("3jca", [eK, nlO, kpo], E3), c.st("jca", [wX, iNL], "( w0 e. %s /\\ I e. %s )" % (XTw, NLr)),
                          p.st("kxtfld", [], "( ( %s /\\ %s /\\ ( w0 e. %s /\\ I e. %s ) ) -> %s )" % (CTXV, E3, XTw, NLr, XI))], XI)
    dm = rsp_at(p, c, "t", "I", NF, lambda u: "%s = %s" % (DM("E", u), MOTz(u)), g(Z2E), iN)
    xm, XM = rw(p, c, xi, XI, dm, DM("E", "I"), MOTz("I"))
    PFS = "( %s e. %s /\\ A. w e. _om ( %s ` ( I +o w ) ) = ( %s ` w ) )" % (PFI, D2, PFI, B0)
    pfs = c.st("syl22anc", [w0D, nlO, iNL, wsw, p.st("kpfsh", [], "( ( ( w0 e. %s /\\ %s e. _om ) /\\ ( I e. %s /\\ %s ) ) -> %s )" % (D2, NLr, NLr, WSHw, PFS))], PFS)
    pfD = c.st("simpld", [pfs], "%s e. %s" % (PFI, D2))
    it = rsp_at(p, c, "e", "I", NF, lambda e: "%s e. _om" % Ie(e), g(INM), iN)
    hm = rsp_at(p, c, "t", "I", NF, HMb, g(HMT), iN)
    m = {"C": "I", "Y": XKI, "R": PFI, "Q": PFI}
    Hk, Ck = tinst(KRCVM_H, m), tinst(KRCVM_C, m)
    assert XM == "%s e. %s" % (XKI, KIa(MOTz("I"), PFI, "V"))
    iO = c.st("syl2anc", [iN, nfO, p.st("elnn", [], "( ( I e. %s /\\ %s e. _om ) -> I e. _om )" % (NF, NF))], "I e. _om")
    facts = {"%s e. _om" % Ie("I"): it, "%s e. %s" % (PFI, D2): pfD, HM1("I"): c.st("simpld", [hm], HM1("I")), HM2("I"): c.st("simprd", [hm], HM2("I")), XM: xm,
             "I e. _om": iO, SH(PFI, "I"): c.st("simprd", [pfs], SH(PFI, "I"))}
    mc = kasm.apply(p, c, "krcvmwp", Hk, Ck, facts)
    mcL = c.st("elin2d", [mc], "%s e. LW" % MCV("I", XKI))
    gL = c.st("eqeltrd", [gq, mcL], "%s e. LW" % GQ)
    it2 = c.st("syl", [gL, p.st("iftrue", [], "( %s e. LW -> %s = %s )" % (GQ, G1, GQ))], "%s = %s" % (G1, GQ))
    c.st("eqtrd", [c.st("3eqtrd", [pos, e1, it2], "( %s ` %s ) = %s" % (CN, KO, GQ)), gq], KCNVMOT_C)
    p.done()


if __name__ == "__main__":
    gen_kcnvmotw()
    open("k107c.msrc", "w").write("\n".join(kh.L) + "\n")
