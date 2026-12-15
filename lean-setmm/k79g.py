#!/usr/bin/env python3
"""Step 4d (k79, seventh part): kfldv, the value at a rule valuation ` w0 `
(reached through the rule's ` NLr ` binders at the constant values ` V ` )
of the variable of a field ` I ` whose type is a former constant lies in
that former's value at ` V ` ( ` kiba ` , ` kaw0 ` , ` kibt ` for the
variable's value ` ( w0 ` KSb <. F , suc I >. ) ` ; ` kxtfld ` at the field's
binder, ` kict ` ).  This is ` kzvx ` 's major premise for an induction
hypothesis.  Writes k79g.msrc."""
import kh
from kh import P
from kind import Ctx
from karith import Arith
from k13b import KPS, up, eq_sub
from k13c import AW, rsp_at
from k16a import DM
from k24a import KXT
from k63a import D1, D2, D3
from k72a import NFM
from k77b import NLr
from k41h import NF, Mm, Fs
from k44b import USp
from k74a import B0
from kasm import tinst
from k79a import M0
del kh.L[:]

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
SGs = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` s ) )" % USp
NB = "( B ` K )"
CST = "<. 2o , <. %s , %s >. >." % (NB, USp)
KP = "( %s +o I )" % NFM
M0I = tinst(M0, {"E": "I"})
KS1 = "( KSb ` <. %s , suc I >. )" % fJ
DV = "( (/) +o %s )" % KS1
HB = "<. (/) , %s >." % DV
assert M0I == "( ( KBa ` <. %s , (/) >. ) ` (/) )" % HB
XTw = KXT("E", NLr, "s", B0, "V")
KFLDV_H = ((("s e. %s" % D1, "S = %s" % SGs, "V e. %s" % D3), ("E e. KEx", KPS("E", NLr), (om(NF), om(Mm), om(fJ)))), ("%s = %s" % (DM("E", KP), CST), "w0 e. %s" % XTw, "I e. %s" % fJ))
FV = "( ( V ` %s ) ` S )" % NB
KFLDV_C = "( ( KI ` %s ) ` <. s , <. w0 , V >. >. ) e. ( %s i^i LW )" % (M0I, FV)


def gen_kfldv():
    p = P("kfldv", "The value at a rule valuation of the variable of a field whose type is a former constant lies in that former's value.")
    c = Ctx(p, KFLDV_H)
    g = c.get
    sS, sE, vD, eK, kpE, nfO, mmO, fO = g("s e. %s" % D1), g("S = %s" % SGs), g("V e. %s" % D3), g("E e. KEx"), g(KPS("E", NLr)), g(om(NF)), g(om(Mm)), g(om(fJ))
    dmE, wX, iF = g("%s = %s" % (DM("E", KP), CST)), g("w0 e. %s" % XTw), g("I e. %s" % fJ)
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO = A.mem(NLr)
    b0D = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (B0, D2))], "%s e. %s" % (B0, D2))
    CTX = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, B0, D2, D3)
    ctx = c.st("3jca", [sS, b0D, vD], CTX)
    EK3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPS("E", NLr))
    ek3 = c.st("3jca", [eK, nlO, kpE], EK3)
    SHR = "( w0 e. %s /\\ A. v e. _om ( w0 ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NLr, B0)
    shr = c.st("syl21anc", [ctx, ek3, wX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ w0 e. %s ) -> %s )" % (CTX, EK3, XTw, SHR))], SHR)
    w0D = c.st("simpld", [shr], "w0 e. %s" % D2)
    # the variable's value
    ks = c.st("syl2anc", [fO, iF, p.st("ksbreg", [], "( ( %s e. _om /\\ I e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = I ) )" % (fJ, fJ, KS1, fJ, fJ, KS1))],
              "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = I )" % (KS1, fJ, fJ, KS1))
    ksO = c.st("syl2anc", [c.st("simpld", [ks], "%s e. %s" % (KS1, fJ)), fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KS1, fJ, fJ, KS1))], om(KS1))
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KIw = lambda e, r: "( ( KI ` %s ) ` <. s , <. %s , V >. >. )" % (e, r)
    BOD = lambda i, r: "%s = %s" % (KIw("( ( KBa ` <. %s , (/) >. ) ` %s )" % (HB, i), r), AW(KIw(HB, r), "(/)", "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (r, i)))
    kb = p.st("kiba", [p.st("opex", [], "%s e. _V" % HB)], "( (/) e. _om -> ( ( s e. %s /\\ V e. %s ) -> A. i e. _om A. r e. %s %s ) )" % (D1, D3, D2, BOD("i", "r")))
    kb1 = c.st("sylc", [z0, c.st("jca", [sS, vD], "( s e. %s /\\ V e. %s )" % (D1, D3)), kb], "A. i e. _om A. r e. %s %s" % (D2, BOD("i", "r")))
    kb2 = rsp_at(p, c, "r", "w0", D2, lambda r: BOD("(/)", r), rsp_at(p, c, "i", "(/)", "_om", lambda i: "A. r e. %s %s" % (D2, BOD(i, "r")), kb1, z0), w0D)
    W0s = "( w e. _om |-> ( w0 ` ( (/) +o w ) ) )"
    w0s = c.st("syl2anc", [w0D, z0, p.st("kshncl", [], "( ( w0 e. %s /\\ (/) e. _om ) -> %s e. %s )" % (D2, W0s, D2))], "%s e. %s" % (W0s, D2))
    a0 = c.st("syl2anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KIw(HB, "w0"))], "%s e. _V" % KIw(HB, "w0")), w0s, p.st("kaw0", [], "( ( %s e. _V /\\ %s e. %s ) -> %s = %s )" % (KIw(HB, "w0"), W0s, D2, AW(KIw(HB, "w0"), "(/)", W0s), KIw(HB, "w0")))],
              "%s = %s" % (AW(KIw(HB, "w0"), "(/)", W0s), KIw(HB, "w0")))
    bt = c.st("syl", [c.st("3jca", [sS, w0D, vD], "( s e. %s /\\ w0 e. %s /\\ V e. %s )" % (D1, D2, D3)), p.st("kibt", [p.st("ovex", [], "%s e. _V" % DV)], "( ( s e. %s /\\ w0 e. %s /\\ V e. %s ) -> %s = ( w0 ` %s ) )" % (D1, D2, D3, KIw(HB, "w0"), DV))],
              "%s = ( w0 ` %s )" % (KIw(HB, "w0"), DV))
    dv = c.st("fveq2d", [c.st("syl", [ksO, p.st("nna0r", [], "( %s e. _om -> %s = %s )" % (KS1, DV, KS1))], "%s = %s" % (DV, KS1))], "( w0 ` %s ) = ( w0 ` %s )" % (DV, KS1))
    val = c.st("eqtrd", [c.st("3eqtrd", [kb2, a0, bt], "%s = ( w0 ` %s )" % (KIw(M0I, "w0"), DV)), dv], "%s = ( w0 ` %s )" % (KIw(M0I, "w0"), KS1))
    # the field's binder
    iO = c.st("syl2anc", [iF, fO, p.st("elnn", [], "( ( I e. %s /\\ %s e. _om ) -> I e. _om )" % (fJ, fJ))], "I e. _om")
    A2 = Arith(p, c, {NF: nfO, Mm: mmO, "I": iO, KS1: ksO})
    kpN = c.st("mpbid", [iF, c.st("syl3anc", [iO, fO, A.mem(NFM), p.st("nnaord", [], "( ( I e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( I e. %s <-> %s e. %s ) )" % (fJ, NFM, fJ, KP, NLr))],
                                    "( I e. %s <-> %s e. %s )" % (fJ, KP, NLr))], "%s e. %s" % (KP, NLr))
    PFX = "( v e. _om |-> ( w0 ` ( ( KSb ` <. %s , %s >. ) +o v ) ) )" % (NLr, KP)
    KFH = "( ( %s /\\ %s /\\ ( w0 e. %s /\\ %s e. %s ) ) -> ( w0 ` ( KSb ` <. %s , suc %s >. ) ) e. ( ( KI ` %s ) ` <. s , <. %s , V >. >. ) )" % (CTX, EK3, XTw, KP, NLr, NLr, KP, DM("E", KP), PFX)
    kf = c.st("syl3anc", [ctx, ek3, c.st("jca", [wX, kpN], "( w0 e. %s /\\ %s e. %s )" % (XTw, KP, NLr)), p.st("kxtfld", [], KFH)],
              "( w0 ` ( KSb ` <. %s , suc %s >. ) ) e. ( ( KI ` %s ) ` <. s , <. %s , V >. >. )" % (NLr, KP, DM("E", KP), PFX))
    inv = c.st("syl2anc", [fO, iF, p.st("ksbinvg", [], "( ( %s e. _om /\\ I e. %s ) -> ( suc I +o %s ) = %s )" % (fJ, fJ, KS1, fJ))], "( suc I +o %s ) = %s" % (KS1, fJ))
    SK = "( suc %s +o %s )" % (KP, KS1)
    n1 = c.st("oveq2d", [c.st("eqcomd", [inv], "%s = ( suc I +o %s )" % (fJ, KS1))], "%s = ( %s +o ( suc I +o %s ) )" % (NLr, NFM, KS1))
    n2 = c.st("eqtrd", [n1, A2.eq("( %s +o ( suc I +o %s ) )" % (NFM, KS1), SK)], "%s = %s" % (NLr, SK))
    m1, M1 = eq_sub(p, c, n2, NLr, SK, "( KSb ` <. %s , suc %s >. )" % (NLr, KP))
    m2 = c.st("syl2anc", [A2.mem("suc %s" % KP), ksO, p.st("ksbadd", [], "( ( suc %s e. _om /\\ %s e. _om ) -> %s = %s )" % (KP, KS1, M1, KS1))], "%s = %s" % (M1, KS1))
    pos = c.st("eqtrd", [m1, m2], "( KSb ` <. %s , suc %s >. ) = %s" % (NLr, KP, KS1))
    kf2, KF2 = eq_sub(p, c, pos, "( KSb ` <. %s , suc %s >. )" % (NLr, KP), KS1, "( w0 ` ( KSb ` <. %s , suc %s >. ) )" % (NLr, KP))
    TY = "( ( KI ` %s ) ` <. s , <. %s , V >. >. )" % (DM("E", KP), PFX)
    t1, T1 = eq_sub(p, c, dmE, DM("E", KP), CST, TY)
    kspO = c.st("simpld", [c.st("syl2anc", [nlO, kpN, p.st("ksbkg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( ( KSb ` <. %s , %s >. ) e. _om /\\ ( %s +o ( KSb ` <. %s , %s >. ) ) = %s ) )" % (NLr, KP, NLr, NLr, KP, KP, NLr, KP, NLr))],
                                 "( ( KSb ` <. %s , %s >. ) e. _om /\\ ( %s +o ( KSb ` <. %s , %s >. ) ) = %s )" % (NLr, KP, KP, NLr, KP, NLr))], "( KSb ` <. %s , %s >. ) e. _om" % (NLr, KP))
    PFXa = "( w e. _om |-> ( w0 ` ( ( KSb ` <. %s , %s >. ) +o w ) ) )" % (NLr, KP)
    pfD0 = c.st("syl2anc", [w0D, kspO, p.st("kshncl", [], "( ( w0 e. %s /\\ ( KSb ` <. %s , %s >. ) e. _om ) -> %s e. %s )" % (D2, NLr, KP, PFXa, D2))], "%s e. %s" % (PFXa, D2))
    cbm = p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( w0 ` ( ( KSb ` <. %s , %s >. ) +o w ) ) = ( w0 ` ( ( KSb ` <. %s , %s >. ) +o v ) ) )" % (NLr, KP, NLr, KP))], "%s = %s" % (PFXa, PFX))
    pfD = c.st("eqeltrrd", [c.st("a1i", [cbm], "%s = %s" % (PFXa, PFX)), pfD0], "%s e. %s" % (PFX, D2))
    usV = p.st("ifex", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , i' >. ) e. _V"), p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , suc i' >. ) e. _V")], "%s e. _V" % USp)
    S3 = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, PFX, D2, D3)
    VS = "( ( V ` %s ) ` %s )" % (NB, SGs)
    kc = c.st("syl", [c.st("3jca", [sS, pfD, vD], S3), p.st("kict", [p.st("fvex", [], "%s e. _V" % NB), usV], "( %s -> %s = %s )" % (S3, T1, VS))], "%s = %s" % (T1, VS))
    sv, SV = eq_sub(p, c, c.st("eqcomd", [sE], "%s = S" % SGs), SGs, "S", VS)
    assert SV == FV
    ty = c.st("3eqtrd", [t1, kc, sv], "%s = %s" % (TY, FV))
    inT = c.st("eleqtrd", [c.st("eqeltrrd", [kf2, kf], "%s e. %s" % (KF2, TY)), ty], "%s e. %s" % (KF2, FV))
    assert KF2 == "( w0 ` %s )" % KS1
    inL = c.st("syl", [w0D, p.st("kfvlw", [], "( w0 e. %s -> %s e. LW )" % (D2, KF2))], "%s e. LW" % KF2)
    inI = c.st("elind", [inT, inL], "%s e. ( %s i^i LW )" % (KF2, FV))
    c.st("eqeltrd", [val, inI], KFLDV_C)
    p.done()


if __name__ == "__main__":
    gen_kfldv()
    open("k79g.msrc", "w").write("\n".join(kh.L) + "\n")
