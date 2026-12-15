#!/usr/bin/env python3
"""v3 copy of k96n (parameters; ` klhstrwp ` ): kihtrwp, an induction hypothesis term of a
field ` I ` without binders takes at the restored constant values ` V `
and a rule valuation ` w0 ` the value it takes at the auxiliary model ` U `
and the converted valuation ` CNV ( w0 ) ` : the term is its body
( ` kiht0 ` , ` kbdy0 ` ), the recursor of the field's target ` TG0 `
applied as in a rule with the field's variable as major premise, so
` klhstrwp ` at ` TG0 ` (the auxiliary recursor's value of ` TG0 ` applied to the
parameters, the inverse conversion ` ( L' ` TG0 ) ` ).  Writes k106p.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import eq_sub
from k13c import AW
from k63a import D1, D2, D3
from k41h import Pp, NF, Mm, Fs
from k41e import Qq
from k44i import IHT
from k105e import KRECTY_H, KCUR
from k79a import KIHT0_H, KIHT0_C, KBDY0_H, KBDY0_C, TG0, RTG0, C0, M0, K0, QTG0, BODY0, NY, LT
from k106n import KLHSTR_H, KLHSTR_C, ZV, XTB, JCV, PV, QU, CN, E1, WSH
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
MI = {"E": "I"}
TGI, RTI, C0I, M0I, K0I, QTI, BDI = [tinst(x, MI) for x in (TG0, RTG0, C0, M0, K0, QTG0, BODY0)]
GU = AW("( ( U ` %s ) ` s )" % RTI, Pp, "Z")
MKL = {"E": TGI, "R": RTI, "C": C0I, "O": M0I, "G": GU, "L": "( L' ` %s )" % TGI}
KRI = tinst(KRECTY_H, MKL)
WGv = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
ZVI, PVI, QUI = tinst(ZV, MKL), tinst(PV, MKL), tinst(QU, MKL)
XTI = tinst(XTB, MKL)
HV = "%s = %s" % (AW("( ( V ` %s ) ` s )" % RTI, Pp, "Z"), tinst(KCUR, MKL))
KIHTR_H = (KRI, (("%s = (/)" % tinst(NY, MI), "%s e. KEx" % tinst(LT, MI), "I e. %s" % fJ), ("%s = (/)" % QTI, "%s e. _om" % RTI, HV), "%s e. _om" % fJ),
           (("w0 e. %s" % D2, WSH), "%s e. %s" % (ZVI, XTI), "%s = %s" % (tinst(JCV(PV), MKL), QUI)))
KIHTR_C = "%s = %s" % (WGv(IHT("I"), "w0", "V"), WGv(IHT("I"), CN, "U"))


def gen_kihtrw():
    p = P("kihtrwp", "v3: an induction hypothesis term takes at the restored constant values and a rule valuation the value it takes at the auxiliary model and the converted valuation.")
    c = Ctx(p, KIHTR_H)
    g = c.get
    by = kasm.apply(p, c, "kbdy0", tinst(KBDY0_H, MI), tinst(KBDY0_C, MI), {})
    c0K = c.st("simp1d", [by], "%s e. KEx" % C0I)
    m0K = c.st("simp2d", [by], "%s e. KEx" % M0I)
    bK = c.st("simp3d", [by], "%s e. KEx" % BDI)
    ih = kasm.apply(p, c, "kiht0", tinst(KIHT0_H, MI), tinst(KIHT0_C, MI), {"%s e. KEx" % BDI: bK})
    assert tinst(KIHT0_C, MI) == "%s = %s" % (IHT("I"), BDI)
    k0 = c.st("syl", [g("%s e. _om" % fJ), p.st("nna0r", [], "( %s e. _om -> %s = %s )" % (fJ, K0I, fJ))], "%s = %s" % (K0I, fJ))
    b1, B1 = eq_sub(p, c, k0, K0I, fJ, BDI)
    QQ = tinst(Qq, {"E": TGI})
    assert QQ == QTI
    assert tinst(E1[1], MKL) == "%s = %s" % (GU, GU)
    facts = {tinst(E1[1], MKL): c.st("eqidd", [], "%s = %s" % (GU, GU)), "%s e. KEx" % C0I: c0K, "%s e. KEx" % M0I: m0K}
    lh = kasm.apply(p, c, "klhstrwp", tinst(KLHSTR_H, MKL), tinst(KLHSTR_C, MKL), facts)
    LC = tinst(KLHSTR_C, MKL)
    assert LC == "%s = %s" % (WGv(B1, "w0", "V"), WGv(B1, CN, "U")), (LC[:200], WGv(B1, "w0", "V")[:200])
    e1, E1_ = eq_sub(p, c, c.st("eqtrd", [ih, b1], "%s = %s" % (IHT("I"), B1)), IHT("I"), B1, WGv(IHT("I"), "w0", "V"))
    e2, E2_ = eq_sub(p, c, c.st("eqtrd", [ih, b1], "%s = %s" % (IHT("I"), B1)), IHT("I"), B1, WGv(IHT("I"), CN, "U"))
    c.st("eqtr4d", [c.st("eqtrd", [e1, lh], "%s = %s" % (WGv(IHT("I"), "w0", "V"), WGv(B1, CN, "U"))), e2], KIHTR_C)
    p.done()


if __name__ == "__main__":
    gen_kihtrw()
    open("k106p.msrc", "w").write("\n".join(kh.L) + "\n")
