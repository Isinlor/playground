#!/usr/bin/env python3
"""Step 4d (k79, ninth part): km0v, the value of the variable of field
` I ` (an induction hypothesis term's major premise ` M0 ` ) at a valuation
` W ` is ` W ` 's entry ` KSb <. F , suc I >. ` ( ` kiba ` , ` kaw0 ` ,
` kibt ` ).  Writes k79i.msrc."""
import kh
from kh import P
from kind import Ctx
from k13c import AW, rsp_at
from k63a import D1, D2, D3
from k41h import Fs
from kasm import tinst
from k79a import M0
del kh.L[:]

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
M0I = tinst(M0, {"E": "I"})
KS1 = "( KSb ` <. %s , suc I >. )" % fJ
DV = "( (/) +o %s )" % KS1
HB = "<. (/) , %s >." % DV
assert M0I == "( ( KBa ` <. %s , (/) >. ) ` (/) )" % HB
KM0V_H = (("s e. %s" % D1, "W e. %s" % D2, "X e. %s" % D3), (om(fJ), "I e. %s" % fJ))
KIw = lambda e, r: "( ( KI ` %s ) ` <. s , <. %s , X >. >. )" % (e, r)
KM0V_C = "%s = ( W ` %s )" % (KIw(M0I, "W"), KS1)


def gen_km0v():
    p = P("km0v", "The value of a field's variable at a valuation is the valuation's entry at the variable's index.")
    c = Ctx(p, KM0V_H)
    g = c.get
    sS, wD, xD, fO, iF = g("s e. %s" % D1), g("W e. %s" % D2), g("X e. %s" % D3), g(om(fJ)), g("I e. %s" % fJ)
    ks = c.st("syl2anc", [fO, iF, p.st("ksbreg", [], "( ( %s e. _om /\\ I e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = I ) )" % (fJ, fJ, KS1, fJ, fJ, KS1))],
              "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = I )" % (KS1, fJ, fJ, KS1))
    ksO = c.st("syl2anc", [c.st("simpld", [ks], "%s e. %s" % (KS1, fJ)), fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KS1, fJ, fJ, KS1))], om(KS1))
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    BOD = lambda i, r: "%s = %s" % (KIw("( ( KBa ` <. %s , (/) >. ) ` %s )" % (HB, i), r), AW(KIw(HB, r), "(/)", "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (r, i)))
    kb = p.st("kiba", [p.st("opex", [], "%s e. _V" % HB)], "( (/) e. _om -> ( ( s e. %s /\\ X e. %s ) -> A. i e. _om A. r e. %s %s ) )" % (D1, D3, D2, BOD("i", "r")))
    kb1 = c.st("sylc", [z0, c.st("jca", [sS, xD], "( s e. %s /\\ X e. %s )" % (D1, D3)), kb], "A. i e. _om A. r e. %s %s" % (D2, BOD("i", "r")))
    kb2 = rsp_at(p, c, "r", "W", D2, lambda r: BOD("(/)", r), rsp_at(p, c, "i", "(/)", "_om", lambda i: "A. r e. %s %s" % (D2, BOD(i, "r")), kb1, z0), wD)
    W0s = "( w e. _om |-> ( W ` ( (/) +o w ) ) )"
    w0s = c.st("syl2anc", [wD, z0, p.st("kshncl", [], "( ( W e. %s /\\ (/) e. _om ) -> %s e. %s )" % (D2, W0s, D2))], "%s e. %s" % (W0s, D2))
    a0 = c.st("syl2anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KIw(HB, "W"))], "%s e. _V" % KIw(HB, "W")), w0s,
                          p.st("kaw0", [], "( ( %s e. _V /\\ %s e. %s ) -> %s = %s )" % (KIw(HB, "W"), W0s, D2, AW(KIw(HB, "W"), "(/)", W0s), KIw(HB, "W")))],
              "%s = %s" % (AW(KIw(HB, "W"), "(/)", W0s), KIw(HB, "W")))
    bt = c.st("syl", [c.st("3jca", [sS, wD, xD], "( s e. %s /\\ W e. %s /\\ X e. %s )" % (D1, D2, D3)),
                      p.st("kibt", [p.st("ovex", [], "%s e. _V" % DV)], "( ( s e. %s /\\ W e. %s /\\ X e. %s ) -> %s = ( W ` %s ) )" % (D1, D2, D3, KIw(HB, "W"), DV))], "%s = ( W ` %s )" % (KIw(HB, "W"), DV))
    dv = c.st("fveq2d", [c.st("syl", [ksO, p.st("nna0r", [], "( %s e. _om -> %s = %s )" % (KS1, DV, KS1))], "%s = %s" % (DV, KS1))], "( W ` %s ) = ( W ` %s )" % (DV, KS1))
    c.st("eqtrd", [c.st("3eqtrd", [kb2, a0, bt], "%s = ( W ` %s )" % (KIw(M0I, "W"), DV)), dv], KM0V_C)
    p.done()


if __name__ == "__main__":
    gen_km0v()
    open("k79i.msrc", "w").write("\n".join(kh.L) + "\n")
