#!/usr/bin/env python3
"""Step 4d (k80, first part): kmajv, the value of a rule's major premise
(constructor ` J ` 's constant applied to the fields, k44t's ` MAJt ` ) at a
valuation ` A ` and constant values ` X ` is the constructor's value applied
to the valuation's first ` F ` entries, when there are no parameters
( ` kiba ` twice, ` kaw0 ` , ` kict ` ).  Writes k80a.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import eq_sub
from k13c import rsp_at, AW
from k63a import D1, D2, D3
from k41h import NF, Mm, Pp, Fs
import k43b
from k44b import USp
import k44t
from k79g import SGs
del kh.L[:]

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
MAJm, CJm = k44t.MAJt, k44t.CJm
KJ = k43b.Ks("J")
K2 = "( ( %s +o %s ) +o %s )" % (fJ, Mm, NF)
B1 = "( ( KBa ` <. %s , %s >. ) ` %s )" % (CJm, Pp, K2)
assert MAJm == "( ( KBa ` <. %s , %s >. ) ` (/) )" % (B1, fJ)
KIg = lambda e, r, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, r, X)
RW = lambda i: "( w e. _om |-> ( A ` ( %s +o w ) ) )" % i
KMAJV_H = (("s e. %s" % D1, "S = %s" % SGs, "X e. %s" % D3), ("A e. %s" % D2, om(Pp), "%s = (/)" % Pp), (om(fJ), om(Mm), om(NF)))
KMAJV_C = "%s = %s" % (KIg(MAJm, "A", "X"), AW("( ( X ` %s ) ` S )" % KJ, fJ, RW("(/)")))


def gen_kmajv():
    p = P("kmajv", "The value of a rule's major premise is the constructor's value applied to the fields' values, when there are no parameters.")
    c = Ctx(p, KMAJV_H)
    g = c.get
    sS, xD, aD, pO, pp0, fO, mO, nO = g("s e. %s" % D1), g("X e. %s" % D3), g("A e. %s" % D2), g(om(Pp)), g("%s = (/)" % Pp), g(om(fJ)), g(om(Mm)), g(om(NF))
    k2O = c.st("syl2anc", [c.st("syl2anc", [fO, mO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) e. _om )" % (fJ, Mm, fJ, Mm))], "( %s +o %s ) e. _om" % (fJ, Mm)), nO,
                           p.st("nnacl", [], "( ( ( %s +o %s ) e. _om /\\ %s e. _om ) -> %s e. _om )" % (fJ, Mm, NF, K2))], om(K2))
    SX = "( s e. %s /\\ X e. %s )" % (D1, D3)
    sx = c.st("jca", [sS, xD], SX)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")

    def kiba(IC, icV, F, Fl, i, il):
        KB = lambda ii, r: "%s = %s" % (KIg("( ( KBa ` <. %s , %s >. ) ` %s )" % (IC, F, ii), r, "X"), AW(KIg(IC, r, "X"), F, "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (r, ii)))
        KA = lambda ii: "A. r e. %s %s" % (D2, KB(ii, "r"))
        k0 = c.st("sylc", [Fl, sx, p.st("kiba", [icV], "( %s e. _om -> ( %s -> A. i e. _om %s ) )" % (F, SX, KA("i")))], "A. i e. _om %s" % KA("i"))
        k1 = rsp_at(p, c, "i", i, "_om", KA, k0, il)
        return rsp_at(p, c, "r", "A", D2, lambda r: KB(i, r), k1, aD)
    outer = kiba(B1, p.st("fvex", [], "%s e. _V" % B1), fJ, fO, "(/)", z0)
    inner = kiba(CJm, p.st("opex", [], "%s e. _V" % CJm), Pp, pO, K2, k2O)
    KC = KIg(CJm, "A", "X")
    i1, I1 = eq_sub(p, c, pp0, Pp, "(/)", AW(KC, Pp, RW(K2)))
    rwD = c.st("syl2anc", [aD, k2O, p.st("kshncl", [], "( ( A e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, K2, RW(K2), D2))], "%s e. %s" % (RW(K2), D2))
    i2 = c.st("syl2anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KC)], "%s e. _V" % KC), rwD, p.st("kaw0", [], "( ( %s e. _V /\\ %s e. %s ) -> %s = %s )" % (KC, RW(K2), D2, I1, KC))], "%s = %s" % (I1, KC))
    usV = p.st("ifex", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , i' >. ) e. _V"), p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , suc i' >. ) e. _V")], "%s e. _V" % USp)
    V3 = "( s e. %s /\\ A e. %s /\\ X e. %s )" % (D1, D2, D3)
    R2 = "( ( X ` %s ) ` %s )" % (KJ, SGs)
    kc = c.st("syl", [c.st("3jca", [sS, aD, xD], V3), p.st("kict", [p.st("fvex", [], "%s e. _V" % KJ), usV], "( %s -> %s = %s )" % (V3, KC, R2))], "%s = %s" % (KC, R2))
    sg, SG = eq_sub(p, c, c.st("eqcomd", [g("S = %s" % SGs)], "%s = S" % SGs), SGs, "S", R2)
    ib = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [inner, i1], "%s = %s" % (KIg(B1, "A", "X"), I1)), i2], "%s = %s" % (KIg(B1, "A", "X"), KC)), kc],
                                       "%s = %s" % (KIg(B1, "A", "X"), R2)), sg], "%s = %s" % (KIg(B1, "A", "X"), SG))
    o1, O1 = eq_sub(p, c, ib, KIg(B1, "A", "X"), SG, AW(KIg(B1, "A", "X"), fJ, RW("(/)")))
    assert "%s = %s" % (KIg(MAJm, "A", "X"), O1) == KMAJV_C
    c.st("eqtrd", [outer, o1], KMAJV_C)
    p.done()


if __name__ == "__main__":
    gen_kmajv()
    open("k80a.msrc", "w").write("\n".join(kh.L) + "\n")
