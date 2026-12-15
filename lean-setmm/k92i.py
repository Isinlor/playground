#!/usr/bin/env python3
"""v2 (k92, ninth part): a label of a Step 4b block from a valuation of a
constructor's fields.  klbin: for a constructor ` J ` and a valuation
` X ` reached through ` J ` 's fields at ` KUt ` from the parameter
valuation ` Z ` , the pair ` <. J , ( X KTu f_J ) >. ` is a label over
` Z ` ( ` kcutu ` , ` opellaml ` , ` klbval ` ; the ending of k24i's
` klabcb ` for any valuation).  Writes k92i.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import D1, D2, D3, FD, KPS
from k13c import rsp_at
from k24a import ONE, KCU, KXT, Bo, UT, LB, LBbody
from k24b import Mm, fo, UTD3, one_fd, kxtsh_q
del kh.L[:]

fJ, BJ = fo("J"), Bo("D", "J")
UTt = UT("D", "T")
XTU = KXT(BJ, fJ, "S", "Z", UTt)
KLBIN_H = (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), (UTD3, "Z e. %s" % D2, "J e. %s" % Mm), (("%s e. _om" % fJ, "%s e. KEx" % BJ, KPS(BJ, fJ)), "X e. %s" % XTU))
TU = "( X KTu %s )" % fJ
KLBIN = "<. J , %s >. e. %s" % (TU, LB("D", "S", "T", "Z"))


def gen_klbin():
    p = P("klbin", "A constructor and the tuple of a valuation reached through its fields at the constant values with the former's family of iterated lambdas into ` 1o ` form a label.")
    c = Ctx(p, KLBIN_H)
    g = c.get
    sS, sT, sD = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V")
    ut, zD, jM = g(UTD3), g("Z e. %s" % D2), g("J e. %s" % Mm)
    fO, bK, kpb, xX = g("%s e. _om" % fJ), g("%s e. KEx" % BJ), g(KPS(BJ, fJ)), g("X e. %s" % XTU)
    ofd = one_fd(p, c)
    CT = "( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s )" % (D1, UTt, D3, ONE, FD)
    BODY = lambda e, r: "( %s -> A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s ) )" % (KPS(e, fJ), KXT(e, fJ, "S", r, UTt), ONE, fJ, KCU(e, fJ, ONE, "S", r, UTt))
    kt = p.st("kcutu", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (fJ, CT, D2, BODY("e", "r")))
    al = c.st("sylc", [fO, c.st("jca", [c.st("jca", [sS, ut], "( S e. %s /\\ %s e. %s )" % (D1, UTt, D3)), ofd], CT), kt], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (BJ, BODY("e", "r"), BODY(BJ, "r"))), p.st("!cong", [], "( r = Z -> ( %s <-> %s ) )" % (BODY(BJ, "r"), BODY(BJ, "Z")))],
               "( ( %s e. KEx /\\ Z e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (BJ, D2, D2, BODY("e", "r"), BODY(BJ, "Z")))
    CUZ = KCU(BJ, fJ, ONE, "S", "Z", UTt)
    b1 = c.st("mpd", [kpb, c.st("sylc", [c.st("jca", [bK, zD], "( %s e. KEx /\\ Z e. %s )" % (BJ, D2)), al, r2], BODY(BJ, "Z"))],
              "A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s )" % (XTU, ONE, fJ, CUZ))
    b2 = rsp_at(p, c, "q", "X", XTU, lambda q: "( (/) e. ( %s ` %s ) -> ( %s KTu %s ) e. %s )" % (ONE, q, q, fJ, CUZ), b1, xX)
    xd = c.st("simpld", [kxtsh_q(p, c, BJ, bK, "Z", zD, fJ, fO, kpb, UTt, ut, "X", xX)], "X e. %s" % D2)
    o1 = c.st("syl", [xd, p.st("fvmpt", [p.st("!cong", [], "( h = X -> 1o = 1o )"), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                "( X e. %s -> ( %s ` X ) = 1o )" % (D2, ONE))], "( %s ` X ) = 1o" % ONE)
    e0 = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), o1], "(/) e. ( %s ` X )" % ONE)
    tin = c.st("mpd", [e0, b2], "%s e. %s" % (TU, CUZ))
    LBB = LBbody("D", "S", "T", "Z")
    BOo = lambda o: KCU(Bo("D", o), fo(o), ONE, "S", "Z", UTt)
    assert BOo("J") == CUZ
    ol = c.st("syl2anc", [jM, tin, p.st("opellaml", [p.st("!cong", [], "( o = J -> %s = %s )" % (BOo("o"), BOo("J")))], "( ( J e. %s /\\ %s e. %s ) -> <. J , %s >. e. %s )" % (Mm, TU, CUZ, TU, LBB))],
              "<. J , %s >. e. %s" % (TU, LBB))
    lv = c.st("syl22anc", [sD, c.st("elexd", [sS], "S e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [zD], "Z e. _V"),
                           p.st("klbval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V ) ) -> %s = %s )" % (LB("D", "S", "T", "Z"), LBB))], "%s = %s" % (LB("D", "S", "T", "Z"), LBB))
    c.st("eleqtrrd", [ol, lv], KLBIN)
    p.done()


if __name__ == "__main__":
    gen_klbin()
    open("k92i.msrc", "w").write("\n".join(kh.L) + "\n")
