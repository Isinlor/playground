#!/usr/bin/env python3
"""Step 4b (k24, seventh part): the valuation of a label is the valuation
reached through its constructor's fields whose tuple is the label's tuple
( kvqeq ).  Writes k24g.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from k13b import D1, D2, D3, KPS, up
from k24a import KXT, Bo, UT, LB, VQ
from k24b import KVQXT_H, G3, LBX, Mm, fo, ut_d3, g3_at

o1 = "( 1st ` X )"
n_ = fo(o1)
E1 = Bo("D", o1)
UTt = UT("D", "T")
XTq = KXT(E1, n_, "S", "Z", UTt)
VQX = VQ("D", "S", "T", "Z", "X")
KVQEQ_H = (KVQXT_H, "Q e. %s" % XTq, "( 2nd ` X ) = ( Q KTu %s )" % n_)


def gen_kvqeq():
    p = P("kvqeq", "The valuation of a label is the valuation reached through its constructor's fields whose tuple is the label's tuple.")
    c = Ctx(p, KVQEQ_H)
    g = c.get
    sS, sT, sD, sZ, xL, g3 = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("Z e. %s" % D2), g("X e. %s" % LB("D", "S", "T", "Z")), g(G3)
    qX, qt = g("Q e. %s" % XTq), g("( 2nd ` X ) = ( Q KTu %s )" % n_)
    vq = kasm.apply(p, c, "kvqxt", KVQXT_H, "( %s e. %s /\\ ( 2nd ` X ) = ( %s KTu %s ) )" % (VQX, XTq, VQX, n_), {})
    vx, vt = c.st("simpld", [vq], "%s e. %s" % (VQX, XTq)), c.st("simprd", [vq], "( 2nd ` X ) = ( %s KTu %s )" % (VQX, n_))
    ut = ut_d3(p, c)
    kl = c.st("syl3anc", [c.st("3jca", [sS, sT, sD], "( S e. %s /\\ T e. %s /\\ D e. _V )" % (D1, D3)), sZ, xL,
                          p.st("klbel", [], "( ( ( S e. %s /\\ T e. %s /\\ D e. _V ) /\\ Z e. %s /\\ X e. %s ) -> ( %s e. %s /\\ ( 2nd ` X ) e. %s ) )" % (D1, D3, D2, LB("D", "S", "T", "Z"), o1, Mm, LBX(o1)))],
              "( %s e. %s /\\ ( 2nd ` X ) e. %s )" % (o1, Mm, LBX(o1)))
    nO, eK, kp = g3_at(p, c, o1, c.st("simpld", [kl], "%s e. %s" % (o1, Mm)), g3)
    tq = c.st("eqtr3d", [vt, qt], "( %s KTu %s ) = ( Q KTu %s )" % (VQX, n_, n_))
    tj = c.st("syl", [c.st("jca", [c.st("jca", [c.st("elexd", [vx], "%s e. _V" % VQX), c.st("elexd", [qX], "Q e. _V")], "( %s e. _V /\\ Q e. _V )" % VQX), nO],
                                   "( ( %s e. _V /\\ Q e. _V ) /\\ %s e. _om )" % (VQX, n_)),
                      p.st("ktuinj", [], "( ( ( %s e. _V /\\ Q e. _V ) /\\ %s e. _om ) -> ( ( %s KTu %s ) = ( Q KTu %s ) -> A. k e. %s ( %s ` k ) = ( Q ` k ) ) )" % (VQX, n_, VQX, n_, n_, n_, VQX))],
              "( ( %s KTu %s ) = ( Q KTu %s ) -> A. k e. %s ( %s ` k ) = ( Q ` k ) )" % (VQX, n_, n_, n_, VQX))
    ag = c.st("mpd", [tq, tj], "A. k e. %s ( %s ` k ) = ( Q ` k )" % (n_, VQX))
    ag2 = c.st("sylib", [ag, p.st("cbvralvw", [p.st("!cong", [], "( k = j -> ( ( %s ` k ) = ( Q ` k ) <-> ( %s ` j ) = ( Q ` j ) ) )" % (VQX, VQX))],
                                  "( A. k e. %s ( %s ` k ) = ( Q ` k ) <-> A. j e. %s ( %s ` j ) = ( Q ` j ) )" % (n_, VQX, n_, VQX))], "A. j e. %s ( %s ` j ) = ( Q ` j )" % (n_, VQX))
    KX = "( ( ( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) ) /\\ ( %s e. %s /\\ Q e. %s /\\ A. j e. %s ( %s ` j ) = ( Q ` j ) ) ) -> %s = Q )" % (
        D1, D2, UTt, D3, E1, E1, n_, KPS(E1, n_), KPS(E1, n_), VQX, XTq, XTq, n_, VQX, VQX)
    h = c.st("jca", [c.st("3jca", [c.st("3jca", [sS, sZ, ut], "( S e. %s /\\ Z e. %s /\\ %s e. %s )" % (D1, D2, UTt, D3)),
                                   c.st("3jca", [eK, eK, nO], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (E1, E1, n_)),
                                   c.st("jca", [kp, kp], "( %s /\\ %s )" % (KPS(E1, n_), KPS(E1, n_)))],
                             "( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s ) )" % (D1, D2, UTt, D3, E1, E1, n_, KPS(E1, n_), KPS(E1, n_))),
                     c.st("3jca", [vx, qX, ag2], "( %s e. %s /\\ Q e. %s /\\ A. j e. %s ( %s ` j ) = ( Q ` j ) )" % (VQX, XTq, XTq, n_, VQX))],
             KX[2:KX.index(" ) -> ")] + " )")
    c.st("syl", [h, p.st("kxteq", [], KX)], "%s = Q" % VQX)
    p.done()


if __name__ == "__main__":
    gen_kvqeq()
    open("k24g.msrc", "w").write("\n".join(kh.L) + "\n")
