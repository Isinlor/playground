#!/usr/bin/env python3
"""v2 copy of Step 4d (k76, first part): krecapw, the restored recursor's value applied
to a valuation reached through its type's binders at the constant values
` V ` is the auxiliary recursor's value ` G ` applied to the converted
valuation ( ` kcuapp ` ; the body's guard holds since ` G ` lies in ` LW ` ,
` lwtr ` , ` kilw ` , ` kawlw2 ` ).  Writes k96e.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
from k13b import KPS, up
from k13c import rsp_at
from k63a import D1, D2, D3
from k72a import RT, NS, Z1
from k96a import KRECTY_H, KCUR, BODYr, CT, B0, KIa, XTr
del kh.L[:]

KTW = k92b.KTW

FD = "( LW ^m %s )" % D2
AWG = lambda q: "( KAw ` <. G , <. %s , ( %s ` %s ) >. >. )" % (NS, CT, q)
AWR = lambda q: "( KAw ` <. %s , <. %s , %s >. >. )" % (KCUR, NS, q)
KRECAP_H = KRECTY_H
KRECAP_C = "A. q e. %s %s = %s" % (XTr(B0, "V"), AWR("q"), AWG("q"))


def gen_krecapw():
    p = P("krecapw", "The restored recursor's value applied to a valuation reached through its type's binders at ` V ` is the auxiliary recursor's value applied to the converted valuation.")
    c = Ctx(p, KRECAP_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    sD, uD, vD = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3)
    z1 = g(Z1)
    rK = c.st("simpld", [z1], "%s e. KEx" % RT)
    kpR = c.st("simprd", [z1], KPS(RT, NS))
    b0D = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (B0, D2))], "%s e. %s" % (B0, D2))
    from k41h import NF, Mm
    from k72a import NFM
    nfm = c.st("syl2anc", [g(om(NF)), g(om(Mm)), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (NF, Mm, NFM))], om(NFM))
    nsO = c.st("syl", [nfm, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (NFM, NS))], om(NS))
    # G lies in LW
    GT = "G e. %s" % KIa(RT, B0, "U")
    V3 = "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, B0, D2, D3)
    kl = c.st("syl2anc", [rK, c.st("3jca", [sD, b0D, uD], V3), p.st("kilw", [], "( ( %s e. KEx /\\ %s ) -> %s e. LW )" % (RT, V3, KIa(RT, B0, "U")))], "%s e. LW" % KIa(RT, B0, "U"))
    TRG = "( ( G e. %s /\\ %s e. LW ) -> G e. LW )" % (KIa(RT, B0, "U"), KIa(RT, B0, "U"))
    tr = p.st("ax-mp", [p.st("lwtr", [], "Tr LW"), p.st("trel", [], "( Tr LW -> %s )" % TRG)], TRG)
    gL = c.st("syl2anc", [g(GT), kl, tr], "G e. LW")
    # BODYr is a function from valuations to LW
    BB = lambda v: "if ( %s e. LW , %s , (/) )" % (AWG(v), AWG(v))
    cv = Ctx(p, (c.t, "v0 e. %s" % D2))
    bl = cv.st("ifclda", [p.st("simpr", [], "( ( %s /\\ %s e. LW ) -> %s e. LW )" % (cv.H, AWG("v0"), AWG("v0"))),
                          p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. %s e. LW ) -> (/) e. LW )" % (cv.H, AWG("v0")))], "%s e. LW" % BB("v0"))
    assert BODYr == "( v0 e. %s |-> %s )" % (D2, BB("v0"))
    fm = c.st("fmptd", [bl, p.st("eqid", [], "%s = %s" % (BODYr, BODYr))], "%s : %s --> LW" % (BODYr, D2))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                        p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, BODYr, FD, BODYr, D2))], "( %s e. %s <-> %s : %s --> LW )" % (BODYr, FD, BODYr, D2))
    bF = c.st("mpbird", [fm, c.st("a1i", [em], "( %s e. %s <-> %s : %s --> LW )" % (BODYr, FD, BODYr, D2))], "%s e. %s" % (BODYr, FD))
    # kcuapp
    XQ = lambda e, r: "A. q e. ( ( KXt ` %s ) ` <. %s , <. s , <. %s , V >. >. >. ) ( KAw ` <. ( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , V >. >. >. >. ) , <. %s , q >. >. ) = ( %s ` q )" % (e, NS, r, e, NS, BODYr, r, NS, BODYr)
    XR = lambda e: "A. r e. %s ( %s -> %s )" % (D2, KPS(e, NS), XQ(e, "r"))
    k1 = c.st("mpd", [c.st("jca", [c.st("jca", [sD, vD], "( s e. %s /\\ V e. %s )" % (D1, D3)), bF], "( ( s e. %s /\\ V e. %s ) /\\ %s e. %s )" % (D1, D3, BODYr, FD)),
                      c.st("syl", [nsO, p.st("kcuapp", [], "( %s e. _om -> ( ( ( s e. %s /\\ V e. %s ) /\\ %s e. %s ) -> A. e e. KEx %s ) )" % (NS, D1, D3, BODYr, FD, XR("e")))],
                           "( ( ( s e. %s /\\ V e. %s ) /\\ %s e. %s ) -> A. e e. KEx %s )" % (D1, D3, BODYr, FD, XR("e")))], "A. e e. KEx %s" % XR("e"))
    k2 = rsp_at(p, c, "e", RT, "KEx", XR, k1, rK)
    k3 = rsp_at(p, c, "r", B0, D2, lambda r: "( %s -> %s )" % (KPS(RT, NS), XQ(RT, r)), k2, b0D)
    k4 = c.st("mpd", [kpR, k3], XQ(RT, B0))
    assert XQ(RT, B0) == "A. q e. %s %s = ( %s ` q )" % (XTr(B0, "V"), AWR("q"), BODYr)
    cq = Ctx(p, (c.t, "q e. %s" % XTr(B0, "V")))
    L = lambda lab, st: up(p, lab, st, [c.H, cq.H])
    qX = cq.get("q e. %s" % XTr(B0, "V"))
    a1 = p.st("r19.21bi", [k4], "( %s -> %s = ( %s ` q ) )" % (cq.H, AWR("q"), BODYr))
    # q is a valuation ( kxtsh )
    SHq = "( q e. %s /\\ A. w e. _om ( q ` ( %s +o w ) ) = ( %s ` w ) )" % (D2, NS, B0)
    XS = lambda e, r: "A. q e. ( ( KXt ` %s ) ` <. %s , <. s , <. %s , V >. >. >. ) ( q e. %s /\\ A. w e. _om ( q ` ( %s +o w ) ) = ( %s ` w ) )" % (e, NS, r, D2, NS, r)
    XSR = lambda e: "A. r e. %s ( %s -> %s )" % (D2, KPS(e, NS), XS(e, "r"))
    s1 = c.st("mpd", [c.st("jca", [sD, vD], "( s e. %s /\\ V e. %s )" % (D1, D3)),
                      c.st("syl", [nsO, p.st("kxtsh", [], "( %s e. _om -> ( ( s e. %s /\\ V e. %s ) -> A. e e. KEx %s ) )" % (NS, D1, D3, XSR("e")))],
                           "( ( s e. %s /\\ V e. %s ) -> A. e e. KEx %s )" % (D1, D3, XSR("e")))], "A. e e. KEx %s" % XSR("e"))
    s2 = rsp_at(p, c, "e", RT, "KEx", XSR, s1, rK)
    s3 = rsp_at(p, c, "r", B0, D2, lambda r: "( %s -> %s )" % (KPS(RT, NS), XS(RT, r)), s2, b0D)
    s4 = c.st("mpd", [kpR, s3], XS(RT, B0))
    qD = cq.st("simpld", [p.st("r19.21bi", [s4], "( %s -> %s )" % (cq.H, SHq))], "q e. %s" % D2)
    bq = cq.st("ifclda", [p.st("simpr", [], "( ( %s /\\ %s e. LW ) -> %s e. LW )" % (cq.H, AWG("q"), AWG("q"))),
                          p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. %s e. LW ) -> (/) e. LW )" % (cq.H, AWG("q")))], "%s e. LW" % BB("q"))
    a2 = cq.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (BODYr, BODYr)), p.st("!cong", [], "( v0 = q -> %s = %s )" % (BB("v0"), BB("q"))), qD, cq.st("elexd", [bq], "%s e. _V" % BB("q"))],
               "( %s ` q ) = %s" % (BODYr, BB("q")))
    aw = cq.st("syl3anc", [L(nsO, om(NS)), L(gL, "G e. LW"), cq.st("a1i", [p.st("fvex", [], "( %s ` q ) e. _V" % CT)], "( %s ` q ) e. _V" % CT),
                           p.st("kawlw2", [], "( ( %s e. _om /\\ G e. LW /\\ ( %s ` q ) e. _V ) -> %s e. LW )" % (NS, CT, AWG("q")))], "%s e. LW" % AWG("q"))
    a3 = cq.st("iftrued", [aw], "%s = %s" % (BB("q"), AWG("q")))
    p.st("ralrimiva", [cq.st("3eqtrd", [a1, a2, a3], "%s = %s" % (AWR("q"), AWG("q")))], "( %s -> %s )" % (c.H, KRECAP_C))
    p.done()


if __name__ == "__main__":
    gen_krecapw()
    open("k96e.msrc", "w").write("\n".join(kh.L) + "\n")
