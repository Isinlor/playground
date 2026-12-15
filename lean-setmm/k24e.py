#!/usr/bin/env python3
"""Step 4b (k24, fifth part): the coherent trees are trees ( kcoss ) and
are closed under the constructor of the W-type when the children's root
index values are those their branches ask ( kcocl ).  Writes k24e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, up
from k24a import LB, BR, RX, CX, WT, CO, CObody, CLO, ROOT

HC = ("S e. %s" % D1, "T e. %s" % D3, "D e. _V")
LBt, BRt, WTt, COt = LB("D", "S", "T", "Z"), BR("D", "S", "T", "Z"), WT("D", "S", "T", "Z"), CO("D", "S", "T", "Z")
cob = CObody("D", "S", "T", "Z")
BX = "( %s \" { X } )" % BRt
MK = "( X LWm LamL y e. %s ( F ` y ) )" % BX
COH = "A. b e. %s %s = %s" % (BX, RX("D", "S", "T", "Z", ROOT("( F ` b )")), CX("D", "S", "T", "Z", "<. X , b >."))


def co_val(p, c):
    g = c.get
    return c.st("syl22anc", [g("D e. _V"), c.st("elexd", [g("S e. %s" % D1)], "S e. _V"), c.st("elexd", [g("T e. %s" % D3)], "T e. _V"), c.st("elexd", [g("Z e. %s" % D2)], "Z e. _V"),
                             p.st("kcoval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V ) ) -> %s = %s )" % (COt, cob))], "%s = %s" % (COt, cob))


def gen_kcoss():
    p = P("kcoss", "The coherent trees are trees.")
    c = Ctx(p, (HC, "Z e. %s" % D2))
    cv = co_val(p, c)
    c.st("eqsstrd", [cv, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (COt, WTt))
    p.done()


def gen_kcocl():
    p = P("kcocl", "The coherent trees are closed under the constructor of the W-type when each child's root index values are those its branch asks.")
    c = Ctx(p, (HC, ("Z e. %s" % D2, "X e. %s" % LBt), ("F e. ( %s ^m %s )" % (COt, BX), COH)))
    g = c.get
    cv = co_val(p, c)
    css = c.st("eqsstrd", [cv, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (cob, WTt))], "%s C_ %s" % (COt, WTt))
    fw = c.st("sseldd", [c.st("syl2anc", [c.st("a1i", [p.st("ovex", [], "%s e. _V" % WTt)], "%s e. _V" % WTt), css,
                                          p.st("mapss", [], "( ( %s e. _V /\\ %s C_ %s ) -> ( %s ^m %s ) C_ ( %s ^m %s ) )" % (WTt, COt, WTt, COt, BX, WTt, BX))],
                                  "( %s ^m %s ) C_ ( %s ^m %s )" % (COt, BX, WTt, BX)), g("F e. ( %s ^m %s )" % (COt, BX))], "F e. ( %s ^m %s )" % (WTt, BX))
    MKb = lambda b, t: "( %s LWm LamL y e. ( %s \" { %s } ) ( %s ` y ) )" % (b, BRt, b, t)
    l0 = p.st("lwtcl", [p.st("fvex", [], "%s e. _V" % LBt), p.st("fvex", [], "%s e. _V" % BRt)],
              "( ( b e. %s /\\ t e. ( %s ^m ( %s \" { b } ) ) ) -> %s e. %s )" % (LBt, WTt, BRt, MKb("b", "t"), WTt))
    l1 = p.st("rgen2", [l0], "A. b e. %s A. t e. ( %s ^m ( %s \" { b } ) ) %s e. %s" % (LBt, WTt, BRt, MKb("b", "t"), WTt))
    l2 = c.st("syl", [g("X e. %s" % LBt), p.st("rspcv", [p.st("!cong", [], "( b = X -> ( A. t e. ( %s ^m ( %s \" { b } ) ) %s e. %s <-> A. t e. ( %s ^m %s ) %s e. %s ) )" % (WTt, BRt, MKb("b", "t"), WTt, WTt, BX, MKb("X", "t"), WTt))],
                                                      "( X e. %s -> ( A. b e. %s A. t e. ( %s ^m ( %s \" { b } ) ) %s e. %s -> A. t e. ( %s ^m %s ) %s e. %s ) )" % (LBt, LBt, WTt, BRt, MKb("b", "t"), WTt, WTt, BX, MKb("X", "t"), WTt))],
              "( A. b e. %s A. t e. ( %s ^m ( %s \" { b } ) ) %s e. %s -> A. t e. ( %s ^m %s ) %s e. %s )" % (LBt, WTt, BRt, MKb("b", "t"), WTt, WTt, BX, MKb("X", "t"), WTt))
    l3 = c.st("mpi", [l1, l2], "A. t e. ( %s ^m %s ) %s e. %s" % (WTt, BX, MKb("X", "t"), WTt))
    mw = c.st("syl", [fw, p.st("rspcv", [p.st("!cong", [], "( t = F -> ( %s e. %s <-> %s e. %s ) )" % (MKb("X", "t"), WTt, MK, WTt))],
                                 "( F e. ( %s ^m %s ) -> ( A. t e. ( %s ^m %s ) %s e. %s -> %s e. %s ) )" % (WTt, BX, WTt, BX, MKb("X", "t"), WTt, MK, WTt))],
              "( A. t e. ( %s ^m %s ) %s e. %s -> %s e. %s )" % (WTt, BX, MKb("X", "t"), WTt, MK, WTt))
    mw = c.st("mpd", [l3, mw], "%s e. %s" % (MK, WTt))
    # every closed subset contains it
    c2 = Ctx(p, ((c.t, "u e. ~P %s" % WTt), CLO("D", "S", "T", "Z", "u")))
    ch2 = [c.H, tstr((c.t, "u e. ~P %s" % WTt)), c2.H]
    L = lambda lab, st: up(p, lab, st, ch2)
    # KCo C_ u
    c3 = Ctx(p, (c2.t, "w e. %s" % COt))
    ch3 = ch2 + [c3.H]
    wr = c3.st("eleqtrd", [c3.get("w e. %s" % COt), up(p, cv, "%s = %s" % (COt, cob), ch3)], "w e. %s" % cob)
    ALLu = lambda t: "A. u e. ~P %s ( %s -> %s e. u )" % (WTt, CLO("D", "S", "T", "Z", "u"), t)
    wa = c3.st("simprd", [c3.st("sylib", [wr, p.st("elrab", [p.st("!cong", [], "( t = w -> ( %s <-> %s ) )" % (ALLu("t"), ALLu("w")))],
                                                    "( w e. %s <-> ( w e. %s /\\ %s ) )" % (cob, WTt, ALLu("w")))], "( w e. %s /\\ %s )" % (WTt, ALLu("w")))], ALLu("w"))
    wu = c3.st("mpd", [c3.get(CLO("D", "S", "T", "Z", "u")), c3.st("mpd", [c3.get("u e. ~P %s" % WTt), c3.st("syl", [wa, p.st("rsp", [], "( %s -> ( u e. ~P %s -> ( %s -> w e. u ) ) )" % (ALLu("w"), WTt, CLO("D", "S", "T", "Z", "u")))],
                                                                                                     "( u e. ~P %s -> ( %s -> w e. u ) )" % (WTt, CLO("D", "S", "T", "Z", "u")))], "( %s -> w e. u )" % CLO("D", "S", "T", "Z", "u"))], "w e. u")
    cu = p.st("ex", [wu], "( %s -> ( w e. %s -> w e. u ) )" % (c2.H, COt))
    cus = p.st("ssrdv", [cu], "( %s -> %s C_ u )" % (c2.H, COt))
    fu = c2.st("sseldd", [c2.st("syl2anc", [c2.st("a1i", [p.st("vex", [], "u e. _V")], "u e. _V"), cus,
                                            p.st("mapss", [], "( ( u e. _V /\\ %s C_ u ) -> ( %s ^m %s ) C_ ( u ^m %s ) )" % (COt, COt, BX, BX))],
                                    "( %s ^m %s ) C_ ( u ^m %s )" % (COt, BX, BX)), L(g("F e. ( %s ^m %s )" % (COt, BX)), "F e. ( %s ^m %s )" % (COt, BX))], "F e. ( u ^m %s )" % BX)
    BA = lambda a: "( %s \" { %s } )" % (BRt, a)
    COHg = lambda a, gg: "A. b e. %s %s = %s" % (BA(a), RX("D", "S", "T", "Z", ROOT("( %s ` b )" % gg)), CX("D", "S", "T", "Z", "<. %s , b >." % a))
    MKg = lambda a, gg: "( %s LWm LamL y e. %s ( %s ` y ) )" % (a, BA(a), gg)
    BODY = lambda a, gg: "( %s -> %s e. u )" % (COHg(a, gg), MKg(a, gg))
    assert CLO("D", "S", "T", "Z", "u") == "A. a e. %s A. g e. ( u ^m %s ) %s" % (LBt, BA("a"), BODY("a", "g"))
    r1 = c2.st("syl", [L(g("X e. %s" % LBt), "X e. %s" % LBt), p.st("rspcv", [p.st("!cong", [], "( a = X -> ( A. g e. ( u ^m %s ) %s <-> A. g e. ( u ^m %s ) %s ) )" % (BA("a"), BODY("a", "g"), BX, BODY("X", "g")))],
                                                                        "( X e. %s -> ( %s -> A. g e. ( u ^m %s ) %s ) )" % (LBt, CLO("D", "S", "T", "Z", "u"), BX, BODY("X", "g")))],
                       "( %s -> A. g e. ( u ^m %s ) %s )" % (CLO("D", "S", "T", "Z", "u"), BX, BODY("X", "g")))
    r2 = c2.st("mpd", [c2.get(CLO("D", "S", "T", "Z", "u")), r1], "A. g e. ( u ^m %s ) %s" % (BX, BODY("X", "g")))
    r3 = c2.st("syl", [fu, p.st("rspcv", [p.st("!cong", [], "( g = F -> ( %s <-> %s ) )" % (BODY("X", "g"), BODY("X", "F")))],
                                 "( F e. ( u ^m %s ) -> ( A. g e. ( u ^m %s ) %s -> %s ) )" % (BX, BX, BODY("X", "g"), BODY("X", "F")))], "( A. g e. ( u ^m %s ) %s -> %s )" % (BX, BODY("X", "g"), BODY("X", "F")))
    r4 = c2.st("mpd", [r2, r3], BODY("X", "F"))
    assert COHg("X", "F") == COH and MKg("X", "F") == MK
    mu = c2.st("mpd", [L(g(COH), COH), r4], "%s e. u" % MK)
    al = p.st("ralrimiva", [p.st("ex", [mu], "( ( %s /\\ u e. ~P %s ) -> ( %s -> %s e. u ) )" % (c.H, WTt, CLO("D", "S", "T", "Z", "u"), MK))], "( %s -> %s )" % (c.H, ALLu(MK)))
    er = c.st("mpbird", [c.st("jca", [mw, al], "( %s e. %s /\\ %s )" % (MK, WTt, ALLu(MK))),
                         c.st("a1i", [p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (MK, ALLu("t"), ALLu(MK)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (MK, cob, MK, WTt, ALLu(MK)))],
                              "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (MK, cob, MK, WTt, ALLu(MK)))], "%s e. %s" % (MK, cob))
    c.st("eleqtrrd", [er, cv], "%s e. %s" % (MK, COt))
    p.done()


if __name__ == "__main__":
    gen_kcoss()
    gen_kcocl()
    open("k24e.msrc", "w").write("\n".join(kh.L) + "\n")
