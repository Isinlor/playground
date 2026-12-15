#!/usr/bin/env python3
"""Step 4c, M4 (k42, second part), ported from k28b: the children of a
coherent tree of a mutual block are coherent with the roots their branches
ask ( kmcoinv ).  Writes k42b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, up
from k13c import ral_intro, rsp_at
from k24a import ROOT
from k40a import MLB as LB, MBR as BR, MRX as RX, MCX as CX, MWT as WT, MCO as CO


HC = ("S e. %s" % D1, "T e. %s" % D3, "D e. _V")


LBt, BRt, WTt, COt = LB("D", "S", "T", "Z"), BR("D", "S", "T", "Z"), WT("D", "S", "T", "Z"), CO("D", "S", "T", "Z")


RXt = lambda a: RX("D", "S", "T", "Z", a)


CXt = lambda x: CX("D", "S", "T", "Z", x)


INV = lambda X, H, b: "( ( %s \" { %s } ) e. %s /\\ %s = %s )" % (H, b, COt, RXt(ROOT("( %s \" { %s } )" % (H, b))), CXt("<. %s , %s >." % (X, b)))


HPROP = lambda w: "A. c e. ( %s \" { %s } ) %s" % (BRt, ROOT(w), INV(ROOT(w), "( %s \" { 1o } )" % w, "c"))


HS = "{ w | %s }" % HPROP("w")


KCOINV_H = ((HC, "Z e. %s" % D2), ("X e. _V", "H e. _V"), "( X LWm H ) e. %s" % COt)


KCOINV_C = "A. b e. ( %s \" { X } ) %s" % (BRt, INV("X", "H", "b"))


def gen_kmcoinv():
    p = P("kmcoinv", "The children of a coherent tree are coherent trees with the root index values their branches ask.")
    c = Ctx(p, KCOINV_H)
    g = c.get
    BA = "( %s \" { a } )" % BRt
    CI = "( %s i^i %s )" % (COt, HS)
    L = "LamL y e. %s ( g ` y )" % BA
    T0 = "( a LWm %s )" % L
    CONDg = "A. b e. %s %s = %s" % (BA, RXt(ROOT("( g ` b )")), CXt("<. a , b >."))
    BODY = "( %s -> %s e. %s )" % (CONDg, T0, CI)
    CL = "A. a e. %s A. g e. ( %s ^m %s ) %s" % (LBt, CI, BA, BODY)
    H1 = "( ( %s /\\ %s /\\ %s ) /\\ Z e. %s )" % (HC + (D2,))
    sH1 = c.st("jca", [c.st("3jca", [g(x) for x in HC], "( %s /\\ %s /\\ %s )" % HC), g("Z e. %s" % D2)], H1)
    coV = p.st("fvex", [], "%s e. _V" % COt)
    LV = p.st("lwtftex", [p.st("fvex", [], "%s e. _V" % BRt)], "%s e. _V" % L)
    MSS = "( %s ^m %s ) C_ ( %s ^m %s )" % (CI, BA, COt, BA)
    mss = p.st("mp2an", [coV, p.st("inss1", [], "%s C_ %s" % (CI, COt)), p.st("mapss", [], "( ( %s e. _V /\\ %s C_ %s ) -> %s )" % (COt, CI, COt, MSS))], MSS)
    rt = p.st("lwmroot2", [p.st("vex", [], "a e. _V"), LV], "%s = a" % ROOT(T0))
    fn = p.st("lwmfun", [p.st("vex", [], "a e. _V"), LV], "( %s \" { 1o } ) = %s" % (T0, L))
    PH1 = "A. c e. %s %s" % (BA, INV("a", "( %s \" { 1o } )" % T0, "c"))
    PH2 = "A. c e. %s %s" % (BA, INV("a", L, "c"))
    e1 = p.st("!cong", [], "( %s = a -> ( %s <-> %s ) )" % (ROOT(T0), HPROP(T0), PH1))
    e2 = p.st("!cong", [], "( ( %s \" { 1o } ) = %s -> ( %s <-> %s ) )" % (T0, L, PH1, PH2))
    ab = p.st("bitri", [p.st("ax-mp", [rt, e1], "( %s <-> %s )" % (HPROP(T0), PH1)), p.st("ax-mp", [fn, e2], "( %s <-> %s )" % (PH1, PH2))], "( %s <-> %s )" % (HPROP(T0), PH2))
    elT = p.st("elabg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (T0, HPROP("w"), HPROP(T0)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (T0, T0, HS, HPROP(T0)))
    elT2 = p.st("ax-mp", [p.st("ovex", [], "%s e. _V" % T0), elT], "( %s e. %s <-> %s )" % (T0, HS, HPROP(T0)))
    elT3 = p.st("bitri", [elT2, ab], "( %s e. %s <-> %s )" % (T0, HS, PH2))

    def in_a(ca):
        def in_g(cg):
            cc = Ctx(p, (cg.t, CONDg))
            chain = [c.H, ca.H, cg.H, cc.H]
            L4 = lambda lab, st: up(p, lab, st, chain)
            aL = up(p, ca.get("a e. %s" % LBt), "a e. %s" % LBt, [ca.H, cg.H, cc.H])
            gM = up(p, cg.get("g e. ( %s ^m %s )" % (CI, BA)), "g e. ( %s ^m %s )" % (CI, BA), [cg.H, cc.H])
            cnd = cc.get(CONDg)
            gC = cc.st("sseldd", [cc.st("a1i", [mss], MSS), gM], "g e. ( %s ^m %s )" % (COt, BA))
            KH = "( ( %s /\\ %s /\\ %s ) /\\ ( Z e. %s /\\ a e. %s ) /\\ ( g e. ( %s ^m %s ) /\\ %s ) )" % (HC + (D2, LBt, COt, BA, CONDg))
            kh_ = cc.st("3jca", [cc.st("3jca", [L4(g(x), x) for x in HC], "( %s /\\ %s /\\ %s )" % HC),
                                 cc.st("jca", [L4(g("Z e. %s" % D2), "Z e. %s" % D2), aL], "( Z e. %s /\\ a e. %s )" % (D2, LBt)),
                                 cc.st("jca", [gC, cnd], "( g e. ( %s ^m %s ) /\\ %s )" % (COt, BA, CONDg))], KH)
            tC = cc.st("syl", [kh_, p.st("kmcocl", [], "( %s -> %s e. %s )" % (KH, T0, COt))], "%s e. %s" % (T0, COt))
            gf = cc.st("elmaprd", [gM], "g : %s --> %s" % (BA, CI))

            def in_c(cd):
                cE = cd.get("v e. %s" % BA)
                chd = [cc.H, cd.H]
                gfc = up(p, gf, "g : %s --> %s" % (BA, CI), chd)
                gcI = cd.st("ffvelcdmd", [gfc, cE], "( g ` v ) e. %s" % CI)
                gcC = cd.st("elin1d", [gcI], "( g ` v ) e. %s" % COt)
                rx = rsp_at(p, cd, "b", "v", BA, lambda b: "%s = %s" % (RXt(ROOT("( g ` %s )" % b)), CXt("<. a , %s >." % b)), up(p, cnd, CONDg, chd), cE)
                GC = "( ( g ` v ) e. %s /\\ %s = %s )" % (COt, RXt(ROOT("( g ` v )")), CXt("<. a , v >."))
                cj = cd.st("jca", [gcC, rx], GC)
                lb = cd.st("syl", [cE, p.st("lamlbeta", [p.st("!cong", [], "( y = v -> ( g ` y ) = ( g ` v ) )")], "( v e. %s -> ( %s \" { v } ) = ( g ` v ) )" % (BA, L))],
                           "( %s \" { v } ) = ( g ` v )" % L)
                bi = cd.st("syl", [lb, p.st("!cong", [], "( ( %s \" { v } ) = ( g ` v ) -> ( %s <-> %s ) )" % (L, INV("a", L, "v"), GC))], "( %s <-> %s )" % (INV("a", L, "v"), GC))
                return cd.st("mpbird", [cj, bi], INV("a", L, "v"))
            ph2 = ral_intro(p, cc, "c", "v", BA, lambda c_: INV("a", L, c_), in_c)
            tH = cc.st("mpbird", [ph2, cc.st("a1i", [elT3], "( %s e. %s <-> %s )" % (T0, HS, PH2))], "%s e. %s" % (T0, HS))
            tI = cc.st("elind", [tC, tH], "%s e. %s" % (T0, CI))
            return p.st("ex", [tI], "( %s -> %s )" % (cg.H, BODY))
        return ral_intro(p, ca, "g", "g", "( %s ^m %s )" % (CI, BA), lambda gg: BODY, in_g)
    cl = ral_intro(p, c, "a", "a", LBt, lambda a: "A. g e. ( %s ^m %s ) %s" % (CI, BA, BODY), in_a)
    sub = c.st("syl2anc", [sH1, cl, p.st("kmcoind", [], "( ( %s /\\ %s ) -> %s C_ %s )" % (H1, CL, COt, HS))], "%s C_ %s" % (COt, HS))
    XH = "( X LWm H )"
    xh = c.st("sseldd", [sub, g("%s e. %s" % (XH, COt))], "%s e. %s" % (XH, HS))
    el = c.st("a1i", [p.st("ax-mp", [p.st("ovex", [], "%s e. _V" % XH),
                                     p.st("elabg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (XH, HPROP("w"), HPROP(XH)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (XH, XH, HS, HPROP(XH)))],
                      "( %s e. %s <-> %s )" % (XH, HS, HPROP(XH)))], "( %s e. %s <-> %s )" % (XH, HS, HPROP(XH)))
    hp = c.st("mpbid", [xh, el], HPROP(XH))
    xV, hV = g("X e. _V"), g("H e. _V")
    r2 = c.st("syl2anc", [xV, hV, p.st("lwmroot2g", [], "( ( X e. _V /\\ H e. _V ) -> %s = X )" % ROOT(XH))], "%s = X" % ROOT(XH))
    f2 = c.st("syl2anc", [xV, hV, p.st("lwmfung", [], "( ( X e. _V /\\ H e. _V ) -> ( %s \" { 1o } ) = H )" % XH)], "( %s \" { 1o } ) = H" % XH)
    Q1 = "A. c e. ( %s \" { X } ) %s" % (BRt, INV("X", "( %s \" { 1o } )" % XH, "c"))
    Q2 = "A. c e. ( %s \" { X } ) %s" % (BRt, INV("X", "H", "c"))
    q1 = c.st("mpbid", [hp, c.st("syl", [r2, p.st("!cong", [], "( %s = X -> ( %s <-> %s ) )" % (ROOT(XH), HPROP(XH), Q1))], "( %s <-> %s )" % (HPROP(XH), Q1))], Q1)
    q2 = c.st("mpbid", [q1, c.st("syl", [f2, p.st("!cong", [], "( ( %s \" { 1o } ) = H -> ( %s <-> %s ) )" % (XH, Q1, Q2))], "( %s <-> %s )" % (Q1, Q2))], Q2)
    c.st("sylib", [q2, p.st("cbvralvw", [p.st("!cong", [], "( c = b -> ( %s <-> %s ) )" % (INV("X", "H", "c"), INV("X", "H", "b")))], "( %s <-> %s )" % (Q2, KCOINV_C))], KCOINV_C)
    p.done()


if __name__ == "__main__":
    gen_kmcoinv()
    open("k42b.msrc", "w").write("\n".join(kh.L) + "\n")
