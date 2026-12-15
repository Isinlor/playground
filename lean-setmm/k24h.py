#!/usr/bin/env python3
"""Step 4b (k24, eighth part): a valuation reached through ` N + K `
binders is reached through the last ` K ` of them over its own shift by
` K ` , which is reached through the first ` N ` ( kxtsplit ).
Writes k24h.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, up
from k13c import rsp_at
from k24a import KXT
from k24b import kxtsh_q

SHX = "( w e. _om |-> ( X ` ( K +o w ) ) )"
BDN = "( ( KBd ` E ) ` N )"
NK = "( N +o K )"
KSP_H = (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), (("E e. KEx", "%s e. KEx" % BDN), ("N e. _om", "K e. _om"), KPS("E", NK)), "X e. %s" % KXT("E", NK, "S", "R", "T"))
CONC = "( %s e. %s /\\ X e. %s )" % (SHX, KXT("E", "N", "S", "R", "T"), KXT(BDN, "K", "S", SHX, "T"))


def gen_kxtsplit():
    p = P("kxtsplit", "A valuation reached through ` N + K ` binders is reached through the last ` K ` of them over its own shift by ` K ` , which is reached through the first ` N ` .")
    c = Ctx(p, KSP_H)
    g = c.get
    sS, sR, sT, sE, bE, sN, sK, kp, xX = (g("S e. %s" % D1), g("R e. %s" % D2), g("T e. %s" % D3), g("E e. KEx"), g("%s e. KEx" % BDN), g("N e. _om"), g("K e. _om"), g(KPS("E", NK)),
                                         g("X e. %s" % KXT("E", NK, "S", "R", "T")))
    PX = "( ( ( ( S e. %s /\\ R e. %s /\\ T e. %s ) /\\ ( ( E e. KEx /\\ %s ) /\\ ( N e. _om /\\ K e. _om ) ) ) /\\ X e. %s ) -> %s e. %s )" % (
        D1, D2, D3, KPS("E", NK), KXT("E", NK, "S", "R", "T"), SHX, KXT("E", "N", "S", "R", "T"))
    h1 = c.st("jca", [c.st("jca", [c.st("3jca", [sS, sR, sT], "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)),
                                   c.st("jca", [c.st("jca", [sE, kp], "( E e. KEx /\\ %s )" % KPS("E", NK)), c.st("jca", [sN, sK], "( N e. _om /\\ K e. _om )")],
                                         "( ( E e. KEx /\\ %s ) /\\ ( N e. _om /\\ K e. _om ) )" % KPS("E", NK))],
                             "( ( S e. %s /\\ R e. %s /\\ T e. %s ) /\\ ( ( E e. KEx /\\ %s ) /\\ ( N e. _om /\\ K e. _om ) ) )" % (D1, D2, D3, KPS("E", NK))), xX],
              PX[2:PX.index(" ) -> ")] + " )")
    p1 = c.st("syl", [h1, p.st("kparxt", [], PX)], "%s e. %s" % (SHX, KXT("E", "N", "S", "R", "T")))
    nw = c.st("syl2anc", [sN, sK, p.st("nnaword1", [], "( ( N e. _om /\\ K e. _om ) -> N C_ %s )" % NK)], "N C_ %s" % NK)
    kpn = c.st("mpd", [kp, c.st("syl", [nw, p.st("ssralv", [], "( N C_ %s -> ( %s -> %s ) )" % (NK, KPS("E", NK), KPS("E", "N")))], "( %s -> %s )" % (KPS("E", NK), KPS("E", "N")))], KPS("E", "N"))
    IU = "U_ g e. %s %s" % (KXT("E", "N", "S", "R", "T"), KXT(BDN, "K", "S", "g", "T"))
    BODY = lambda e, r: "( %s -> %s = U_ g e. %s %s )" % (KPS(e, "N"), KXT(e, NK, "S", r, "T"), KXT(e, "N", "S", r, "T"), KXT("( ( KBd ` %s ) ` N )" % e, "K", "S", "g", "T"))
    kc = p.st("kxtcmp", [], "( N e. _om -> ( ( ( S e. %s /\\ T e. %s ) /\\ K e. _om ) -> A. e e. KEx A. r e. %s %s ) )" % (D1, D3, D2, BODY("e", "r")))
    al = c.st("sylc", [sN, c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), sK], "( ( S e. %s /\\ T e. %s ) /\\ K e. _om )" % (D1, D3)), kc], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (BODY("e", "r"), BODY("E", "r"))), p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (BODY("E", "r"), BODY("E", "R")))],
               "( ( E e. KEx /\\ R e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (D2, D2, BODY("e", "r"), BODY("E", "R")))
    b = c.st("mpd", [kpn, c.st("sylc", [c.st("jca", [sE, sR], "( E e. KEx /\\ R e. %s )" % D2), al, r2], BODY("E", "R"))], "%s = %s" % (KXT("E", NK, "S", "R", "T"), IU))
    x1 = c.st("eleqtrd", [xX, b], "X e. %s" % IU)
    x2 = c.st("sylib", [x1, p.st("eliun", [], "( X e. %s <-> E. g e. %s X e. %s )" % (IU, KXT("E", "N", "S", "R", "T"), KXT(BDN, "K", "S", "g", "T")))],
              "E. g e. %s X e. %s" % (KXT("E", "N", "S", "R", "T"), KXT(BDN, "K", "S", "g", "T")))
    GL = "X e. %s" % KXT(BDN, "K", "S", SHX, "T")
    c2t0 = (c.t, "g e. %s" % KXT("E", "N", "S", "R", "T"))
    c2 = Ctx(p, (c2t0, "X e. %s" % KXT(BDN, "K", "S", "g", "T")))
    ch2 = [c.H, tstr(c2t0), c2.H]
    L = lambda lab, st: up(p, lab, st, ch2)
    gX, xg = c2.get("g e. %s" % KXT("E", "N", "S", "R", "T")), c2.get("X e. %s" % KXT(BDN, "K", "S", "g", "T"))
    gD = c2.st("simpld", [kxtsh_q(p, c2, "E", L(sE, "E e. KEx"), "R", L(sR, "R e. %s" % D2), "N", L(sN, "N e. _om"), L(kpn, KPS("E", "N")), "T", L(sT, "T e. %s" % D3), "g", gX)], "g e. %s" % D2)
    kpb = c2.st("syl2anc", [c2.st("jca", [L(sE, "E e. KEx"), L(kp, KPS("E", NK))], "( E e. KEx /\\ %s )" % KPS("E", NK)), c2.st("jca", [L(sN, "N e. _om"), L(sK, "K e. _om")], "( N e. _om /\\ K e. _om )"),
                            p.st("kpsbd", [], "( ( ( E e. KEx /\\ %s ) /\\ ( N e. _om /\\ K e. _om ) ) -> %s )" % (KPS("E", NK), KPS(BDN, "K")))], KPS(BDN, "K"))
    sh = c2.st("simprd", [kxtsh_q(p, c2, BDN, L(bE, "%s e. KEx" % BDN), "g", gD, "K", L(sK, "K e. _om"), kpb, "T", L(sT, "T e. %s" % D3), "X", xg)],
               "A. y e. _om ( X ` ( K +o y ) ) = ( g ` y )")
    c3 = Ctx(p, (c2.t, "w e. _om"))
    e3 = rsp_at(p, c3, "y", "w", "_om", lambda y: "( X ` ( K +o %s ) ) = ( g ` %s )" % (y, y), up(p, sh, "A. y e. _om ( X ` ( K +o y ) ) = ( g ` y )", [c2.H, c3.H]), c3.get("w e. _om"))
    me = p.st("mpteq2dva", [c3.st("eqcomd", [e3], "( g ` w ) = ( X ` ( K +o w ) )")], "( %s -> ( w e. _om |-> ( g ` w ) ) = %s )" % (c2.H, SHX))
    gfn = c2.st("syl", [c2.st("syl", [gD, p.st("elmapi", [], "( g e. %s -> g : _om --> LW )" % D2)], "g : _om --> LW"), p.st("ffn", [], "( g : _om --> LW -> g Fn _om )")], "g Fn _om")
    ge = c2.st("sylib", [gfn, p.st("dffn5", [], "( g Fn _om <-> g = ( w e. _om |-> ( g ` w ) ) )")], "g = ( w e. _om |-> ( g ` w ) )")
    gs = c2.st("eqtrd", [ge, me], "g = %s" % SHX)
    gl = c2.st("mpbid", [xg, c2.st("syl", [gs, p.st("!cong", [], "( g = %s -> ( X e. %s <-> %s ) )" % (SHX, KXT(BDN, "K", "S", "g", "T"), GL))], "( X e. %s <-> %s )" % (KXT(BDN, "K", "S", "g", "T"), GL))], GL)
    rl = p.st("rexlimdva", [p.st("ex", [gl], "( %s -> ( X e. %s -> %s ) )" % (tstr(c2t0), KXT(BDN, "K", "S", "g", "T"), GL))],
              "( %s -> ( E. g e. %s X e. %s -> %s ) )" % (c.H, KXT("E", "N", "S", "R", "T"), KXT(BDN, "K", "S", "g", "T"), GL))
    c.st("jca", [p1, c.st("mpd", [x2, rl], GL)], CONC)
    p.done()


if __name__ == "__main__":
    gen_kxtsplit()
    open("k24h.msrc", "w").write("\n".join(kh.L) + "\n")
