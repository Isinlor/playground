#!/usr/bin/env python3
"""Step 4d (k79, second part): kxtcons, a valuation reached through ` N `
binders, consed with a value of the next binder's domain, is reached
through ` suc N ` binders ( ` kxtsnoc ` ).  kzvx: the entries of a rule
valuation after its last ` K ` binders (the fields), consed with a major
premise, are reached through a recursor type's ` suc N ` binders when the
first ` N ` binder types agree ( ` kxtsplit ` , ` kxtdm ` , ` kxtcons ` ).
Writes k79b.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from k13b import KPS
from k16a import DM, BD
from k24a import KXT
from k63a import D1, D2, D3
del kh.L[:]

XT = lambda m: KXT("E", m, "S", "R", "T")
KIg = lambda e, r: "( ( KI ` %s ) ` <. S , <. %s , T >. >. )" % (e, r)
KXTCONS_H = ((("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "N e. _om", KPS("E", "suc N"))), ("G e. %s" % XT("N"), "Y e. ( %s i^i LW )" % KIg(DM("E", "N"), "G")))
KXTCONS_C = "( G KCons Y ) e. %s" % XT("suc N")


def gen_kxtcons():
    p = P("kxtcons", "A valuation reached through ` N ` binders, consed with a value of the next binder's domain, is reached through one more binder.")
    c = Ctx(p, KXTCONS_H)
    g = c.get
    CTX = "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)
    DOMg = lambda gg: "( %s i^i LW )" % KIg(DM("E", "N"), gg)
    IU_y = lambda gg: "U_ y e. %s { ( %s KCons y ) }" % (DOMg(gg), gg)
    IU_g = "U_ g e. %s %s" % (XT("N"), IU_y("g"))
    SNC = "( ( %s /\\ ( E e. KEx /\\ N e. _om /\\ %s ) ) -> %s = %s )" % (CTX, KPS("E", "suc N"), XT("suc N"), IU_g)
    sn = c.st("syl2anc", [c.st("3jca", [g("S e. %s" % D1), g("R e. %s" % D2), g("T e. %s" % D3)], CTX), c.st("3jca", [g("E e. KEx"), g("N e. _om"), g(KPS("E", "suc N"))], "( E e. KEx /\\ N e. _om /\\ %s )" % KPS("E", "suc N")),
                          p.st("kxtsnoc", [], SNC)], "%s = %s" % (XT("suc N"), IU_g))
    GY = "( G KCons Y )"
    sB = p.st("ssiun2s", [p.st("!cong", [], "( y = Y -> { ( G KCons y ) } = { %s } )" % GY)], "( Y e. %s -> { %s } C_ %s )" % (DOMg("G"), GY, IU_y("G")))
    sC = p.st("ssiun2s", [p.st("!cong", [], "( g = G -> %s = %s )" % (IU_y("g"), IU_y("G")))], "( G e. %s -> %s C_ %s )" % (XT("N"), IU_y("G"), IU_g))
    sBC = c.st("sstrd", [c.st("syl", [g("Y e. %s" % DOMg("G")), sB], "{ %s } C_ %s" % (GY, IU_y("G"))), c.st("syl", [g("G e. %s" % XT("N")), sC], "%s C_ %s" % (IU_y("G"), IU_g))], "{ %s } C_ %s" % (GY, IU_g))
    gv = c.st("a1i", [p.st("ovex", [], "%s e. _V" % GY)], "%s e. _V" % GY)
    sin = c.st("sseldd", [sBC, c.st("syl", [gv, p.st("snidg", [], "( %s e. _V -> %s e. { %s } )" % (GY, GY, GY))], "%s e. { %s }" % (GY, GY))], "%s e. %s" % (GY, IU_g))
    c.st("eleqtrrd", [sin, sn], KXTCONS_C)
    p.done()


PFk = lambda W: "( w e. _om |-> ( %s ` ( K +o w ) ) )" % W
XTg = lambda e, m, r: KXT(e, m, "S", r, "T")
DMAG = "A. k e. N %s = %s" % (DM("E", "k"), DM("H", "k"))
KZVX_H = ((("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), (("E e. KEx", "%s e. KEx" % BD("E", "N")), ("N e. _om", "K e. _om"), KPS("E", "( N +o K )"))),
          (("H e. KEx", KPS("H", "suc N"), DMAG), ("W e. %s" % XTg("E", "( N +o K )", "R"), "M e. ( %s i^i LW )" % KIg(DM("H", "N"), PFk("W")))))
KZVX_C = "( %s KCons M ) e. %s" % (PFk("W"), XTg("H", "suc N", "R"))


def gen_kzvx():
    p = P("kzvx", "The entries of a valuation reached through a telescope's first ` N +o K ` binders after the last ` K ` , consed with a value of the next binder's domain of another telescope with the same first ` N ` binder types, are reached through ` suc N ` binders of that telescope.")
    c = Ctx(p, KZVX_H)
    g = c.get
    sS, rD, sT, eK, beK, nO, kO, kpE = g("S e. %s" % D1), g("R e. %s" % D2), g("T e. %s" % D3), g("E e. KEx"), g("%s e. KEx" % BD("E", "N")), g("N e. _om"), g("K e. _om"), g(KPS("E", "( N +o K )"))
    hK, kpH, dag, wX, mY = g("H e. KEx"), g(KPS("H", "suc N")), g(DMAG), g("W e. %s" % XTg("E", "( N +o K )", "R")), g("M e. ( %s i^i LW )" % KIg(DM("H", "N"), PFk("W")))
    CTX = "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)
    ctx = c.st("3jca", [sS, rD, sT], CTX)
    SPL = "( %s e. %s /\\ W e. %s )" % (PFk("W"), XTg("E", "N", "R"), KXT(BD("E", "N"), "K", "S", PFk("W"), "T"))
    SPH = "( ( %s /\\ ( ( E e. KEx /\\ %s e. KEx ) /\\ ( N e. _om /\\ K e. _om ) /\\ %s ) /\\ W e. %s ) -> %s )" % (CTX, BD("E", "N"), KPS("E", "( N +o K )"), XTg("E", "( N +o K )", "R"), SPL)
    sp = c.st("syl3anc", [ctx, c.st("3jca", [c.st("jca", [eK, beK], "( E e. KEx /\\ %s e. KEx )" % BD("E", "N")), c.st("jca", [nO, kO], "( N e. _om /\\ K e. _om )"), kpE],
                                    "( ( E e. KEx /\\ %s e. KEx ) /\\ ( N e. _om /\\ K e. _om ) /\\ %s )" % (BD("E", "N"), KPS("E", "( N +o K )"))), wX, p.st("kxtsplit", [], SPH)], SPL)
    pX = c.st("simpld", [sp], "%s e. %s" % (PFk("W"), XTg("E", "N", "R")))
    nk = c.st("syl2anc", [nO, kO, p.st("nnaword1", [], "( ( N e. _om /\\ K e. _om ) -> N C_ ( N +o K ) )")], "N C_ ( N +o K )")
    kpN = c.st("mpd", [kpE, c.st("syl", [nk, p.st("ssralv", [], "( N C_ ( N +o K ) -> ( %s -> %s ) )" % (KPS("E", "( N +o K )"), KPS("E", "N")))], "( %s -> %s )" % (KPS("E", "( N +o K )"), KPS("E", "N")))], KPS("E", "N"))
    kpHN = c.st("mpd", [kpH, c.st("a1i", [p.st("ax-mp", [p.st("sssucid", [], "N C_ suc N"), p.st("ssralv", [], "( N C_ suc N -> ( %s -> %s ) )" % (KPS("H", "suc N"), KPS("H", "N")))],
                                                     "( %s -> %s )" % (KPS("H", "suc N"), KPS("H", "N")))], "( %s -> %s )" % (KPS("H", "suc N"), KPS("H", "N")))], KPS("H", "N"))
    DMH = "( %s /\\ ( E e. KEx /\\ H e. KEx /\\ N e. _om ) /\\ ( %s /\\ %s /\\ A. k e. N %s = %s ) )" % (CTX, KPS("E", "N"), KPS("H", "N"), DM("E", "k"), DM("H", "k"))
    xd = c.st("syl", [c.st("3jca", [ctx, c.st("3jca", [eK, hK, nO], "( E e. KEx /\\ H e. KEx /\\ N e. _om )"), c.st("3jca", [kpN, kpHN, dag], "( %s /\\ %s /\\ A. k e. N %s = %s )" % (KPS("E", "N"), KPS("H", "N"), DM("E", "k"), DM("H", "k")))], DMH),
                      p.st("kxtdm", [], "( %s -> %s = %s )" % (DMH, XTg("E", "N", "R"), XTg("H", "N", "R")))], "%s = %s" % (XTg("E", "N", "R"), XTg("H", "N", "R")))
    pH = c.st("eleqtrd", [pX, xd], "%s e. %s" % (PFk("W"), XTg("H", "N", "R")))
    m = {"E": "H", "G": PFk("W"), "Y": "M"}
    kasm.apply(p, c, "kxtcons", tinst(KXTCONS_H, m), tinst(KXTCONS_C, m), {"%s e. %s" % (PFk("W"), XTg("H", "N", "R")): pH})
    p.done()


if __name__ == "__main__":
    gen_kxtcons()
    gen_kzvx()
    open("k79b.msrc", "w").write("\n".join(kh.L) + "\n")
