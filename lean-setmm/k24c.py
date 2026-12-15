#!/usr/bin/env python3
"""Step 4b (k24, third part): the W-type of the trees lies in ` LW `
( kwtlw ) and in a Grothendieck universe containing _om and the domains of
the fields and of the recursive fields' binders ( kwtu ); the coherent trees
with given root index values are trees ( kcyss ).  Writes k24c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, FD, W, KI, KPS, up
from k13c import XT, ral_intro, rsp_at
from k15b import dpr, R0
from k24a import (ONE, KCU, KXT, SH, KSB, Bo, DM, UT, LB, RP, NY, VQ, BR, RX, CX, WT, CO, CObody, CY, PAR, ROOT)
from k24b import (Aa, Pp, Qq, Mm, fo, I_, NN, G3, G3R, DOMSL, DOMSB, LBH, LBHU, KBR_H, KBRU_H, INNER)

HD = (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), (("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq), KPS(Aa, NN)))
WTH = (HD[0], HD[1], ((G3, G3R), "Z e. %s" % D2, "%s e. _om" % Mm))
UB = ("U e. Univ", "_om e. U", ("%s e. U" % Mm, "1o e. U", (DOMSL("U"), DOMSB("U"))))
WTHU = (HD[0], HD[1], ((G3, G3R), "Z e. %s" % D2, UB))
WTT = WT("D", "S", "T", "Z")
LBt, BRt = LB("D", "S", "T", "Z"), BR("D", "S", "T", "Z")


def lw_facts(p):
    om = p.st("lwom", [], "_om e. LW")
    return p.st("lwuniv", [], "LW e. Univ"), om


def gen_kwtlw():
    p = P("kwtlw", "The trees of an inductive declaration form a set in ` LW ` .")
    c = Ctx(p, WTH)
    lu, om = lw_facts(p)
    lbl = kasm.apply(p, c, "klblw", LBH, "%s e. LW" % LBt, {})

    def pb(c2):
        H = tinst(KBR_H, {"X": "x"})
        return kasm.apply(p, c2, "kbrlw", H, "( %s \" { x } ) e. LW" % BRt, {})
    al = ral_intro(p, c, "b", "x", LBt, lambda b: "( %s \" { %s } ) e. LW" % (BRt, b), pb)
    h = c.st("3jca", [c.st("a1i", [lu], "LW e. Univ"), c.st("a1i", [om], "_om e. LW"), c.st("jca", [lbl, al], "( %s e. LW /\\ A. b e. %s ( %s \" { b } ) e. LW )" % (LBt, LBt, BRt))],
             "( LW e. Univ /\\ _om e. LW /\\ ( %s e. LW /\\ A. b e. %s ( %s \" { b } ) e. LW ) )" % (LBt, LBt, BRt))
    c.st("syl", [h, p.st("lwtu", [p.st("fvex", [], "%s e. _V" % LBt), p.st("fvex", [], "%s e. _V" % BRt)], "( ( LW e. Univ /\\ _om e. LW /\\ ( %s e. LW /\\ A. b e. %s ( %s \" { b } ) e. LW ) ) -> %s e. LW )" % (LBt, LBt, BRt, WTT))], "%s e. LW" % WTT)
    p.done()


def gen_kwtu():
    p = P("kwtu", "The trees of an inductive declaration form a set in a Grothendieck universe containing _om and the domains of the fields and of the binders of the recursive fields' domains.")
    c = Ctx(p, WTHU)
    lbl = kasm.apply(p, c, "klbu", LBHU, "%s e. U" % LBt, {})

    def pb(c2):
        H = tinst(KBRU_H, {"X": "x"})
        return kasm.apply(p, c2, "kbru", H, "( %s \" { x } ) e. U" % BRt, {})
    al = ral_intro(p, c, "b", "x", LBt, lambda b: "( %s \" { %s } ) e. U" % (BRt, b), pb)
    h = c.st("3jca", [c.get("U e. Univ"), c.get("_om e. U"), c.st("jca", [lbl, al], "( %s e. U /\\ A. b e. %s ( %s \" { b } ) e. U )" % (LBt, LBt, BRt))],
             "( U e. Univ /\\ _om e. U /\\ ( %s e. U /\\ A. b e. %s ( %s \" { b } ) e. U ) )" % (LBt, LBt, BRt))
    c.st("syl", [h, p.st("lwtu", [p.st("fvex", [], "%s e. _V" % LBt), p.st("fvex", [], "%s e. _V" % BRt)], "( ( U e. Univ /\\ _om e. U /\\ ( %s e. U /\\ A. b e. %s ( %s \" { b } ) e. U ) ) -> %s e. U )" % (LBt, LBt, BRt, WTT))], "%s e. U" % WTT)
    p.done()


def gen_kcyss():
    p = P("kcyss", "The coherent trees with given root index values are trees.")
    c = Ctx(p, (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), "z e. %s" % D2))
    g = c.get
    sS, sT, sD, sz = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V"), g("z e. %s" % D2)
    Zp = PAR("D", "z")
    Wp = WT("D", "S", "T", Zp)
    cy = CY("D", "S", "T", "z")
    cob = CObody("D", "S", "T", Zp)
    zV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % Zp)], "%s e. _V" % Zp)
    cv = c.st("syl22anc", [sD, c.st("elexd", [sS], "S e. _V"), c.st("elexd", [sT], "T e. _V"), zV,
                           p.st("kcoval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (Zp, CO("D", "S", "T", Zp), cob))],
              "%s = %s" % (CO("D", "S", "T", Zp), cob))
    s1 = p.st("ssrab2", [], "%s C_ %s" % (cy, CO("D", "S", "T", Zp)))
    s2 = c.st("eqsstrd", [cv, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (cob, Wp))], "%s C_ %s" % (cob, Wp))], "%s C_ %s" % (CO("D", "S", "T", Zp), Wp))
    c.st("sstrd", [c.st("a1i", [s1], "%s C_ %s" % (cy, CO("D", "S", "T", Zp))), s2], "%s C_ %s" % (cy, Wp))
    p.done()


if __name__ == "__main__":
    gen_kwtlw()
    gen_kwtu()
    gen_kcyss()
    open("k24c.msrc", "w").write("\n".join(kh.L) + "\n")
