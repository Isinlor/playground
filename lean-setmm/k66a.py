#!/usr/bin/env python3
"""Step 4d (k66, first part): kbr0k, v1: at a label of constructor ` J ` , a
recursive field ` K ` without binders gives the branch ` <. K , (/) >. `
( ` kmbrim ` : the branches at ` K ` are the values of ` KCu ` of the constant
function ` 1o ` , which at no binders is ` 1o ` ).  Writes k66a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k57a import leaves_of
from k13b import KPS, trep, up
from k13c import rsp_at
from k24n import xtsh2
from k40b import UTD3
from k40c import G3, KVQXT_H, KLBEL_H, g3_at
from k42c import KVQXT_CX, X1, VQXT1, cg, BJ, UTt
from k42d import KZL_CTX, RPJ, fJ, dmK, NYK, VQX, BRX, Mm
from k63a import D1, D2, D3
from k64a import V1, kcu0c
del kh.L[:]

KBR0_H = (KZL_CTX, V1, "K e. %s" % RPJ)
KBR0_C = "<. K , (/) >. e. %s" % BRX
FJX = "( 1st ` ( 2nd ` ( 2nd ` ( ( 2nd ` ( 2nd ` D ) ) ` ( 1st ` X ) ) ) ) )"
VSH = lambda k, f: "( v e. _om |-> ( %s ` ( ( KSb ` <. %s , %s >. ) +o v ) ) )" % (VQX, f, k)
HH = "( h e. ( LW ^m _om ) |-> 1o )"
BODY = lambda k, J, f: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , %s >. >. >. >. )" % (trep(dmK(k), "J", J), trep(NYK(k), "J", J), HH, VSH(k, f), UTt)


def br_eq(p, c):
    """in a context extending KBR0_H's first two parts: ( c.H -> BRX = LamL k e. RPJ BODY ( k ) )"""
    g = c.get
    x1 = g("( 1st ` X ) = J")
    JX = "( 1st ` X )"
    RPX = "( KMrp ` <. D , %s >. )" % JX
    BRI = "%s = LamL k e. %s %s" % (BRX, RPX, BODY("k", JX, FJX))
    br = kasm.apply(p, c, "kmbrim", KLBEL_H, BRI, {})
    BRJ = "%s = LamL k e. %s %s" % (BRX, RPJ, BODY("k", "J", fJ))
    return c.st("mpbid", [br, c.st("syl", [x1, p.st("!cong", [], "( %s = J -> ( %s <-> %s ) )" % (JX, BRI, BRJ))], "( %s <-> %s )" % (BRI, BRJ))], BRJ)


def br_body(p, c, K, kR):
    """in a context extending KBR0_H's first two parts, for K with kR : ( c.H -> K e. RPJ ): ( c.H -> BODY ( K ) = 1o )"""
    g = c.get
    sS, sT, sU, sZ, sD, jM, g3, x1, ut = (g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("Z e. %s" % D2), g("D e. _V"), g("J e. %s" % Mm), g(G3),
                                          g("( 1st ` X ) = J"), g(UTD3))
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    # the body at K
    ny0 = rsp_at(p, c, "k", K, RPJ, lambda k: "%s = (/)" % NYK(k), g(V1), kR)
    B0 = BODY(K, "J", fJ)
    B1 = B0.replace("<. %s , <. %s" % (NYK(K), HH), "<. (/) , <. %s" % HH)
    HQ = "( q' e. %s |-> 1o )" % D2
    B2 = B1.replace(HH, HQ)
    r1 = c.st("syl", [ny0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NYK(K), B0, B1))], "%s = %s" % (B0, B1))
    hq = p.st("cbvmptv", [p.st("!cong", [], "( h = q' -> 1o = 1o )")], "%s = %s" % (HH, HQ))
    r2 = c.st("a1i", [p.st("ax-mp", [hq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (HH, HQ, B1, B2))], "%s = %s" % (B1, B2))], "%s = %s" % (B1, B2))
    # VQX is a valuation, so its shift is
    vq = kasm.apply(p, c, "kmvqxt", KVQXT_H, KVQXT_CX, {})
    vqX = cg(p, c, c.st("simpld", [vq], VQXT1), x1, X1, "J", VQXT1)
    vqD = c.st("simpld", [xtsh2(p, c, BJ, bK, "Z", sZ, fJ, fO, kpb, UTt, ut, VQX, vqX)], "%s e. %s" % (VQX, D2))
    L9 = leaves_of(KZL_CTX)[9]
    PRE = "A. o e. %s " % Mm
    assert L9.startswith(PRE)
    IN1 = L9[len(PRE):]
    l9j = rsp_at(p, c, "o", "J", Mm, lambda o: tinst(IN1, {"o": o}), g(L9), jM)
    IN2 = tinst(IN1, {"o": "J"})
    PRE2 = "A. k e. %s " % RPJ
    assert IN2.startswith(PRE2)
    IN3 = IN2[len(PRE2):]
    l9k = rsp_at(p, c, "k", K, RPJ, lambda k: tinst(IN3, {"k": k}), l9j, kR)
    dk = c.st("simp1d", [l9k], "%s e. KEx" % dmK(K))
    jV = c.st("elexd", [jM], "J e. _V")
    kss = c.st("syl2anc", [sD, jV, p.st("kmrpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, fJ))], "%s C_ %s" % (RPJ, fJ))
    kF = c.st("sseldd", [kss, kR], "%s e. %s" % (K, fJ))
    KG = "( KSb ` <. %s , %s >. )" % (fJ, K)
    kgO = c.st("simpld", [c.st("syl2anc", [fO, kF, p.st("ksbkg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (fJ, K, fJ, KG, K, KG, fJ))],
                               "( %s e. _om /\\ ( %s +o %s ) = %s )" % (KG, K, KG, fJ))], "%s e. _om" % KG)
    PW = "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (VQX, KG)
    pw = c.st("syl2anc", [vqD, kgO, p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (VQX, D2, KG, PW, D2))], "%s e. %s" % (PW, D2))
    cbw = p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o v ) ) )" % (VQX, KG, VQX, KG))], "%s = %s" % (PW, VSH(K, fJ)))
    vsd = c.st("eqeltrrd", [c.st("a1i", [cbw], "%s = %s" % (PW, VSH(K, fJ))), pw], "%s e. %s" % (VSH(K, fJ), D2))
    l1 = c.st("a1i", [p.st("mp2an", [p.st("lw2o", [], "2o e. LW"), p.st("1oel2o", [], "1o e. 2o"), p.st("lwel", [], "( ( 2o e. LW /\\ 1o e. 2o ) -> 1o e. LW )")], "1o e. LW")], "1o e. LW")
    kk = kcu0c(p, sS, dk, c, [c.H], "1o", l1, VSH(K, fJ), vsd, UTt, ut, K)
    return c.st("eqtrd", [c.st("eqtrd", [r1, r2], "%s = %s" % (B0, B2)), kk], "%s = 1o" % B0)


def gen_kbr0k():
    p = P("kbr0k", "v1: a recursive field without binders gives the branch ` <. K , (/) >. ` at a label of its constructor.")
    c = Ctx(p, KBR0_H)
    kR = c.get("K e. %s" % RPJ)
    brj = br_eq(p, c)
    bk = br_body(p, c, "K", kR)
    B0 = BODY("K", "J", fJ)
    zin = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), bk], "(/) e. %s" % B0)
    LAM = "LamL k e. %s %s" % (RPJ, BODY("k", "J", fJ))
    ol = c.st("syl2anc", [kR, zin, p.st("opellaml", [p.st("!cong", [], "( k = K -> %s = %s )" % (BODY("k", "J", fJ), B0))], "( ( K e. %s /\\ (/) e. %s ) -> <. K , (/) >. e. %s )" % (RPJ, B0, LAM))],
              "<. K , (/) >. e. %s" % LAM)
    c.st("eleqtrrd", [ol, brj], KBR0_C)
    p.done()


if __name__ == "__main__":
    gen_kbr0k()
    open("k66a.msrc", "w").write("\n".join(kh.L) + "\n")
