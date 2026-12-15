#!/usr/bin/env python3
"""Step 4b (k24, fourteenth part): the terms of the children of the tree a
constructor builds (the branch valuation, the child, the index values the
branch asks) and their semantic hypotheses, used by k28p's ` kchcb ` .
The earlier proof of ` kchcb ` here assumed ` HBR ` , an equation between
binder sets over different bases that cannot hold once a recursive field
with a value precedes another; k28p restates it.  Writes k24n.msrc
(empty)."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k15d import KIg, LL
from k24a import KXT, SH, KSB, BDy, DM, UT, LB, RP, NY, VQ, BR, VY, CX, CXbody, ZR, LAB, CHV, FIb, VIB, PAR
from k24b import Aa, Pp, Qq, Mm, Co, fo, I_, NN, G3, G3R, UTD3, g3_at
from k24i import KLAB_H, KLAB_C, SHv, SHw, PF
from k24l import KVYXT_H, KVYXT_C
from k24m import KXTFLD_H, KXTFLD_C, KFIBFD_H, KPVPOS_H, KPVPOS_C, DMe
from k24j import KSPF_H, KSPF_C, Z0 as Z0J
from k24h import KSP_H, CONC as KSP_C

CJ, fJ = Co("J"), fo("J")
BJ = "( ( KBd ` %s ) ` %s )" % (CJ, Pp)
K1 = "( 1st ` y )"
dmK = lambda k: DM("D", "J", k)
NYK = lambda k: NY(dmK(k))
BK = lambda k: BDy(dmK(k), NYK(k))
GK = lambda k: "( c' e. _om |-> ( %s KAg ( KSb ` <. %s , suc c' >. ) ) )" % (BK(k), NN)
IC = "<. 2o , <. %s , %s >. >." % (I_, LL)
SHk = lambda k: SH("z", KSB(fJ, k))
ZRz = ZR("D", "J", "z")
LABz = LAB("D", "J", "z")
ZRu = ZRz.replace("( v e. _om |-> ", "( u e. _om |-> ").replace("( v e. ", "( u e. ").replace("suc v >.", "suc u >.").replace("( z ` v )", "( z ` u )")
assert " v " not in ZRu, ZRu
LABu = "<. J , ( %s KTu %s ) >." % (ZRu, fo("J"))
UTt = UT("D", "T")
RPJ = RP("D", "J")
HBR = "A. k e. %s %s = %s" % (RPJ, KXT(dmK("k"), NYK("k"), "S", SHk("k"), "U"), KXT(dmK("k"), NYK("k"), "S", SH(ZRu, KSB(fJ, "k")), UTt))
SPKb = lambda k: ("( ( A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KSp %s ) = %s ) /\\ ( A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( ( %s +o %s ) +o w ) >. /\\ A. o e. %s ( ( KNm ` ( %s KAg o ) ) ` Y ) = 1o ) )"
                  % (NN, BK(k), BK(k), NN, IC, Pp, BK(k), Qq, NYK(k), k, NN, BK(k)))
SPK = "A. k e. %s %s" % (RPJ, SPKb("k"))
TY = lambda k, kk: "( 1st ` ( 2nd ` ( <. %s , %s >. KTy %s ) ) )" % (Aa, GK(k), kk)
TYKb = lambda k, q, kk="k'": "A. %s e. %s %s e. %s" % (kk, NN, KIg("( %s ` %s )" % (GK(k), kk), q, "T"), KIg(TY(k, kk), q, "T"))
TYK = "A. k e. %s A. q e. %s %s" % (RPJ, KXT(dmK("k"), NYK("k"), "S", SHk("k"), "U"), TYKb("k", "q"))
NMP = "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (Pp, DMe(CJ, "k"))
AGR = "A. o e. Y ( T ` o ) = ( U ` o )"
CLA = "( ( KCl ` %s ) ` (/) ) = 1o" % Aa
UIV = "( U ` %s ) = %s" % (I_, VIB("D", "T"))
BRY = "y e. ( %s \" { %s } )" % (BR("D", "S", "T", SHv), LABz)
KCHCB_H = (KLAB_H, ((G3R, "%s e. _om" % Mm, CLA), (UIV, ("Y e. ~P _om", AGR, "-. %s e. Y" % I_)), NMP), ((HBR, SPK, TYK), BRY))

CHVy = CHV("D", "J", "S", "T", "z", "y")
PRy = "<. %s , y >." % LABz
VYy = VY("D", "S", "T", SHv, PRy)
FI = FIb("D", "S", "T")
M3 = {"A": Aa, "N": NN, "F": FI, "R": VYy, "G": GK(K1), "B": BK(K1)}
Wy = tsub(Z0J, M3)
CXy = CX("D", "S", "T", SHv, PRy)
KCHCB_C = "( ( %s e. %s /\\ %s e. ( %s ` %s ) ) /\\ ( %s = %s /\\ ( i e. %s |-> ( %s ` i ) ) = %s ) )" % (Wy, KXT(Aa, NN, "S", R0, "T"), CHVy, FI, Wy, PAR("D", Wy), SHv, Qq, Wy, CXy)


def xtsh2(p, c, E, El, R, Rl, N, Nl, kpsl, T, Tl, u, ul, kv="k"):
    """( H -> ( u e. D2 /\\ A. v e. _om ( u ` ( N +o v ) ) = ( R ` v ) ) ) from kxtsh (bound names a, b, q, v)"""
    CTXs = "( S e. %s /\\ %s e. %s )" % (D1, T, D3)
    concl = lambda e, r: "A. q e. %s ( q e. %s /\\ A. t e. _om ( q ` ( %s +o t ) ) = ( %s ` t ) )" % (KXT(e, N, "S", r, T), D2, N, r)
    body = lambda e, r: "( %s -> %s )" % (KPS(e, N, kv), concl(e, r))
    k = p.st("kxtsh", [], "( %s e. _om -> ( %s -> A. a e. KEx A. b e. %s %s ) )" % (N, CTXs, D2, body("a", "b")))
    ctx = c.st("jca", [c.get("S e. %s" % D1), Tl], CTXs)
    allr = c.st("sylc", [Nl, ctx, k], "A. a e. KEx A. b e. %s %s" % (D2, body("a", "b")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (E, body("a", "b"), body(E, "b"))),
                          p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (R, body(E, "b"), body(E, R)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. a e. KEx A. b e. %s %s -> %s ) )" % (E, R, D2, D2, body("a", "b"), body(E, R)))
    b = c.st("sylc", [c.st("jca", [El, Rl], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2)), allr, r2s], body(E, R))
    cc = c.st("mpd", [kpsl, b], concl(E, R))
    return rsp_at(p, c, "q", u, KXT(E, N, "S", R, T), lambda q: "( %s e. %s /\\ A. t e. _om ( %s ` ( %s +o t ) ) = ( %s ` t ) )" % (q, D2, q, N, R), cc, ul)


if __name__ == "__main__":
    open("k24n.msrc", "w").write("\n".join(kh.L) + "\n")
    print("wrote k24n.msrc")
