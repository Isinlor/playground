#!/usr/bin/env python3
"""Terms of the children of the tree a constructor of a mutual block builds
and their semantic hypotheses (the analogue of k24n's constants, which k28
and k30 import).  A recursive field ` k ` of constructor ` J ` has the target
former ` TGk ( k ) = KTg ` <. D , NAME >. ` (the name heading its domain's
codomain); the codomain's spine applies that former to the parameters and
its ` Q ` indices ( ` SPKb ` ), the arguments are typed by the target's type
( ` TYKb ` ); the per-target closedness ( ` CLAk ` ), value ( ` UIVk ` ) and
fresh names ( ` NIk ` ) are stated at the target, and for every former of the
block in the universal forms ` CLA ` , ` UIV ` , ` NI ` ."""
from k13b import KPS
from k15d import KIg, LL
from k24a import KXT, SH, KSB, BDy, NY
from k40a import mpr, DM, MUT as UT, MRP as RP, MBR as BR, MVY as VY, MCX as CX, MZR as ZR, MLAB as LAB, MCHV as CHV, MFI, MVI, MPAR, TGK
from k40d import NF
from k40f import SHv
from k24m import DMe

Dq = mpr("D")
Pp, Mm, fo, Co, NMS = Dq["P"], Dq["M"], Dq["f"], Dq["C"], Dq["NMS"]
CJ, fJ = Co("J"), fo("J")
BJ = "( ( KBd ` %s ) ` %s )" % (CJ, Pp)
K1 = "( 1st ` y )"
dmK = lambda k: DM("D", "J", k)
NYK = lambda k: NY(dmK(k))
BK = lambda k: BDy(dmK(k), NYK(k))
TGk = lambda k: TGK("D", "J", k)
Ak = lambda k: Dq["A"](TGk(k))
Qk = lambda k: Dq["Q"](TGk(k))
Ik = lambda k: Dq["I"](TGk(k))
NNk = lambda k: "( %s +o %s )" % (Pp, Qk(k))
GK = lambda k: "( c' e. _om |-> ( %s KAg ( KSb ` <. %s , suc c' >. ) ) )" % (BK(k), NNk(k))
ICk = lambda k: "<. 2o , <. %s , %s >. >." % (Ik(k), LL)
SHk = lambda k: SH("z", KSB(fJ, k))
ZRz = ZR("D", "J", "z")
LABz = LAB("D", "J", "z")
ZRu = ZRz.replace("( v e. _om |-> ", "( u e. _om |-> ").replace("( v e. ", "( u e. ").replace("suc v >.", "suc u >.").replace("( z ` v )", "( z ` u )")
assert " v " not in ZRu, ZRu
LABu = "<. J , ( %s KTu %s ) >." % (ZRu, fJ)
UTt = UT("D", "T")
RPJ = RP("D", "J")
HBR = "A. k e. %s %s = %s" % (RPJ, KXT(dmK("k"), NYK("k"), "S", SHk("k"), "U"), KXT(dmK("k"), NYK("k"), "S", SH(ZRu, KSB(fJ, "k")), UTt))
SPKb = lambda k: ("( ( A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KSp %s ) = %s ) /\\ ( A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( ( %s +o %s ) +o w ) >. /\\ A. o e. %s ( ( KNm ` ( %s KAg o ) ) ` Y ) = 1o ) )"
                  % (NNk(k), BK(k), BK(k), NNk(k), ICk(k), Pp, BK(k), Qk(k), NYK(k), k, NNk(k), BK(k)))
SPK = "A. k e. %s %s" % (RPJ, SPKb("k"))
TY = lambda k, kk: "( 1st ` ( 2nd ` ( <. %s , %s >. KTy %s ) ) )" % (Ak(k), GK(k), kk)
TYKb = lambda k, q, kk="k'": "A. %s e. %s %s e. %s" % (kk, NNk(k), KIg("( %s ` %s )" % (GK(k), kk), q, "T"), KIg(TY(k, kk), q, "T"))
TYK = "A. k e. %s A. q e. %s %s" % (RPJ, KXT(dmK("k"), NYK("k"), "S", SHk("k"), "U"), TYKb("k", "q"))
NMP = "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (Pp, DMe(CJ, "k"))
AGR = "A. o e. Y ( T ` o ) = ( U ` o )"
CLAk = lambda k: "( ( KCl ` %s ) ` (/) ) = 1o" % Ak(k)
UIVk = lambda k: "( U ` %s ) = %s" % (Ik(k), MVI("D", "T", TGk(k)))
NIk = lambda k: "-. %s e. Y" % Ik(k)
CLA = "A. e e. %s ( ( KCl ` %s ) ` (/) ) = 1o" % (NF, Dq["A"]("e"))
UIV = "A. e e. %s ( U ` %s ) = %s" % (NF, Dq["I"]("e"), MVI("D", "T", "e"))
NI = "( Y i^i %s ) = (/)" % NMS
TGF = "A. k e. %s %s e. %s" % (RPJ, TGk("k"), NF)
BRY = "y e. ( %s \" { %s } )" % (BR("D", "S", "T", SHv), LABz)

# ------------------------------------------------------------------ the block-level hypotheses and the per-target facts
from k13b import D1, D3
from k13c import rsp_at
from k40b import UTD3, FORM, nms_in
from k40c import G3, G3R

HAm = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3), ("D e. _V", "J e. %s" % Mm, UTD3), ((FORM, "%s e. _om" % Pp), (G3, G3R, CLA)))
HNm = (UIV, ("Y e. ~P _om", AGR, NI), (NMP, "%s e. _om" % Mm, TGF))


def tg_in(p, c, k, kl):
    """( H -> TGk ( k ) e. NF ) from TGF and ( H -> k e. RPJ )"""
    return rsp_at(p, c, "k", k, RPJ, lambda kk: "%s e. %s" % (TGk(kk), NF), c.get(TGF), kl)


def target_facts(p, c, k, kl):
    """the per-target facts of kmchild at recursive position k ( kl: ( H -> k e. RPJ ) ),
    from the block-level hypotheses FORM , CLA , UIV , NI , TGF in the context"""
    T_ = TGk(k)
    tgl = tg_in(p, c, k, kl)
    A, Q, I = Dq["A"], Dq["Q"], Dq["I"]
    bd = lambda v: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (A(v), Q(v), KPS(A(v), "( %s +o %s )" % (Pp, Q(v))))
    x = rsp_at(p, c, "e", T_, NF, bd, c.get(FORM), tgl)
    out = {"%s e. KEx" % Ak(k): c.st("simp1d", [x], "%s e. KEx" % Ak(k)), "%s e. _om" % Qk(k): c.st("simp2d", [x], "%s e. _om" % Qk(k)),
           KPS(Ak(k), NNk(k)): c.st("simp3d", [x], KPS(Ak(k), NNk(k)))}
    out[CLAk(k)] = rsp_at(p, c, "e", T_, NF, lambda v: "( ( KCl ` %s ) ` (/) ) = 1o" % A(v), c.get(CLA), tgl)
    out[UIVk(k)] = rsp_at(p, c, "e", T_, NF, lambda v: "( U ` %s ) = %s" % (I(v), MVI("D", "T", v)), c.get(UIV), tgl)
    nm = nms_in(p, c, T_, tgl)
    ic = c.st("a1i", [p.st("incom", [], "( Y i^i %s ) = ( %s i^i Y )" % (NMS, NMS))], "( Y i^i %s ) = ( %s i^i Y )" % (NMS, NMS))
    d2 = c.st("eqtr3d", [ic, c.get(NI)], "( %s i^i Y ) = (/)" % NMS)
    out[NIk(k)] = c.st("syl2anc", [d2, nm, p.st("disjel", [], "( ( ( %s i^i Y ) = (/) /\\ %s e. %s ) -> %s )" % (NMS, Ik(k), NMS, NIk(k)))], NIk(k))
    out["%s e. %s" % (T_, NF)] = tgl
    return out
