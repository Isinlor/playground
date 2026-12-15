#!/usr/bin/env python3
"""Step 4c, M4 (k42, first part): the value of the recursor of former ` E `
of a mutual block ( KMvrb ), with ` KMsq ` (the state of the chain of
induction hypotheses after ` n ` fields of constructor ` j ` , as in
` df-kmrt ` ) and ` KMih ` (an induction hypothesis's type); the analogue of
k28a's ` KVrb ` .

` KMvrb ` <. D , <. E , <. T , U >. >. >. ` is, at each level valuation, the
iterated lambda over the binders of ` ( D KMrt E ) ` of layer 1's W recursion
on the block's trees over the parameters' values, at the major premise
(Type) or at the coherent trees with root ` <. E , idx >. ` (Prop; the
Prop test is at former ` (/) ` 's sort, as in k40's values).  As in
4b the step applies the minor premise of a label's constructor to the
fields and the induction hypotheses; the relation ` MREL ` sends a coherent
tree to the motive of its root's former (offset ` KSb ` <. n , suc e >. `
after the minor premises) at the root's index values and at the tree
( ` (/) ` when the block is a proposition at the recursor's levels).  The
binders of ` KMrt ` : parameters, ` n ` motives, ` m ` minor premises, the
indices of ` E ` , the major premise.  Writes k42a.msrc."""
import re
import kh
from kh import P
from k13b import D1, D2, D3, trep
from k15b import R0, TupleDef
from k16a import BD, DM
from k24a import KXT
import k41h as H
from k41h import Pp, NF, Mm, USp
from k40a import mpr, MRX, MRP, MCY


def BV(*terms):
    """the bound variables of terms: lowercase letters with primes, a 0 or a 1"""
    out = set()
    for t in terms:
        out |= set(w for w in t.split() if re.match(r"^[a-z](['\"]*|[01])$", w))
    return sorted(out)


def tsub(s, **kw):
    """simultaneous token substitution (placeholders first replaced by fresh markers)"""
    for i, k in enumerate(kw):
        s = trep(s, k, "@%d@" % i)
    for i, k in enumerate(kw):
        s = trep(s, "@%d@" % i, kw[k])
    return s


def SQd(d, j, n):
    return "( KMsq ` <. %s , <. %s , %s >. >. )" % (d, j, n)


def IHd(d, j, e, r):
    return "( KMih ` <. %s , <. %s , <. %s , %s >. >. >. )" % (d, j, e, r)


RRd = lambda d, j, e: "( 1st ` %s )" % SQd(d, j, e)


def SGg(d, s):
    """the level valuation of the block's own levels read off the recursor's"""
    return "( j' e. _om |-> ( ( KEv ` ( %s ` j' ) ) ` %s ) )" % (trep(USp, "D", d), s)


def mvrbg(d, s, t, u, z, MOf, Gf, Vf, E, SGo=None, PZo=None, lab="a", ch="f", vl="g", Jo=None):
    """the generic parts: d, s, t, u, z (indices of E and parameters), MOf(e) (motive of former e),
    Gf(J) (minor premise of constructor J), Vf(J) (valuation before it), E (the recursor's former);
    SGo, PZo override the levels and the parameters' valuation, lab, ch, vl name the label, the
    children and their values, Jo the constructor index (default ( 1st ` lab ) )"""
    q = mpr(d)
    SG = SGg(d, s) if SGo is None else SGo
    PR0 = "( ( KEv ` %s ) ` %s ) = (/)" % (q["u"]("(/)"), SG)
    if PZo is None:
        PZ = "( w0 e. _om |-> ( %s ` ( %s +o w0 ) ) )" % (z, q["Q"](E))
    else:
        PZ = PZo
    XK = "<. %s , <. %s , <. %s , %s >. >. >." % (d, SG, t, PZ)
    LBX, BRX = "( KMlb ` %s )" % XK, "( KMbr ` %s )" % XK
    TREES = "( %s LWt %s )" % (LBX, BRX)
    COH = "( KMco ` %s )" % XK
    ROOTV = lambda w: MRX(d, SG, t, PZ, "U. ( %s \" { (/) } )" % w)
    TAG = lambda w: "( 1st ` %s )" % ROOTV(w)
    MOTV = lambda w: "( ( KAw ` <. %s , <. %s , ( l' e. _om |-> ( ( 2nd ` %s ) ` l' ) ) >. >. ) \" { if ( %s , (/) , %s ) } )" % (
        MOf(TAG(w)), q["Q"](TAG(w)), ROOTV(w), PR0, w)
    MREL = "LamL w' e. %s if ( w' e. %s , %s , LW )" % (TREES, COH, MOTV("w'"))
    J = "( 1st ` %s )" % lab if Jo is None else Jo
    fJ = q["f"](J)
    PR = PR0
    LAB = "<. %s , <. %s , <. %s , <. %s , %s >. >. >. >." % (d, SG, t, PZ, lab)
    BCP = BD(q["C"](J), q["P"])
    DMc = DM(BCP, "e")
    NYc = "( KNy ` %s )" % DMc
    # the fields' valuation in the constructor's context, on top of the parameters
    FLD = ("if ( e e. %s , if ( %s , (/) , ( ( KCu ` %s ) ` <. %s , <. ( q' e. %s |-> ( %s \" { <. e , ( q' KTu %s ) >. } ) ) , <. %s , <. c , %s >. >. >. >. ) ) , ( ( KMvq ` %s ) ` ( KSb ` <. %s , suc e >. ) ) )"
           % (MRP(d, J), PR, DMc, NYc, D2, ch, NYc, SG, u, LAB, fJ))
    ZL = "( seqom ( ( e e. _om , c e. _V |-> ( c KCons %s ) ) , %s ) ` %s )" % (FLD, PZ, fJ)
    LJ = trep(H.Lj(J), "D", d)
    MAPp = "( v0 e. _om |-> ( p ` if ( v0 e. %s , v0 , ( ( %s +o %s ) +o v0 ) ) ) )" % (fJ, trep(NF, "D", d), J)
    FVS = "( iota_ p e. %s %s = %s )" % (KXT(LJ, fJ, s, Vf(J), u), MAPp, ZL)
    IHe = IHd(d, J, "e", RRd(d, J, "e"))
    NYh = trep(trep(H.NY(J, "e", "RRX", "m'"), "D", d), "RRX", RRd(d, J, "e"))
    IHV = "( ( KCu ` %s ) ` <. %s , <. ( q e. %s |-> ( %s \" { <. e , ( q KTu %s ) >. } ) ) , <. %s , <. b , %s >. >. >. >. )" % (IHe, NYh, D2, vl, NYc, s, u)
    IAS = "( seqom ( ( e e. _om , b e. _V |-> if ( %s , b , ( b KCons %s ) ) ) , %s ) ` %s )" % (trep(H.NOREC(J, "e"), "D", d), IHV, FVS, fJ)
    NRV = RRd(d, J, fJ)
    VAL = "( KAw ` <. %s , <. ( %s +o %s ) , %s >. >. )" % (Gf(J), fJ, NRV, IAS)
    FST = ("LamL a e. %s LamL f e. PiL y e. ( %s \" { a } ) %s LamL g e. PiL i e. ( %s \" { a } ) ( %s \" { ( f \" { i } ) } ) %s"
           % (LBX, BRX, TREES, BRX, MREL, VAL))
    return dict(SG=SG, PR=PR, PZ=PZ, XK=XK, LBX=LBX, BRX=BRX, TREES=TREES, COH=COH, ROOTV=ROOTV, TAG=TAG, MOTV=MOTV, MREL=MREL,
                J=J, fJ=fJ, LAB=LAB, BCP=BCP, DMc=DMc, NYc=NYc, FLD=FLD, ZL=ZL, LJ=LJ, MAPp=MAPp, FVS=FVS, IHe=IHe, NYh=NYh, IHV=IHV, IAS=IAS,
                NRV=NRV, VAL=VAL, FST=FST)


def mvr_terms(d, s, E, x="x'"):
    """the positions of a valuation x reached through the binders of ( d KMrt E )"""
    q = mpr(d)
    Q_, M_, NF_ = q["Q"](E), q["M"], q["NF"]
    X1 = "( u' e. _om |-> ( %s ` ( 1o +o u' ) ) )" % x
    HH = "( t' e. _om |-> ( %s ` ( %s +o t' ) ) )" % (X1, Q_)
    ZZ = "( q' e. _om |-> ( %s ` if ( q' e. %s , q' , ( ( %s +o %s ) +o q' ) ) ) )" % (X1, Q_, M_, NF_)
    MIN = lambda j: "( %s ` ( KSb ` <. %s , suc %s >. ) )" % (HH, M_, j)
    MOf = lambda e: "( %s ` ( %s +o ( KSb ` <. %s , suc %s >. ) ) )" % (HH, M_, NF_, e)
    NRd = "( %s +o ( %s +o ( %s +o suc %s ) ) )" % (q["P"], NF_, M_, Q_)
    return dict(X1=X1, HH=HH, ZZ=ZZ, MIN=MIN, MOf=MOf, NR=NRd)


def mvrb_terms(d, s, E, t, u, x="x'"):
    """the parts of the value of the recursor of former E at the recursor's valuation x"""
    v = mvr_terms(d, s, E, x)
    q = mpr(d)
    HH, ZZ, MIN = v["HH"], v["ZZ"], v["MIN"]
    YJ = lambda j: "( y0 e. _om |-> ( %s ` ( suc ( KSb ` <. %s , suc %s >. ) +o y0 ) ) )" % (HH, q["M"], j)
    g = mvrbg(d, s, t, u, ZZ, v["MOf"], MIN, YJ, E)
    X0 = "( %s ` (/) )" % x
    WITB = "if ( %s , %s , { %s } )" % (g["PR"], MCY(d, g["SG"], t, ZZ, E), X0)
    BB = 'U_ t" e. %s ( %s LWr <. %s , t" >. )' % (WITB, g["TREES"], g["FST"])
    FRB = "( %s e. %s |-> if ( %s e. LW , %s , (/) ) )" % (x, D2, BB, BB)
    out = dict(v)
    out.update(g)
    out.update(YJ=YJ, X0=X0, WITB=WITB, BB=BB, FRB=FRB)
    return out


def MVRBbody(d, e, t, u):
    v = mvrb_terms(d, "s", e, t, u)
    return "( s e. %s |-> ( ( KCu ` ( %s KMrt %s ) ) ` <. %s , <. %s , <. s , <. %s , %s >. >. >. >. ) )" % (D1, d, e, v["NR"], v["FRB"], R0, u)


def MVRB(d, e, t, u):
    return "( KMvrb ` <. %s , <. %s , <. %s , %s >. >. >. )" % (d, e, t, u)


def gen_kmvrbdef():
    sq = TupleDef("KMsq", "the state after ` n ` fields of the chain of induction hypotheses of constructor ` j ` of the mutual block ` d ` in its "
                  "minor premise ( ` df-kmrt ` ), for ` x = <. d , <. j , n >. >. ` : the number of induction hypotheses and the chain.",
                  ["D", "J", "N"], lambda d, j, n: tsub(H.SQF("JJ", "NN"), D=d, JJ=j, NN=n), BV(H.SQF("J", "N")))
    sq.exf = lambda p, b: p.st("fvex", [], "%s e. _V" % b)
    sq.emit()
    ih = TupleDef("KMih", "the induction hypothesis of field ` e ` of constructor ` j ` of the mutual block ` d ` preceded by ` r ` induction "
                  "hypotheses in its minor premise ( ` df-kmrt ` ), for ` x = <. d , <. j , <. e , r >. >. >. ` .",
                  ["D", "J", "E", "R"], lambda d, j, e, r: tsub(H.IHm("JJ", "EE", "RR"), D=d, JJ=j, EE=e, RR=r), BV(H.IHm("J", "E", "R")))
    ih.exf = lambda p, b: p.st("fvex", [], "%s e. _V" % b)
    ih.emit()
    vr = TupleDef("KMvrb", "the value of the recursor of former ` e ` of the mutual block ` d ` at constant values ` t ` (without the block) and "
                  "` u ` (with it), for ` x = <. d , <. e , <. t , u >. >. >. ` : the iterated lambda over the recursor's binders of the W "
                  "recursion on the block's trees, whose step applies the minor premise of a label's constructor to the fields and the "
                  "induction hypotheses, the motive chosen by the root's former.",
                  ["D", "E", "T", "U"], MVRBbody, BV(MVRBbody("D", "E", "T", "U")))
    vr.exf = lambda p, b: p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % b)
    vr.emit()


if __name__ == "__main__":
    gen_kmvrbdef()
    open("k42a.msrc", "w").write("\n".join(kh.L) + "\n")
