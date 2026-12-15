#!/usr/bin/env python3
"""Step 4b (k28, the recursor's value), first part: the definition of the
value of the recursor with induction hypotheses ( KVrb ), with the
auxiliary ` KSq ` (the state of the chain of induction hypotheses after
` n ` fields, as in ` df-krtr ` ) and ` KIh ` (an induction hypothesis's
type).

` KVrb ` <. D , <. T , U >. >. ` is, at each level valuation, the iterated
lambda over the binders of ` ( KRtr ` D ) ` of the union, over the trees in
` WITB ` (the major premise; in the Prop case the coherent trees with the
indices' values as root index values, the set ` CY ` of the type former's
value), of layer 1's W recursion ` ( TREES LWr <. F , t >. ) ` on the trees
over the parameters' values.  The step ` F ` takes a label ` a ` , the
children ` f ` and their values ` g ` and applies the minor premise of
` a ` 's constructor ( ` KAw ` ) to the valuation built by two ` seqom ` s
over the fields: the fields on top of the minor's own valuation (a
non-recursive field from the label's valuation ` KVq ` , a recursive one
the ` KCu ` of the children at its branches, or ` (/) ` in the Prop case),
then the induction hypotheses (the ` KCu ` of the children's values) for
the fields that mention the type former, as the chain of ` df-krtr ` does.
The domains of ` F ` are those of layer 1's typed recursion ` lwrclg ` ,
with the relation ` MREL ` sending a coherent tree to the motive at its
root index values and at the tree ( ` (/) ` in the Prop case), and any
other tree to ` LW ` .

The terms are built generically ( ` vrbg ` ) in the declaration ` D ` , the
recursor's level valuation ` S ` , the constant values ` T ` , ` U ` , the
valuation ` Z ` of the indices and parameters, the motive ` O ` and, for
constructor ` J ` , its minor premise ` G ( J ) ` and the valuation
` V ( J ) ` of the binders before it; the definition instantiates them at
the recursor's valuation ` x' ` .  Writes k28a.msrc."""
import re
import kh
from kh import P
from k13b import D1, D2, D3, trep
from k15b import R0, dpr, TupleDef
from k16d import vr_terms
from k24a import CY, RX, PAR, KXT, RP
from k16a import BD, DM
from k16b import Cs, Lj, Pp
import k27h as H


def BV(*terms):
    """the bound variables of terms: lowercase letters with primes or a 0"""
    out = set()
    for t in terms:
        out |= set(w for w in t.split() if re.match(r"^[a-z](['\"]*|0)$", w))
    return sorted(out)


def tsub(s, **kw):
    """simultaneous token substitution (placeholders first replaced by fresh markers)"""
    for i, k in enumerate(kw):
        s = trep(s, k, "@%d@" % i)
    for i, k in enumerate(kw):
        s = trep(s, "@%d@" % i, kw[k])
    return s


def SQd(d, j, n):
    return "( KSq ` <. %s , <. %s , %s >. >. )" % (d, j, n)


def IHd(d, j, e, r):
    return "( KIh ` <. %s , <. %s , <. %s , %s >. >. >. )" % (d, j, e, r)


RRd = lambda d, j, e: "( 1st ` %s )" % SQd(d, j, e)


def SGg(d, s):
    """the level valuation of the type's own levels read off the recursor's"""
    return vr_terms(d, s, "T", "U")["SG"]


def PRg(d, s):
    """the type is a proposition at the recursor's levels s"""
    return "( ( KEv ` %s ) ` %s ) = (/)" % (dpr(d)["u"], SGg(d, s))


def vrbg(d, s, t, u, z, o, Gf, Vf, SGo=None, PZo=None, lab="a", ch="f", vl="g", Jo=None):
    """the generic parts: d, s, t, u, z (indices and parameters), o (motive),
    Gf(J) (minor premise of constructor J), Vf(J) (valuation before it);
    SGo, PZo override the levels and the parameters' valuation, lab, ch, vl
    name the label, the children and their values, Jo the constructor
    index (default ( 1st ` lab ) ); FST is meaningful with the defaults only"""
    q = dpr(d)
    Q_ = q["Q"]
    SG = SGg(d, s) if SGo is None else SGo
    PR = "( ( KEv ` %s ) ` %s ) = (/)" % (q["u"], SG)
    # the parameters' valuation with binder w0 ( w is bound in the generic lemmas' hypotheses, whose $d keep it apart from Z )
    if PZo is None:
        PZ = "( w0 e. _om |-> ( %s ` ( %s +o w0 ) ) )" % (z, q["Q"])
        assert PZ == tsub(PAR(d, z), w="w0")
    else:
        PZ = PZo
    XK = "<. %s , <. %s , <. %s , %s >. >. >." % (d, SG, t, PZ)
    LBX, BRX = "( KLb ` %s )" % XK, "( KBr ` %s )" % XK
    TREES = "( %s LWt %s )" % (LBX, BRX)
    COH = "( KCo ` %s )" % XK
    ROOTV = lambda w: RX(d, SG, t, PZ, "U. ( %s \" { (/) } )" % w)
    MOTV = lambda w: "( ( KAw ` <. %s , <. %s , ( l' e. _om |-> ( %s ` l' ) ) >. >. ) \" { if ( %s , (/) , %s ) } )" % (o, Q_, ROOTV(w), PR, w)
    MREL = "LamL w' e. %s if ( w' e. %s , %s , LW )" % (TREES, COH, MOTV("w'"))
    J = "( 1st ` %s )" % lab if Jo is None else Jo
    DD = lambda s_: trep(s_, "D", d)
    fJ = q["f"](J)
    LAB = "<. %s , <. %s , <. %s , <. %s , %s >. >. >. >." % (d, SG, t, PZ, lab)
    BCP = DD(BD(Cs(J), Pp))
    DMc = DM(BCP, "e")
    NYc = "( KNy ` %s )" % DMc
    # the fields' valuation in the constructor's context, on top of the parameters
    FLD = ("if ( e e. %s , if ( %s , (/) , ( ( KCu ` %s ) ` <. %s , <. ( q' e. %s |-> ( %s \" { <. e , ( q' KTu %s ) >. } ) ) , <. %s , <. c , %s >. >. >. >. ) ) , ( ( KVq ` %s ) ` ( KSb ` <. %s , suc e >. ) ) )"
           % (RP(d, J), PR, DMc, NYc, D2, ch, NYc, SG, u, LAB, fJ))
    # binders e , c , q' as in k28d's ` kzlxt ` (whose step lemma keeps b and q distinct from the valuation)
    ZL = "( seqom ( ( e e. _om , c e. _V |-> ( c KCons %s ) ) , %s ) ` %s )" % (FLD, PZ, fJ)
    # the valuation of the minor premise's field binders: the unique lift of ZL over V(J)
    LJ = DD(Lj(J))
    MAPp = "( v0 e. _om |-> ( p ` if ( v0 e. %s , v0 , ( suc %s +o v0 ) ) ) )" % (fJ, J)
    FVS = "( iota_ p e. %s %s = %s )" % (KXT(LJ, fJ, s, Vf(J), u), MAPp, ZL)
    IHe = IHd(d, J, "e", RRd(d, J, "e"))
    NYh = trep(DD(H.NY(J, "e", "RRX", "m'")), "RRX", RRd(d, J, "e"))
    IHV = "( ( KCu ` %s ) ` <. %s , <. ( q e. %s |-> ( %s \" { <. e , ( q KTu %s ) >. } ) ) , <. %s , <. b , %s >. >. >. >. )" % (IHe, NYh, D2, vl, NYc, s, u)
    IAS = "( seqom ( ( e e. _om , b e. _V |-> if ( %s , b , ( b KCons %s ) ) ) , %s ) ` %s )" % (DD(H.NOREC(J, "e")), IHV, FVS, fJ)
    NRV = RRd(d, J, fJ)
    VAL = "( KAw ` <. %s , <. ( %s +o %s ) , %s >. >. )" % (Gf(J), fJ, NRV, IAS)
    FST = ("LamL a e. %s LamL f e. PiL y e. ( %s \" { a } ) %s LamL g e. PiL i e. ( %s \" { a } ) ( %s \" { ( f \" { i } ) } ) %s"
           % (LBX, BRX, TREES, BRX, MREL, VAL))
    return dict(SG=SG, PR=PR, PZ=PZ, XK=XK, LBX=LBX, BRX=BRX, TREES=TREES, COH=COH, ROOTV=ROOTV, MOTV=MOTV, MREL=MREL,
                J=J, fJ=fJ, LAB=LAB, BCP=BCP, DMc=DMc, NYc=NYc, FLD=FLD, ZL=ZL, LJ=LJ, MAPp=MAPp, FVS=FVS, IHe=IHe, NYh=NYh, IHV=IHV, IAS=IAS, NRV=NRV, VAL=VAL, FST=FST)


def vrb_terms(d, s, t, u, x="x'"):
    """the parts of the value of the recursor with induction hypotheses at the recursor's valuation x"""
    v = vr_terms(d, s, t, u, x)
    q = dpr(d)
    HH, ZZ, MIN = v["HH"], v["ZZ"], v["MIN"]
    MO = "( %s ` %s )" % (HH, q["M"])
    YJ = lambda j: "( y0 e. _om |-> ( %s ` ( suc ( KSb ` <. %s , suc %s >. ) +o y0 ) ) )" % (HH, q["M"], j)
    g = vrbg(d, s, t, u, ZZ, MO, MIN, YJ)
    X0 = "( %s ` (/) )" % x
    WITB = "if ( %s , %s , { %s } )" % (g["PR"], CY(d, g["SG"], t, ZZ), X0)
    BB = 'U_ t" e. %s ( %s LWr <. %s , t" >. )' % (WITB, g["TREES"], g["FST"])
    FRB = "( %s e. %s |-> if ( %s e. LW , %s , (/) ) )" % (x, D2, BB, BB)
    out = dict(v)
    out.update(g)
    out.update(MO=MO, YJ=YJ, X0=X0, WITB=WITB, BB=BB, FRB=FRB)
    return out


def VRBbody(d, t, u):
    v = vrb_terms(d, "s", t, u)
    return "( s e. %s |-> ( ( KCu ` ( KRtr ` %s ) ) ` <. %s , <. %s , <. s , <. %s , %s >. >. >. >. ) )" % (D1, d, v["NR"], v["FRB"], R0, u)


def VRB(d, t, u):
    return "( KVrb ` <. %s , <. %s , %s >. >. )" % (d, t, u)


def gen_kvrbdef():
    sq = TupleDef("KSq", "the state after ` n ` fields of the chain of induction hypotheses of "
                  "constructor ` j ` of ` d ` in its minor premise ( ` df-krtr ` ), for "
                  "` x = <. d , <. j , n >. >. ` : the number of induction hypotheses and the chain.",
                  ["D", "J", "N"], lambda d, j, n: tsub(H.SQF("JJ", "NN"), D=d, JJ=j, NN=n), BV(H.SQF("J", "N")))
    sq.exf = lambda p, b: p.st("fvex", [], "%s e. _V" % b)
    sq.emit()
    ih = TupleDef("KIh", "the induction hypothesis of field ` e ` of constructor ` j ` of ` d ` "
                  "preceded by ` r ` induction hypotheses in its minor premise ( ` df-krtr ` ), for "
                  "` x = <. d , <. j , <. e , r >. >. >. ` .",
                  ["D", "J", "E", "R"], lambda d, j, e, r: tsub(H.IHm("JJ", "EE", "RR"), D=d, JJ=j, EE=e, RR=r), BV(H.IHm("J", "E", "R")))
    ih.exf = lambda p, b: p.st("fvex", [], "%s e. _V" % b)
    ih.emit()
    vr = TupleDef("KVrb", "the value of the recursor with induction hypotheses of ` d ` at constant "
                  "values ` t ` (without the block) and ` u ` (with it), for "
                  "` x = <. d , <. t , u >. >. ` : the iterated lambda over the recursor's binders of "
                  "the W recursion on the trees, whose step applies the minor premise of a label's "
                  "constructor to the fields and the induction hypotheses.",
                  ["D", "T", "U"], VRBbody, BV(VRBbody("D", "T", "U")))
    vr.exf = lambda p, b: p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % b)
    vr.emit()


if __name__ == "__main__":
    gen_kvrbdef()
    open("k28a.msrc", "w").write("\n".join(kh.L) + "\n")
