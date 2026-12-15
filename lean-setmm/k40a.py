#!/usr/bin/env python3
"""Step 4c, M3 (k40, first part): definitions of the model of a mutual
inductive block (DESIGN4c.md).  A block is
` D = <. TS , <. <. P , LG >. , CS >. >. ` with
` TS : e |-> <. I_e , <. A_e , Q_e >. >. ` and
` CS : j |-> <. K_j , <. C_j , <. F_j , O_j >. >. >. ` .  As in Step 4b (k24a)
the trees are Step 1's W-types, now one W-type for the whole block: labels
are constructor tags (in block order) with field tuples, branching runs over
the recursive positions (fields whose domains mention some former of the
block), and the root of a tree is the pair of its constructor's owner and
the index values; a child must have the root that its branch asks, the
former named by the head of the recursive field's codomain ( KTg ) with the
codomain's index arguments.  For a block ` D ` , level valuation ` S ` ,
constant values ` T ` and a valuation ` Z ` of the parameters:

  KMtf   former ` E ` 's values as a true proposition;
  KMut   ` T ` with every former's name sent to its ` KMtf ` ;
  KMlb   labels;  KMrp  recursive positions;  KMvq  the valuation reached
         by a label's fields;  KMbr  branching;  KMvy  the valuation reached
         by a branch;  KMrx  the root of a label;  KMcx  the root a branch
         asks of its child;  KMco  the coherent trees;
  KMvi   the value of former ` E ` ;  KMvc  the value of constructor ` J ` .
The Prop test of the values (the former's value is a truth value, the
constructor's value ` (/) ` ) is taken at former ` (/) ` 's sort: the kernel
puts all formers of a block in one universe, and admissibility makes their
sorts' values agree.
Writes k40a.msrc."""
import kh
from k13b import D1, D2
from k15b import R0, TupleDef
from k24a import (KCU, KXT, SH, KSB, BDy, NY, ROOT, ONE, mptex_D1, mptex_om, lb_ex, br_ex, rab_fv,
                  riota_ex, co_ex)


def mpr(D):
    """projections of a mutual block"""
    TS = "( 1st ` %s )" % D
    CS = "( 2nd ` ( 2nd ` %s ) )" % D
    P = "( 1st ` ( 1st ` ( 2nd ` %s ) ) )" % D
    return dict(
        TS=TS, CS=CS, P=P, LG="( 2nd ` ( 1st ` ( 2nd ` %s ) ) )" % D,
        NF="dom %s" % TS, M="dom %s" % CS,
        I=lambda e: "( 1st ` ( %s ` %s ) )" % (TS, e),
        A=lambda e: "( 1st ` ( 2nd ` ( %s ` %s ) ) )" % (TS, e),
        Q=lambda e: "( 2nd ` ( 2nd ` ( %s ` %s ) ) )" % (TS, e),
        c=lambda j: "( 1st ` ( %s ` %s ) )" % (CS, j),
        C=lambda j: "( 1st ` ( 2nd ` ( %s ` %s ) ) )" % (CS, j),
        f=lambda j: "( 1st ` ( 2nd ` ( 2nd ` ( %s ` %s ) ) ) )" % (CS, j),
        O=lambda j: "( 2nd ` ( 2nd ` ( 2nd ` ( %s ` %s ) ) ) )" % (CS, j),
        u=lambda e: "( 2nd ` ( ( KBd ` ( 1st ` ( 2nd ` ( %s ` %s ) ) ) ) ` ( %s +o ( 2nd ` ( 2nd ` ( %s ` %s ) ) ) ) ) )" % (TS, e, P, TS, e),
        NMS="ran ( o e. dom %s |-> ( 1st ` ( %s ` o ) ) )" % (TS, TS))


def Bo(D, o):
    q = mpr(D)
    return BDy(q["C"](o), q["P"])


def DM(D, o, k):
    """the domain of field k of constructor o"""
    return "( 1st ` ( 2nd ` %s ) )" % BDy(Bo(D, o), k)


def NAP(B):
    return "|^| { q1 e. _om | -. ( 1st ` ( %s KSp q1 ) ) = 3o }" % B


def NAME(B):
    """the name of the constant heading B after its applications"""
    return "( 1st ` ( 2nd ` ( %s KSp %s ) ) )" % (B, NAP(B))


def KTG(D, n):
    return "( KTg ` <. %s , %s >. )" % (D, n)


def COD(D, o, k):
    """the codomain of the domain of field k of constructor o"""
    dm = DM(D, o, k)
    return BDy(dm, NY(dm))


def TGK(D, o, k):
    """the target former of field k of constructor o"""
    return KTG(D, NAME(COD(D, o, k)))


def MTF(D, T, E):
    return "( KMtf ` <. %s , <. %s , %s >. >. )" % (D, T, E)


def MUT(D, T):
    return "( KMut ` <. %s , %s >. )" % (D, T)


def MLB(D, S, T, Z):
    return "( KMlb ` <. %s , <. %s , <. %s , %s >. >. >. )" % (D, S, T, Z)


def MRP(D, J):
    return "( KMrp ` <. %s , %s >. )" % (D, J)


def MVQ(D, S, T, Z, A):
    return "( KMvq ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (D, S, T, Z, A)


def MBR(D, S, T, Z):
    return "( KMbr ` <. %s , <. %s , <. %s , %s >. >. >. )" % (D, S, T, Z)


def MVY(D, S, T, Z, X):
    return "( KMvy ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (D, S, T, Z, X)


def MRX(D, S, T, Z, A):
    return "( KMrx ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (D, S, T, Z, A)


def MCX(D, S, T, Z, X):
    return "( KMcx ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (D, S, T, Z, X)


def MWT(D, S, T, Z):
    return "( %s LWt %s )" % (MLB(D, S, T, Z), MBR(D, S, T, Z))


def MCO(D, S, T, Z):
    return "( KMco ` <. %s , <. %s , <. %s , %s >. >. >. )" % (D, S, T, Z)


def MVI(D, T, E):
    return "( KMvi ` <. %s , <. %s , %s >. >. )" % (D, T, E)


def MVC(D, J, T, U):
    return "( KMvc ` <. %s , <. %s , <. %s , %s >. >. >. )" % (D, J, T, U)


# ------------------------------------------------------------------ bodies
def MTFbody(D, T, E):
    q = mpr(D)
    return "( s e. %s |-> %s )" % (D1, KCU(q["A"](E), "( %s +o %s )" % (q["P"], q["Q"](E)), ONE, "s", R0, T))


def MUTbody(D, T):
    q = mpr(D)
    return "( n e. _om |-> if ( n e. %s , %s , ( %s ` n ) ) )" % (q["NMS"], MTF(D, T, KTG(D, "n")), T)


def MLBbody(D, S, T, Z):
    q = mpr(D)
    return "LamL o e. %s %s" % (q["M"], KCU(Bo(D, "o"), q["f"]("o"), ONE, S, Z, MUT(D, T)))


def MRPbody(D, J):
    q = mpr(D)
    return "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ %s ) ) = 1o }" % (q["f"](J), DM(D, J, "k"), q["NMS"])


def MVQbody(D, S, T, Z, A):
    q = mpr(D)
    o = "( 1st ` %s )" % A
    return "( iota_ q e. %s ( 2nd ` %s ) = ( q KTu %s ) )" % (KXT(Bo(D, o), q["f"](o), S, Z, MUT(D, T)), A, q["f"](o))


def MBRbody(D, S, T, Z):
    q = mpr(D)
    o = "( 1st ` a )"
    dm = DM(D, o, "k")
    inner = KCU(dm, NY(dm), ONE, S, SH(MVQ(D, S, T, Z, "a"), KSB(q["f"](o), "k")), MUT(D, T))
    return "LamL a e. %s LamL k e. %s %s" % (MLB(D, S, T, Z), MRP(D, o), inner)


def MVYbody(D, S, T, Z, X):
    q = mpr(D)
    A, B = "( 1st ` %s )" % X, "( 2nd ` %s )" % X
    o, k = "( 1st ` %s )" % A, "( 1st ` %s )" % B
    dm = DM(D, o, k)
    return "( iota_ q e. %s ( 2nd ` %s ) = ( q KTu %s ) )" % (KXT(dm, NY(dm), S, SH(MVQ(D, S, T, Z, A), KSB(q["f"](o), k)), MUT(D, T)), B, NY(dm))


def MRXbody(D, S, T, Z, A):
    q = mpr(D)
    o = "( 1st ` %s )" % A
    e = q["O"](o)
    return "<. %s , ( i e. %s |-> ( ( KI ` ( %s KAg i ) ) ` <. %s , <. %s , %s >. >. ) ) >." % (
        e, q["Q"](e), BDy(Bo(D, o), q["f"](o)), S, MVQ(D, S, T, Z, A), MUT(D, T))


def MCXbody(D, S, T, Z, X):
    q = mpr(D)
    A, B = "( 1st ` %s )" % X, "( 2nd ` %s )" % X
    o, k = "( 1st ` %s )" % A, "( 1st ` %s )" % B
    e = TGK(D, o, k)
    return "<. %s , ( i e. %s |-> ( ( KI ` ( %s KAg i ) ) ` <. %s , <. %s , %s >. >. ) ) >." % (
        e, q["Q"](e), COD(D, o, k), S, MVY(D, S, T, Z, X), MUT(D, T))


def MCLO(D, S, T, Z, x):
    """closure of x under the constructor, for coherent children"""
    G = MBR(D, S, T, Z)
    return ("A. a e. %s A. g e. ( %s ^m ( %s \" { a } ) ) ( A. b e. ( %s \" { a } ) %s = %s -> ( a LWm LamL y e. ( %s \" { a } ) ( g ` y ) ) e. %s )"
            % (MLB(D, S, T, Z), x, G, G, MRX(D, S, T, Z, ROOT("( g ` b )")), MCX(D, S, T, Z, "<. a , b >."), G, x))


def MCObody(D, S, T, Z):
    W = MWT(D, S, T, Z)
    return "{ t e. %s | A. u e. ~P %s ( %s -> t e. u ) }" % (W, W, MCLO(D, S, T, Z, "u"))


def MPAR(D, z, E):
    q = mpr(D)
    return "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (z, q["Q"](E))


def MCY(D, s, T, z, E):
    q = mpr(D)
    Z = MPAR(D, z, E)
    return "{ t e. %s | %s = <. %s , ( i e. %s |-> ( %s ` i ) ) >. }" % (MCO(D, s, T, Z), MRX(D, s, T, Z, ROOT("t")), E, q["Q"](E), z)


def MFI(D, s, T, E):
    q = mpr(D)
    c = MCY(D, s, T, "z", E)
    return "( z e. %s |-> if ( ( ( KEv ` %s ) ` %s ) = (/) , if ( %s = (/) , (/) , 1o ) , %s ) )" % (D2, q["u"]("(/)"), s, c, c)


def MVIbody(D, T, E):
    q = mpr(D)
    return "( s e. %s |-> %s )" % (D1, KCU(q["A"](E), "( %s +o %s )" % (q["P"], q["Q"](E)), MFI(D, "s", T, E), "s", R0, T))


def MZR(D, J, z):
    q = mpr(D)
    f = q["f"](J)
    return "( v e. _om |-> if ( ( v e. %s /\\ %s e. %s ) , (/) , ( %s ` v ) ) )" % (f, KSB(f, "suc v"), MRP(D, J), z)


def MLAB(D, J, z):
    q = mpr(D)
    return "<. %s , ( %s KTu %s ) >." % (J, MZR(D, J, z), q["f"](J))


def MCHV(D, J, s, T, z, y):
    q = mpr(D)
    f = q["f"](J)
    dm = DM(D, J, "( 1st ` %s )" % y)
    return "( KAw ` <. ( %s ` %s ) , <. %s , %s >. >. )" % (z, KSB(f, "suc ( 1st ` %s )" % y), NY(dm), MVY(D, s, T, SH(z, f), "<. %s , %s >." % (MLAB(D, J, z), y)))


def MFC(D, J, s, T):
    q = mpr(D)
    f = q["f"](J)
    G = MBR(D, s, T, SH("z", f))
    return "( z e. %s |-> if ( ( ( KEv ` %s ) ` %s ) = (/) , (/) , ( %s LWm LamL y e. ( %s \" { %s } ) %s ) ) )" % (
        D2, q["u"]("(/)"), s, MLAB(D, J, "z"), G, MLAB(D, J, "z"), MCHV(D, J, s, T, "z", "y"))


def MVCbody(D, J, T, U):
    q = mpr(D)
    return "( s e. %s |-> %s )" % (D1, KCU(q["C"](J), "( %s +o %s )" % (q["P"], q["f"](J)), MFC(D, J, "s", T), "s", R0, U))


def opex_(p, b):
    return p.st("opex", [], "%s e. _V" % b)


DEFS = [
    ("KMtf", "the values of former ` e ` of the mutual block ` d ` as a true proposition, at constant values ` t ` , for ` x = <. d , <. t , e >. >. ` .",
     ["D", "T", "E"], MTFbody, ["s", "h"], mptex_D1),
    ("KMut", "the constant values ` t ` with the name of each former ` e ` of the mutual block ` d ` sent to ` KMtf ` , for ` x = <. d , t >. ` .",
     ["D", "T"], MUTbody, ["n", "o"], mptex_om),
    ("KMlb", "the labels of the trees of the mutual block ` d ` : constructor tags with field tuples over the parameter valuation ` z ` at ` KMut ` , for ` x = <. d , <. s , <. t , z >. >. >. ` .",
     ["D", "S", "T", "Z"], MLBbody, ["o", "h"], lb_ex),
    ("KMrp", "the recursive positions of constructor ` j ` of the mutual block ` d ` : the fields whose domains mention a former of the block, for ` x = <. d , j >. ` .",
     ["D", "J"], MRPbody, ["k", "o"], rab_fv),
    ("KMvq", "the valuation reached by the fields of a label ` a ` of the mutual block ` d ` , for ` x = <. d , <. s , <. t , <. z , a >. >. >. >. ` .",
     ["D", "S", "T", "Z", "A"], MVQbody, ["q"], riota_ex),
    ("KMbr", "the branching of the trees of the mutual block ` d ` : a label branches over its recursive positions paired with tuples of values of the binders of their domains, for ` x = <. d , <. s , <. t , z >. >. >. ` .",
     ["D", "S", "T", "Z"], MBRbody, ["a", "k", "h", "v", "n"], br_ex),
    ("KMvy", "the valuation reached by the values of a branch ` b ` of a label ` a ` of the mutual block ` d ` , for ` x = <. d , <. s , <. t , <. z , <. a , b >. >. >. >. >. ` .",
     ["D", "S", "T", "Z", "X"], MVYbody, ["q", "v", "n"], riota_ex),
    ("KMrx", "the root of a label ` a ` of the mutual block ` d ` : its constructor's owner with the index values, for ` x = <. d , <. s , <. t , <. z , a >. >. >. >. ` .",
     ["D", "S", "T", "Z", "A"], MRXbody, ["i"], opex_),
    ("KMcx", "the root that a branch ` b ` of a label ` a ` of the mutual block ` d ` asks of its child: the former named by the head of the recursive field's codomain with the codomain's index arguments, for ` x = <. d , <. s , <. t , <. z , <. a , b >. >. >. >. >. ` .",
     ["D", "S", "T", "Z", "X"], MCXbody, ["i", "q1", "n"], opex_),
    ("KMco", "the coherent trees of the mutual block ` d ` over the parameter valuation ` z ` , for ` x = <. d , <. s , <. t , z >. >. >. ` .",
     ["D", "S", "T", "Z"], MCObody, ["t", "u", "a", "g", "b", "y"], co_ex),
    ("KMvi", "the value of former ` e ` of the mutual block ` d ` at constant values ` t ` , for ` x = <. d , <. t , e >. >. ` .",
     ["D", "T", "E"], MVIbody, ["s", "z", "t", "i", "w"], mptex_D1),
    ("KMvc", "the value of constructor ` j ` of the mutual block ` d ` : the iterated lambda over its binders at constant values ` u ` of the tree built at constant values ` t ` , for ` x = <. d , <. j , <. t , u >. >. >. ` .",
     ["D", "J", "T", "U"], MVCbody, ["s", "z", "v", "y", "n"], mptex_D1),
]


def gen_defs():
    for name, desc, cv, body, dv, exf in DEFS:
        d = TupleDef(name, desc, cv, body, dv)
        d.exf = exf
        d.emit()


if __name__ == "__main__":
    gen_defs()
    open("k40a.msrc", "w").write("\n".join(kh.L) + "\n")
