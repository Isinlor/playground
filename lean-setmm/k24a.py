#!/usr/bin/env python3
"""Step 4b (k24, first part): definitions of the model of an inductive
declaration with recursive fields (DESIGN4b.md).  For a declaration ` D ` ,
level valuation ` S ` , constant values ` T ` and a valuation ` Z ` of the
parameters:

  KTf    the former's values as a true proposition: the iterated lambda over
         its binders of ` 1o ` ;
  KUt    ` T ` with the former's name sent to ` KTf ` ;
  KLb    labels: ` LamL o e. M ` of the field tuples of constructor ` o `
         over ` Z ` at ` KUt ` (recursive fields then have the single value
         ` (/) ` );
  KRp    the recursive positions of a constructor (field domains that
         mention the former);
  KNy    the number of leading binders of an expression;
  KVq    the valuation reached by a label's fields;
  KBr    branching: label ` a ` branches over the pairs of a recursive
         position ` k ` and a tuple of values of the binders of field
         ` k ` 's domain;
  KVy    the valuation reached by a branch;
  KRx    the index values of a label (result type's index arguments);
  KCx    the index values a branch asks of its child (the codomain's index
         arguments of the recursive field);
  KCo    the coherent trees: the least subset of the W-type ` ( KLb LWt
         KBr ) ` closed under the constructor when each child's root
         index values are those its branch asks;
  KVib   the former's value: at each level valuation the iterated lambda
         over its binders of the coherent trees with matching root index
         values (Type) or of their truth (Prop);
  KVcb   a constructor's value: at each level valuation the iterated lambda
         over its binders (at constant values ` U ` , which give the former
         its value) of the tree (labels and branching at ` T ` ) whose label
         is the constructor with its fields, ` (/) ` at the recursive
         positions, and whose children are the recursive fields applied to
         the branches' values (Type), or ` (/) ` (Prop).
Writes k24a.msrc."""
import kh
from kh import P
from k13b import D1, D2, D3
from k15b import dpr, R0, TupleDef

ONE = "( h e. %s |-> 1o )" % D2


def KCU(e, n, F, S, R, T):
    return "( ( KCu ` %s ) ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (e, n, F, S, R, T)


def KXT(e, n, S, R, T):
    return "( ( KXt ` %s ) ` <. %s , <. %s , <. %s , %s >. >. >. )" % (e, n, S, R, T)


def SH(q, m):
    return "( v e. _om |-> ( %s ` ( %s +o v ) ) )" % (q, m)


def KSB(a, b):
    return "( KSb ` <. %s , %s >. )" % (a, b)


def BDy(e, k):
    return "( ( KBd ` %s ) ` %s )" % (e, k)


def Bo(D, o):
    q = dpr(D)
    return BDy(q["C"](o), q["P"])


def DM(D, o, k):
    """the domain of field k of constructor o"""
    return "( 1st ` ( 2nd ` %s ) )" % BDy(Bo(D, o), k)


def TF(D, T):
    return "( KTf ` <. %s , %s >. )" % (D, T)


def UT(D, T):
    return "( KUt ` <. %s , %s >. )" % (D, T)


def LB(D, S, T, Z):
    return "( KLb ` <. %s , <. %s , <. %s , %s >. >. >. )" % (D, S, T, Z)


def RP(D, J):
    return "( KRp ` <. %s , %s >. )" % (D, J)


def NY(e):
    return "( KNy ` %s )" % e


def VQ(D, S, T, Z, A):
    return "( KVq ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (D, S, T, Z, A)


def BR(D, S, T, Z):
    return "( KBr ` <. %s , <. %s , <. %s , %s >. >. >. )" % (D, S, T, Z)


def VY(D, S, T, Z, X):
    return "( KVy ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (D, S, T, Z, X)


def RX(D, S, T, Z, A):
    return "( KRx ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (D, S, T, Z, A)


def CX(D, S, T, Z, X):
    return "( KCx ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (D, S, T, Z, X)


def WT(D, S, T, Z):
    return "( %s LWt %s )" % (LB(D, S, T, Z), BR(D, S, T, Z))


def CO(D, S, T, Z):
    return "( KCo ` <. %s , <. %s , <. %s , %s >. >. >. )" % (D, S, T, Z)


def VIB(D, T):
    return "( KVib ` <. %s , %s >. )" % (D, T)


def VCB(D, J, T, U):
    return "( KVcb ` <. %s , <. %s , <. %s , %s >. >. >. )" % (D, J, T, U)


def ROOT(t):
    return "U. ( %s \" { (/) } )" % t


# ------------------------------------------------------------------ bodies
def TFbody(D, T):
    q = dpr(D)
    return "( s e. %s |-> %s )" % (D1, KCU(q["A"], "( %s +o %s )" % (q["P"], q["Q"]), ONE, "s", R0, T))


def UTbody(D, T):
    q = dpr(D)
    return "( n e. _om |-> if ( n = %s , %s , ( %s ` n ) ) )" % (q["I"], TF(D, T), T)


def LBbody(D, S, T, Z):
    q = dpr(D)
    return "LamL o e. %s %s" % (q["M"], KCU(Bo(D, "o"), q["f"]("o"), ONE, S, Z, UT(D, T)))


def RPbody(D, J):
    q = dpr(D)
    return "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ { %s } ) ) = 1o }" % (q["f"](J), DM(D, J, "k"), q["I"])


def NYbody(E):
    return "( _om i^i |^| { n e. _om | -. ( 1st ` ( ( KBd ` %s ) ` n ) ) = 5o } )" % E


def VQbody(D, S, T, Z, A):
    q = dpr(D)
    o = "( 1st ` %s )" % A
    return "( iota_ q e. %s ( 2nd ` %s ) = ( q KTu %s ) )" % (KXT(Bo(D, o), q["f"](o), S, Z, UT(D, T)), A, q["f"](o))


def BRbody(D, S, T, Z):
    q = dpr(D)
    o = "( 1st ` a )"
    dm = DM(D, o, "k")
    inner = KCU(dm, NY(dm), ONE, S, SH(VQ(D, S, T, Z, "a"), KSB(q["f"](o), "k")), UT(D, T))
    return "LamL a e. %s LamL k e. %s %s" % (LB(D, S, T, Z), RP(D, o), inner)


def VYbody(D, S, T, Z, X):
    q = dpr(D)
    A, B = "( 1st ` %s )" % X, "( 2nd ` %s )" % X
    o, k = "( 1st ` %s )" % A, "( 1st ` %s )" % B
    dm = DM(D, o, k)
    return "( iota_ q e. %s ( 2nd ` %s ) = ( q KTu %s ) )" % (KXT(dm, NY(dm), S, SH(VQ(D, S, T, Z, A), KSB(q["f"](o), k)), UT(D, T)), B, NY(dm))


def RXbody(D, S, T, Z, A):
    q = dpr(D)
    o = "( 1st ` %s )" % A
    return "( i e. %s |-> ( ( KI ` ( %s KAg i ) ) ` <. %s , <. %s , %s >. >. ) )" % (q["Q"], BDy(Bo(D, o), q["f"](o)), S, VQ(D, S, T, Z, A), UT(D, T))


def CXbody(D, S, T, Z, X):
    q = dpr(D)
    A, B = "( 1st ` %s )" % X, "( 2nd ` %s )" % X
    o, k = "( 1st ` %s )" % A, "( 1st ` %s )" % B
    dm = DM(D, o, k)
    return "( i e. %s |-> ( ( KI ` ( %s KAg i ) ) ` <. %s , <. %s , %s >. >. ) )" % (q["Q"], BDy(dm, NY(dm)), S, VY(D, S, T, Z, X), UT(D, T))


def CLO(D, S, T, Z, x):
    """closure of x under the constructor, for coherent children"""
    G = BR(D, S, T, Z)
    return ("A. a e. %s A. g e. ( %s ^m ( %s \" { a } ) ) ( A. b e. ( %s \" { a } ) %s = %s -> ( a LWm LamL y e. ( %s \" { a } ) ( g ` y ) ) e. %s )"
            % (LB(D, S, T, Z), x, G, G, RX(D, S, T, Z, ROOT("( g ` b )")), CX(D, S, T, Z, "<. a , b >."), G, x))


def CObody(D, S, T, Z):
    W = WT(D, S, T, Z)
    return "{ t e. %s | A. u e. ~P %s ( %s -> t e. u ) }" % (W, W, CLO(D, S, T, Z, "u"))


def PAR(D, z):
    q = dpr(D)
    return "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (z, q["Q"])


def CY(D, s, T, z):
    q = dpr(D)
    Z = PAR(D, z)
    return "{ t e. %s | %s = ( i e. %s |-> ( %s ` i ) ) }" % (CO(D, s, T, Z), RX(D, s, T, Z, ROOT("t")), q["Q"], z)


def FIb(D, s, T):
    q = dpr(D)
    c = CY(D, s, T, "z")
    return "( z e. %s |-> if ( ( ( KEv ` %s ) ` %s ) = (/) , if ( %s = (/) , (/) , 1o ) , %s ) )" % (D2, q["u"], s, c, c)


def VIBbody(D, T):
    q = dpr(D)
    return "( s e. %s |-> %s )" % (D1, KCU(q["A"], "( %s +o %s )" % (q["P"], q["Q"]), FIb(D, "s", T), "s", R0, T))


def ZR(D, J, z):
    q = dpr(D)
    f = q["f"](J)
    return "( v e. _om |-> if ( ( v e. %s /\\ %s e. %s ) , (/) , ( %s ` v ) ) )" % (f, KSB(f, "suc v"), RP(D, J), z)


def LAB(D, J, z):
    q = dpr(D)
    return "<. %s , ( %s KTu %s ) >." % (J, ZR(D, J, z), q["f"](J))


def CHV(D, J, s, T, z, y):
    q = dpr(D)
    f = q["f"](J)
    dm = DM(D, J, "( 1st ` %s )" % y)
    return "( KAw ` <. ( %s ` %s ) , <. %s , %s >. >. )" % (z, KSB(f, "suc ( 1st ` %s )" % y), NY(dm), VY(D, s, T, SH(z, f), "<. %s , %s >." % (LAB(D, J, z), y)))


def FCb(D, J, s, T):
    q = dpr(D)
    f = q["f"](J)
    G = BR(D, s, T, SH("z", f))
    return "( z e. %s |-> if ( ( ( KEv ` %s ) ` %s ) = (/) , (/) , ( %s LWm LamL y e. ( %s \" { %s } ) %s ) ) )" % (
        D2, q["u"], s, LAB(D, J, "z"), G, LAB(D, J, "z"), CHV(D, J, s, T, "z", "y"))


def VCBbody(D, J, T, U):
    q = dpr(D)
    return "( s e. %s |-> %s )" % (D1, KCU(q["C"](J), "( %s +o %s )" % (q["P"], q["f"](J)), FCb(D, J, "s", T), "s", R0, U))


# ------------------------------------------------------------------ set-hood proofs
def mptex_D1(p, b):
    return p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % b)


def mptex_om(p, b):
    return p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % b)


def split_laml(b):
    """LamL v e. X Y -> (v, X, Y)"""
    toks = b.split()
    assert toks[0] == "LamL" and toks[2] == "e."
    v = toks[1]
    depth, i = 0, 3
    while toks[i] == "dom":
        i += 1
    while True:
        t = toks[i]
        if t in ("(", "{", "<."):
            depth += 1
        elif t in (")", "}", ">."):
            depth -= 1
        i += 1
        if depth == 0:
            break
    return v, " ".join(toks[3:i]), " ".join(toks[i:])


def lamlex_g(p, b, xex, yex):
    """b = LamL v e. X Y is a set, from labels of X e. _V and Y e. _V (Y may mention v)"""
    v, X, Y = split_laml(b)
    d = p.st("df-laml", [], "%s = U_ %s e. %s ( { %s } X. %s )" % (b, v, X, v, Y))
    xp = p.st("xpex", [p.st("snex", [], "{ %s } e. _V" % v), yex], "( { %s } X. %s ) e. _V" % (v, Y))
    iu = p.st("iunex", [xex, xp], "U_ %s e. %s ( { %s } X. %s ) e. _V" % (v, X, v, Y))
    return p.st("eqeltri", [d, iu], "%s e. _V" % b)


def lb_ex(p, b):
    v, X, Y = split_laml(b)
    return lamlex_g(p, b, p.st("dmex", [p.st("fvex", [], "%s e. _V" % X[4:])], "%s e. _V" % X), p.st("fvex", [], "%s e. _V" % Y))


def br_ex(p, b):
    v, X, Y = split_laml(b)
    v2, X2, Y2 = split_laml(Y)
    inner = lamlex_g(p, Y, p.st("fvex", [], "%s e. _V" % X2), p.st("fvex", [], "%s e. _V" % Y2))
    return lamlex_g(p, b, p.st("fvex", [], "%s e. _V" % X), inner)


def rab_fv(p, b):
    X = b[len("{ k e. "):b.index(" | ")]
    return p.st("rabex", [p.st("fvex", [], "%s e. _V" % X)], "%s e. _V" % b)


def ny_ex(p, b):
    rest = b[len("( _om i^i "):-2]
    return p.st("inex1", [p.st("omex", [], "_om e. _V")], "( _om i^i %s ) e. _V" % rest)


def riota_ex(p, b):
    return p.st("riotaex", [], "%s e. _V" % b)


def co_ex(p, b):
    W = b[len("{ t e. "):b.index(" | ")]
    return p.st("rabex", [p.st("ovex", [], "%s e. _V" % W)], "%s e. _V" % b)


DEFS = [
    ("KTf", "the values of the type former of ` d ` as a true proposition, at constant values ` t ` , for ` x = <. d , t >. ` .", ["D", "T"], TFbody, ["s", "h"], mptex_D1),
    ("KUt", "the constant values ` t ` with the type former of ` d ` sent to ` KTf ` , for ` x = <. d , t >. ` .", ["D", "T"], UTbody, ["n"], mptex_om),
    ("KLb", "the labels of the trees of ` d ` : constructor tags with field tuples over the parameter valuation ` z ` at ` KUt ` , for ` x = <. d , <. s , <. t , z >. >. >. ` .", ["D", "S", "T", "Z"], LBbody, ["o", "h"], lb_ex),
    ("KRp", "the recursive positions of constructor ` j ` of ` d ` : the fields whose domains mention the type former, for ` x = <. d , j >. ` .", ["D", "J"], RPbody, ["k"], rab_fv),
    ("KVq", "the valuation reached by the fields of a label ` a ` , for ` x = <. d , <. s , <. t , <. z , a >. >. >. >. ` .", ["D", "S", "T", "Z", "A"], VQbody, ["q"], riota_ex),
    ("KBr", "the branching of the trees of ` d ` : a label branches over its recursive positions paired with tuples of values of the binders of their domains, for ` x = <. d , <. s , <. t , z >. >. >. ` .", ["D", "S", "T", "Z"], BRbody, ["a", "k", "h", "v"], br_ex),
    ("KVy", "the valuation reached by the values of a branch ` b ` of a label ` a ` , for ` x = <. d , <. s , <. t , <. z , <. a , b >. >. >. >. >. ` .", ["D", "S", "T", "Z", "X"], VYbody, ["q", "v"], riota_ex),
    ("KRx", "the index values of a label ` a ` , for ` x = <. d , <. s , <. t , <. z , a >. >. >. >. ` .", ["D", "S", "T", "Z", "A"], RXbody, ["i"], None),
    ("KCx", "the index values that a branch ` b ` of a label ` a ` asks of its child, for ` x = <. d , <. s , <. t , <. z , <. a , b >. >. >. >. >. ` .", ["D", "S", "T", "Z", "X"], CXbody, ["i"], None),
    ("KCo", "the coherent trees of ` d ` over the parameter valuation ` z ` , for ` x = <. d , <. s , <. t , z >. >. >. ` .", ["D", "S", "T", "Z"], CObody, ["t", "u", "a", "g", "b", "y"], co_ex),
    ("KVib", "the value of the type former of ` d ` (recursive fields allowed) at constant values ` t ` , for ` x = <. d , t >. ` .", ["D", "T"], VIBbody, ["s", "z", "t", "i", "w"], mptex_D1),
    ("KVcb", "the value of constructor ` j ` of ` d ` (recursive fields allowed): the iterated lambda over its binders at constant values ` u ` of the tree built at constant values ` t ` , for ` x = <. d , <. j , <. t , u >. >. >. ` .", ["D", "J", "T", "U"], VCBbody, ["s", "z", "v", "y"], mptex_D1),
]


def rx_ex(p, b):
    Q = b[len("( i e. "):b.index(" |->")]
    return p.st("mptex", [p.st("fvex", [], "%s e. _V" % Q)], "%s e. _V" % b)


def gen_kny():
    kh.L.extend(("""$c KNy $.
$( Extend class notation with ` KNy ` . $)
ckny $a class KNy $.
${
  $d n x $.
  $( Define ` KNy ` , the number of leading binder types of an expression
     ` x ` (the least ` n ` whose body is not a binder type; ` _om ` if there
     is none). $)
  df-kny $a |- KNy = ( x e. _V |-> %s ) $.
$}
""" % NYbody("x")).split("\n"))
    p = P("knyval", "The value of ` KNy ` .")
    cg = p.st("!cong", [], "( x = E -> %s = %s )" % (NYbody("x"), NYbody("E")))
    df = p.st("df-kny", [], "KNy = ( x e. _V |-> %s )" % NYbody("x"))
    p.st("fvmpt", [cg, df, ny_ex(p, NYbody("E"))], "( E e. _V -> ( KNy ` E ) = %s )" % NYbody("E"))
    p.done()


def gen_defs():
    gen_kny()
    for name, desc, cv, body, dv, exf in DEFS:
        d = TupleDef(name, desc, cv, body, dv)
        d.exf = exf or rx_ex
        d.emit()


if __name__ == "__main__":
    gen_defs()
    open("k24a.msrc", "w").write("\n".join(kh.L) + "\n")
