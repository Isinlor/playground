#!/usr/bin/env python3
"""v2 (k92, first part): ` KTw ` , the conversion of an auxiliary former's
trees into the recorded former's values when the recorded block may be a
Step 4b block (DESIGN4d.md, "Piece C, concretely").  As k62a's ` KTo ` ,
with one more argument ` K ` , the auxiliary formers whose recorded block
is a Step 4b block: for a label of an auxiliary constructor ` J ` of a
former in ` K ` the step gives the W-tree whose label is
` <. ( M ` J ) , ( q KTu f_J ) >. ` , ` q ` the fields' valuation with
` (/) ` at the recursive fields whose target is ` J ` 's own former (the
container's recursion), and whose children are the recursion values ` g `
at the branches ` <. k , (/) >. ` of those fields; for a former outside
` K ` the step is ` KTo ` 's pair (no field targets its own former then).
` KTw ` <. D , <. S , <. T , <. Z , <. N , <. M , <. K , W >. >. >. >. >. >. >. ` .
Writes k92a.msrc."""
import kh
from k13b import D2
from k15b import TupleDef
from k42a import mvrbg, BV
from k40a import mpr, MRP, TGK


def SELF(d, J):
    """the recursive fields of constructor J whose target is J's own former"""
    return "{ k e. %s | %s = %s }" % (MRP(d, J), TGK(d, J, "k"), mpr(d)["O"](J))


def KTWparts(d, s, t, z, n, m, kk):
    """the pieces of KTw's step: the label LBL , the tree TREE , the case split IF2 , VAL0 , VAL , the W recursion's FST and its
    relation's sets"""
    dummy = lambda x: "(/)"
    g = mvrbg(d, s, t, "T", z, dummy, dummy, dummy, "(/)", SGo=s, PZo=z)
    q = mpr(d)
    J, fJ, PR, LAB, DMc, NYc, SG, PZ = g["J"], g["fJ"], g["PR"], g["LAB"], g["DMc"], g["NYc"], g["SG"], g["PZ"]
    OJ = q["O"](J)
    HSEL = "if ( %s e. %s , f , g )" % (TGK(d, J, "e"), n)
    FLD = ("if ( e e. %s , if ( %s , (/) , if ( %s = %s , (/) , ( ( KCu ` %s ) ` <. %s , <. ( q' e. %s |-> ( %s \" { <. e , ( q' KTu %s ) >. } ) ) , <. %s , <. c , %s >. >. >. >. ) ) ) , ( ( KMvq ` %s ) ` ( KSb ` <. %s , suc e >. ) ) )"
           % (MRP(d, J), PR, TGK(d, J, "e"), OJ, DMc, NYc, D2, HSEL, NYc, SG, t, LAB, fJ))
    ZL = "( seqom ( ( e e. _om , c e. _V |-> ( c KCons %s ) ) , %s ) ` %s )" % (FLD, PZ, fJ)
    LBL = "<. ( %s ` %s ) , ( %s KTu %s ) >." % (m, J, ZL, fJ)
    TREE = "( %s LWm LamL y e. ( %s X. { (/) } ) ( g \" { y } ) )" % (LBL, SELF(d, J))
    IF2 = "if ( %s e. %s , %s , %s )" % (OJ, kk, TREE, LBL)
    VAL0 = "if ( %s , (/) , %s )" % (PR, IF2)
    VAL = "if ( %s e. LW , %s , (/) )" % (VAL0, VAL0)
    REL = "( %s X. LW )" % g["TREES"]
    FST = ("LamL a e. %s LamL f e. PiL y e. ( %s \" { a } ) %s LamL g e. PiL i e. ( %s \" { a } ) ( %s \" { ( f \" { i } ) } ) %s"
           % (g["LBX"], g["BRX"], g["TREES"], g["BRX"], REL, VAL))
    return dict(LBL=LBL, TREE=TREE, IF2=IF2, VAL0=VAL0, VAL=VAL, FST=FST, PR=PR, ZL=ZL, FLD=FLD, TREES=g["TREES"], LBX=g["LBX"], BRX=g["BRX"], REL=REL, OJ=OJ, J=J, fJ=fJ)


def KTWbody(d, s, t, z, n, m, kk, w):
    r = KTWparts(d, s, t, z, n, m, kk)
    return "( %s LWr <. %s , %s >. )" % (r["TREES"], r["FST"], w)


def gen_ktwdef():
    """KTw's argument is the right-nested tuple of d, s, t, z, n, m, k, w; TupleDef takes the last four as one"""
    Y4 = lambda y: ("( 1st ` %s )" % y, "( 1st ` ( 2nd ` %s ) )" % y, "( 1st ` ( 2nd ` ( 2nd ` %s ) ) )" % y, "( 2nd ` ( 2nd ` ( 2nd ` %s ) ) )" % y)
    body = lambda d, s, t, z, y: KTWbody(d, s, t, z, *Y4(y))
    td = TupleDef("KTw", "the conversion of a tree of an auxiliary former of the block ` d ` (Step 4c's format) into the value of the "
                  "recorded former it stands for, a Step 4b block's for the auxiliary formers in ` k ` , at the level valuation ` s ` , "
                  "the constant values ` t ` , the parameters' valuation ` z ` , the number ` n ` of original formers and the map ` m ` "
                  "from auxiliary constructors to the recorded ones, for "
                  "` x = <. d , <. s , <. t , <. z , <. n , <. m , <. k , w >. >. >. >. >. >. >. ` .",
                  ["D", "S", "T", "Z", "Y"], body, BV(body("d", "s", "t", "z", "y")))
    td.exf = lambda p, b: p.st("ovex", [], "%s e. _V" % b)
    td.emit()


if __name__ == "__main__":
    del kh.L[:]
    gen_ktwdef()
    open("k92a.msrc", "w").write("\n".join(kh.L) + "\n")
