#!/usr/bin/env python3
"""Step 4d (k62, first part): ` KTo ` , the conversion of an auxiliary
former's trees into the old former's values (DESIGN4d.md, "to_old in Step
4c's encoding").  For a block ` D ` (the auxiliary block in Step 4c's
format), level valuation ` S ` , constant values ` T ` , parameters' valuation
` Z ` , the number ` N ` of the original formers (the auxiliary ones come
after them), the map ` M ` from an auxiliary constructor to the constructor
of the recorded block it copies, and a tree ` W ` :
` KTo ` <. D , <. S , <. T , <. Z , <. N , <. M , W >. >. >. >. >. >. ` is layer 1's
W recursion over the block's trees (as k42a's ` KMvrb ` ) whose step sends a
label of constructor ` J ` with children ` f ` and recursion values ` g ` to
` <. ( M ` J ) , ( q KTu F_J ) >. ` ( ` (/) ` at a zero sort, and ` (/) ` when not in
` LW ` ), ` q ` the fields'
valuation built from the label with each recursive field read off ` g ` at
the branches whose target former is auxiliary ( ` N ` or later) and off ` f `
otherwise.  Writes k62a.msrc."""
import kh
from k13b import D2
from k15b import TupleDef
import k42a
from k42a import mvrbg, BV
from k40a import mpr, MRP, TGK


def KTObody(d, s, t, z, n, m, w):
    dummy = lambda x: "(/)"
    g = mvrbg(d, s, t, "T", z, dummy, dummy, dummy, "(/)", SGo=s, PZo=z)
    q = mpr(d)
    J, fJ, PR, LAB, DMc, NYc, SG, PZ = g["J"], g["fJ"], g["PR"], g["LAB"], g["DMc"], g["NYc"], g["SG"], g["PZ"]
    HSEL = "if ( %s e. %s , f , g )" % (TGK(d, J, "e"), n)
    FLD = ("if ( e e. %s , if ( %s , (/) , ( ( KCu ` %s ) ` <. %s , <. ( q' e. %s |-> ( %s \" { <. e , ( q' KTu %s ) >. } ) ) , <. %s , <. c , %s >. >. >. >. ) ) , ( ( KMvq ` %s ) ` ( KSb ` <. %s , suc e >. ) ) )"
           % (MRP(d, J), PR, DMc, NYc, D2, HSEL, NYc, SG, t, LAB, fJ))
    ZL = "( seqom ( ( e e. _om , c e. _V |-> ( c KCons %s ) ) , %s ) ` %s )" % (FLD, PZ, fJ)
    VAL0 = "if ( %s , (/) , <. ( %s ` %s ) , ( %s KTu %s ) >. )" % (PR, m, J, ZL, fJ)
    # in LW by construction (as KMvrb's FRB), so that kwrcl types the recursion without the fields' analysis
    VAL = "if ( %s e. LW , %s , (/) )" % (VAL0, VAL0)
    # the values' relation ( TREES X. LW ) (every tree's value in LW), in the form layer 1's typing kwrcl reads
    REL = "( %s X. LW )" % g["TREES"]
    FST = ("LamL a e. %s LamL f e. PiL y e. ( %s \" { a } ) %s LamL g e. PiL i e. ( %s \" { a } ) ( %s \" { ( f \" { i } ) } ) %s"
           % (g["LBX"], g["BRX"], g["TREES"], g["BRX"], REL, VAL))
    return "( %s LWr <. %s , %s >. )" % (g["TREES"], FST, w)


def gen_ktodef():
    """KTo's argument is the right-nested tuple of d, s, t, z, n, m, w; TupleDef takes the last three as one"""
    Y3 = lambda y: ("( 1st ` %s )" % y, "( 1st ` ( 2nd ` %s ) )" % y, "( 2nd ` ( 2nd ` %s ) )" % y)
    body = lambda d, s, t, z, y: KTObody(d, s, t, z, *Y3(y))
    td = TupleDef("KTo", "the conversion of a tree of an auxiliary former of the block ` d ` (Step 4c's format) into the value of the "
                  "recorded former it stands for, at the level valuation ` s ` , the constant values ` t ` , the parameters' valuation ` z ` , "
                  "the number ` n ` of original formers and the map ` m ` from auxiliary constructors to the recorded ones, for "
                  "` x = <. d , <. s , <. t , <. z , <. n , <. m , w >. >. >. >. >. >. ` .",
                  ["D", "S", "T", "Z", "Y"], body, BV(body("d", "s", "t", "z", "y")))
    td.exf = lambda p, b: p.st("ovex", [], "%s e. _V" % b)
    td.emit()


if __name__ == "__main__":
    del kh.L[:]
    gen_ktodef()
    open("k62a.msrc", "w").write("\n".join(kh.L) + "\n")
