#!/usr/bin/env python3
"""v2 (k93, tenth part): ranks of W-trees, for ` KTw ` 's onto direction:
the label of a tree ` ( a LWm f ) ` has smaller rank than the tree
( krklab ), and a child ` ( f " { x } ) ` has at most its rank ( krkch : the
child's elements are members of members of ... the tree, but the child need
not be smaller, so the onto direction at a Step 4b former goes by induction
over the coherent trees inside its rank induction).  Writes k93j.msrc."""
import kh
from kh import P
del kh.L[:]

T = "( a LWm f )"
TV = "( { <. (/) , a >. } u. ( { 1o } X. f ) )"


def lwm_val(p):
    return p.st("lwmval", [p.st("vex", [], "a e. _V"), p.st("vex", [], "f e. _V")], "%s = %s" % (T, TV))


def gen_krklab():
    p = P("krklab", "The label of a W-tree has smaller rank than the tree.")
    o = "<. (/) , a >."
    s1 = p.st("snid", [p.st("opex", [], "%s e. _V" % o)], "%s e. { %s }" % (o, o))
    s2 = p.st("elun1", [], "( %s e. { %s } -> %s e. %s )" % (o, o, o, TV))
    s3 = p.st("ax-mp", [s1, s2], "%s e. %s" % (o, TV))
    s4 = p.st("eleqtrri", [s3, lwm_val(p)], "%s e. %s" % (o, T))
    r1 = p.st("rankel", [p.st("ovex", [], "%s e. _V" % T)], "( %s e. %s -> ( rank ` %s ) e. ( rank ` %s ) )" % (o, T, o, T))
    r2 = p.st("ax-mp", [s4, r1], "( rank ` %s ) e. ( rank ` %s )" % (o, T))
    r0 = p.st("rankopel2", [p.st("0ex", [], "(/) e. _V"), p.st("vex", [], "a e. _V")], "( rank ` a ) e. ( rank ` %s )" % o)
    ot = p.st("ax-mp", [p.st("rankon", [], "( rank ` %s ) e. On" % T), p.st("eloni", [], "( ( rank ` %s ) e. On -> Ord ( rank ` %s ) )" % (T, T))], "Ord ( rank ` %s )" % T)
    tr = p.st("ordtr1", [], "( Ord ( rank ` %s ) -> ( ( ( rank ` a ) e. ( rank ` %s ) /\\ ( rank ` %s ) e. ( rank ` %s ) ) -> ( rank ` a ) e. ( rank ` %s ) ) )" % (T, o, o, T, T))
    p.st("mp2", [ot, p.st("pm3.2i", [r0, r2], "( ( rank ` a ) e. ( rank ` %s ) /\\ ( rank ` %s ) e. ( rank ` %s ) )" % (o, o, T)), tr], "( rank ` a ) e. ( rank ` %s )" % T)
    p.done()


def gen_krkch():
    p = P("krkch", "A child of a W-tree has at most the rank of the tree.")
    IM = "( f \" { x } )"
    RT = "( rank ` %s )" % T
    XZ = "<. x , z >."
    OZ = "<. 1o , %s >." % XZ
    ot = p.st("ax-mp", [p.st("rankon", [], "%s e. On" % RT), p.st("eloni", [], "( %s e. On -> Ord %s )" % (RT, RT))], "Ord %s" % RT)
    el = p.st("elimasn", [p.st("vex", [], "x e. _V"), p.st("vex", [], "z e. _V")], "( z e. %s <-> %s e. f )" % (IM, XZ))
    e0 = p.st("biimpi", [el], "( z e. %s -> %s e. f )" % (IM, XZ))
    one = p.st("snid", [p.st("1oex", [], "1o e. _V")], "1o e. { 1o }")
    xp = p.st("mpan", [one, p.st("opelxpi", [], "( ( 1o e. { 1o } /\\ %s e. f ) -> %s e. ( { 1o } X. f ) )" % (XZ, OZ))], "( %s e. f -> %s e. ( { 1o } X. f ) )" % (XZ, OZ))
    e1 = p.st("syl", [e0, xp], "( z e. %s -> %s e. ( { 1o } X. f ) )" % (IM, OZ))
    e2 = p.st("syl", [e1, p.st("elun2", [], "( %s e. ( { 1o } X. f ) -> %s e. %s )" % (OZ, OZ, TV))], "( z e. %s -> %s e. %s )" % (IM, OZ, TV))
    bi = p.st("eleq2i", [lwm_val(p)], "( %s e. %s <-> %s e. %s )" % (OZ, T, OZ, TV))
    e3 = p.st("sylibr", [e2, bi], "( z e. %s -> %s e. %s )" % (IM, OZ, T))
    r3 = p.st("syl", [e3, p.st("rankel", [p.st("ovex", [], "%s e. _V" % T)], "( %s e. %s -> ( rank ` %s ) e. %s )" % (OZ, T, OZ, RT))], "( z e. %s -> ( rank ` %s ) e. %s )" % (IM, OZ, RT))
    r1 = p.st("rankopel2", [p.st("vex", [], "x e. _V"), p.st("vex", [], "z e. _V")], "( rank ` z ) e. ( rank ` %s )" % XZ)
    r2 = p.st("rankopel2", [p.st("1oex", [], "1o e. _V"), p.st("opex", [], "%s e. _V" % XZ)], "( rank ` %s ) e. ( rank ` %s )" % (XZ, OZ))
    RO = "( rank ` %s )" % OZ
    oo = p.st("ax-mp", [p.st("rankon", [], "%s e. On" % RO), p.st("eloni", [], "( %s e. On -> Ord %s )" % (RO, RO))], "Ord %s" % RO)
    r12 = p.st("mp2", [oo, p.st("pm3.2i", [r1, r2], "( ( rank ` z ) e. ( rank ` %s ) /\\ ( rank ` %s ) e. %s )" % (XZ, XZ, RO)),
                       p.st("ordtr1", [], "( Ord %s -> ( ( ( rank ` z ) e. ( rank ` %s ) /\\ ( rank ` %s ) e. %s ) -> ( rank ` z ) e. %s ) )" % (RO, XZ, XZ, RO, RO))], "( rank ` z ) e. %s" % RO)
    tr = p.st("ax-mp", [ot, p.st("ordtr1", [], "( Ord %s -> ( ( ( rank ` z ) e. %s /\\ %s e. %s ) -> ( rank ` z ) e. %s ) )" % (RT, RO, RO, RT, RT))],
              "( ( ( rank ` z ) e. %s /\\ %s e. %s ) -> ( rank ` z ) e. %s )" % (RO, RO, RT, RT))
    t2 = p.st("mpan", [r12, tr], "( %s e. %s -> ( rank ` z ) e. %s )" % (RO, RT, RT))
    zr = p.st("syl", [r3, t2], "( z e. %s -> ( rank ` z ) e. %s )" % (IM, RT))
    sc = p.st("syl", [zr, p.st("ax-mp", [ot, p.st("ordsucss", [], "( Ord %s -> ( ( rank ` z ) e. %s -> suc ( rank ` z ) C_ %s ) )" % (RT, RT, RT))],
                                "( ( rank ` z ) e. %s -> suc ( rank ` z ) C_ %s )" % (RT, RT))], "( z e. %s -> suc ( rank ` z ) C_ %s )" % (IM, RT))
    al = p.st("rgen", [sc], "A. z e. %s suc ( rank ` z ) C_ %s" % (IM, RT))
    rb = p.st("rankbnd", [p.st("imaex", [p.st("vex", [], "f e. _V")], "%s e. _V" % IM)], "( A. z e. %s suc ( rank ` z ) C_ %s <-> ( rank ` %s ) C_ %s )" % (IM, RT, IM, RT))
    p.st("mpbi", [al, rb], "( rank ` %s ) C_ %s" % (IM, RT))
    p.done()


if __name__ == "__main__":
    gen_krklab()
    gen_krkch()
    open("k93j.msrc", "w").write("\n".join(kh.L) + "\n")
