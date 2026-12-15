#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), eighth part:
` kvrbeq ` : the W recursion of the recursor's value at a tree
` ( X LWm F ) ` is the step at its label, its children and their values
( layer 1's ` lwreqf ` , then ` lamlbeta ` three times, the children's
values typed by ` kvrbrec ` ), in the generic context of k28n.
Writes k30h.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import up
from k13c import ral_intro
import k28n
from k28n import KVR_H, KVR_C, REC, MREL, TREES, FST, VAL, BRK, LBX0, FPI, PFa, PGa, VALa

BRX = "( %s \" { X } )" % BRK
XF = "( X LWm F )"
LG = "LamL x e. %s ( %s LWr <. %s , ( F \" { x } ) >. )" % (BRX, TREES, FST)
VALX = tinst(VAL, {"J": "( 1st ` X )"})
KVRBEQ_H = (KVR_H, ("X e. %s" % LBX0, FPI, "G = %s" % LG))
assert " G " not in " %s " % tstr(KVR_H) and " G " not in " %s " % FST
assert " X " not in " %s " % tstr(KVR_H) and " F " not in " %s " % tstr(KVR_H)
RECW = lambda w: tinst(REC, {"W": w})
KVRBEQ_C = "%s = %s" % (RECW(XF), VALX)


LWX_H = ("X e. A", "H e. PiL y e. ( G \" { X } ) ( A LWt G )")
LWXL = lambda v: "LamL %s e. ( G \" { X } ) ( ( A LWt G ) LWr <. K , ( H \" { %s } ) >. )" % (v, v)
LWX_C = "( ( A LWt G ) LWr <. K , ( X LWm H ) >. ) = ( ( ( K \" { X } ) \" { H } ) \" { %s } )" % LWXL("x")


def gen_lwreqx():
    p = P("lwreqx", "Layer 1's ` lwreqf ` for a step ` K ` with the children's values bound by ` x ` .",
          hyps=["lwreqx.1 |- A e. _V", "lwreqx.2 |- G e. _V", "lwreqx.3 |- K e. _V"])
    c = Ctx(p, LWX_H)
    EQi = "( ( A LWt G ) LWr <. K , ( X LWm H ) >. ) = ( ( ( K \" { X } ) \" { H } ) \" { %s } )" % LWXL("i")
    e0 = c.st("syl2anc", [c.get("X e. A"), c.get(LWX_H[1]), p.st("lwreqf", ["lwreqx.1", "lwreqx.2", "lwreqx.3"], "( ( %s /\\ %s ) -> %s )" % (LWX_H[0], LWX_H[1], EQi))], EQi)
    B = lambda v: "( ( A LWt G ) LWr <. K , ( H \" { %s } ) >. )" % v
    cb = p.st("lamlcbv", [p.st("!cong", [], "( i = x -> %s = %s )" % (B("i"), B("x")))], "%s = %s" % (LWXL("i"), LWXL("x")))
    R = lambda L: "( ( ( K \" { X } ) \" { H } ) \" { %s } )" % L
    r = p.st("ax-mp", [cb, p.st("!cong", [], "( %s = %s -> %s = %s )" % (LWXL("i"), LWXL("x"), R(LWXL("i")), R(LWXL("x"))))], "%s = %s" % (R(LWXL("i")), R(LWXL("x"))))
    c.st("eqtrd", [e0, c.st("a1i", [r], "%s = %s" % (R(LWXL("i")), R(LWXL("x"))))], LWX_C)
    p.done()


def fst_ex(p):
    """closed: FST e. _V (the lamlex chain of k28b's kwrcl)"""
    from k28n import COH, MOTV, KAWO
    vV = p.st("fvex", [], "%s e. _V" % VALa)
    IFB = lambda w: "if ( %s e. %s , %s , LW )" % (w, COH, MOTV(w))
    mV = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % KAWO("w'")), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (KAWO("w'"), MOTV("w'")))], "%s e. _V" % MOTV("w'"))
    ifv = p.st("ifcli", [mV, p.st("lwex", [], "LW e. _V")], "%s e. _V" % IFB("w'"))
    rV = p.st("mp2an", [p.st("ovex", [], "%s e. _V" % TREES), p.st("rgenw", [ifv], "A. w' e. %s %s e. _V" % (TREES, IFB("w'"))),
                        p.st("lamlex", [], "( ( %s e. _V /\\ A. w' e. %s %s e. _V ) -> %s e. _V )" % (TREES, TREES, IFB("w'"), MREL))], "%s e. _V" % MREL)
    GA = "( %s \" { a } )" % BRK
    gaV = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BRK), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BRK, GA))], "%s e. _V" % GA)
    riV = p.st("ax-mp", [rV, p.st("imaexg", [], "( %s e. _V -> ( %s \" { ( f \" { i } ) } ) e. _V )" % (MREL, MREL))], "( %s \" { ( f \" { i } ) } ) e. _V" % MREL)
    pgV = p.st("mp2an", [gaV, p.st("rgenw", [riV], "A. i e. %s ( %s \" { ( f \" { i } ) } ) e. _V" % (GA, MREL)),
                         p.st("pilex", [], "( ( %s e. _V /\\ A. i e. %s ( %s \" { ( f \" { i } ) } ) e. _V ) -> %s e. _V )" % (GA, GA, MREL, PGa))], "%s e. _V" % PGa)
    wV = p.st("ovex", [], "%s e. _V" % TREES)
    pfV = p.st("mp2an", [gaV, p.st("rgenw", [wV], "A. y e. %s %s e. _V" % (GA, TREES)),
                         p.st("pilex", [], "( ( %s e. _V /\\ A. y e. %s %s e. _V ) -> %s e. _V )" % (GA, GA, TREES, PFa))], "%s e. _V" % PFa)
    LGa = "LamL g e. %s %s" % (PGa, VALa)
    LFa = "LamL f e. %s %s" % (PFa, LGa)
    lgV = p.st("mp2an", [pgV, p.st("rgenw", [vV], "A. g e. %s %s e. _V" % (PGa, VALa)), p.st("lamlex", [], "( ( %s e. _V /\\ A. g e. %s %s e. _V ) -> %s e. _V )" % (PGa, PGa, VALa, LGa))], "%s e. _V" % LGa)
    lfV = p.st("mp2an", [pfV, p.st("rgenw", [lgV], "A. f e. %s %s e. _V" % (PFa, LGa)), p.st("lamlex", [], "( ( %s e. _V /\\ A. f e. %s %s e. _V ) -> %s e. _V )" % (PFa, PFa, LGa, LFa))], "%s e. _V" % LFa)
    assert FST == "LamL a e. %s %s" % (LBX0, LFa)
    return p.st("mp2an", [p.st("fvex", [], "%s e. _V" % LBX0), p.st("rgenw", [lfV], "A. a e. %s %s e. _V" % (LBX0, LFa)), p.st("lamlex", [], "( ( %s e. _V /\\ A. a e. %s %s e. _V ) -> %s e. _V )" % (LBX0, LBX0, LFa, FST))], "%s e. _V" % FST)


def gen_kvrbeq():
    p = P("kvrbeq", "The W recursion of the recursor's value at a tree is the minor premise of the label's constructor applied to the fields and the values at the children.")
    c = Ctx(p, KVRBEQ_H)
    g = c.get
    xL, fP = g("X e. %s" % LBX0), g(FPI)
    assert TREES == "( %s LWt %s )" % (LBX0, BRK)
    assert FPI == "F e. PiL y e. %s %s" % (BRX, TREES)
    LGR = LG
    EQ0 = "%s = ( ( ( %s \" { X } ) \" { F } ) \" { %s } )" % (RECW(XF), FST, LGR)
    e0 = c.st("syl2anc", [xL, fP, p.st("lwreqx", [p.st("fvex", [], "%s e. _V" % LBX0), p.st("fvex", [], "%s e. _V" % BRK), fst_ex(p)], "( ( X e. %s /\\ %s ) -> %s )" % (LBX0, FPI, EQ0))], EQ0)
    # the label
    B1 = lambda a: tinst("LamL f e. %s LamL g e. %s %s" % (PFa, PGa, VALa), {"a": a})
    assert FST == "LamL a e. %s %s" % (LBX0, B1("a"))
    b1 = c.st("syl", [xL, p.st("lamlbeta", [p.st("!cong", [], "( a = X -> %s = %s )" % (B1("a"), B1("X")))], "( X e. %s -> ( %s \" { X } ) = %s )" % (LBX0, FST, B1("X")))], "( %s \" { X } ) = %s" % (FST, B1("X")))
    # the children
    PFX, PGX, VX = tinst(PFa, {"a": "X"}), tinst(PGa, {"a": "X"}), tinst(VALa, {"a": "X"})
    assert PFX == "PiL y e. %s %s" % (BRX, TREES)
    B2 = lambda f: tinst("LamL g e. %s %s" % (PGX, VX), {"f": f})
    assert B1("X") == "LamL f e. %s %s" % (PFX, B2("f"))
    b2 = c.st("syl", [fP, p.st("lamlbeta", [p.st("!cong", [], "( f = F -> %s = %s )" % (B2("f"), B2("F")))], "( F e. %s -> ( %s \" { F } ) = %s )" % (PFX, B1("X"), B2("F")))], "( %s \" { F } ) = %s" % (B1("X"), B2("F")))
    # their values: rename g , then beta
    PGF, VF = tinst(PGX, {"f": "F"}), tinst(VX, {"f": "F"})
    assert B2("F") == "LamL g e. %s %s" % (PGF, VF)
    VFg = lambda v: tinst(VF, {"g": v})
    LCB = "LamL g\" e. %s %s" % (PGF, VFg('g"'))
    cb = p.st("lamlcbv", [p.st("!cong", [], '( g = g" -> %s = %s )' % (VF, VFg('g"')))], "%s = %s" % (B2("F"), LCB))
    # LGR e. PGF
    assert PGF == "PiL i e. %s ( %s \" { ( F \" { i } ) } )" % (BRX, MREL)
    PI = lambda i: "%s e. ( %s \" { ( F \" { %s } ) } )" % (RECW("( F \" { %s } )" % i), MREL, i)

    def pv(c2):
        FB = "( F \" { z } )"
        bB = c2.get("z e. %s" % BRX)
        fb = c2.st("syl2anc", [up(p, fP, FPI, [c.H, c2.H]), bB, p.st("pilapp", [p.st("!cong", [], "( y = z -> %s = %s )" % (TREES, TREES))], "( ( %s /\\ z e. %s ) -> %s e. %s )" % (FPI, BRX, FB, TREES))], "%s e. %s" % (FB, TREES))
        return kasm.apply(p, c2, "kvrbrec", (KVR_H, "%s e. %s" % (FB, TREES)), tinst(KVR_C, {"W": FB}), {"%s e. %s" % (FB, TREES): fb})
    alv = ral_intro(p, c, "x", "z", BRX, PI, pv)
    bV = c.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BRK), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BRK, BRX))], "%s e. _V" % BRX)], "%s e. _V" % BRX)
    PGFx = "PiL x e. %s ( %s \" { ( F \" { x } ) } )" % (BRX, MREL)
    lgP0 = c.st("syl2anc", [bV, alv, p.st("lamlpi", [], "( ( %s e. _V /\\ A. x e. %s %s ) -> %s e. %s )" % (BRX, BRX, PI("x"), LGR, PGFx))], "%s e. %s" % (LGR, PGFx))
    pcb = p.st("kupilcbv", [p.st("!cong", [], "( x = i -> ( %s \" { ( F \" { x } ) } ) = ( %s \" { ( F \" { i } ) } ) )" % (MREL, MREL))], "%s = %s" % (PGFx, PGF))
    lgP = c.st("eleqtrd", [lgP0, c.st("a1i", [pcb], "%s = %s" % (PGFx, PGF))], "%s e. %s" % (LGR, PGF))
    gq = c.get("G = %s" % LG)
    gP = c.st("eqeltrd", [gq, lgP], "G e. %s" % PGF)
    b3g = c.st("syl", [gP, p.st("lamlbeta", [p.st("!cong", [], '( g" = G -> %s = %s )' % (VFg('g"'), VFg("G")))], "( G e. %s -> ( %s \" { G } ) = %s )" % (PGF, LCB, VFg("G")))],
               "( %s \" { G } ) = %s" % (LCB, VFg("G")))
    ig = c.st("syl", [gq, p.st("!cong", [], "( G = %s -> ( %s \" { G } ) = ( %s \" { %s } ) )" % (LGR, LCB, LCB, LGR))], "( %s \" { G } ) = ( %s \" { %s } )" % (LCB, LCB, LGR))
    b3 = c.st("eqtr3d", [ig, b3g], "( %s \" { %s } ) = %s" % (LCB, LGR, VFg("G")))
    assert VFg("G") == VALX, (VFg("G")[:300], VALX[:300])
    i1 = c.st("imaeq1d", [b1], "( ( %s \" { X } ) \" { F } ) = ( %s \" { F } )" % (FST, B1("X")))
    i2 = c.st("eqtrd", [i1, b2], "( ( %s \" { X } ) \" { F } ) = %s" % (FST, B2("F")))
    i3 = c.st("eqtrd", [i2, c.st("a1i", [cb], "%s = %s" % (B2("F"), LCB))], "( ( %s \" { X } ) \" { F } ) = %s" % (FST, LCB))
    i4 = c.st("imaeq1d", [i3], "( ( ( %s \" { X } ) \" { F } ) \" { %s } ) = ( %s \" { %s } )" % (FST, LGR, LCB, LGR))
    c.st("eqtrd", [e0, c.st("eqtrd", [i4, b3], "( ( ( %s \" { X } ) \" { F } ) \" { %s } ) = %s" % (FST, LGR, VALX))], KVRBEQ_C)
    p.done()


if __name__ == "__main__":
    gen_lwreqx()
    gen_kvrbeq()
    open("k30h.msrc", "w").write("\n".join(kh.L) + "\n")
