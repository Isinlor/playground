#!/usr/bin/env python3
"""Step 4d (k62, second part): first facts on ` KTo ` .  ktov: its value at
a tree as the W recursion; ktolw: every tree's value lies in ` LW ` (layer
1's typing ` kwrcl ` , the step's value being in ` LW ` by construction).
Writes k62b.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import up, trep
from k13c import ral_intro
import k62a
from k42a import mvrbg
from k40a import mpr
del kh.L[:]

VS = ("D e. _V", "S e. _V", "T e. _V", "Z e. _V", "N e. _V", "M e. _V")
CTX_V = ((VS[0], VS[1], VS[2]), (VS[3], VS[4], VS[5]))
X7 = lambda w: "<. D , <. S , <. T , <. Z , <. N , <. M , %s >. >. >. >. >. >." % w
KTO = lambda w: "( KTo ` %s )" % X7(w)
Yw = lambda w: "<. N , <. M , %s >. >." % w
BODYW = lambda w: k62a.KTObody("D", "S", "T", "Z", "N", "M", w)
BODYY = lambda w: k62a.KTObody("D", "S", "T", "Z", "( 1st ` %s )" % Yw(w), "( 1st ` ( 2nd ` %s ) )" % Yw(w), "( 2nd ` ( 2nd ` %s ) )" % Yw(w))
_g = mvrbg("D", "S", "T", "T", "Z", lambda x: "(/)", lambda x: "(/)", lambda x: "(/)", "(/)", SGo="S", PZo="Z")
LBX, BRX, TREES = _g["LBX"], _g["BRX"], _g["TREES"]
REL = "( %s X. LW )" % TREES


def parts(w):
    """( TREES LWr <. FST , w >. ): FST's pieces"""
    b = BODYW(w)
    head = "( %s LWr <. " % TREES
    assert b.startswith(head) and b.endswith(" , %s >. )" % w)
    FST = b[len(head):-len(" , %s >. )" % w)]
    pre = "LamL a e. %s LamL f e. PiL y e. ( %s \" { a } ) %s LamL g e. PiL i e. ( %s \" { a } ) ( %s \" { ( f \" { i } ) } ) " % (LBX, BRX, TREES, BRX, REL)
    assert FST.startswith(pre)
    return FST, FST[len(pre):]


def gen_ktov():
    p = P("ktov", "The conversion of an auxiliary former's tree is layer 1's W recursion at the tree.")
    c = Ctx(p, (CTX_V, "W e. _V"))
    g = c.get
    mw = p.st("opex", [], "<. M , W >. e. _V")
    nmw = p.st("opex", [], "%s e. _V" % Yw("W"))
    HV = "( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) )" % Yw("W")
    hv = c.st("jca", [c.st("jca", [g("D e. _V"), g("S e. _V")], "( D e. _V /\\ S e. _V )"),
                      c.st("3jca", [g("T e. _V"), g("Z e. _V"), c.st("a1i", [nmw], "%s e. _V" % Yw("W"))], "( T e. _V /\\ Z e. _V /\\ %s e. _V )" % Yw("W"))], HV)
    v0 = c.st("syl", [hv, p.st("ktoval", [], "( %s -> %s = %s )" % (HV, KTO("W"), BODYY("W")))], "%s = %s" % (KTO("W"), BODYY("W")))
    o1 = c.st("syl2anc", [g("N e. _V"), c.st("a1i", [mw], "<. M , W >. e. _V"), p.st("op1stg", [], "( ( N e. _V /\\ <. M , W >. e. _V ) -> ( 1st ` %s ) = N )" % Yw("W"))], "( 1st ` %s ) = N" % Yw("W"))
    o2 = c.st("syl2anc", [g("N e. _V"), c.st("a1i", [mw], "<. M , W >. e. _V"), p.st("op2ndg", [], "( ( N e. _V /\\ <. M , W >. e. _V ) -> ( 2nd ` %s ) = <. M , W >. )" % Yw("W"))], "( 2nd ` %s ) = <. M , W >." % Yw("W"))
    o3 = c.st("syl2anc", [g("M e. _V"), g("W e. _V"), p.st("op1stg", [], "( ( M e. _V /\\ W e. _V ) -> ( 1st ` <. M , W >. ) = M )")], "( 1st ` <. M , W >. ) = M")
    o4 = c.st("syl2anc", [g("M e. _V"), g("W e. _V"), p.st("op2ndg", [], "( ( M e. _V /\\ W e. _V ) -> ( 2nd ` <. M , W >. ) = W )")], "( 2nd ` <. M , W >. ) = W")
    m1 = c.st("eqtrd", [c.st("fveq2d", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. M , W >. )" % Yw("W")), o3], "( 1st ` ( 2nd ` %s ) ) = M" % Yw("W"))
    w1 = c.st("eqtrd", [c.st("fveq2d", [o2], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. M , W >. )" % Yw("W")), o4], "( 2nd ` ( 2nd ` %s ) ) = W" % Yw("W"))
    B1 = k62a.KTObody("D", "S", "T", "Z", "N", "( 1st ` ( 2nd ` %s ) )" % Yw("W"), "( 2nd ` ( 2nd ` %s ) )" % Yw("W"))
    B2 = k62a.KTObody("D", "S", "T", "Z", "N", "M", "( 2nd ` ( 2nd ` %s ) )" % Yw("W"))
    e1 = c.st("syl", [o1, p.st("!cong", [], "( ( 1st ` %s ) = N -> %s = %s )" % (Yw("W"), BODYY("W"), B1))], "%s = %s" % (BODYY("W"), B1))
    e2 = c.st("syl", [m1, p.st("!cong", [], "( ( 1st ` ( 2nd ` %s ) ) = M -> %s = %s )" % (Yw("W"), B1, B2))], "%s = %s" % (B1, B2))
    e3 = c.st("syl", [w1, p.st("!cong", [], "( ( 2nd ` ( 2nd ` %s ) ) = W -> %s = %s )" % (Yw("W"), B2, BODYW("W")))], "%s = %s" % (B2, BODYW("W")))
    c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [v0, e1], "%s = %s" % (KTO("W"), B1)), e2], "%s = %s" % (KTO("W"), B2)), e3], "%s = %s" % (KTO("W"), BODYW("W")))
    p.done()


def gen_ktolw():
    p = P("ktolw", "The conversion of a tree of the block lies in ` LW ` .")
    FST, VAL = parts("W")
    L = (len(VAL) - len("if (  e. LW ,  , (/) )")) // 2
    V0 = VAL[5:5 + L]
    assert VAL == "if ( %s e. LW , %s , (/) )" % (V0, V0)
    assert V0.startswith("if ( ") and " , (/) , <. " in V0
    PR = V0[5:V0.index(" , (/) , <. ")]
    PRS = V0[len("if ( %s , (/) , " % PR):-2]
    assert V0 == "if ( %s , (/) , %s )" % (PR, PRS) and PRS.startswith("<. ") and PRS.endswith(" >.")
    PF = "PiL y e. ( %s \" { a } ) %s" % (BRX, TREES)
    PG = "PiL i e. ( %s \" { a } ) ( %s \" { ( f \" { i } ) } )" % (BRX, REL)
    lbv = p.st("fvex", [], "%s e. _V" % LBX)
    brv = p.st("fvex", [], "%s e. _V" % BRX)
    relv = p.st("xpex", [p.st("ovex", [], "%s e. _V" % TREES), p.st("lwex", [], "LW e. _V")], "%s e. _V" % REL)
    v0v = p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "%s e. _V" % PRS)], "%s e. _V" % V0)
    valv = p.st("ifex", [v0v, p.st("0ex", [], "(/) e. _V")], "%s e. _V" % VAL)
    # the step's value lies in LW at every label, children and values
    cv = Ctx(p, CTX_V)
    ca = Ctx(p, (cv.t, "a e. %s" % LBX))
    cf = Ctx(p, (ca.t, "f e. %s" % PF))
    cg = Ctx(p, (cf.t, "g e. %s" % PG))
    tm = cg.st("syl2anc", [up(p, ca.get("a e. %s" % LBX), "a e. %s" % LBX, [ca.H, cf.H, cg.H]), up(p, cf.get("f e. %s" % PF), "f e. %s" % PF, [cf.H, cg.H]),
                           p.st("lwtmk", [lbv, brv], "( ( a e. %s /\\ f e. %s ) -> ( a LWm f ) e. %s )" % (LBX, PF, TREES))], "( a LWm f ) e. %s" % TREES)
    xi = cg.st("syl", [tm, p.st("xpimasn", [], "( ( a LWm f ) e. %s -> ( %s \" { ( a LWm f ) } ) = LW )" % (TREES, REL))], "( %s \" { ( a LWm f ) } ) = LW" % REL)
    c1 = Ctx(p, (cg.t, "%s e. LW" % V0))
    i1 = c1.st("eqeltrd", [c1.st("iftrued", [c1.get("%s e. LW" % V0)], "%s = %s" % (VAL, V0)), c1.get("%s e. LW" % V0)], "%s e. LW" % VAL)
    c2 = Ctx(p, (cg.t, "-. %s e. LW" % V0))
    i2 = c2.st("eqeltrd", [c2.st("iffalsed", [c2.get("-. %s e. LW" % V0)], "%s = (/)" % VAL), c2.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "%s e. LW" % VAL)
    vl = p.st("pm2.61dan", [i1, i2], "( %s -> %s e. LW )" % (cg.H, VAL))
    vr = cg.st("eleqtrrd", [vl, xi], "%s e. ( %s \" { ( a LWm f ) } )" % (VAL, REL))
    BOD = "%s e. ( %s \" { ( a LWm f ) } )" % (VAL, REL)
    r1 = p.st("ralrimiva", [vr], "( %s -> A. g e. %s %s )" % (cf.H, PG, BOD))
    r2 = p.st("ralrimiva", [r1], "( %s -> A. f e. %s A. g e. %s %s )" % (ca.H, PF, PG, BOD))
    r3 = p.st("ralrimiva", [r2], "( %s -> A. a e. %s A. f e. %s A. g e. %s %s )" % (cv.H, LBX, PF, PG, BOD))
    # the recursion
    c = Ctx(p, (CTX_V, "W e. %s" % TREES))
    wv = c.st("elexd", [c.get("W e. %s" % TREES)], "W e. _V")
    HV = (CTX_V, "W e. _V")
    hv = c.st("jca", [c.st("jca", [c.st("3jca", [c.get(VS[0]), c.get(VS[1]), c.get(VS[2])], "( %s /\\ %s /\\ %s )" % VS[:3]),
                                    c.st("3jca", [c.get(VS[3]), c.get(VS[4]), c.get(VS[5])], "( %s /\\ %s /\\ %s )" % VS[3:])], cv.H), wv],
              "( %s /\\ W e. _V )" % cv.H)
    kv = c.st("syl", [hv, p.st("ktov", [], "( ( %s /\\ W e. _V ) -> %s = %s )" % (cv.H, KTO("W"), BODYW("W")))], "%s = %s" % (KTO("W"), BODYW("W")))
    kw = p.st("kwrcl", [lbv, brv, relv, valv, r3], "( ( %s /\\ W e. %s ) -> %s e. ( %s \" { W } ) )" % (cv.H, TREES, BODYW("W"), REL))
    kw2 = c.st("eleqtrd", [kw, c.st("syl", [c.get("W e. %s" % TREES), p.st("xpimasn", [], "( W e. %s -> ( %s \" { W } ) = LW )" % (TREES, REL))], "( %s \" { W } ) = LW" % REL)],
               "%s e. LW" % BODYW("W"))
    c.st("eqeltrd", [kv, kw2], "%s e. LW" % KTO("W"))
    p.done()


def fst_exs(p, FST, VAL):
    """closed: FST e. _V, and the pieces' existence"""
    L = (len(VAL) - len("if (  e. LW ,  , (/) )")) // 2
    V0 = VAL[5:5 + L]
    PR = V0[5:V0.index(" , (/) , <. ")]
    PRS = V0[len("if ( %s , (/) , " % PR):-2]
    v0v = p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "%s e. _V" % PRS)], "%s e. _V" % V0)
    vV = p.st("ifex", [v0v, p.st("0ex", [], "(/) e. _V")], "%s e. _V" % VAL)
    brv = p.st("fvex", [], "%s e. _V" % BRX)
    lbv = p.st("fvex", [], "%s e. _V" % LBX)
    relv = p.st("xpex", [p.st("ovex", [], "%s e. _V" % TREES), p.st("lwex", [], "LW e. _V")], "%s e. _V" % REL)
    GA = "( %s \" { a } )" % BRX
    gaV = p.st("ax-mp", [brv, p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BRX, GA))], "%s e. _V" % GA)
    RI = "( %s \" { ( f \" { i } ) } )" % REL
    riV = p.st("ax-mp", [relv, p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (REL, RI))], "%s e. _V" % RI)
    PGa = "PiL i e. %s %s" % (GA, RI)
    pgV = p.st("mp2an", [gaV, p.st("rgenw", [riV], "A. i e. %s %s e. _V" % (GA, RI)), p.st("pilex", [], "( ( %s e. _V /\\ A. i e. %s %s e. _V ) -> %s e. _V )" % (GA, GA, RI, PGa))], "%s e. _V" % PGa)
    trV = p.st("ovex", [], "%s e. _V" % TREES)
    PFa = "PiL y e. %s %s" % (GA, TREES)
    pfV = p.st("mp2an", [gaV, p.st("rgenw", [trV], "A. y e. %s %s e. _V" % (GA, TREES)), p.st("pilex", [], "( ( %s e. _V /\\ A. y e. %s %s e. _V ) -> %s e. _V )" % (GA, GA, TREES, PFa))], "%s e. _V" % PFa)
    LGa = "LamL g e. %s %s" % (PGa, VAL)
    lgV = p.st("mp2an", [pgV, p.st("rgenw", [vV], "A. g e. %s %s e. _V" % (PGa, VAL)), p.st("lamlex", [], "( ( %s e. _V /\\ A. g e. %s %s e. _V ) -> %s e. _V )" % (PGa, PGa, VAL, LGa))], "%s e. _V" % LGa)
    LFa = "LamL f e. %s %s" % (PFa, LGa)
    lfV = p.st("mp2an", [pfV, p.st("rgenw", [lgV], "A. f e. %s %s e. _V" % (PFa, LGa)), p.st("lamlex", [], "( ( %s e. _V /\\ A. f e. %s %s e. _V ) -> %s e. _V )" % (PFa, PFa, LGa, LFa))], "%s e. _V" % LFa)
    assert FST == "LamL a e. %s %s" % (LBX, LFa)
    fV = p.st("mp2an", [lbv, p.st("rgenw", [lfV], "A. a e. %s %s e. _V" % (LBX, LFa)), p.st("lamlex", [], "( ( %s e. _V /\\ A. a e. %s %s e. _V ) -> %s e. _V )" % (LBX, LBX, LFa, FST))], "%s e. _V" % FST)
    return fV, lbv, brv, relv, PFa, PGa


def gen_ktoeq():
    p = P("ktoeq", "The conversion at a tree is the step at its label, its children and the conversions of its children.")
    FST, VAL = parts("W")
    for v in ("x", "X", "F"):
        assert v not in VAL.split(), v
    assert VAL.split().count("a") >= 1 and VAL.split().count("f") == 2 and VAL.split().count("g") == 2
    fV, lbv, brv, relv, PFa, PGa = fst_exs(p, FST, VAL)
    BX = "( %s \" { X } )" % BRX
    PFX = "PiL y e. %s %s" % (BX, TREES)
    XF = "( X LWm F )"
    c = Ctx(p, (CTX_V, ("X e. %s" % LBX, "F e. %s" % PFX, "G = LamL x e. %s %s" % (BX, KTO("( F \" { x } )")))))
    g = c.get
    xL, fP = g("X e. %s" % LBX), g("F e. %s" % PFX)
    cvh = c.st("jca", [c.st("3jca", [g(VS[0]), g(VS[1]), g(VS[2])], "( %s /\\ %s /\\ %s )" % VS[:3]), c.st("3jca", [g(VS[3]), g(VS[4]), g(VS[5])], "( %s /\\ %s /\\ %s )" % VS[3:])],
                "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s /\\ %s ) )" % VS)
    CVH = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s /\\ %s ) )" % VS
    # KTo at the tree
    xfv = c.st("a1i", [p.st("ovex", [], "%s e. _V" % XF)], "%s e. _V" % XF)
    kxf = c.st("syl2anc", [cvh, xfv, p.st("ktov", [], "( ( %s /\\ %s e. _V ) -> %s = %s )" % (CVH, XF, KTO(XF), BODYW(XF)))], "%s = %s" % (KTO(XF), BODYW(XF)))
    LG = "LamL x e. %s ( %s LWr <. %s , ( F \" { x } ) >. )" % (BX, TREES, FST)
    EQ0 = "%s = ( ( ( %s \" { X } ) \" { F } ) \" { %s } )" % (BODYW(XF), FST, LG)
    e0 = c.st("syl2anc", [xL, fP, p.st("lwreqx", [lbv, brv, fV], "( ( X e. %s /\\ F e. %s ) -> %s )" % (LBX, PFX, EQ0))], EQ0)
    B1 = lambda a: trep("LamL f e. %s LamL g e. %s %s" % (PFa, PGa, VAL), "a", a)
    assert FST == "LamL a e. %s %s" % (LBX, B1("a"))
    b1 = c.st("syl", [xL, p.st("lamlbeta", [p.st("!cong", [], "( a = X -> %s = %s )" % (B1("a"), B1("X")))], "( X e. %s -> ( %s \" { X } ) = %s )" % (LBX, FST, B1("X")))], "( %s \" { X } ) = %s" % (FST, B1("X")))
    PFX2, PGX, VX = trep(PFa, "a", "X"), trep(PGa, "a", "X"), trep(VAL, "a", "X")
    assert PFX2 == PFX
    B2 = lambda f: trep("LamL g e. %s %s" % (PGX, VX), "f", f)
    b2 = c.st("syl", [fP, p.st("lamlbeta", [p.st("!cong", [], "( f = F -> %s = %s )" % (B2("f"), B2("F")))], "( F e. %s -> ( %s \" { F } ) = %s )" % (PFX, B1("X"), B2("F")))], "( %s \" { F } ) = %s" % (B1("X"), B2("F")))
    PGF, VF = trep(PGX, "f", "F"), trep(VX, "f", "F")
    # the children's values lie in LW
    PI = lambda i: "( %s LWr <. %s , ( F \" { %s } ) >. ) e. ( %s \" { ( F \" { %s } ) } )" % (TREES, FST, i, REL, i)

    def pv(c2):
        ch = [c.H, c2.H]
        FB = "( F \" { z } )"
        bB = c2.get("z e. %s" % BX)
        fb = c2.st("syl2anc", [up(p, fP, "F e. %s" % PFX, ch), bB, p.st("pilapp", [p.st("!cong", [], "( y = z -> %s = %s )" % (TREES, TREES))], "( ( F e. %s /\\ z e. %s ) -> %s e. %s )" % (PFX, BX, FB, TREES))], "%s e. %s" % (FB, TREES))
        fbv = c2.st("elexd", [fb], "%s e. _V" % FB)
        k1 = c2.st("syl2anc", [up(p, cvh, CVH, ch), fbv, p.st("ktov", [], "( ( %s /\\ %s e. _V ) -> %s = %s )" % (CVH, FB, KTO(FB), BODYW(FB)))], "%s = %s" % (KTO(FB), BODYW(FB)))
        k2 = c2.st("syl2anc", [up(p, cvh, CVH, ch), fb, p.st("ktolw", [], "( ( %s /\\ %s e. %s ) -> %s e. LW )" % (CVH, FB, TREES, KTO(FB)))], "%s e. LW" % KTO(FB))
        k3 = c2.st("eqeltrrd", [k1, k2], "%s e. LW" % BODYW(FB))
        xi = c2.st("syl", [fb, p.st("xpimasn", [], "( %s e. %s -> ( %s \" { %s } ) = LW )" % (FB, TREES, REL, FB))], "( %s \" { %s } ) = LW" % (REL, FB))
        assert BODYW(FB) == "( %s LWr <. %s , %s >. )" % (TREES, FST, FB)
        return c2.st("eleqtrrd", [k3, xi], PI("z"))
    alv = ral_intro(p, c, "x", "z", BX, PI, pv)
    bV = c.st("a1i", [p.st("ax-mp", [brv, p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BRX, BX))], "%s e. _V" % BX)], "%s e. _V" % BX)
    PGFx = "PiL x e. %s ( %s \" { ( F \" { x } ) } )" % (BX, REL)
    lgP0 = c.st("syl2anc", [bV, alv, p.st("lamlpi", [], "( ( %s e. _V /\\ A. x e. %s %s ) -> %s e. %s )" % (BX, BX, PI("x"), LG, PGFx))], "%s e. %s" % (LG, PGFx))
    assert PGF == "PiL i e. %s ( %s \" { ( F \" { i } ) } )" % (BX, REL)
    pcb = p.st("kupilcbv", [p.st("!cong", [], "( x = i -> ( %s \" { ( F \" { x } ) } ) = ( %s \" { ( F \" { i } ) } ) )" % (REL, REL))], "%s = %s" % (PGFx, PGF))
    lgP = c.st("eleqtrd", [lgP0, c.st("a1i", [pcb], "%s = %s" % (PGFx, PGF))], "%s e. %s" % (LG, PGF))
    GK = "LamL x e. %s %s" % (BX, KTO("( F \" { x } )"))
    assert VF.count(" g ") == 2
    VGv = VF.replace(" g ", " G ")
    gq = c.get("G = %s" % GK)
    # LG is GK
    EQX = lambda i: "( %s LWr <. %s , ( F \" { %s } ) >. ) = %s" % (TREES, FST, i, KTO("( F \" { %s } )" % i))

    def pk(c2):
        ch = [c.H, c2.H]
        FB = "( F \" { z } )"
        fbv = c2.st("elexd", [c2.st("syl2anc", [up(p, fP, "F e. %s" % PFX, ch), c2.get("z e. %s" % BX), p.st("pilapp", [p.st("!cong", [], "( y = z -> %s = %s )" % (TREES, TREES))], "( ( F e. %s /\\ z e. %s ) -> %s e. %s )" % (PFX, BX, FB, TREES))], "%s e. %s" % (FB, TREES))], "%s e. _V" % FB)
        k1 = c2.st("syl2anc", [up(p, cvh, CVH, ch), fbv, p.st("ktov", [], "( ( %s /\\ %s e. _V ) -> %s = %s )" % (CVH, FB, KTO(FB), BODYW(FB)))], "%s = %s" % (KTO(FB), BODYW(FB)))
        return c2.st("eqcomd", [k1], EQX("z"))
    alk = ral_intro(p, c, "x", "z", BX, EQX, pk)
    lq = c.st("syl", [alk, p.st("lamleq", [], "( A. x e. %s %s -> %s = %s )" % (BX, EQX("x"), LG, GK))], "%s = %s" % (LG, GK))
    lgg = c.st("eqtr4d", [lq, gq], "%s = G" % LG)
    gP = c.st("eqeltrrd", [lgg, lgP], "G e. %s" % PGF)
    b3 = c.st("syl", [gP, p.st("lamlbeta", [p.st("!cong", [], "( g = G -> %s = %s )" % (VF, VGv))], "( G e. %s -> ( %s \" { G } ) = %s )" % (PGF, B2("F"), VGv))],
              "( %s \" { G } ) = %s" % (B2("F"), VGv))
    # chain the images
    i1 = c.st("imaeq1d", [b1], "( ( %s \" { X } ) \" { F } ) = ( %s \" { F } )" % (FST, B1("X")))
    i2 = c.st("eqtrd", [i1, b2], "( ( %s \" { X } ) \" { F } ) = %s" % (FST, B2("F")))
    i3 = c.st("imaeq1d", [i2], "( ( ( %s \" { X } ) \" { F } ) \" { %s } ) = ( %s \" { %s } )" % (FST, LG, B2("F"), LG))
    i3b = c.st("syl", [lgg, p.st("!cong", [], "( %s = G -> ( %s \" { %s } ) = ( %s \" { G } ) )" % (LG, B2("F"), LG, B2("F")))], "( %s \" { %s } ) = ( %s \" { G } )" % (B2("F"), LG, B2("F")))
    i4 = c.st("eqtrd", [c.st("eqtrd", [i3, i3b], "( ( ( %s \" { X } ) \" { F } ) \" { %s } ) = ( %s \" { G } )" % (FST, LG, B2("F"))), b3], "( ( ( %s \" { X } ) \" { F } ) \" { %s } ) = %s" % (FST, LG, VGv))
    c.st("eqtrd", [c.st("eqtrd", [kxf, e0], "%s = ( ( ( %s \" { X } ) \" { F } ) \" { %s } )" % (KTO(XF), FST, LG)), i4], "%s = %s" % (KTO(XF), VGv))
    p.done()


if __name__ == "__main__":
    gen_ktov()
    gen_ktolw()
    gen_ktoeq()
    open("k62b.msrc", "w").write("\n".join(kh.L) + "\n")
