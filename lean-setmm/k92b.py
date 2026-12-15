#!/usr/bin/env python3
"""v2 (k92, second part): first facts on ` KTw ` , as k62b's on ` KTo ` .
ktwv: its value at a tree as the W recursion; ktwlw: every tree's value
lies in ` LW ` (layer 1's typing ` kwrcl ` , the step's value being in
` LW ` by construction); ktweq: the value at a tree is the step at its
label, its children and the conversions of its children.  Writes
k92b.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import up, trep
from k13c import ral_intro
import k92a
del kh.L[:]

VS = ("D e. _V", "S e. _V", "T e. _V", "Z e. _V", "N e. _V", "M e. _V", "K e. _V")
CTX_V = ((VS[0], VS[1], VS[2]), (VS[3], VS[4]), (VS[5], VS[6]))
CVH = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % VS
X8 = lambda w: "<. D , <. S , <. T , <. Z , <. N , <. M , <. K , %s >. >. >. >. >. >. >." % w
KTW = lambda w: "( KTw ` %s )" % X8(w)
Yw = lambda w: "<. N , <. M , <. K , %s >. >. >." % w
BODYW = lambda w: k92a.KTWbody("D", "S", "T", "Z", "N", "M", "K", w)
PW = k92a.KTWparts("D", "S", "T", "Z", "N", "M", "K")
LBX, BRX, TREES, REL, FST, VAL = PW["LBX"], PW["BRX"], PW["TREES"], PW["REL"], PW["FST"], PW["VAL"]
V0, IF2, TREE, LBL = PW["VAL0"], PW["IF2"], PW["TREE"], PW["LBL"]
assert VAL == "if ( %s e. LW , %s , (/) )" % (V0, V0)


def cvh_of(p, c):
    """( c.H -> CVH ) from the context's seven sethood hypotheses"""
    g = c.get
    return c.st("3jca", [c.st("3jca", [g(VS[0]), g(VS[1]), g(VS[2])], "( %s /\\ %s /\\ %s )" % VS[:3]), c.st("jca", [g(VS[3]), g(VS[4])], "( %s /\\ %s )" % VS[3:5]),
                         c.st("jca", [g(VS[5]), g(VS[6])], "( %s /\\ %s )" % VS[5:])], CVH)


def gen_ktwv():
    p = P("ktwv", "The conversion of an auxiliary former's tree, with Step 4b containers, is layer 1's W recursion at the tree.")
    c = Ctx(p, (CTX_V, "W e. _V"))
    g = c.get
    kw = p.st("opex", [], "<. K , W >. e. _V")
    mkw = p.st("opex", [], "<. M , <. K , W >. >. e. _V")
    ymw = p.st("opex", [], "%s e. _V" % Yw("W"))
    HV = "( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) )" % Yw("W")
    hv = c.st("jca", [c.st("jca", [g("D e. _V"), g("S e. _V")], "( D e. _V /\\ S e. _V )"),
                      c.st("3jca", [g("T e. _V"), g("Z e. _V"), c.st("a1i", [ymw], "%s e. _V" % Yw("W"))], "( T e. _V /\\ Z e. _V /\\ %s e. _V )" % Yw("W"))], HV)
    P4 = ["( 1st ` %s )" % Yw("W"), "( 1st ` ( 2nd ` %s ) )" % Yw("W"), "( 1st ` ( 2nd ` ( 2nd ` %s ) ) )" % Yw("W"), "( 2nd ` ( 2nd ` ( 2nd ` %s ) ) )" % Yw("W")]
    BY = lambda a: k92a.KTWbody("D", "S", "T", "Z", *a)
    v0 = c.st("syl", [hv, p.st("ktwval", [], "( %s -> %s = %s )" % (HV, KTW("W"), BY(P4)))], "%s = %s" % (KTW("W"), BY(P4)))

    def op12(a, al, b, bl):
        """( c.H -> ( 1st ` <. a , b >. ) = a ) and ( c.H -> ( 2nd ` <. a , b >. ) = b )"""
        H2 = "( %s e. _V /\\ %s e. _V )" % (a, b)
        o1 = c.st("syl2anc", [al, bl, p.st("op1stg", [], "( %s -> ( 1st ` <. %s , %s >. ) = %s )" % (H2, a, b, a))], "( 1st ` <. %s , %s >. ) = %s" % (a, b, a))
        o2 = c.st("syl2anc", [al, bl, p.st("op2ndg", [], "( %s -> ( 2nd ` <. %s , %s >. ) = %s )" % (H2, a, b, b))], "( 2nd ` <. %s , %s >. ) = %s" % (a, b, b))
        return o1, o2
    a1 = lambda lab, x: c.st("a1i", [lab], x)
    YW = Yw("W")
    MKW, KW = "<. M , <. K , W >. >.", "<. K , W >."
    n1, s1 = op12("N", g("N e. _V"), MKW, a1(mkw, "%s e. _V" % MKW))
    m1, s2 = op12("M", g("M e. _V"), KW, a1(kw, "%s e. _V" % KW))
    k1, w1 = op12("K", g("K e. _V"), "W", g("W e. _V"))
    # ( 1st ` ( 2nd ` YW ) ) = M and so on
    t2 = c.st("fveq2d", [s1], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` %s )" % (YW, MKW))
    em = c.st("eqtrd", [t2, m1], "%s = M" % P4[1])
    u2 = c.st("fveq2d", [s1], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` %s )" % (YW, MKW))
    u3 = c.st("eqtrd", [u2, s2], "( 2nd ` ( 2nd ` %s ) ) = %s" % (YW, KW))
    ek = c.st("eqtrd", [c.st("fveq2d", [u3], "%s = ( 1st ` %s )" % (P4[2], KW)), k1], "%s = K" % P4[2])
    ew = c.st("eqtrd", [c.st("fveq2d", [u3], "%s = ( 2nd ` %s )" % (P4[3], KW)), w1], "%s = W" % P4[3])
    cur, lab = list(P4), v0
    for i, (e_, val) in enumerate(((n1, "N"), (em, "M"), (ek, "K"), (ew, "W"))):
        nxt = list(cur)
        nxt[i] = val
        e2 = c.st("syl", [e_, p.st("!cong", [], "( %s = %s -> %s = %s )" % (cur[i], val, BY(cur), BY(nxt)))], "%s = %s" % (BY(cur), BY(nxt)))
        lab = c.st("eqtrd", [lab, e2], "%s = %s" % (KTW("W"), BY(nxt)))
        cur = nxt
    assert BY(cur) == BODYW("W")
    p.done()


def exs(p):
    """closed: the step value's pieces are sets"""
    lbl = p.st("opex", [], "%s e. _V" % LBL)
    i2 = p.st("ifex", [p.st("ovex", [], "%s e. _V" % TREE), lbl], "%s e. _V" % IF2)
    v0v = p.st("ifex", [p.st("0ex", [], "(/) e. _V"), i2], "%s e. _V" % V0)
    return v0v, p.st("ifex", [v0v, p.st("0ex", [], "(/) e. _V")], "%s e. _V" % VAL)


def gen_ktwlw():
    p = P("ktwlw", "The conversion of a tree of the block, with Step 4b containers, lies in ` LW ` .")
    PF = "PiL y e. ( %s \" { a } ) %s" % (BRX, TREES)
    PG = "PiL i e. ( %s \" { a } ) ( %s \" { ( f \" { i } ) } )" % (BRX, REL)
    lbv = p.st("fvex", [], "%s e. _V" % LBX)
    brv = p.st("fvex", [], "%s e. _V" % BRX)
    relv = p.st("xpex", [p.st("ovex", [], "%s e. _V" % TREES), p.st("lwex", [], "LW e. _V")], "%s e. _V" % REL)
    v0v, valv = exs(p)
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
    c = Ctx(p, (CTX_V, "W e. %s" % TREES))
    wv = c.st("elexd", [c.get("W e. %s" % TREES)], "W e. _V")
    hv = c.st("jca", [cvh_of(p, c), wv], "( %s /\\ W e. _V )" % CVH)
    kv = c.st("syl", [hv, p.st("ktwv", [], "( ( %s /\\ W e. _V ) -> %s = %s )" % (CVH, KTW("W"), BODYW("W")))], "%s = %s" % (KTW("W"), BODYW("W")))
    kw = p.st("kwrcl", [lbv, brv, relv, valv, r3], "( ( %s /\\ W e. %s ) -> %s e. ( %s \" { W } ) )" % (CVH, TREES, BODYW("W"), REL))
    kw2 = c.st("eleqtrd", [kw, c.st("syl", [c.get("W e. %s" % TREES), p.st("xpimasn", [], "( W e. %s -> ( %s \" { W } ) = LW )" % (TREES, REL))], "( %s \" { W } ) = LW" % REL)],
               "%s e. LW" % BODYW("W"))
    c.st("eqeltrd", [kv, kw2], "%s e. LW" % KTW("W"))
    p.done()


def fst_exs(p):
    """closed: FST e. _V , and the sets of its binders"""
    v0v, vV = exs(p)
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


def gen_ktweq():
    p = P("ktweq", "The conversion with Step 4b containers at a tree is the step at its label, its children and the conversions of its children.")
    for v in ("x", "X", "F", "G"):
        assert v not in VAL.split(), v
    fV, lbv, brv, relv, PFa, PGa = fst_exs(p)
    BX = "( %s \" { X } )" % BRX
    PFX = "PiL y e. %s %s" % (BX, TREES)
    XF = "( X LWm F )"
    c = Ctx(p, (CTX_V, ("X e. %s" % LBX, "F e. %s" % PFX, "G = LamL x e. %s %s" % (BX, KTW("( F \" { x } )")))))
    g = c.get
    xL, fP = g("X e. %s" % LBX), g("F e. %s" % PFX)
    cvh = cvh_of(p, c)
    xfv = c.st("a1i", [p.st("ovex", [], "%s e. _V" % XF)], "%s e. _V" % XF)
    kxf = c.st("syl2anc", [cvh, xfv, p.st("ktwv", [], "( ( %s /\\ %s e. _V ) -> %s = %s )" % (CVH, XF, KTW(XF), BODYW(XF)))], "%s = %s" % (KTW(XF), BODYW(XF)))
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
    PI = lambda i: "( %s LWr <. %s , ( F \" { %s } ) >. ) e. ( %s \" { ( F \" { %s } ) } )" % (TREES, FST, i, REL, i)
    FBT = lambda c2, FB: c2.st("syl2anc", [up(p, fP, "F e. %s" % PFX, [c.H, c2.H]), c2.get("z e. %s" % BX),
                                           p.st("pilapp", [p.st("!cong", [], "( y = z -> %s = %s )" % (TREES, TREES))], "( ( F e. %s /\\ z e. %s ) -> %s e. %s )" % (PFX, BX, FB, TREES))], "%s e. %s" % (FB, TREES))

    def pv(c2):
        ch = [c.H, c2.H]
        FB = "( F \" { z } )"
        fb = FBT(c2, FB)
        fbv = c2.st("elexd", [fb], "%s e. _V" % FB)
        k1 = c2.st("syl2anc", [up(p, cvh, CVH, ch), fbv, p.st("ktwv", [], "( ( %s /\\ %s e. _V ) -> %s = %s )" % (CVH, FB, KTW(FB), BODYW(FB)))], "%s = %s" % (KTW(FB), BODYW(FB)))
        k2 = c2.st("syl2anc", [up(p, cvh, CVH, ch), fb, p.st("ktwlw", [], "( ( %s /\\ %s e. %s ) -> %s e. LW )" % (CVH, FB, TREES, KTW(FB)))], "%s e. LW" % KTW(FB))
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
    GK = "LamL x e. %s %s" % (BX, KTW("( F \" { x } )"))
    VGv = " ".join("G" if t == "g" else t for t in VF.split())
    gq = c.get("G = %s" % GK)
    EQX = lambda i: "( %s LWr <. %s , ( F \" { %s } ) >. ) = %s" % (TREES, FST, i, KTW("( F \" { %s } )" % i))

    def pk(c2):
        ch = [c.H, c2.H]
        FB = "( F \" { z } )"
        fbv = c2.st("elexd", [FBT(c2, FB)], "%s e. _V" % FB)
        k1 = c2.st("syl2anc", [up(p, cvh, CVH, ch), fbv, p.st("ktwv", [], "( ( %s /\\ %s e. _V ) -> %s = %s )" % (CVH, FB, KTW(FB), BODYW(FB)))], "%s = %s" % (KTW(FB), BODYW(FB)))
        return c2.st("eqcomd", [k1], EQX("z"))
    alk = ral_intro(p, c, "x", "z", BX, EQX, pk)
    lq = c.st("syl", [alk, p.st("lamleq", [], "( A. x e. %s %s -> %s = %s )" % (BX, EQX("x"), LG, GK))], "%s = %s" % (LG, GK))
    lgg = c.st("eqtr4d", [lq, gq], "%s = G" % LG)
    gP = c.st("eqeltrrd", [lgg, lgP], "G e. %s" % PGF)
    b3 = c.st("syl", [gP, p.st("lamlbeta", [p.st("!cong", [], "( g = G -> %s = %s )" % (VF, VGv))], "( G e. %s -> ( %s \" { G } ) = %s )" % (PGF, B2("F"), VGv))],
              "( %s \" { G } ) = %s" % (B2("F"), VGv))
    i1 = c.st("imaeq1d", [b1], "( ( %s \" { X } ) \" { F } ) = ( %s \" { F } )" % (FST, B1("X")))
    i2 = c.st("eqtrd", [i1, b2], "( ( %s \" { X } ) \" { F } ) = %s" % (FST, B2("F")))
    i3 = c.st("imaeq1d", [i2], "( ( ( %s \" { X } ) \" { F } ) \" { %s } ) = ( %s \" { %s } )" % (FST, LG, B2("F"), LG))
    i3b = c.st("syl", [lgg, p.st("!cong", [], "( %s = G -> ( %s \" { %s } ) = ( %s \" { G } ) )" % (LG, B2("F"), LG, B2("F")))], "( %s \" { %s } ) = ( %s \" { G } )" % (B2("F"), LG, B2("F")))
    i4 = c.st("eqtrd", [c.st("eqtrd", [i3, i3b], "( ( ( %s \" { X } ) \" { F } ) \" { %s } ) = ( %s \" { G } )" % (FST, LG, B2("F"))), b3], "( ( ( %s \" { X } ) \" { F } ) \" { %s } ) = %s" % (FST, LG, VGv))
    c.st("eqtrd", [c.st("eqtrd", [kxf, e0], "%s = ( ( ( %s \" { X } ) \" { F } ) \" { %s } )" % (KTW(XF), FST, LG)), i4], "%s = %s" % (KTW(XF), VGv))
    p.done()


if __name__ == "__main__":
    gen_ktwv()
    gen_ktwlw()
    gen_ktweq()
    open("k92b.msrc", "w").write("\n".join(kh.L) + "\n")
