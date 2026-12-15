#!/usr/bin/env python3
"""Step 4b (k28, second part): ` lwmfung ` (the children of a node);
` kcoinv ` : the children of a coherent tree are coherent with the root
index values their branches ask (inversion of ` kcoind ` ).
Writes k28b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, up
from k13c import ral_intro, rsp_at
from k24a import LB, BR, RX, CX, WT, CO, ROOT

HC = ("S e. %s" % D1, "T e. %s" % D3, "D e. _V")
LBt, BRt, WTt, COt = LB("D", "S", "T", "Z"), BR("D", "S", "T", "Z"), WT("D", "S", "T", "Z"), CO("D", "S", "T", "Z")
RXt = lambda a: RX("D", "S", "T", "Z", a)
CXt = lambda x: CX("D", "S", "T", "Z", x)


def gen_lwmfung():
    p = P("lwmfung", "The children of a node.")
    base = p.st("lwmfun", [p.st("vex", [], "a e. _V"), p.st("vex", [], "f e. _V")], "( ( a LWm f ) \" { 1o } ) = f")
    p.st("vtocl2g", [p.st("!cong", [], "( a = A -> ( ( ( a LWm f ) \" { 1o } ) = f <-> ( ( A LWm f ) \" { 1o } ) = f ) )"),
                     p.st("!cong", [], "( f = F -> ( ( ( A LWm f ) \" { 1o } ) = f <-> ( ( A LWm F ) \" { 1o } ) = F ) )"), base],
         "( ( A e. V /\\ F e. W ) -> ( ( A LWm F ) \" { 1o } ) = F )")
    p.done()


# the class of trees whose children are coherent with the asked root index values
INV = lambda X, H, b: "( ( %s \" { %s } ) e. %s /\\ %s = %s )" % (H, b, COt, RXt(ROOT("( %s \" { %s } )" % (H, b))), CXt("<. %s , %s >." % (X, b)))
HPROP = lambda w: "A. c e. ( %s \" { %s } ) %s" % (BRt, ROOT(w), INV(ROOT(w), "( %s \" { 1o } )" % w, "c"))
HS = "{ w | %s }" % HPROP("w")
KCOINV_H = ((HC, "Z e. %s" % D2), ("X e. _V", "H e. _V"), "( X LWm H ) e. %s" % COt)
KCOINV_C = "A. b e. ( %s \" { X } ) %s" % (BRt, INV("X", "H", "b"))


def gen_kcoinv():
    p = P("kcoinv", "The children of a coherent tree are coherent trees with the root index values their branches ask.")
    c = Ctx(p, KCOINV_H)
    g = c.get
    BA = "( %s \" { a } )" % BRt
    CI = "( %s i^i %s )" % (COt, HS)
    L = "LamL y e. %s ( g ` y )" % BA
    T0 = "( a LWm %s )" % L
    CONDg = "A. b e. %s %s = %s" % (BA, RXt(ROOT("( g ` b )")), CXt("<. a , b >."))
    BODY = "( %s -> %s e. %s )" % (CONDg, T0, CI)
    CL = "A. a e. %s A. g e. ( %s ^m %s ) %s" % (LBt, CI, BA, BODY)
    H1 = "( ( %s /\\ %s /\\ %s ) /\\ Z e. %s )" % (HC + (D2,))
    sH1 = c.st("jca", [c.st("3jca", [g(x) for x in HC], "( %s /\\ %s /\\ %s )" % HC), g("Z e. %s" % D2)], H1)
    coV = p.st("fvex", [], "%s e. _V" % COt)
    LV = p.st("lwtftex", [p.st("fvex", [], "%s e. _V" % BRt)], "%s e. _V" % L)
    MSS = "( %s ^m %s ) C_ ( %s ^m %s )" % (CI, BA, COt, BA)
    mss = p.st("mp2an", [coV, p.st("inss1", [], "%s C_ %s" % (CI, COt)), p.st("mapss", [], "( ( %s e. _V /\\ %s C_ %s ) -> %s )" % (COt, CI, COt, MSS))], MSS)
    rt = p.st("lwmroot2", [p.st("vex", [], "a e. _V"), LV], "%s = a" % ROOT(T0))
    fn = p.st("lwmfun", [p.st("vex", [], "a e. _V"), LV], "( %s \" { 1o } ) = %s" % (T0, L))
    PH1 = "A. c e. %s %s" % (BA, INV("a", "( %s \" { 1o } )" % T0, "c"))
    PH2 = "A. c e. %s %s" % (BA, INV("a", L, "c"))
    e1 = p.st("!cong", [], "( %s = a -> ( %s <-> %s ) )" % (ROOT(T0), HPROP(T0), PH1))
    e2 = p.st("!cong", [], "( ( %s \" { 1o } ) = %s -> ( %s <-> %s ) )" % (T0, L, PH1, PH2))
    ab = p.st("bitri", [p.st("ax-mp", [rt, e1], "( %s <-> %s )" % (HPROP(T0), PH1)), p.st("ax-mp", [fn, e2], "( %s <-> %s )" % (PH1, PH2))], "( %s <-> %s )" % (HPROP(T0), PH2))
    elT = p.st("elabg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (T0, HPROP("w"), HPROP(T0)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (T0, T0, HS, HPROP(T0)))
    elT2 = p.st("ax-mp", [p.st("ovex", [], "%s e. _V" % T0), elT], "( %s e. %s <-> %s )" % (T0, HS, HPROP(T0)))
    elT3 = p.st("bitri", [elT2, ab], "( %s e. %s <-> %s )" % (T0, HS, PH2))

    def in_a(ca):
        def in_g(cg):
            cc = Ctx(p, (cg.t, CONDg))
            chain = [c.H, ca.H, cg.H, cc.H]
            L4 = lambda lab, st: up(p, lab, st, chain)
            aL = up(p, ca.get("a e. %s" % LBt), "a e. %s" % LBt, [ca.H, cg.H, cc.H])
            gM = up(p, cg.get("g e. ( %s ^m %s )" % (CI, BA)), "g e. ( %s ^m %s )" % (CI, BA), [cg.H, cc.H])
            cnd = cc.get(CONDg)
            gC = cc.st("sseldd", [cc.st("a1i", [mss], MSS), gM], "g e. ( %s ^m %s )" % (COt, BA))
            KH = "( ( %s /\\ %s /\\ %s ) /\\ ( Z e. %s /\\ a e. %s ) /\\ ( g e. ( %s ^m %s ) /\\ %s ) )" % (HC + (D2, LBt, COt, BA, CONDg))
            kh_ = cc.st("3jca", [cc.st("3jca", [L4(g(x), x) for x in HC], "( %s /\\ %s /\\ %s )" % HC),
                                 cc.st("jca", [L4(g("Z e. %s" % D2), "Z e. %s" % D2), aL], "( Z e. %s /\\ a e. %s )" % (D2, LBt)),
                                 cc.st("jca", [gC, cnd], "( g e. ( %s ^m %s ) /\\ %s )" % (COt, BA, CONDg))], KH)
            tC = cc.st("syl", [kh_, p.st("kcocl", [], "( %s -> %s e. %s )" % (KH, T0, COt))], "%s e. %s" % (T0, COt))
            gf = cc.st("elmaprd", [gM], "g : %s --> %s" % (BA, CI))

            def in_c(cd):
                cE = cd.get("v e. %s" % BA)
                chd = [cc.H, cd.H]
                gfc = up(p, gf, "g : %s --> %s" % (BA, CI), chd)
                gcI = cd.st("ffvelcdmd", [gfc, cE], "( g ` v ) e. %s" % CI)
                gcC = cd.st("elin1d", [gcI], "( g ` v ) e. %s" % COt)
                rx = rsp_at(p, cd, "b", "v", BA, lambda b: "%s = %s" % (RXt(ROOT("( g ` %s )" % b)), CXt("<. a , %s >." % b)), up(p, cnd, CONDg, chd), cE)
                GC = "( ( g ` v ) e. %s /\\ %s = %s )" % (COt, RXt(ROOT("( g ` v )")), CXt("<. a , v >."))
                cj = cd.st("jca", [gcC, rx], GC)
                lb = cd.st("syl", [cE, p.st("lamlbeta", [p.st("!cong", [], "( y = v -> ( g ` y ) = ( g ` v ) )")], "( v e. %s -> ( %s \" { v } ) = ( g ` v ) )" % (BA, L))],
                           "( %s \" { v } ) = ( g ` v )" % L)
                bi = cd.st("syl", [lb, p.st("!cong", [], "( ( %s \" { v } ) = ( g ` v ) -> ( %s <-> %s ) )" % (L, INV("a", L, "v"), GC))], "( %s <-> %s )" % (INV("a", L, "v"), GC))
                return cd.st("mpbird", [cj, bi], INV("a", L, "v"))
            ph2 = ral_intro(p, cc, "c", "v", BA, lambda c_: INV("a", L, c_), in_c)
            tH = cc.st("mpbird", [ph2, cc.st("a1i", [elT3], "( %s e. %s <-> %s )" % (T0, HS, PH2))], "%s e. %s" % (T0, HS))
            tI = cc.st("elind", [tC, tH], "%s e. %s" % (T0, CI))
            return p.st("ex", [tI], "( %s -> %s )" % (cg.H, BODY))
        return ral_intro(p, ca, "g", "g", "( %s ^m %s )" % (CI, BA), lambda gg: BODY, in_g)
    cl = ral_intro(p, c, "a", "a", LBt, lambda a: "A. g e. ( %s ^m %s ) %s" % (CI, BA, BODY), in_a)
    sub = c.st("syl2anc", [sH1, cl, p.st("kcoind", [], "( ( %s /\\ %s ) -> %s C_ %s )" % (H1, CL, COt, HS))], "%s C_ %s" % (COt, HS))
    XH = "( X LWm H )"
    xh = c.st("sseldd", [sub, g("%s e. %s" % (XH, COt))], "%s e. %s" % (XH, HS))
    el = c.st("a1i", [p.st("ax-mp", [p.st("ovex", [], "%s e. _V" % XH),
                                     p.st("elabg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (XH, HPROP("w"), HPROP(XH)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (XH, XH, HS, HPROP(XH)))],
                      "( %s e. %s <-> %s )" % (XH, HS, HPROP(XH)))], "( %s e. %s <-> %s )" % (XH, HS, HPROP(XH)))
    hp = c.st("mpbid", [xh, el], HPROP(XH))
    xV, hV = g("X e. _V"), g("H e. _V")
    r2 = c.st("syl2anc", [xV, hV, p.st("lwmroot2g", [], "( ( X e. _V /\\ H e. _V ) -> %s = X )" % ROOT(XH))], "%s = X" % ROOT(XH))
    f2 = c.st("syl2anc", [xV, hV, p.st("lwmfung", [], "( ( X e. _V /\\ H e. _V ) -> ( %s \" { 1o } ) = H )" % XH)], "( %s \" { 1o } ) = H" % XH)
    Q1 = "A. c e. ( %s \" { X } ) %s" % (BRt, INV("X", "( %s \" { 1o } )" % XH, "c"))
    Q2 = "A. c e. ( %s \" { X } ) %s" % (BRt, INV("X", "H", "c"))
    q1 = c.st("mpbid", [hp, c.st("syl", [r2, p.st("!cong", [], "( %s = X -> ( %s <-> %s ) )" % (ROOT(XH), HPROP(XH), Q1))], "( %s <-> %s )" % (HPROP(XH), Q1))], Q1)
    q2 = c.st("mpbid", [q1, c.st("syl", [f2, p.st("!cong", [], "( ( %s \" { 1o } ) = H -> ( %s <-> %s ) )" % (XH, Q1, Q2))], "( %s <-> %s )" % (Q1, Q2))], Q2)
    c.st("sylib", [q2, p.st("cbvralvw", [p.st("!cong", [], "( c = b -> ( %s <-> %s ) )" % (INV("X", "H", "c"), INV("X", "H", "b")))], "( %s <-> %s )" % (Q2, KCOINV_C))], KCOINV_C)
    p.done()


GS = "( g e. _V |-> ( r e. ( LW ^m _om ) |-> ( ( g ` ( v e. _om |-> ( r ` suc v ) ) ) \" { ( r ` (/) ) } ) ) )"
BS = "( r e. ( LW ^m _om ) |-> V )"
RCs = "rec ( %s , %s )" % (GS, BS)
GSB = lambda y: "( r e. ( LW ^m _om ) |-> ( ( %s ` ( v e. _om |-> ( r ` suc v ) ) ) \" { ( r ` (/) ) } ) )" % y


def gen_kawdm():
    p = P("kawdm", "The stages of the recursion defining ` KAw ` are functions on valuations.")
    DM_ = lambda n: "dom ( %s ` %s ) C_ %s" % (RCs, n, D2)
    d2V = p.st("ovex", [], "%s e. _V" % D2)
    bV = p.st("mptex", [d2V], "%s e. _V" % BS)
    b0e = p.st("ax-mp", [bV, p.st("rdg0g", [], "( %s e. _V -> ( %s ` (/) ) = %s )" % (BS, RCs, BS))], "( %s ` (/) ) = %s" % (RCs, BS))
    dB = p.st("dmmptss", [p.st("eqid", [], "%s = %s" % (BS, BS))], "dom %s C_ %s" % (BS, D2))
    d0 = p.st("eqsstri", [p.st("dmeqi", [b0e], "dom ( %s ` (/) ) = dom %s" % (RCs, BS)), dB], DM_("(/)"))
    z = p.st("mpbiri", [d0, p.st("!cong", [], "( N = (/) -> ( %s <-> %s ) )" % (DM_("N"), DM_("(/)")))], "( N = (/) -> %s )" % DM_("N"))
    Y = "( %s ` x )" % RCs
    xo = p.st("nnon", [], "( x e. _om -> x e. On )")
    rs = p.st("syl", [xo, p.st("rdgsuc", [], "( x e. On -> ( %s ` suc x ) = ( %s ` %s ) )" % (RCs, GS, Y))], "( x e. _om -> ( %s ` suc x ) = ( %s ` %s ) )" % (RCs, GS, Y))
    GSBz = lambda h: "( z e. ( LW ^m _om ) |-> ( ( %s ` ( v e. _om |-> ( z ` suc v ) ) ) \" { ( z ` (/) ) } ) )" % h
    GS2 = "( h e. _V |-> %s )" % GSBz("h")
    ea = p.st("cbvmptv", [p.st("!cong", [], "( g = h -> %s = %s )" % (GSB("g"), GSB("h")))], "%s = ( h e. _V |-> %s )" % (GS, GSB("h")))
    eb = p.st("cbvmptv", [p.st("!cong", [], "( r = z -> ( ( h ` ( v e. _om |-> ( r ` suc v ) ) ) \" { ( r ` (/) ) } ) = ( ( h ` ( v e. _om |-> ( z ` suc v ) ) ) \" { ( z ` (/) ) } ) )")],
              "%s = %s" % (GSB("h"), GSBz("h")))
    ec = p.st("eqtri", [ea, p.st("mpteq2i", [eb], "( h e. _V |-> %s ) = %s" % (GSB("h"), GS2))], "%s = %s" % (GS, GS2))
    gV = p.st("mptex", [d2V], "%s e. _V" % GSBz(Y))
    fv0 = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % Y),
                         p.st("fvmpt", [p.st("!cong", [], "( h = %s -> %s = %s )" % (Y, GSBz("h"), GSBz(Y))), p.st("eqid", [], "%s = %s" % (GS2, GS2)), gV],
                              "( %s e. _V -> ( %s ` %s ) = %s )" % (Y, GS2, Y, GSBz(Y)))], "( %s ` %s ) = %s" % (GS2, Y, GSBz(Y)))
    fv = p.st("eqtri", [p.st("fveq1i", [ec], "( %s ` %s ) = ( %s ` %s )" % (GS, Y, GS2, Y)), fv0], "( %s ` %s ) = %s" % (GS, Y, GSBz(Y)))
    dG = p.st("dmmptss", [p.st("eqid", [], "%s = %s" % (GSBz(Y), GSBz(Y)))], "dom %s C_ %s" % (GSBz(Y), D2))
    dGY = p.st("eqsstri", [p.st("dmeqi", [fv], "dom ( %s ` %s ) = dom %s" % (GS, Y, GSBz(Y))), dG], "dom ( %s ` %s ) C_ %s" % (GS, Y, D2))
    ds = p.st("syl", [rs, p.st("!cong", [], "( ( %s ` suc x ) = ( %s ` %s ) -> ( %s <-> dom ( %s ` %s ) C_ %s ) )" % (RCs, GS, Y, DM_("suc x"), GS, Y, D2))],
              "( x e. _om -> ( %s <-> dom ( %s ` %s ) C_ %s ) )" % (DM_("suc x"), GS, Y, D2))
    ds2 = p.st("mpbiri", [dGY, ds], "( x e. _om -> %s )" % DM_("suc x"))
    sc = p.st("rexlimiv", [p.st("syl5ibrcom", [ds2, p.st("!cong", [], "( N = suc x -> ( %s <-> %s ) )" % (DM_("N"), DM_("suc x")))],
                                 "( x e. _om -> ( N = suc x -> %s ) )" % DM_("N"))], "( E. x e. _om N = suc x -> %s )" % DM_("N"))
    p.st("syl", [p.st("nn0suc", [], "( N e. _om -> ( N = (/) \\/ E. x e. _om N = suc x ) )"), p.st("jaoi", [z, sc], "( ( N = (/) \\/ E. x e. _om N = suc x ) -> %s )" % DM_("N"))],
         "( N e. _om -> %s )" % DM_("N"))
    p.done()


def gen_kawlw2():
    p = P("kawlw2", "An application of a value in ` LW ` to the values of any set is in ` LW ` .")
    c = Ctx(p, ("N e. _om", "V e. LW", "R e. _V"))
    g = c.get
    KA = "( KAw ` <. V , <. N , R >. >. )"
    c1 = Ctx(p, (c.t, "R e. %s" % D2))
    l1 = c1.st("syl3anc", [up(p, g("N e. _om"), "N e. _om", [c.H, c1.H]), c1.get("R e. %s" % D2), up(p, g("V e. LW"), "V e. LW", [c.H, c1.H]),
                           p.st("kawlw", [], "( ( N e. _om /\\ R e. %s /\\ V e. LW ) -> %s e. LW )" % (D2, KA))], "%s e. LW" % KA)
    c2 = Ctx(p, (c.t, "-. R e. %s" % D2))
    L2 = lambda lab, st: up(p, lab, st, [c.H, c2.H])
    kv = c2.st("syl3anc", [c2.st("elexd", [L2(g("V e. LW"), "V e. LW")], "V e. _V"), L2(g("N e. _om"), "N e. _om"), L2(g("R e. _V"), "R e. _V"),
                           p.st("kawval", [], "( ( V e. _V /\\ N e. _om /\\ R e. _V ) -> %s = ( ( %s ` N ) ` R ) )" % (KA, RCs))], "%s = ( ( %s ` N ) ` R )" % (KA, RCs))
    dm = c2.st("syl", [L2(g("N e. _om"), "N e. _om"), p.st("kawdm", [], "( N e. _om -> dom ( %s ` N ) C_ %s )" % (RCs, D2))], "dom ( %s ` N ) C_ %s" % (RCs, D2))
    nd = c2.st("mtod", [c2.get("-. R e. %s" % D2), c2.st("sseld", [dm], "( R e. dom ( %s ` N ) -> R e. %s )" % (RCs, D2))], "-. R e. dom ( %s ` N )" % RCs)
    z = c2.st("syl", [nd, p.st("ndmfv", [], "( -. R e. dom ( %s ` N ) -> ( ( %s ` N ) ` R ) = (/) )" % (RCs, RCs))], "( ( %s ` N ) ` R ) = (/)" % RCs)
    l2 = c2.st("eqeltrd", [c2.st("eqtrd", [kv, z], "%s = (/)" % KA), c2.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "%s e. LW" % KA)
    p.st("pm2.61dan", [l1, l2], "( %s -> %s e. LW )" % (c.H, KA))
    p.done()


PFs = "PiL y e. ( G \" { a } ) ( A LWt G )"
PGs = "PiL i e. ( G \" { a } ) ( R \" { ( f \" { i } ) } )"
FFs = "LamL a e. A LamL f e. %s LamL g e. %s V" % (PFs, PGs)
TYs = "PiL a e. A PiL f e. %s PiL g e. %s ( R \" { ( a LWm f ) } )" % (PFs, PGs)
KWRCL5 = "( ph -> A. a e. A A. f e. %s A. g e. %s V e. ( R \" { ( a LWm f ) } ) )" % (PFs, PGs)


def gen_kwrcl():
    p = P("kwrcl", "Typing of layer 1's W recursion ` LWr ` with a step that is an iterated ` LamL ` over the label, the children and their values: the value at each tree lies in the image of the relation ` R ` at that tree.",
          hyps=["kwrcl.1 |- A e. _V", "kwrcl.2 |- G e. _V", "kwrcl.3 |- R e. _V", "kwrcl.4 |- V e. _V", "kwrcl.5 |- " + KWRCL5])
    GA = "( G \" { a } )"
    gaV = p.st("ax-mp", ["kwrcl.2", p.st("imaexg", [], "( G e. _V -> %s e. _V )" % GA)], "%s e. _V" % GA)
    riV = p.st("ax-mp", ["kwrcl.3", p.st("imaexg", [], "( R e. _V -> ( R \" { ( f \" { i } ) } ) e. _V )")], "( R \" { ( f \" { i } ) } ) e. _V")
    pgV = p.st("mp2an", [gaV, p.st("rgenw", [riV], "A. i e. %s ( R \" { ( f \" { i } ) } ) e. _V" % GA),
                         p.st("pilex", [], "( ( %s e. _V /\\ A. i e. %s ( R \" { ( f \" { i } ) } ) e. _V ) -> %s e. _V )" % (GA, GA, PGs))], "%s e. _V" % PGs)
    wV = p.st("ovex", [], "( A LWt G ) e. _V")
    pfV = p.st("mp2an", [gaV, p.st("rgenw", [wV], "A. y e. %s ( A LWt G ) e. _V" % GA),
                         p.st("pilex", [], "( ( %s e. _V /\\ A. y e. %s ( A LWt G ) e. _V ) -> %s e. _V )" % (GA, GA, PFs))], "%s e. _V" % PFs)
    LG = "LamL g e. %s V" % PGs
    LF = "LamL f e. %s %s" % (PFs, LG)
    lgV = p.st("mp2an", [pgV, p.st("rgenw", ["kwrcl.4"], "A. g e. %s V e. _V" % PGs), p.st("lamlex", [], "( ( %s e. _V /\\ A. g e. %s V e. _V ) -> %s e. _V )" % (PGs, PGs, LG))], "%s e. _V" % LG)
    lfV = p.st("mp2an", [pfV, p.st("rgenw", [lgV], "A. f e. %s %s e. _V" % (PFs, LG)), p.st("lamlex", [], "( ( %s e. _V /\\ A. f e. %s %s e. _V ) -> %s e. _V )" % (PFs, PFs, LG, LF))], "%s e. _V" % LF)
    ffV = p.st("mp2an", ["kwrcl.1", p.st("rgenw", [lfV], "A. a e. A %s e. _V" % LF), p.st("lamlex", [], "( ( A e. _V /\\ A. a e. A %s e. _V ) -> %s e. _V )" % (LF, FFs))], "%s e. _V" % FFs)
    c = Ctx(p, "ph")
    h5 = "kwrcl.5"
    TG = "PiL g e. %s ( R \" { ( a LWm f ) } )" % PGs
    TF = "PiL f e. %s %s" % (PFs, TG)

    ALL = KWRCL5[len("( ph -> "):-2]
    BA_ = "A. f e. %s A. g e. %s V e. ( R \" { ( a LWm f ) } )" % (PFs, PGs)
    BF_ = "A. g e. %s V e. ( R \" { ( a LWm f ) } )" % PGs

    def in_a(ca):
        def in_f(cf):
            chain = [c.H, ca.H, cf.H]
            al = up(p, h5, ALL, chain)
            aA = up(p, ca.get("a e. A"), "a e. A", [ca.H, cf.H])
            ba = cf.st("sylc", [al, aA, p.st("rsp", [], "( %s -> ( a e. A -> %s ) )" % (ALL, BA_))], BA_)
            bf = cf.st("sylc", [ba, cf.get("f e. %s" % PFs), p.st("rsp", [], "( %s -> ( f e. %s -> %s ) )" % (BA_, PFs, BF_))], BF_)
            return cf.st("sylancr", [pgV, bf, p.st("lamlpi", [], "( ( %s e. _V /\\ %s ) -> %s e. %s )" % (PGs, BF_, LG, TG))], "%s e. %s" % (LG, TG))
        rf = ral_intro(p, ca, "f", "f", PFs, lambda f: "%s e. %s" % (LG, TG), in_f)
        return ca.st("sylancr", [pfV, rf, p.st("lamlpi", [], "( ( %s e. _V /\\ A. f e. %s %s e. %s ) -> %s e. %s )" % (PFs, PFs, LG, TG, LF, TF))], "%s e. %s" % (LF, TF))
    ra = ral_intro(p, c, "a", "a", "A", lambda a: "%s e. %s" % (LF, TF), in_a)
    fty = c.st("sylancr", ["kwrcl.1", ra, p.st("lamlpi", [], "( ( A e. _V /\\ A. a e. A %s e. %s ) -> %s e. %s )" % (LF, TF, FFs, TYs))], "%s e. %s" % (FFs, TYs))
    # rename the binders y , g , i of the type to those of the instance of lwrclg
    PF2 = "PiL y' e. ( G \" { a } ) ( A LWt G )"
    PG2 = "PiL k' e. ( G \" { a } ) ( R \" { ( f \" { k' } ) } )"
    TG1 = "PiL g e. %s ( R \" { ( a LWm f ) } )" % PG2
    TG2 = "PiL g' e. %s ( R \" { ( a LWm f ) } )" % PG2
    TY2 = "PiL a e. A PiL f e. %s %s" % (PF2, TG2)
    e1 = p.st("kupilcbv", [p.st("!cong", [], "( y = y' -> ( A LWt G ) = ( A LWt G ) )")], "%s = %s" % (PFs, PF2))
    e2 = p.st("kupilcbv", [p.st("!cong", [], "( i = k' -> ( R \" { ( f \" { i } ) } ) = ( R \" { ( f \" { k' } ) } ) )")], "%s = %s" % (PGs, PG2))
    tr = lambda lab, st: p.st("a1i", [lab], "( T. -> %s )" % st)
    t1 = p.st("pileq12d", [tr(e2, "%s = %s" % (PGs, PG2)), p.st("eqidd", [], "( T. -> ( R \" { ( a LWm f ) } ) = ( R \" { ( a LWm f ) } ) )")], "( T. -> %s = %s )" % (TG, TG1))
    t2 = p.st("kupilcbv", [p.st("!cong", [], "( g = g' -> ( R \" { ( a LWm f ) } ) = ( R \" { ( a LWm f ) } ) )")], "%s = %s" % (TG1, TG2))
    t3 = p.st("eqtrdi", [t1, t2], "( T. -> %s = %s )" % (TG, TG2))
    t4 = p.st("pileq12d", [tr(e1, "%s = %s" % (PFs, PF2)), t3], "( T. -> %s = PiL f e. %s %s )" % (TF, PF2, TG2))
    t5 = p.st("pileq12d", [p.st("eqidd", [], "( T. -> A = A )"), t4], "( T. -> %s = %s )" % (TYs, TY2))
    ty = p.st("mptru", [t5], "%s = %s" % (TYs, TY2))
    fty2 = c.st("eleqtrd", [fty, c.st("a1i", [ty], "%s = %s" % (TYs, TY2))], "%s e. %s" % (FFs, TY2))
    c2 = Ctx(p, ("ph", "W e. ( A LWt G )"))
    REC = "( ( A LWt G ) LWr <. %s , W >. )" % FFs
    c2.st("syl2anc", [c2.st("syl", [c2.get("ph"), fty2], "%s e. %s" % (FFs, TY2)), c2.get("W e. ( A LWt G )"),
                      p.st("lwrclg", ["kwrcl.1", "kwrcl.2", ffV], "( ( %s e. %s /\\ W e. ( A LWt G ) ) -> %s e. ( R \" { W } ) )" % (FFs, TY2, REC))], "%s e. ( R \" { W } )" % REC)
    p.done()


if __name__ == "__main__":
    gen_lwmfung()
    gen_kcoinv()
    gen_kawdm()
    gen_kawlw2()
    gen_kwrcl()
    open("k28b.msrc", "w").write("\n".join(kh.L) + "\n")
