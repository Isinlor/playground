#!/usr/bin/env python3
"""Step 4c, M3 (k40, second part): ` KTg ` finds a former by its name
( ktgel , and ktgid when the names are distinct); ` KMut ` gives constant
values ( kmutd3 ).  Writes k40b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, KPS, up
from k13c import rsp_at
from k15b import R0
from k24a import ONE, KCU
from k24b import one_fd, kculw_at
from k39a import KTGbody
from k40a import mpr, MTF, MUT, MTFbody, MUTbody, KTG

Dm = mpr("D")
NF, Pm, NMS = Dm["NF"], Dm["P"], Dm["NMS"]
IN = Dm["I"]
LWD1 = "( LW ^m %s )" % D1
NMSb = "( o e. %s |-> %s )" % (NF, IN("o"))
assert NMS == "ran %s" % NMSb
SEQ = "seqom ( ( o e. _om , a e. _V |-> if ( %s = N , o , a ) ) , (/) )" % IN("o")
MPO = "( o e. _om , a e. _V |-> if ( %s = N , o , a ) )" % IN("o")
assert KTGbody("D", "N") == "( %s ` %s )" % (SEQ, NF)
DIST = "A. a e. %s A. b e. %s ( %s = %s -> a = b )" % (NF, NF, IN("a"), IN("b"))


def gen_ktgel():
    p = P("ktgel", "If ` N ` names a former of the mutual block ` D ` , ` KTg ` finds a former with that name.")
    Fm = lambda m: "( %s ` %s )" % (SEQ, m)
    PH = lambda m: "( E. o e. %s %s = N -> ( %s e. %s /\\ %s = N ) )" % (m, IN("o"), Fm(m), m, IN(Fm(m)))
    cg = lambda b: p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (b, PH("m"), PH(b)))
    base = p.st("pm2.21i", [p.st("rex0", [], "-. E. o e. (/) %s = N" % IN("o"))], PH("(/)"))
    # step
    c = Ctx(p, (("y e. _om", PH("y")), "E. o e. suc y %s = N" % IN("o")))
    g = c.get
    yo = g("y e. _om")
    eqF = p.st("eqid", [], "%s = %s" % (SEQ, SEQ))
    sc = c.st("syl", [yo, p.st("seqomsuc", [eqF], "( y e. _om -> %s = ( y %s %s ) )" % (Fm("suc y"), MPO, Fm("y")))], "%s = ( y %s %s )" % (Fm("suc y"), MPO, Fm("y")))
    IFy = lambda b: "if ( %s = N , y , %s )" % (IN("y"), b)
    MPO2 = "( u e. _om , v e. _V |-> if ( %s = N , u , v ) )" % IN("u")
    cbm = p.st("cbvmpov", [p.st("!cong", [], "( o = u -> if ( %s = N , o , a ) = if ( %s = N , u , a ) )" % (IN("o"), IN("u"))),
                           p.st("!cong", [], "( a = v -> if ( %s = N , u , a ) = if ( %s = N , u , v ) )" % (IN("u"), IN("u")))], "%s = %s" % (MPO, MPO2))
    ov0 = p.st("ovmpo", [p.st("!cong", [], "( u = y -> if ( %s = N , u , v ) = %s )" % (IN("u"), IFy("v"))),
                         p.st("!cong", [], "( v = %s -> %s = %s )" % (Fm("y"), IFy("v"), IFy(Fm("y")))),
                         p.st("eqid", [], "%s = %s" % (MPO2, MPO2)),
                         p.st("ifex", [p.st("vex", [], "y e. _V"), p.st("fvex", [], "%s e. _V" % Fm("y"))], "%s e. _V" % IFy(Fm("y")))],
                 "( ( y e. _om /\\ %s e. _V ) -> ( y %s %s ) = %s )" % (Fm("y"), MPO2, Fm("y"), IFy(Fm("y"))))
    ovq = p.st("oveqi", [cbm], "( y %s %s ) = ( y %s %s )" % (MPO, Fm("y"), MPO2, Fm("y")))
    ov = p.st("eqtrd", [p.st("a1i", [ovq], "( ( y e. _om /\\ %s e. _V ) -> ( y %s %s ) = ( y %s %s ) )" % (Fm("y"), MPO, Fm("y"), MPO2, Fm("y"))), ov0],
              "( ( y e. _om /\\ %s e. _V ) -> ( y %s %s ) = %s )" % (Fm("y"), MPO, Fm("y"), IFy(Fm("y"))))
    ovv = c.st("syl2anc", [yo, c.st("a1i", [p.st("fvex", [], "%s e. _V" % Fm("y"))], "%s e. _V" % Fm("y")), ov], "( y %s %s ) = %s" % (MPO, Fm("y"), IFy(Fm("y"))))
    fs = c.st("eqtrd", [sc, ovv], "%s = %s" % (Fm("suc y"), IFy(Fm("y"))))
    GOAL = "( %s e. suc y /\\ %s = N )" % (Fm("suc y"), IN(Fm("suc y")))
    GL = lambda v: "( %s e. suc y /\\ %s = N )" % (v, IN(v))
    # case I(y) = N
    ca = Ctx(p, (c.t, "%s = N" % IN("y")))
    cha = [c.H, ca.H]
    fa = ca.st("eqtrd", [up(p, fs, "%s = %s" % (Fm("suc y"), IFy(Fm("y"))), cha), ca.st("syl", [ca.get("%s = N" % IN("y")), p.st("iftrue", [], "( %s = N -> %s = y )" % (IN("y"), IFy(Fm("y"))))], "%s = y" % IFy(Fm("y")))],
                "%s = y" % Fm("suc y"))
    ga = ca.st("jca", [ca.st("a1i", [p.st("sucid", [p.st("vex", [], "y e. _V")], "y e. suc y")], "y e. suc y"), ca.get("%s = N" % IN("y"))], GL("y"))
    ra = ca.st("mpbird", [ga, ca.st("syl", [fa, p.st("!cong", [], "( %s = y -> ( %s <-> %s ) )" % (Fm("suc y"), GOAL, GL("y")))], "( %s <-> %s )" % (GOAL, GL("y")))], GOAL)
    # case -. I(y) = N
    cb = Ctx(p, (c.t, "-. %s = N" % IN("y")))
    chb = [c.H, cb.H]
    fb = cb.st("eqtrd", [up(p, fs, "%s = %s" % (Fm("suc y"), IFy(Fm("y"))), chb), cb.st("syl", [cb.get("-. %s = N" % IN("y")), p.st("iffalse", [], "( -. %s = N -> %s = %s )" % (IN("y"), IFy(Fm("y")), Fm("y")))], "%s = %s" % (IFy(Fm("y")), Fm("y")))],
                "%s = %s" % (Fm("suc y"), Fm("y")))
    # E. o e. y I(o) = N
    c3 = Ctx(p, ((cb.t, "c e. suc y"), "%s = N" % IN("c")))
    ch3 = chb + [tstr((cb.t, "c e. suc y")), c3.H]
    c4 = Ctx(p, (c3.t, "c = y"))
    i4 = c4.st("eqtr3d", [c4.st("syl", [c4.get("c = y"), p.st("!cong", [], "( c = y -> %s = %s )" % (IN("c"), IN("y")))], "%s = %s" % (IN("c"), IN("y"))), c4.get("%s = N" % IN("c"))], "%s = N" % IN("y"))
    imp = p.st("ex", [i4], "( %s -> ( c = y -> %s = N ) )" % (c3.H, IN("y")))
    noy = c3.st("mtod", [up(p, cb.get("-. %s = N" % IN("y")), "-. %s = N" % IN("y"), ch3[1:]), imp], "-. c = y")
    dj = c3.st("syl", [c3.get("c e. suc y"), p.st("elsuci", [], "( c e. suc y -> ( c e. y \\/ c = y ) )")], "( c e. y \\/ c = y )")
    oy = c3.st("ord", [c3.st("orcomd", [dj], "( c = y \\/ c e. y )")], "( -. c = y -> c e. y )")
    oy2 = c3.st("mpd", [noy, oy], "c e. y")
    ex3 = c3.st("syl2anc", [oy2, c3.get("%s = N" % IN("c")), p.st("rspcev", [p.st("!cong", [], "( o = c -> ( %s = N <-> %s = N ) )" % (IN("o"), IN("c")))],
                                                                 "( ( c e. y /\\ %s = N ) -> E. o e. y %s = N )" % (IN("c"), IN("o")))], "E. o e. y %s = N" % IN("o"))
    r3 = p.st("rexlimdva", [p.st("ex", [ex3], "( ( %s /\\ c e. suc y ) -> ( %s = N -> E. o e. y %s = N ) )" % (cb.H, IN("c"), IN("o")))],
              "( %s -> ( E. c e. suc y %s = N -> E. o e. y %s = N ) )" % (cb.H, IN("c"), IN("o")))
    cbx = p.st("cbvrexvw", [p.st("!cong", [], "( o = c -> ( %s = N <-> %s = N ) )" % (IN("o"), IN("c")))], "( E. o e. suc y %s = N <-> E. c e. suc y %s = N )" % (IN("o"), IN("c")))
    exc = cb.st("sylib", [up(p, g("E. o e. suc y %s = N" % IN("o")), "E. o e. suc y %s = N" % IN("o"), chb), cbx], "E. c e. suc y %s = N" % IN("c"))
    exy = cb.st("mpd", [exc, r3], "E. o e. y %s = N" % IN("o"))
    ih = cb.st("mpd", [exy, up(p, g(PH("y")), PH("y"), chb)], "( %s e. y /\\ %s = N )" % (Fm("y"), IN(Fm("y"))))
    fyy = cb.st("simpld", [ih], "%s e. y" % Fm("y"))
    fsy = cb.st("sseldd", [cb.st("a1i", [p.st("sssucid", [], "y C_ suc y")], "y C_ suc y"), fyy], "%s e. suc y" % Fm("y"))
    gb = cb.st("jca", [fsy, cb.st("simprd", [ih], "%s = N" % IN(Fm("y")))], GL(Fm("y")))
    rb = cb.st("mpbird", [gb, cb.st("syl", [fb, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (Fm("suc y"), Fm("y"), GOAL, GL(Fm("y"))))], "( %s <-> %s )" % (GOAL, GL(Fm("y"))))], GOAL)
    st = p.st("pm2.61dan", [ra, rb], "( %s -> %s )" % (c.H, GOAL))
    st1 = p.st("ex", [st], "( ( y e. _om /\\ %s ) -> ( E. o e. suc y %s = N -> %s ) )" % (PH("y"), IN("o"), GOAL))
    st2 = p.st("ex", [st1], "( y e. _om -> ( %s -> %s ) )" % (PH("y"), PH("suc y")))
    ind = p.st("finds", [cg("(/)"), cg("y"), cg("suc y"), cg(NF), base, st2], "( %s e. _om -> %s )" % (NF, PH(NF)))
    # main
    H = ("D e. _V", "%s e. _om" % NF, "N e. %s" % NMS)
    cm = Ctx(p, H)
    gm = cm.get
    nv = cm.st("elexd", [gm("N e. %s" % NMS)], "N e. _V")
    er = cm.st("syl", [nv, p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (NMSb, NMSb))], "( N e. _V -> ( N e. %s <-> E. o e. %s N = %s ) )" % (NMS, NF, IN("o")))],
               "( N e. %s <-> E. o e. %s N = %s )" % (NMS, NF, IN("o")))
    e1 = cm.st("mpbid", [gm("N e. %s" % NMS), er], "E. o e. %s N = %s" % (NF, IN("o")))
    e2 = cm.st("sylib", [e1, p.st("rexbii", [p.st("eqcom", [], "( N = %s <-> %s = N )" % (IN("o"), IN("o")))], "( E. o e. %s N = %s <-> E. o e. %s %s = N )" % (NF, IN("o"), NF, IN("o")))],
               "E. o e. %s %s = N" % (NF, IN("o")))
    fa2 = cm.st("mpd", [e2, cm.st("syl", [gm("%s e. _om" % NF), ind], PH(NF))], "( %s e. %s /\\ %s = N )" % (Fm(NF), NF, IN(Fm(NF))))
    kv = cm.st("syl2anc", [gm("D e. _V"), nv, p.st("ktgval", [], "( ( D e. _V /\\ N e. _V ) -> %s = %s )" % (KTG("D", "N"), Fm(NF)))], "%s = %s" % (KTG("D", "N"), Fm(NF)))
    G2 = lambda v: "( %s e. %s /\\ %s = N )" % (v, NF, IN(v))
    cm.st("mpbird", [fa2, cm.st("syl", [kv, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (KTG("D", "N"), Fm(NF), G2(KTG("D", "N")), G2(Fm(NF))))], "( %s <-> %s )" % (G2(KTG("D", "N")), G2(Fm(NF))))],
          G2(KTG("D", "N")))
    p.done()


KTGEL_H = ("D e. _V", "%s e. _om" % NF, "N e. %s" % NMS)


def ktgel_at(p, c, n, Dl, NFl, nl):
    """( H -> ( KTg(D,n) e. NF /\\ I(KTg(D,n)) = n ) )"""
    G = KTG("D", n)
    return c.st("syl3anc", [Dl, NFl, nl, p.st("ktgel", [], "( ( D e. _V /\\ %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ %s = %s ) )" % (NF, n, NMS, G, NF, IN(G), n))],
                "( %s e. %s /\\ %s = %s )" % (G, NF, IN(G), n))


def nms_in(p, c, e, el):
    """( H -> I(e) e. NMS ) from ( H -> e e. NF )"""
    r = c.st("syl2anc", [el, c.st("a1i", [p.st("eqid", [], "%s = %s" % (IN(e), IN(e)))], "%s = %s" % (IN(e), IN(e))),
                         p.st("rspcev", [p.st("!cong", [], "( o = %s -> ( %s = %s <-> %s = %s ) )" % (e, IN(e), IN("o"), IN(e), IN(e)))],
                              "( ( %s e. %s /\\ %s = %s ) -> E. o e. %s %s = %s )" % (e, NF, IN(e), IN(e), NF, IN(e), IN("o")))],
             "E. o e. %s %s = %s" % (NF, IN(e), IN("o")))
    er = p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (NMSb, NMSb))], "( %s e. _V -> ( %s e. %s <-> E. o e. %s %s = %s ) )" % (IN(e), IN(e), NMS, NF, IN(e), IN("o")))
    er2 = c.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % IN(e)), er], "( %s e. %s <-> E. o e. %s %s = %s )" % (IN(e), NMS, NF, IN(e), IN("o")))],
               "( %s e. %s <-> E. o e. %s %s = %s )" % (IN(e), NMS, NF, IN(e), IN("o")))
    return c.st("mpbird", [r, er2], "%s e. %s" % (IN(e), NMS))


def gen_ktgid():
    p = P("ktgid", "When the formers of a mutual block have distinct names, ` KTg ` finds each former from its name.")
    c = Ctx(p, (("D e. _V", "%s e. _om" % NF), (DIST, "E e. %s" % NF)))
    g = c.get
    eN = g("E e. %s" % NF)
    nm = nms_in(p, c, "E", eN)
    G = KTG("D", IN("E"))
    tg = ktgel_at(p, c, IN("E"), g("D e. _V"), g("%s e. _om" % NF), nm)
    gN = c.st("simpld", [tg], "%s e. %s" % (G, NF))
    body = lambda a, b: "( %s = %s -> %s = %s )" % (IN(a), IN(b), a, b)
    r1 = rsp_at(p, c, "a", G, NF, lambda a: "A. b e. %s %s" % (NF, body(a, "b")), g(DIST), gN)
    r2 = rsp_at(p, c, "b", "E", NF, lambda b: body(G, b), r1, eN)
    c.st("mpd", [c.st("simprd", [tg], "%s = %s" % (IN(G), IN("E"))), r2], "%s = E" % G)
    p.done()


FORM = "A. e e. %s ( %s e. KEx /\\ %s e. _om /\\ %s )" % (NF, Dm["A"]("e"), Dm["Q"]("e"), KPS(Dm["A"]("e"), "( %s +o %s )" % (Pm, Dm["Q"]("e"))))
MUTH = ("T e. %s" % D3, ("D e. _V", "%s e. _om" % NF, "%s e. _om" % Pm), FORM)
UTD3 = "%s e. %s" % (MUT("D", "T"), D3)


def form_at(p, c, e, el, forml):
    """( H -> A(e) e. KEx ) , ( H -> Q(e) e. _om ) , ( H -> KPS ) from FORM"""
    A, Q = Dm["A"], Dm["Q"]
    bd = lambda v: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (A(v), Q(v), KPS(A(v), "( %s +o %s )" % (Pm, Q(v))))
    x = rsp_at(p, c, "e", e, NF, bd, forml, el)
    return (c.st("simp1d", [x], "%s e. KEx" % A(e)), c.st("simp2d", [x], "%s e. _om" % Q(e)),
            c.st("simp3d", [x], KPS(A(e), "( %s +o %s )" % (Pm, Q(e)))))


def mtf_lw(p, c, e, el, sT, sD, sP, forml):
    """( H -> KMTF(D,T,e) e. ( LW ^m D1 ) )"""
    A, Q = Dm["A"], Dm["Q"]
    NN = "( %s +o %s )" % (Pm, Q(e))
    eA, eQ, kp = form_at(p, c, e, el, forml)
    nN = c.st("syl2anc", [sP, eQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pm, Q(e), NN))], "%s e. _om" % NN)
    ofd = one_fd(p, c)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    c2 = Ctx(p, (c.t, "s e. %s" % D1))
    ch2 = [c.H, c2.H]
    L = lambda lab, st: up(p, lab, st, ch2)
    cu = kculw_at(p, c2, A(e), L(eA, "%s e. KEx" % A(e)), NN, L(nN, "%s e. _om" % NN), ONE, L(ofd, "%s e. %s" % (ONE, FD)), "s", c2.get("s e. %s" % D1),
                  R0, L(r0, "%s e. %s" % (R0, D2)), "T", L(sT, "T e. %s" % D3), L(kp, KPS(A(e), NN)))
    tfb = MTFbody("D", "T", e)
    f = p.st("fmptd", [cu, p.st("eqid", [], "%s = %s" % (tfb, tfb))], "( %s -> %s : %s --> LW )" % (c.H, tfb, D1))
    m = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D1),
                       p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D1, tfb, LWD1, tfb, D1))],
             "( %s e. %s <-> %s : %s --> LW )" % (tfb, LWD1, tfb, D1))
    tbm = c.st("mpbird", [f, c.st("a1i", [m], "( %s e. %s <-> %s : %s --> LW )" % (tfb, LWD1, tfb, D1))], "%s e. %s" % (tfb, LWD1))
    tV = c.st("elexd", [sT], "T e. _V")
    eV = c.st("elexd", [el], "%s e. _V" % e)
    tfv = c.st("syl3anc", [sD, tV, eV, p.st("kmtfval", [], "( ( D e. _V /\\ T e. _V /\\ %s e. _V ) -> %s = %s )" % (e, MTF("D", "T", e), tfb))], "%s = %s" % (MTF("D", "T", e), tfb))
    return c.st("eqeltrd", [tfv, tbm], "%s e. %s" % (MTF("D", "T", e), LWD1))


def gen_kmutd3():
    p = P("kmutd3", "The constant values ` T ` with the formers of a mutual block sent to their values as true propositions are constant values.")
    c = Ctx(p, MUTH)
    g = c.get
    sT, sD, sNF, sP, fm = g("T e. %s" % D3), g("D e. _V"), g("%s e. _om" % NF), g("%s e. _om" % Pm), g(FORM)
    tV = c.st("elexd", [sT], "T e. _V")
    utb = MUTbody("D", "T")
    tf_ = c.st("syl", [sT, p.st("elmapi", [], "( T e. %s -> T : _om --> %s )" % (D3, LWD1))], "T : _om --> %s" % LWD1)
    c3 = Ctx(p, (c.t, "n e. _om"))
    ch3 = [c.H, c3.H]
    G = KTG("D", "n")
    ca = Ctx(p, (c3.t, "n e. %s" % NMS))
    cha = ch3 + [ca.H]
    La = lambda lab, st: up(p, lab, st, cha)
    tg = ktgel_at(p, ca, "n", La(sD, "D e. _V"), La(sNF, "%s e. _om" % NF), ca.get("n e. %s" % NMS))
    gN = ca.st("simpld", [tg], "%s e. %s" % (G, NF))
    ta = mtf_lw(p, ca, G, gN, La(sT, "T e. %s" % D3), La(sD, "D e. _V"), La(sP, "%s e. _om" % Pm), La(fm, FORM))
    cb = Ctx(p, (c3.t, "-. n e. %s" % NMS))
    tb = cb.st("ffvelcdmd", [up(p, tf_, "T : _om --> %s" % LWD1, ch3 + [cb.H]), up(p, c3.get("n e. _om"), "n e. _om", [c3.H, cb.H])], "( T ` n ) e. %s" % LWD1)
    ic = p.st("ifclda", [ta, tb], "( %s -> if ( n e. %s , %s , ( T ` n ) ) e. %s )" % (c3.H, NMS, MTF("D", "T", G), LWD1))
    f2 = p.st("fmptd", [ic, p.st("eqid", [], "%s = %s" % (utb, utb))], "( %s -> %s : _om --> %s )" % (c.H, utb, LWD1))
    m2 = p.st("mp2an", [p.st("ovex", [], "%s e. _V" % LWD1), p.st("omex", [], "_om e. _V"),
                        p.st("elmapg", [], "( ( %s e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> %s ) )" % (LWD1, utb, D3, utb, LWD1))],
              "( %s e. %s <-> %s : _om --> %s )" % (utb, D3, utb, LWD1))
    ubm = c.st("mpbird", [f2, c.st("a1i", [m2], "( %s e. %s <-> %s : _om --> %s )" % (utb, D3, utb, LWD1))], "%s e. %s" % (utb, D3))
    utv = c.st("syl2anc", [sD, tV, p.st("kmutval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (MUT("D", "T"), utb))], "%s = %s" % (MUT("D", "T"), utb))
    c.st("eqeltrd", [utv, ubm], UTD3)
    p.done()


if __name__ == "__main__":
    gen_ktgel()
    gen_ktgid()
    gen_kmutd3()
    open("k40b.msrc", "w").write("\n".join(kh.L) + "\n")
