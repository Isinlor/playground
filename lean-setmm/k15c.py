#!/usr/bin/env python3
"""Step 4a (k15, the type former's value lies in its type): ` kvityp ` .
Under the shape conditions on the declaration and a bound on the field
domains of the constructors (to be discharged from the field typing
judgments), ` ( ( KVi ` <. D , T >. ) ` S ) ` lies in the value of the
former's type.  Writes k15c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up, vexl
from k13c import XT, CU, AW, TInd, Pi, opg, rewrite, ral_intro, rsp_at, xt0, kxtsh_inst
from k14b import kxtcmp_inst
from k15b import dpr, R0, FS, FSbody, FIfun, VIbody, VI

BD = lambda e, k: "( ( KBd ` %s ) ` %s )" % (e, k)
DM = lambda e, k: "( 1st ` ( 2nd ` %s ) )" % BD(e, k)
WS = lambda r: W("S", r, "T")


def lw1o(p):
    k = p.st("kutaglw", [], "( ( (/) e. LW /\\ 1o e. LW /\\ 2o e. LW ) /\\ ( 3o e. LW /\\ 4o e. LW /\\ 5o e. LW ) )")
    return p.st("simp2i", [p.st("simpli", [k], "( (/) e. LW /\\ 1o e. LW /\\ 2o e. LW )")], "1o e. LW")


def gen_kr0():
    p = P("kr0", "The valuation with all values ` (/) ` .")
    f = p.st("fconst6g", [], "( (/) e. LW -> %s : _om --> LW )" % R0)
    f2 = p.st("ax-mp", [p.st("lw0", [], "(/) e. LW"), f], "%s : _om --> LW" % R0)
    m = p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (R0, D2, R0))
    m2 = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), m], "( %s e. %s <-> %s : _om --> LW )" % (R0, D2, R0))
    p.st("mpbir", [f2, m2], "%s e. %s" % (R0, D2))
    p.done()


def gen_kbdcmp():
    p = P("kbdcmp", "The body after ` K ` binders of the body after ` N ` binder types is the body after ` N + K ` .")
    concl = lambda e, r, N: "%s = %s" % (BD(BD(e, N), "K"), BD(e, "( %s +o K )" % N))
    ti = TInd(p, "K e. _om", lambda e, r, N: KPS(e, N), concl, doms=("KEx", "1o"))
    c = ti.base_ctx()
    sE, sK = c.get("e e. KEx"), c.get("K e. _om")
    kb0 = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> %s = e )" % BD("e", "(/)"))], "%s = e" % BD("e", "(/)"))
    a = c.st("fveq1d", [c.st("fveq2d", [kb0], "( KBd ` %s ) = ( KBd ` e )" % BD("e", "(/)"))], "%s = %s" % (BD(BD("e", "(/)"), "K"), BD("e", "K")))
    n0 = c.st("syl", [sK, p.st("nna0r", [], "( K e. _om -> ( (/) +o K ) = K )")], "( (/) +o K ) = K")
    b = c.st("fveq2d", [n0], "%s = %s" % (BD("e", "( (/) +o K )"), BD("e", "K")))
    b2 = ti.base_close(c.st("eqtr4d", [a, b], concl("e", "r", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sK = c.get("K e. _om")
    kbe = pi.kbe()
    a = c.st("fveq1d", [c.st("fveq2d", [kbe], "( KBd ` %s ) = ( KBd ` %s )" % (BD("e", "suc n"), BD(pi.B1, "n")))], "%s = %s" % (BD(BD("e", "suc n"), "K"), BD(BD(pi.B1, "n"), "K")))
    ihl = pi.ih(c, [c.H], "r", c.get("r e. 1o"), [])
    nk = c.st("syl2anc", [pi.sN, sK, p.st("nnacl", [], "( ( n e. _om /\\ K e. _om ) -> ( n +o K ) e. _om )")], "( n +o K ) e. _om")
    e0, bX = pi.eqX(BD("e", "suc ( n +o K )"), "KBd")
    e1 = c.st("syl", [nk, p.st("kbdsuc", [pi.vA, pi.vB], "( ( n +o K ) e. _om -> %s = %s )" % (bX, BD(pi.B1, "( n +o K )")))], "%s = %s" % (bX, BD(pi.B1, "( n +o K )")))
    s1 = c.st("syl2anc", [pi.sN, sK, p.st("nnsucadd2", [], "( ( n e. _om /\\ K e. _om ) -> ( suc n +o K ) = suc ( n +o K ) )")], "( suc n +o K ) = suc ( n +o K )")
    r1 = c.st("fveq2d", [s1], "%s = %s" % (BD("e", "( suc n +o K )"), BD("e", "suc ( n +o K )")))
    R = c.st("eqtrd", [c.st("eqtrd", [r1, e0], "%s = %s" % (BD("e", "( suc n +o K )"), bX)), e1], "%s = %s" % (BD("e", "( suc n +o K )"), BD(pi.B1, "( n +o K )")))
    st = c.st("eqtr4d", [c.st("eqtrd", [a, ihl], "%s = %s" % (BD(BD("e", "suc n"), "K"), BD(pi.B1, "( n +o K )"))), R], concl("e", "r", "suc n"))
    fin = ti.finish(b2, ti.step_close(st))
    c = Ctx(p, (("E e. KEx", KPS("E", "N")), ("N e. _om", "K e. _om")))
    al = c.st("mpd", [c.get("K e. _om"), c.st("syl", [c.get("N e. _om"), fin], ti.PH("N"))], ti.ALL("N", "e", "r"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (ti.body("e", "r", "N"), ti.body("E", "r", "N"))),
                          p.st("!cong", [], "( r = (/) -> ( %s <-> %s ) )" % (ti.body("E", "r", "N"), ti.body("E", "(/)", "N")))],
               "( ( E e. KEx /\\ (/) e. 1o ) -> ( %s -> %s ) )" % (ti.ALL("N", "e", "r"), ti.body("E", "(/)", "N")))
    b = c.st("sylc", [c.st("jca", [c.get("E e. KEx"), c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o")], "( E e. KEx /\\ (/) e. 1o )"), al, r2s], ti.body("E", "(/)", "N"))
    c.st("mpd", [c.get(KPS("E", "N")), b], concl("E", "r", "N"))
    p.done()


def gen_kpsbd():
    p = P("kpsbd", "The body after ` N ` binder types of an expression with ` N + K ` binder types has ` K ` binder types.")
    c = Ctx(p, (("E e. KEx", KPS("E", "( N +o K )")), ("N e. _om", "K e. _om")))
    sE, sN, sK, kp = c.get("E e. KEx"), c.get("N e. _om"), c.get("K e. _om"), c.get(KPS("E", "( N +o K )"))
    kpn = c.st("mpd", [kp, c.st("syl", [c.st("syl2anc", [sN, sK, p.st("nnaword1", [], "( ( N e. _om /\\ K e. _om ) -> N C_ ( N +o K ) )")], "N C_ ( N +o K )"),
                                      p.st("ssralv", [], "( N C_ ( N +o K ) -> ( %s -> %s ) )" % (KPS("E", "( N +o K )"), KPS("E", "N")))], "( %s -> %s )" % (KPS("E", "( N +o K )"), KPS("E", "N")))], KPS("E", "N"))

    def pj(c2):
        ch2 = [c.H, c2.H]
        jK = c2.get("j e. K")
        jo = c2.st("syl2anc", [jK, up(p, sK, "K e. _om", ch2), p.st("elnn", [], "( ( j e. K /\\ K e. _om ) -> j e. _om )")], "j e. _om")
        lt = c2.st("mpbid", [jK, c2.st("syl3anc", [jo, up(p, sK, "K e. _om", ch2), up(p, sN, "N e. _om", ch2), p.st("nnaord", [], "( ( j e. _om /\\ K e. _om /\\ N e. _om ) -> ( j e. K <-> ( N +o j ) e. ( N +o K ) ) )")],
                                            "( j e. K <-> ( N +o j ) e. ( N +o K ) )")], "( N +o j ) e. ( N +o K )")
        t5 = rsp_at(p, c2, "k", "( N +o j )", "( N +o K )", lambda k: "( 1st ` %s ) = 5o" % BD("E", k), up(p, kp, KPS("E", "( N +o K )"), ch2), lt)
        cm = c2.st("syl22anc", [up(p, sE, "E e. KEx", ch2), up(p, kpn, KPS("E", "N"), ch2), up(p, sN, "N e. _om", ch2), jo,
                                p.st("kbdcmp", [], "( ( ( E e. KEx /\\ %s ) /\\ ( N e. _om /\\ j e. _om ) ) -> %s = %s )" % (KPS("E", "N"), BD(BD("E", "N"), "j"), BD("E", "( N +o j )")))],
                    "%s = %s" % (BD(BD("E", "N"), "j"), BD("E", "( N +o j )")))
        return c2.st("eqtrd", [c2.st("fveq2d", [cm], "( 1st ` %s ) = ( 1st ` %s )" % (BD(BD("E", "N"), "j"), BD("E", "( N +o j )"))), t5], "( 1st ` %s ) = 5o" % BD(BD("E", "N"), "j"))
    ral_intro(p, c, "k", "j", "K", lambda k: "( 1st ` %s ) = 5o" % BD(BD("E", "N"), k), pj)
    p.done()


PARt = lambda Y, Qq: "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (Y, Qq)


def gen_kparxt():
    p = P("kparxt", "A valuation reached through ` N + K ` binders, with its first ` K ` values dropped, is reached through ` N ` binders.")
    H_t = ((("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), (("E e. KEx", KPS("E", "( N +o K )")), ("N e. _om", "K e. _om"))), "X e. %s" % XT("E", "( N +o K )", "R"))
    c = Ctx(p, H_t)
    sE, sN, sK, sR, kp = c.get("E e. KEx"), c.get("N e. _om"), c.get("K e. _om"), c.get("R e. %s" % D2), c.get(KPS("E", "( N +o K )"))
    kpn = c.st("mpd", [kp, c.st("syl", [c.st("syl2anc", [sN, sK, p.st("nnaword1", [], "( ( N e. _om /\\ K e. _om ) -> N C_ ( N +o K ) )")], "N C_ ( N +o K )"),
                                      p.st("ssralv", [], "( N C_ ( N +o K ) -> ( %s -> %s ) )" % (KPS("E", "( N +o K )"), KPS("E", "N")))], "( %s -> %s )" % (KPS("E", "( N +o K )"), KPS("E", "N")))], KPS("E", "N"))
    cm = kxtcmp_inst(p, c, "E", sE, "R", sR, "N", sN, "K", sK, kpn)
    Y = lambda g: "( ( KXt ` %s ) ` <. K , %s >. )" % (BD("E", "N"), W("S", g, "T"))
    IU = "U_ g e. %s %s" % (XT("E", "N", "R"), Y("g"))
    x1 = c.st("eleqtrd", [c.get("X e. %s" % XT("E", "( N +o K )", "R")), cm], "X e. %s" % IU)
    x2 = c.st("sylib", [x1, p.st("eliun", [], "( X e. %s <-> E. g e. %s X e. %s )" % (IU, XT("E", "N", "R"), Y("g")))], "E. g e. %s X e. %s" % (XT("E", "N", "R"), Y("g")))
    bdx = c.st("syl3anc", [sE, sN, kpn, p.st("kbdex", [], "( ( E e. KEx /\\ N e. _om /\\ %s ) -> %s e. KEx )" % (KPS("E", "N"), BD("E", "N")))], "%s e. KEx" % BD("E", "N"))
    kpb = c.st("syl2anc", [c.st("jca", [sE, kp], "( E e. KEx /\\ %s )" % KPS("E", "( N +o K )")), c.st("jca", [sN, sK], "( N e. _om /\\ K e. _om )"),
                           p.st("kpsbd", [], "( ( ( E e. KEx /\\ %s ) /\\ ( N e. _om /\\ K e. _om ) ) -> %s )" % (KPS("E", "( N +o K )"), KPS(BD("E", "N"), "K")))], KPS(BD("E", "N"), "K"))
    c2 = Ctx(p, ((c.t, "g e. %s" % XT("E", "N", "R")), "X e. %s" % Y("g")))
    ch2 = [c.H, tstr((c.t, "g e. %s" % XT("E", "N", "R"))), c2.H]
    gX = c2.get("g e. %s" % XT("E", "N", "R"))
    shg = kxtsh_inst(p, c2, "E", up(p, sE, "E e. KEx", ch2), "R", up(p, sR, "R e. %s" % D2, ch2), "N", up(p, sN, "N e. _om", ch2), up(p, kpn, KPS("E", "N"), ch2), "g", gX)
    gD = c2.st("simpld", [shg], "g e. %s" % D2)
    shx = kxtsh_inst(p, c2, BD("E", "N"), up(p, bdx, "%s e. KEx" % BD("E", "N"), ch2), "g", gD, "K", up(p, sK, "K e. _om", ch2), up(p, kpb, KPS(BD("E", "N"), "K"), ch2), "X", c2.get("X e. %s" % Y("g")))
    allv = c2.st("simprd", [shx], "A. v e. _om ( X ` ( K +o v ) ) = ( g ` v )")
    c3 = Ctx(p, (c2.t, "w e. _om"))
    ev = rsp_at(p, c3, "v", "w", "_om", lambda v: "( X ` ( K +o %s ) ) = ( g ` %s )" % (v, v), up(p, allv, "A. v e. _om ( X ` ( K +o v ) ) = ( g ` v )", [c2.H, c3.H]), c3.get("w e. _om"))
    m1 = p.st("mpteq2dva", [ev], "( %s -> %s = ( w e. _om |-> ( g ` w ) ) )" % (c2.H, PARt("X", "K")))
    fg = c2.st("syl", [gD, p.st("elmapi", [], "( g e. %s -> g : _om --> LW )" % D2)], "g : _om --> LW")
    m2 = c2.st("feqmptd", [fg], "g = ( w e. _om |-> ( g ` w ) )")
    pe = c2.st("eqtr4d", [m1, m2], "%s = g" % PARt("X", "K"))
    pin = c2.st("eqeltrd", [pe, gX], "%s e. %s" % (PARt("X", "K"), XT("E", "N", "R")))
    i1 = p.st("ex", [pin], "( %s -> ( X e. %s -> %s e. %s ) )" % (tstr((c.t, "g e. %s" % XT("E", "N", "R"))), Y("g"), PARt("X", "K"), XT("E", "N", "R")))
    r1 = p.st("rexlimdva", [i1], "( %s -> ( E. g e. %s X e. %s -> %s e. %s ) )" % (c.H, XT("E", "N", "R"), Y("g"), PARt("X", "K"), XT("E", "N", "R")))
    c.st("mpd", [x2, r1], "%s e. %s" % (PARt("X", "K"), XT("E", "N", "R")))
    p.done()


Dq = dpr("D")
Aa, Pp, Qq, Mm, Co, fo, uu = Dq["A"], Dq["P"], Dq["Q"], Dq["M"], Dq["C"], Dq["f"], Dq["u"]
G3 = "A. o e. %s ( %s e. _om /\\ %s e. KEx /\\ %s )" % (Mm, fo("o"), BD(Co("o"), Pp), KPS(BD(Co("o"), Pp), fo("o")))
DOMSY = lambda Y, U: "A. o e. %s A. k e. %s A. q e. %s %s e. %s" % (Mm, fo("o"), XT(BD(Co("o"), Pp), "k", PARt(Y, Qq)), KI(DM(BD(Co("o"), Pp), "k"), WS("q")), U)
GO = lambda h: "if ( A. i e. %s ( ( KI ` ( ( ( KBd ` %s ) ` ( %s +o %s ) ) KAg i ) ) ` <. S , <. %s , T >. >. ) = ( Y ` i ) , 1o , (/) )" % (Qq, Co("o"), Pp, fo("o"), h)
GF = "( h e. %s |-> %s )" % (D2, GO("h"))


def g3at(p, c, a, alab, g3lab):
    """from G3 at a: f(a) e. _om , BD(C(a),P) e. KEx , KPS"""
    body = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (fo(o), BD(Co(o), Pp), KPS(BD(Co(o), Pp), fo(o)))
    x = rsp_at(p, c, "o", a, Mm, body, g3lab, alab)
    return c.st("simp1d", [x], "%s e. _om" % fo(a)), c.st("simp2d", [x], "%s e. KEx" % BD(Co(a), Pp)), c.st("simp3d", [x], KPS(BD(Co(a), Pp), fo(a)))


def gf_fd(p, c, a, U=None, Ulabs=None):
    """( H -> GF[o:=a] e. FD ) and, if U given with labels of 1o e. U , (/) e. U , ( H -> A. q e. X ( GF ` q ) e. U ) helper"""
    GFa = trep(GF, "o", a)
    GOa = lambda h: trep(GO(h), "o", a)
    c2 = Ctx(p, (c.t, "h e. %s" % D2))
    l1 = lw1o(p)
    v = c2.st("a1i", [p.st("ifcli", [l1, p.st("lw0", [], "(/) e. LW")], "%s e. LW" % GOa("h"))], "%s e. LW" % GOa("h"))
    f = p.st("fmptd", [v, p.st("eqid", [], "%s = %s" % (GFa, GFa))], "( %s -> %s : %s --> LW )" % (c.H, GFa, D2))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, GFa, FD, GFa, D2))], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, GFa, FD, GFa, D2))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2)], "( %s e. %s <-> %s : %s --> LW )" % (GFa, FD, GFa, D2))
    return c.st("mpbird", [f, m2], "%s e. %s" % (GFa, FD))


def gen_kfslw():
    p = P("kfslw", "The constructor fields with matching indices form a set in ` LW ` .")
    c = Ctx(p, (("S e. %s" % D1, "T e. %s" % D3), (("D e. _V", "%s e. _om" % Qq, "%s e. _om" % Mm), G3), "Y e. %s" % D2))
    sS, sT, sD, sQ, sM, g3, sY = c.get("S e. %s" % D1), c.get("T e. %s" % D3), c.get("D e. _V"), c.get("%s e. _om" % Qq), c.get("%s e. _om" % Mm), c.get(G3), c.get("Y e. %s" % D2)
    fv = c.st("syl22anc", [sD, c.st("elexd", [sS], "S e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sY], "Y e. _V"),
                           p.st("kfsval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Y e. _V ) ) -> %s = %s )" % (FS("D", "S", "T", "Y"), FSbody("D", "S", "T", "Y")))],
              "%s = %s" % (FS("D", "S", "T", "Y"), FSbody("D", "S", "T", "Y")))
    body = FSbody("D", "S", "T", "Y")
    inner = body[len("LamL o e. %s " % Mm):]
    par = c.st("syl2anc", [sY, sQ, p.st("kshncl", [], "( ( Y e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, Qq, PARt("Y", Qq), D2))], "%s e. %s" % (PARt("Y", Qq), D2))

    def pa(c2):
        ch2 = [c.H, c2.H]
        aM = c2.get("a e. %s" % Mm)
        fa, ba, ka = g3at(p, c2, "a", aM, up(p, g3, G3, ch2))
        gfd = gf_fd(p, c2, "a")
        GFa = trep(GF, "o", "a")
        ia = trep(inner, "o", "a")
        return c2.st("syl3anc", [fa, c2.st("jca", [c2.st("jca", [c2.st("jca", [c2.get("S e. %s" % D1), c2.get("T e. %s" % D3)], "( S e. %s /\\ T e. %s )" % (D1, D3)), gfd],
                                                                  "( ( S e. %s /\\ T e. %s ) /\\ %s e. %s )" % (D1, D3, GFa, FD)), c2.st("jca", [ba, up(p, par, "%s e. %s" % (PARt("Y", Qq), D2), ch2)], "( %s e. KEx /\\ %s e. %s )" % (BD(Co("a"), Pp), PARt("Y", Qq), D2))],
                                             "( ( ( S e. %s /\\ T e. %s ) /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. %s ) )" % (D1, D3, GFa, FD, BD(Co("a"), Pp), PARt("Y", Qq), D2)), ka,
                                     kculw_inst(p, BD(Co("a"), Pp), fo("a"), GFa, PARt("Y", Qq))], "%s e. LW" % ia)
    al = ral_intro(p, c, "o", "a", Mm, lambda o: "%s e. LW" % trep(inner, "o", o), pa)
    ml = c.st("syl", [sM, p.st("kuomlw", [], "( %s e. _om -> %s e. LW )" % (Mm, Mm))], "%s e. LW" % Mm)
    ll = c.st("syl2anc", [ml, al, p.st("kulaml", [], "( ( %s e. LW /\\ A. o e. %s %s e. LW ) -> %s e. LW )" % (Mm, Mm, inner, body))], "%s e. LW" % body)
    c.st("eqeltrd", [fv, ll], "%s e. LW" % FS("D", "S", "T", "Y"))
    p.done()


def kculw_inst(p, E, N, F, R):
    """( ( N e. _om /\\ ( ( ( S, T ) /\\ F e. FD ) /\\ ( E e. KEx /\\ R e. D2 ) ) /\\ KPS(E,N) ) -> CU(E,N,F,R) e. LW ) as a closed lemma use"""
    return p.st("kculwc", [], "( ( %s e. _om /\\ ( ( ( S e. %s /\\ T e. %s ) /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. %s ) ) /\\ %s ) -> %s e. LW )" % (N, D1, D3, F, FD, E, R, D2, KPS(E, N), CU(E, N, F, R)))


def gen_kculwc():
    """a closed form of kculw"""
    p = P("kculwc", "The iterated lambda over ` N ` binders is in ` LW ` (closed form).")
    c = Ctx(p, ("N e. _om", ((("S e. %s" % D1, "T e. %s" % D3), "F e. %s" % FD), ("E e. KEx", "R e. %s" % D2)), KPS("E", "N")))
    concl = lambda e, r: "%s e. LW" % CU(e, "N", "F", r)
    body = lambda e, r: "( %s -> %s )" % (KPS(e, "N"), concl(e, r))
    k = p.st("kculw", [], "( N e. _om -> ( ( ( S e. %s /\\ T e. %s ) /\\ F e. %s ) -> A. a e. KEx A. b e. %s %s ) )" % (D1, D3, FD, D2, body("a", "b")))
    allr = c.st("sylc", [c.get("N e. _om"), c.get("( ( S e. %s /\\ T e. %s ) /\\ F e. %s )" % (D1, D3, FD)), k], "A. a e. KEx A. b e. %s %s" % (D2, body("a", "b")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = E -> ( %s <-> %s ) )" % (body("a", "b"), body("E", "b"))), p.st("!cong", [], "( b = R -> ( %s <-> %s ) )" % (body("E", "b"), body("E", "R")))],
               "( ( E e. KEx /\\ R e. %s ) -> ( A. a e. KEx A. b e. %s %s -> %s ) )" % (D2, D2, body("a", "b"), body("E", "R")))
    b = c.st("sylc", [c.get("( E e. KEx /\\ R e. %s )" % D2), allr, r2s], body("E", "R"))
    c.st("mpd", [c.get(KPS("E", "N")), b], concl("E", "R"))
    p.done()


def gen_kcugruc():
    p = P("kcugruc", "The iterated lambda is in a Grothendieck universe (closed form of kcugru).")
    DOMS = lambda e, r, N: "A. k e. %s A. q e. %s %s e. U" % (N, XT(e, "k", r), KI(DM(e, "k"), W("S", "q", "T")))
    FVU = lambda e, r, N: "A. q e. %s ( F ` q ) e. U" % XT(e, N, r)
    CT = "( ( ( S e. %s /\\ T e. %s ) /\\ F e. %s ) /\\ U e. Univ )" % (D1, D3, FD)
    c = Ctx(p, (("N e. _om", ((((("S e. %s" % D1, "T e. %s" % D3), "F e. %s" % FD), "U e. Univ")), ("E e. KEx", "R e. %s" % D2))), (KPS("E", "N"), DOMS("E", "R", "N"), FVU("E", "R", "N"))))
    concl = lambda e, r: "%s e. U" % CU(e, "N", "F", r)
    body = lambda e, r: "( ( %s /\\ %s /\\ %s ) -> %s )" % (KPS(e, "N"), DOMS(e, r, "N"), FVU(e, r, "N"), concl(e, r))
    k = p.st("kcugru", [], "( N e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (CT, D2, body("e", "r")))
    allr = c.st("sylc", [c.get("N e. _om"), c.get(CT), k], "A. e e. KEx A. r e. %s %s" % (D2, body("e", "r")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (body("e", "r"), body("E", "r"))), p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (body("E", "r"), body("E", "R")))],
               "( ( E e. KEx /\\ R e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (D2, D2, body("e", "r"), body("E", "R")))
    b = c.st("sylc", [c.get("( E e. KEx /\\ R e. %s )" % D2), allr, r2s], body("E", "R"))
    c.st("mpd", [c.get("( %s /\\ %s /\\ %s )" % (KPS("E", "N"), DOMS("E", "R", "N"), FVU("E", "R", "N"))), b], concl("E", "R"))
    p.done()


def gen_kfsu():
    p = P("kfsu", "The constructor fields with matching indices form a set in a Grothendieck universe containing the field domains.")
    H_t = ((("S e. %s" % D1, "T e. %s" % D3), ("U e. Univ", "%s e. U" % Mm, ("1o e. U", "(/) e. U"))), ((("D e. _V", "%s e. _om" % Qq), G3, "Y e. %s" % D2), DOMSY("Y", "U")))
    c = Ctx(p, H_t)
    sS, sT, sD, sQ, g3, sY = c.get("S e. %s" % D1), c.get("T e. %s" % D3), c.get("D e. _V"), c.get("%s e. _om" % Qq), c.get(G3), c.get("Y e. %s" % D2)
    sU, mU, oU, zU, dy = c.get("U e. Univ"), c.get("%s e. U" % Mm), c.get("1o e. U"), c.get("(/) e. U"), c.get(DOMSY("Y", "U"))
    fv = c.st("syl22anc", [sD, c.st("elexd", [sS], "S e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sY], "Y e. _V"),
                           p.st("kfsval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Y e. _V ) ) -> %s = %s )" % (FS("D", "S", "T", "Y"), FSbody("D", "S", "T", "Y")))],
              "%s = %s" % (FS("D", "S", "T", "Y"), FSbody("D", "S", "T", "Y")))
    body = FSbody("D", "S", "T", "Y")
    inner = body[len("LamL o e. %s " % Mm):]
    par = c.st("syl2anc", [sY, sQ, p.st("kshncl", [], "( ( Y e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, Qq, PARt("Y", Qq), D2))], "%s e. %s" % (PARt("Y", Qq), D2))
    PY = PARt("Y", Qq)

    def pa(c2):
        ch2 = [c.H, c2.H]
        aM = c2.get("c e. %s" % Mm)
        fa, ba, ka = g3at(p, c2, "c", aM, up(p, g3, G3, ch2))
        gfd = gf_fd(p, c2, "c")
        GFa = trep(GF, "o", "c")
        GOa = lambda h: trep(GO(h), "o", "c")
        Ea = BD(Co("c"), Pp)
        dsa = rsp_at(p, c2, "o", "c", Mm, lambda o: "A. k e. %s A. q e. %s %s e. U" % (fo(o), XT(BD(Co(o), Pp), "k", PY), KI(DM(BD(Co(o), Pp), "k"), WS("q"))), up(p, dy, DOMSY("Y", "U"), ch2), aM)
        pc = up(p, par, "%s e. %s" % (PY, D2), ch2)

        def px(c3):
            ch3 = ch2 + [c3.H]
            xX = c3.get("x e. %s" % XT(Ea, fo("c"), PY))
            sh = kxtsh_inst(p, c3, Ea, up(p, ba, "%s e. KEx" % Ea, [c2.H, c3.H]), PY, up(p, pc, "%s e. %s" % (PY, D2), [c2.H, c3.H]), fo("c"), up(p, fa, "%s e. _om" % fo("c"), [c2.H, c3.H]),
                            up(p, ka, KPS(Ea, fo("c")), [c2.H, c3.H]), "x", xX)
            xD = c3.st("simpld", [sh], "x e. %s" % D2)
            f1 = c3.st("syl", [xD, p.st("fvmpt", [p.st("!cong", [], "( h = x -> %s = %s )" % (GOa("h"), GOa("x"))), p.st("eqid", [], "%s = %s" % (GFa, GFa)),
                                                  p.st("ifex", [p.st("1oex", [], "1o e. _V"), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % GOa("x"))],
                                           "( x e. %s -> ( %s ` x ) = %s )" % (D2, GFa, GOa("x")))], "( %s ` x ) = %s" % (GFa, GOa("x")))
            ic = c3.st("ifcld", [up(p, oU, "1o e. U", ch3), up(p, zU, "(/) e. U", ch3)], "%s e. U" % GOa("x"))
            return c3.st("eqeltrd", [f1, ic], "( %s ` x ) e. U" % GFa)
        fvu = ral_intro(p, c2, "q", "x", XT(Ea, fo("c"), PY), lambda q: "( %s ` %s ) e. U" % (GFa, q), px)
        ia = trep(inner, "o", "c")
        CT = "( ( ( ( S e. %s /\\ T e. %s ) /\\ %s e. %s ) /\\ U e. Univ ) /\\ ( %s e. KEx /\\ %s e. %s ) )" % (D1, D3, GFa, FD, Ea, PY, D2)
        ct = c2.st("jca", [c2.st("jca", [c2.st("jca", [c2.st("jca", [c2.get("S e. %s" % D1), c2.get("T e. %s" % D3)], "( S e. %s /\\ T e. %s )" % (D1, D3)), gfd],
                                                       "( ( S e. %s /\\ T e. %s ) /\\ %s e. %s )" % (D1, D3, GFa, FD)), up(p, sU, "U e. Univ", ch2)], "( ( ( S e. %s /\\ T e. %s ) /\\ %s e. %s ) /\\ U e. Univ )" % (D1, D3, GFa, FD)),
                                c2.st("jca", [ba, pc], "( %s e. KEx /\\ %s e. %s )" % (Ea, PY, D2))], CT)
        DOMSa = "A. k e. %s A. q e. %s %s e. U" % (fo("c"), XT(Ea, "k", PY), KI(DM(Ea, "k"), WS("q")))
        an = c2.st("3jca", [ka, dsa, fvu], "( %s /\\ %s /\\ A. q e. %s ( %s ` q ) e. U )" % (KPS(Ea, fo("c")), DOMSa, XT(Ea, fo("c"), PY), GFa))
        lem = p.st("kcugruc", [], "( ( ( %s e. _om /\\ %s ) /\\ ( %s /\\ %s /\\ A. q e. %s ( %s ` q ) e. U ) ) -> %s e. U )" % (fo("c"), CT, KPS(Ea, fo("c")), DOMSa, XT(Ea, fo("c"), PY), GFa, ia))
        return c2.st("syl2anc", [c2.st("jca", [fa, ct], "( %s e. _om /\\ %s )" % (fo("c"), CT)), an, lem], "%s e. U" % ia)
    al = ral_intro(p, c, "o", "c", Mm, lambda o: "%s e. U" % trep(inner, "o", o), pa)
    ll = c.st("syl3anc", [sU, mU, al, p.st("lamlgru", [], "( ( U e. Univ /\\ %s e. U /\\ A. o e. %s %s e. U ) -> %s e. U )" % (Mm, Mm, inner, body))], "%s e. U" % body)
    c.st("eqeltrd", [fv, ll], "%s e. U" % FS("D", "S", "T", "Y"))
    p.done()


def gen_nnunicl():
    p = P("nnunicl", "The union of a nonzero natural number is a natural number.")
    c = Ctx(p, ("N e. _om", "N =/= (/)"))
    ex = c.st("syl2anc", [c.get("N e. _om"), c.get("N =/= (/)"), p.st("nnsuc", [], "( ( N e. _om /\\ N =/= (/) ) -> E. x e. _om N = suc x )")], "E. x e. _om N = suc x")
    c2 = Ctx(p, ((c.t, "x e. _om"), "N = suc x"))
    u = c2.st("eqtrd", [c2.st("unieqd", [c2.get("N = suc x")], "U. N = U. suc x"), c2.st("syl", [c2.get("x e. _om"), p.st("kuunisuc", [], "( x e. _om -> U. suc x = x )")], "U. suc x = x")], "U. N = x")
    g = c2.st("eqeltrd", [u, c2.get("x e. _om")], "U. N e. _om")
    r = p.st("rexlimdva", [p.st("ex", [g], "( ( %s /\\ x e. _om ) -> ( N = suc x -> U. N e. _om ) )" % c.H)], "( %s -> ( E. x e. _om N = suc x -> U. N e. _om ) )" % c.H)
    c.st("mpd", [ex, r], "U. N e. _om")
    p.done()


EVu = "( ( KEv ` %s ) ` S )" % uu
LUK = "( LU ` U. %s )" % EVu
G1t = ("S e. %s" % D1, "T e. %s" % D3)
G2a = ("D e. _V", ("%s e. KEx" % Aa, "%s e. _om" % Pp, "%s e. _om" % Qq))
NN = "( %s +o %s )" % (Pp, Qq)
G2b = ("%s e. _om" % Mm, KPS(Aa, NN), ("%s = <. 1o , %s >." % (BD(Aa, NN), uu), "%s e. ( KLv ` _om )" % uu))
G4 = "( %s =/= (/) -> A. g e. %s A. o e. %s A. k e. %s A. q e. %s %s e. %s )" % (EVu, XT(Aa, Pp, R0), Mm, fo("o"), XT(BD(Co("o"), Pp), "k", "g"), KI(DM(BD(Co("o"), Pp), "k"), WS("q")), LUK)
KVI_H = (G1t, (G2a, G2b), (G3, G4))


def gen_kvityp():
    p = P("kvityp", "The value of the type former of an inductive declaration lies in the value of its type.")
    c = Ctx(p, KVI_H)
    sS, sT, sD, sA, sP, sQ = c.get("S e. %s" % D1), c.get("T e. %s" % D3), c.get("D e. _V"), c.get("%s e. KEx" % Aa), c.get("%s e. _om" % Pp), c.get("%s e. _om" % Qq)
    sM, kp, bdu, uL, g3, g4 = c.get("%s e. _om" % Mm), c.get(KPS(Aa, NN)), c.get("%s = <. 1o , %s >." % (BD(Aa, NN), uu)), c.get("%s e. ( KLv ` _om )" % uu), c.get(G3), c.get(G4)
    tV = c.st("elexd", [sT], "T e. _V")
    vi = c.st("syl2anc", [sD, tV, p.st("kvival", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (VI("D", "T"), VIbody("D", "T")))], "%s = %s" % (VI("D", "T"), VIbody("D", "T")))
    FI = FIfun("D", "S", "T")
    CUS = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (Aa, NN, FI, R0)
    body_s = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , T >. >. >. >. )" % (Aa, NN, FIfun("D", "s", "T"), R0)
    f1 = c.st("fveq1d", [vi], "( %s ` S ) = ( %s ` S )" % (VI("D", "T"), VIbody("D", "T")))
    f2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (body_s, CUS)), p.st("eqid", [], "%s = %s" % (VIbody("D", "T"), VIbody("D", "T"))), p.st("fvex", [], "%s e. _V" % CUS)],
                                  "( S e. %s -> ( %s ` S ) = %s )" % (D1, VIbody("D", "T"), CUS))], "( %s ` S ) = %s" % (VIbody("D", "T"), CUS))
    vS = c.st("eqtrd", [f1, f2], "( %s ` S ) = %s" % (VI("D", "T"), CUS))
    # FI e. FD
    FV = lambda z: "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVu, FS("D", "S", "T", z), FS("D", "S", "T", z))
    c2 = Ctx(p, (c.t, "z e. %s" % D2))
    ch2 = [c.H, c2.H]
    fl = c2.st("syl3anc", [c2.st("jca", [c2.get("S e. %s" % D1), c2.get("T e. %s" % D3)], "( S e. %s /\\ T e. %s )" % (D1, D3)),
                           c2.st("jca", [c2.st("3jca", [c2.get("D e. _V"), c2.get("%s e. _om" % Qq), c2.get("%s e. _om" % Mm)], "( D e. _V /\\ %s e. _om /\\ %s e. _om )" % (Qq, Mm)), c2.get(G3)],
                                 "( ( D e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s )" % (Qq, Mm, G3)), c2.get("z e. %s" % D2),
                           p.st("kfslw", [], "( ( ( S e. %s /\\ T e. %s ) /\\ ( ( D e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s ) /\\ z e. %s ) -> %s e. LW )" % (D1, D3, Qq, Mm, G3, D2, FS("D", "S", "T", "z")))],
               "%s e. LW" % FS("D", "S", "T", "z"))
    i1 = c2.st("a1i", [p.st("ifcli", [p.st("lw0", [], "(/) e. LW"), lw1o(p)], "if ( %s = (/) , (/) , 1o ) e. LW" % FS("D", "S", "T", "z"))], "if ( %s = (/) , (/) , 1o ) e. LW" % FS("D", "S", "T", "z"))
    fvl = c2.st("ifcld", [i1, fl], "%s e. LW" % FV("z"))
    ff = p.st("fmptd", [fvl, p.st("eqid", [], "%s = %s" % (FI, FI))], "( %s -> %s : %s --> LW )" % (c.H, FI, D2))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FI, FD, FI, D2))], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FI, FD, FI, D2))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2)], "( %s e. %s <-> %s : %s --> LW )" % (FI, FD, FI, D2))
    fiD = c.st("mpbird", [ff, m2], "%s e. %s" % (FI, FD))
    nN = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    eu = c.st("syl2anc", [sS, uL, p.st("kevom", [], "( ( S e. %s /\\ %s e. ( KLv ` _om ) ) -> %s e. _om )" % (D1, uu, EVu))], "%s e. _om" % EVu)
    kiS = lambda x: c.st("syl", [c.st("3jca", [sS, x[0], sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, x[1], D2, D3)),
                                 p.st("kist", [p.st("fvex", [], "%s e. _V" % uu)], "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) -> %s = ( LSort ` %s ) )" % (D1, x[1], D2, D3, KI("<. 1o , %s >." % uu, WS(x[1])), EVu))],
                         "%s = ( LSort ` %s )" % (KI("<. 1o , %s >." % uu, WS(x[1])), EVu))
    # the codomain condition
    def px(c3):
        ch3 = [c.H, c3.H]
        L = lambda lab, st: up(p, lab, st, ch3)
        xX = c3.get("x e. %s" % XT(Aa, NN, R0))
        sh = kxtsh_inst(p, c3, Aa, L(sA, "%s e. KEx" % Aa), R0, L(r0, "%s e. %s" % (R0, D2)), NN, L(nN, "%s e. _om" % NN), L(kp, KPS(Aa, NN)), "x", xX)
        xD = c3.st("simpld", [sh], "x e. %s" % D2)
        f = c3.st("syl", [xD, p.st("fvmpt", [p.st("!cong", [], "( z = x -> %s = %s )" % (FV("z"), FV("x"))), p.st("eqid", [], "%s = %s" % (FI, FI)),
                                             p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % FS("D", "S", "T", "x")),
                                                           p.st("fvex", [], "%s e. _V" % FS("D", "S", "T", "x"))], "%s e. _V" % FV("x"))],
                                      "( x e. %s -> ( %s ` x ) = %s )" % (D2, FI, FV("x")))], "( %s ` x ) = %s" % (FI, FV("x")))
        k1 = c3.st("fveq1d", [c3.st("fveq2d", [L(bdu, "%s = <. 1o , %s >." % (BD(Aa, NN), uu))], "( KI ` %s ) = ( KI ` <. 1o , %s >. )" % (BD(Aa, NN), uu))],
                   "%s = %s" % (KI(BD(Aa, NN), WS("x")), KI("<. 1o , %s >." % uu, WS("x"))))
        k2 = c3.st("syl", [c3.st("3jca", [c3.get("S e. %s" % D1), xD, c3.get("T e. %s" % D3)], "( S e. %s /\\ x e. %s /\\ T e. %s )" % (D1, D2, D3)),
                           p.st("kist", [p.st("fvex", [], "%s e. _V" % uu)], "( ( S e. %s /\\ x e. %s /\\ T e. %s ) -> %s = ( LSort ` %s ) )" % (D1, D2, D3, KI("<. 1o , %s >." % uu, WS("x")), EVu))],
                   "%s = ( LSort ` %s )" % (KI("<. 1o , %s >." % uu, WS("x")), EVu))
        ks = c3.st("eqtrd", [k1, k2], "%s = ( LSort ` %s )" % (KI(BD(Aa, NN), WS("x")), EVu))
        # case EVu = (/)
        c4 = Ctx(p, (c3.t, "%s = (/)" % EVu))
        ls0 = c4.st("eqtrd", [c4.st("fveq2d", [c4.get("%s = (/)" % EVu)], "( LSort ` %s ) = ( LSort ` (/) )" % EVu), c4.st("a1i", [p.st("lsort0", [], "( LSort ` (/) ) = 2o")], "( LSort ` (/) ) = 2o")],
                      "( LSort ` %s ) = 2o" % EVu)
        o2 = p.st("eleqtrri", [p.st("sucid", [p.st("1oex", [], "1o e. _V")], "1o e. suc 1o"), p.st("df-2o", [], "2o = suc 1o")], "1o e. 2o")
        i2 = c4.st("a1i", [p.st("ifcli", [p.st("0el2o", [], "(/) e. 2o"), o2], "if ( %s = (/) , (/) , 1o ) e. 2o" % FS("D", "S", "T", "x"))], "if ( %s = (/) , (/) , 1o ) e. 2o" % FS("D", "S", "T", "x"))
        cA = c4.st("eleqtrrd", [i2, ls0], "if ( %s = (/) , (/) , 1o ) e. ( LSort ` %s )" % (FS("D", "S", "T", "x"), EVu))
        # case EVu =/= (/)
        c5 = Ctx(p, (c3.t, "-. %s = (/)" % EVu))
        ch5 = ch3 + [c5.H]
        ne = c5.st("neqned", [c5.get("-. %s = (/)" % EVu)], "%s =/= (/)" % EVu)
        eu5 = up(p, eu, "%s e. _om" % EVu, ch5)
        un = c5.st("syl2anc", [eu5, ne, p.st("nnunicl", [], "( ( %s e. _om /\\ %s =/= (/) ) -> U. %s e. _om )" % (EVu, EVu, EVu))], "U. %s e. _om" % EVu)
        lsn = c5.st("syl2anc", [eu5, ne, p.st("lsortn0", [], "( ( %s e. _om /\\ %s =/= (/) ) -> ( LSort ` %s ) = %s )" % (EVu, EVu, EVu, LUK))], "( LSort ` %s ) = %s" % (EVu, LUK))
        uU = c5.st("syl", [un, p.st("luuniv", [], "( U. %s e. _om -> %s e. Univ )" % (EVu, LUK))], "%s e. Univ" % LUK)
        mono = c5.st("syl3anc", [c5.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), un, c5.st("a1i", [p.st("0ss", [], "(/) C_ U. %s" % EVu)], "(/) C_ U. %s" % EVu),
                                 p.st("lumono", [], "( ( (/) e. _om /\\ U. %s e. _om /\\ (/) C_ U. %s ) -> ( LU ` (/) ) C_ %s )" % (EVu, EVu, LUK))], "( LU ` (/) ) C_ %s" % LUK)
        omU = c5.st("sseldd", [mono, c5.st("a1i", [p.st("omlu0", [], "_om e. ( LU ` (/) )")], "_om e. ( LU ` (/) )")], "_om e. %s" % LUK)
        tU = c5.st("sseldd", [mono, c5.st("a1i", [p.st("2olu0", [], "2o e. ( LU ` (/) )")], "2o e. ( LU ` (/) )")], "2o e. %s" % LUK)
        mU = c5.st("syl3anc", [uU, omU, up(p, sM, "%s e. _om" % Mm, ch5), p.st("gruel", [], "( ( %s e. Univ /\\ _om e. %s /\\ %s e. _om ) -> %s e. %s )" % (LUK, LUK, Mm, Mm, LUK))], "%s e. %s" % (Mm, LUK))
        oU = c5.st("syl3anc", [uU, tU, c5.st("a1i", [o2], "1o e. 2o"), p.st("gruel", [], "( ( %s e. Univ /\\ 2o e. %s /\\ 1o e. 2o ) -> 1o e. %s )" % (LUK, LUK, LUK))], "1o e. %s" % LUK)
        zU = c5.st("syl3anc", [uU, tU, c5.st("a1i", [p.st("0el2o", [], "(/) e. 2o")], "(/) e. 2o"), p.st("gruel", [], "( ( %s e. Univ /\\ 2o e. %s /\\ (/) e. 2o ) -> (/) e. %s )" % (LUK, LUK, LUK))], "(/) e. %s" % LUK)
        pin = c5.st("syl2anc", [c5.st("jca", [c5.st("3jca", [c5.get("S e. %s" % D1), up(p, r0, "%s e. %s" % (R0, D2), ch5), c5.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)),
                                              c5.st("jca", [c5.st("jca", [c5.get("%s e. KEx" % Aa), c5.get(KPS(Aa, NN))], "( %s e. KEx /\\ %s )" % (Aa, KPS(Aa, NN))), c5.st("jca", [c5.get("%s e. _om" % Pp), c5.get("%s e. _om" % Qq)], "( %s e. _om /\\ %s e. _om )" % (Pp, Qq))],
                                                    "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) )" % (Aa, KPS(Aa, NN), Pp, Qq))],
                                        "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (D1, R0, D2, D3, Aa, KPS(Aa, NN), Pp, Qq)),
                                up(p, xX, "x e. %s" % XT(Aa, NN, R0), [c3.H, c5.H]),
                                p.st("kparxt", [], "( ( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ x e. %s ) -> %s e. %s )" % (
                                    D1, R0, D2, D3, Aa, KPS(Aa, NN), Pp, Qq, XT(Aa, NN, R0), PARt("x", Qq), XT(Aa, Pp, R0)))], "%s e. %s" % (PARt("x", Qq), XT(Aa, Pp, R0)))
        g4m = c5.st("mpd", [ne, c5.get(G4)], "A. g e. %s A. o e. %s A. k e. %s A. q e. %s %s e. %s" % (XT(Aa, Pp, R0), Mm, fo("o"), XT(BD(Co("o"), Pp), "k", "g"), KI(DM(BD(Co("o"), Pp), "k"), WS("q")), LUK))
        dsy = rsp_at(p, c5, "g", PARt("x", Qq), XT(Aa, Pp, R0), lambda g: "A. o e. %s A. k e. %s A. q e. %s %s e. %s" % (Mm, fo("o"), XT(BD(Co("o"), Pp), "k", g), KI(DM(BD(Co("o"), Pp), "k"), WS("q")), LUK), g4m, pin)
        KH = (((("S e. %s" % D1, "T e. %s" % D3), ("%s e. Univ" % LUK, "%s e. %s" % (Mm, LUK), ("1o e. %s" % LUK, "(/) e. %s" % LUK))), ((("D e. _V", "%s e. _om" % Qq), G3, "x e. %s" % D2), DOMSY("x", LUK))))
        fu = c5.st("syl2anc", [c5.st("jca", [c5.st("jca", [c5.get("S e. %s" % D1), c5.get("T e. %s" % D3)], "( S e. %s /\\ T e. %s )" % (D1, D3)), c5.st("3jca", [uU, mU, c5.st("jca", [oU, zU], "( 1o e. %s /\\ (/) e. %s )" % (LUK, LUK))], tstr(KH[0][1]))], tstr(KH[0])),
                               c5.st("jca", [c5.st("3jca", [c5.st("jca", [c5.get("D e. _V"), c5.get("%s e. _om" % Qq)], "( D e. _V /\\ %s e. _om )" % Qq), c5.get(G3), up(p, xD, "x e. %s" % D2, [c3.H, c5.H])], tstr(KH[1][0])), dsy], tstr(KH[1])),
                               p.st("kfsu", [], "( ( %s /\\ %s ) -> %s e. %s )" % (tstr(KH[0]), tstr(KH[1]), FS("D", "S", "T", "x"), LUK))],
                   "%s e. %s" % (FS("D", "S", "T", "x"), LUK))
        cB = c5.st("eleqtrrd", [fu, lsn], "%s e. ( LSort ` %s )" % (FS("D", "S", "T", "x"), EVu))
        ic = p.st("ifclda", [cA, cB], "( %s -> %s e. ( LSort ` %s ) )" % (c3.H, FV("x"), EVu))
        g1 = c3.st("eqeltrd", [f, ic], "( %s ` x ) e. ( LSort ` %s )" % (FI, EVu))
        return c3.st("eleqtrrd", [g1, ks], "( %s ` x ) e. %s" % (FI, KI(BD(Aa, NN), WS("x"))))
    hyp = ral_intro(p, c, "q", "x", XT(Aa, NN, R0), lambda q: "( %s ` %s ) e. %s" % (FI, q, KI(BD(Aa, NN), WS(q))), px)
    # kcutyp
    HYP = lambda e, r: "A. q e. %s ( %s ` q ) e. %s" % (XT(e, NN, r), FI, KI(BD(e, NN), WS("q")))
    CON = lambda e, r: "( ( KCu ` %s ) ` <. %s , <. %s , %s >. >. ) e. %s" % (e, NN, FI, WS(r), KI(e, WS(r)))
    body = lambda e, r: "( ( %s /\\ %s ) -> %s )" % (KPS(e, NN), HYP(e, r), CON(e, r))
    k = p.st("kcutyp", [], "( %s e. _om -> ( ( ( S e. %s /\\ T e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NN, D1, D3, FI, FD, D2, body("e", "r")))
    allr = c.st("sylc", [nN, c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), fiD], "( ( S e. %s /\\ T e. %s ) /\\ %s e. %s )" % (D1, D3, FI, FD)), k], "A. e e. KEx A. r e. %s %s" % (D2, body("e", "r")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (Aa, body("e", "r"), body(Aa, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, body(Aa, "r"), body(Aa, R0)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (Aa, R0, D2, D2, body("e", "r"), body(Aa, R0)))
    b = c.st("sylc", [c.st("jca", [sA, r0], "( %s e. KEx /\\ %s e. %s )" % (Aa, R0, D2)), allr, r2s], body(Aa, R0))
    cn = c.st("mpd", [c.st("jca", [kp, hyp], "( %s /\\ %s )" % (KPS(Aa, NN), HYP(Aa, R0))), b], CON(Aa, R0))
    c.st("eqeltrd", [vS, cn], "( %s ` S ) e. %s" % (VI("D", "T"), KI(Aa, WS(R0))))
    p.done()


if __name__ == "__main__":
    gen_kr0()
    gen_kbdcmp()
    gen_kpsbd()
    gen_kparxt()
    gen_kculwc()
    gen_kfslw()
    gen_kcugruc()
    gen_kfsu()
    gen_nnunicl()
    gen_kvityp()
    open("k15c.msrc", "w").write("\n".join(kh.L) + "\n")
