#!/usr/bin/env python3
"""Step 4e (k57, twentieth part): a model of the extension by a structure's
projections and entries.  At an assignment ` U ` that models 4a's
extension, gives the former and the constructor 4a's values and the
projection names the values ` KVp ` , the projections' types hold at
every level valuation and tail ( kmpy : k57i's ` kpyty ` at ` R0 ` and
closedness), and so do the eta entry ( kmee ) and the reduction entries
( kmpr ); so ` U ` models the environment with the projection constants
and the entries added ( kmodsu , by k20's ` kmodx1 ` and ` kmodx2 ` ).
Writes k57t.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import W, KI, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16b import Pp, Is, As, Ks, Mm, GC, GCo
from k20c import EXT, KVCALL
import k57d
from k57c import C0, NF
from k57e import G2_0
from k57h import STH, PRJH, PYJ, KVPJ, NPF, st0
import k57i
import k57m
import k57n
import k57o
import k57q
import k57s
from kasm import apply, build, tinst, tsub
del kh.L[:]

NS = "suc %s" % Pp
UZ = k57d.UZ
UZl = lambda l: tsub(UZ, {"S": l})
UZA = "A. l' e. %s %s" % (D1, UZl("l'"))
S0 = ((("T e. %s" % D3, "U e. %s" % D3), STH[0][1], STH[0][2]), (STH[1][0], STH[1][1], UZA))
KMODSU_H = (S0, (PRJH, KVCALL), ("U KMod %s" % EXT, CL(As, "(/)")))
UVJ = "A. j e. %s ( U ` ( N ` j ) ) = %s" % (NF, KVPJ("j"))
K0 = Ks("(/)")
Wsf = lambda s, f: W(s, f, "U")
EL, ER, EY = k57m.EL, k57m.ER, k57m.EY
PRLk = lambda k: tsub(k57n.PRL, {"K": k})
PRRk = lambda k: tsub(k57n.PRR, {"K": k})
PRYk = lambda k: tsub(k57o.PRY, {"K": k})


def base_facts(p, c):
    """st0's facts and the facts of the closedness lemmas"""
    f = st0(p, c)
    gc0 = rsp_at(p, c, "j'", "(/)", Mm, GCo, c.get(GC), f["z1"])
    f["k0"] = c.st("simp1d", [c.st("simprd", [gc0], G2_0)], "%s e. _om" % K0)
    f["r0"] = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    f["FX"] = {"%s e. _om" % NF: f["sF"], KPS(As, Pp): f["kpP"], "%s e. KEx" % C0: f["cK"], KPS(C0, NPF): f["kpC"], "%s e. _om" % K0: f["k0"]}
    return f


def tail_eq(p, c, X, xK, clX, s, sl, f_, fl, r0l):
    """kdefcl0: ( H -> KI(X)(W(s, f, U)) = KI(X)(W(s, R0, U)) )"""
    HC = "( ( %s e. KEx /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ %s )" % (X, s, D1, D3, f_, D2, R0, D2, CL(X, "(/)"))
    h = c.st("3jca", [c.st("3jca", [xK, sl, c.get("U e. %s" % D3)], "( %s e. KEx /\\ %s e. %s /\\ U e. %s )" % (X, s, D1, D3)), c.st("jca", [fl, r0l], "( %s e. %s /\\ %s e. %s )" % (f_, D2, R0, D2)), clX], HC)
    return c.st("syl", [h, p.st("kdefcl0", [], "( %s -> %s = %s )" % (HC, KI(X, Wsf(s, f_)), KI(X, Wsf(s, R0))))], "%s = %s" % (KI(X, Wsf(s, f_)), KI(X, Wsf(s, R0))))


KMPYB = lambda k, s, f: "( ( U ` ( N ` %s ) ) ` %s ) e. %s" % (k, s, KI(PYJ(k), Wsf(s, f)))
KMPY = "A. k e. %s A. s e. %s A. f e. %s %s" % (NF, D1, D2, KMPYB("k", "s", "f"))


def gen_kmpy():
    p = P("kmpy", "At a model of a structure's step, the values of the projection constants lie in their types at every level valuation and tail.")
    c = Ctx(p, KMODSU_H)
    f = base_facts(p, c)
    clpy = apply(p, c, "kclpy", k57q.KCLPY_H, k57q.KCLPY, f["FX"])
    pyex = apply(p, c, "kpyex", k57s.KPYEX_H, k57s.KPYEX, f["FX"])
    EXB = lambda k: "( %s e. KEx /\\ %s )" % (PYJ(k), KPS(PYJ(k), NS))

    def pk(c2):
        ch2 = [c.H, c2.H]
        bN = c2.get("b e. %s" % NF)
        clb = rsp_at(p, c2, "k", "b", NF, lambda k: CL(PYJ(k), "(/)"), up(p, clpy, k57q.KCLPY, ch2), bN)
        exb = c2.st("simpld", [rsp_at(p, c2, "c'", "b", NF, EXB, up(p, pyex, k57s.KPYEX, ch2), bN)], "%s e. KEx" % PYJ("b"))
        uvb = rsp_at(p, c2, "j", "b", NF, lambda j: "( U ` ( N ` %s ) ) = %s" % (j, KVPJ(j)), c2.get(UVJ), bN)

        def ps(c3):
            ch3 = [c2.H, c3.H]
            sD = c3.get("s e. %s" % D1)
            uzs = rsp_at(p, c3, "l'", "s", D1, UZl, c3.get(UZA), sD)
            MS = {"S": "s"}
            ty = apply(p, c3, "kpyty", tinst(k57i.KPYTY_H, MS), tsub(k57i.KPYTY, MS), {UZl("s"): uzs})
            assert tsub(k57i.KPYTY, MS) == "A. k e. %s ( %s ` s ) e. %s" % (NF, KVPJ("k"), KI(PYJ("k"), Wsf("s", R0)))
            tyb = rsp_at(p, c3, "k", "b", NF, lambda k: "( %s ` s ) e. %s" % (KVPJ(k), KI(PYJ(k), Wsf("s", R0))), ty, up(p, bN, "b e. %s" % NF, ch3))
            e1 = c3.st("fveq1d", [up(p, uvb, "( U ` ( N ` b ) ) = %s" % KVPJ("b"), ch3)], "( ( U ` ( N ` b ) ) ` s ) = ( %s ` s )" % KVPJ("b"))
            m0 = c3.st("eqeltrd", [e1, tyb], KMPYB("b", "s", R0))

            def pf(c4):
                ch4 = [c2.H, c3.H, c4.H]
                dc = tail_eq(p, c4, PYJ("b"), up(p, exb, "%s e. KEx" % PYJ("b"), ch4), up(p, clb, CL(PYJ("b"), "(/)"), ch4), "s", up(p, sD, "s e. %s" % D1, [c3.H, c4.H]),
                             "f", c4.get("f e. %s" % D2), up(p, f["r0"], "%s e. %s" % (R0, D2), [c.H] + ch4))
                return c4.st("eleqtrrd", [up(p, m0, KMPYB("b", "s", R0), [c3.H, c4.H]), dc], KMPYB("b", "s", "f"))
            return ral_intro(p, c3, "f", "f", D2, lambda v: KMPYB("b", "s", v), pf)
        return ral_intro(p, c2, "s", "s", D1, lambda v: "A. f e. %s %s" % (D2, KMPYB("b", v, "f")), ps)
    ral_intro(p, c, "k", "b", NF, lambda k: "A. s e. %s A. f e. %s %s" % (D1, D2, KMPYB(k, "s", "f")), pk)
    p.done()


ENB = lambda a, b, r, s, f: "( %s = %s /\\ %s e. %s )" % (KI(a, Wsf(s, f)), KI(b, Wsf(s, f)), KI(a, Wsf(s, f)), KI(r, Wsf(s, f)))
KMEE = "A. s e. %s A. f e. %s %s" % (D1, D2, ENB(EL, ER, EY, "s", "f"))


def ent_tail(p, c, sides, cls, exs, base, s, sl, f_, fl, r0l):
    """from ENB(a, b, r, s, R0) get ENB(a, b, r, s, f) by kdefcl0 on each of a , b , r"""
    a, b, r = sides
    st = ENB(a, b, r, s, R0)
    lab = base
    for X, xK, clX in zip(sides, exs, cls):
        e = tail_eq(p, c, X, xK, clX, s, sl, f_, fl, r0l)
        lab, st = rw(p, c, lab, st, c.st("eqcomd", [e], "%s = %s" % (KI(X, Wsf(s, R0)), KI(X, Wsf(s, f_)))), KI(X, Wsf(s, R0)), KI(X, Wsf(s, f_)))
    assert st == ENB(a, b, r, s, f_), st
    return lab


def gen_kmee():
    p = P("kmee", "At a model of a structure's step, the eta entry holds at every level valuation and tail.")
    c = Ctx(p, KMODSU_H)
    f = base_facts(p, c)
    cl = apply(p, c, "kclee", k57q.KCLEE_H, k57q.KCLEE, f["FX"])
    X3 = (EL, ER, EY)
    parts = [c.st(r_, [cl], k57q.EXCL(X)) for r_, X in zip(("simp1d", "simp2d", "simp3d"), X3)]
    exs = [c.st("simpld", [q], "%s e. KEx" % X) for q, X in zip(parts, X3)]
    cls = [c.st("simprd", [q], CL(X, "(/)")) for q, X in zip(parts, X3)]

    def ps(c3):
        ch3 = [c.H, c3.H]
        sD = c3.get("s e. %s" % D1)
        uzs = rsp_at(p, c3, "l'", "s", D1, UZl, c3.get(UZA), sD)
        MS = {"S": "s"}
        et = apply(p, c3, "keeta", tinst(k57m.KEETA_H, MS), tsub(k57m.KEETA, MS), {UZl("s"): uzs})
        assert tsub(k57m.KEETA, MS) == ENB(EL, ER, EY, "s", R0)

        def pf(c4):
            ch4 = [c.H, c3.H, c4.H]
            return ent_tail(p, c4, X3, [up(p, x, CL(X, "(/)"), ch4) for x, X in zip(cls, X3)], [up(p, x, "%s e. KEx" % X, ch4) for x, X in zip(exs, X3)],
                            up(p, et, ENB(EL, ER, EY, "s", R0), [c3.H, c4.H]), "s", up(p, sD, "s e. %s" % D1, [c3.H, c4.H]), "f", c4.get("f e. %s" % D2), up(p, f["r0"], "%s e. %s" % (R0, D2), ch4))
        return ral_intro(p, c3, "f", "f", D2, lambda v: ENB(EL, ER, EY, "s", v), pf)
    ral_intro(p, c, "s", "s", D1, lambda v: "A. f e. %s %s" % (D2, ENB(EL, ER, EY, v, "f")), ps)
    p.done()


KMPR = "A. k e. %s A. s e. %s A. f e. %s %s" % (NF, D1, D2, ENB(PRLk("k"), PRRk("k"), PRYk("k"), "s", "f"))


def gen_kmpr():
    p = P("kmpr", "At a model of a structure's step, the reduction entries hold at every level valuation and tail.")
    c = Ctx(p, KMODSU_H)
    f = base_facts(p, c)

    def pk(c2):
        ch2 = [c.H, c2.H]
        bN = c2.get("b e. %s" % NF)
        MB = {"K": "b"}
        fx = {k_: up(p, v_, k_, ch2) for k_, v_ in f["FX"].items()}
        fx["b e. %s" % NF] = bN
        cl = apply(p, c2, "kclpr", tinst(k57q.KCLPR_H, MB), tsub(k57q.KCLPR, MB), fx)
        X3 = (PRLk("b"), PRRk("b"), PRYk("b"))
        parts = [c2.st(r_, [cl], k57q.EXCL(X)) for r_, X in zip(("simp1d", "simp2d", "simp3d"), X3)]
        exs = [c2.st("simpld", [q], "%s e. KEx" % X) for q, X in zip(parts, X3)]
        cls = [c2.st("simprd", [q], CL(X, "(/)")) for q, X in zip(parts, X3)]

        def ps(c3):
            ch3 = [c2.H, c3.H]
            sD = c3.get("s e. %s" % D1)
            uzs = rsp_at(p, c3, "l'", "s", D1, UZl, c3.get(UZA), sD)
            MS = {"S": "s", "K": "b"}
            pr = apply(p, c3, "kprred", tinst(k57o.KPRRED_H, MS), tsub(k57o.KPRRED, MS), {UZl("s"): uzs, "b e. %s" % NF: up(p, bN, "b e. %s" % NF, ch3)})
            assert tsub(k57o.KPRRED, MS) == ENB(X3[0], X3[1], X3[2], "s", R0)

            def pf(c4):
                ch4 = [c2.H, c3.H, c4.H]
                return ent_tail(p, c4, X3, [up(p, x, CL(X, "(/)"), ch4) for x, X in zip(cls, X3)], [up(p, x, "%s e. KEx" % X, ch4) for x, X in zip(exs, X3)],
                                up(p, pr, ENB(X3[0], X3[1], X3[2], "s", R0), [c3.H, c4.H]), "s", up(p, sD, "s e. %s" % D1, [c3.H, c4.H]), "f", c4.get("f e. %s" % D2),
                                up(p, f["r0"], "%s e. %s" % (R0, D2), [c.H] + ch4))
            return ral_intro(p, c3, "f", "f", D2, lambda v: ENB(X3[0], X3[1], X3[2], "s", v), pf)
        return ral_intro(p, c2, "s", "s", D1, lambda v: "A. f e. %s %s" % (D2, ENB(X3[0], X3[1], X3[2], v, "f")), ps)
    ral_intro(p, c, "k", "b", NF, lambda k: "A. s e. %s A. f e. %s %s" % (D1, D2, ENB(PRLk(k), PRRk(k), PRYk(k), "s", "f")), pk)
    p.done()


PCS = "ran ( k e. %s |-> <. ( N ` k ) , <. L , %s >. >. )" % (NF, PYJ("k"))
ETA = "<. L , <. %s , <. %s , %s >. >. >." % (EL, ER, EY)
PRE = lambda k: "<. L , <. %s , <. %s , %s >. >. >." % (PRLk(k), PRRk(k), PRYk(k))
ENTS = "( { %s } u. ran ( k e. %s |-> %s ) )" % (ETA, NF, PRE("k"))
E1 = "<. ( ( 1st ` %s ) u. %s ) , ( 2nd ` %s ) >." % (EXT, PCS, EXT)
EXTS = "<. ( ( 1st ` %s ) u. %s ) , ( ( 2nd ` %s ) u. %s ) >." % (EXT, PCS, EXT, ENTS)
KMODSU = "U KMod %s" % EXTS
C1 = "<. p , <. q , r >. >."
C2 = "<. q , <. a , <. b , r >. >. >."
G1 = "A. s e. %s A. f e. %s ( ( U ` p ) ` s ) e. %s" % (D1, D2, KI("r", Wsf("s", "f")))
G2 = "A. s e. %s A. f e. %s %s" % (D1, D2, ENB("a", "b", "r", "s", "f"))


def opth2(p, c, A, B, Al, Bl, C, D, eqlab):
    """( H -> ( A = C /\\ B = D ) ) from ( H -> <. A , B >. = <. C , D >. ) with closed labels A e. _V , B e. _V"""
    return c.st("sylib", [eqlab, p.st("opth", [Al, Bl], "( <. %s , %s >. = <. %s , %s >. <-> ( %s = %s /\\ %s = %s ) )" % (A, B, C, D, A, C, B, D))], "( %s = %s /\\ %s = %s )" % (A, C, B, D))


def gen_kmodsu():
    p = P("kmodsu", "An assignment that models 4a's extension by a structure and gives the projection names the values ` KVp ` models the extension with the projection constants and the entries.")
    c = Ctx(p, KMODSU_H)
    g = c.get
    m1 = apply(p, c, "kmpy", KMODSU_H, KMPY, {})
    m2 = apply(p, c, "kmee", KMODSU_H, KMEE, {})
    m3 = apply(p, c, "kmpr", KMODSU_H, KMPR, {})
    nfV = p.st("fvex", [], "%s e. _V" % NF)
    # ---- the constants
    PB = lambda k: "<. ( N ` %s ) , <. L , %s >. >." % (k, PYJ(k))
    MPT1 = "( k e. %s |-> %s )" % (NF, PB("k"))
    c1 = Ctx(p, (c.t, "p e. _om"))
    c2 = Ctx(p, (c1.t, "q e. _om"))
    c3 = Ctx(p, (c2.t, "r e. KEx"))
    c4 = Ctx(p, (c3.t, "%s e. %s" % (C1, PCS)))
    erm = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % C1), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPT1, MPT1))], "( %s e. _V -> ( %s e. %s <-> E. k e. %s %s = %s ) )" % (C1, C1, PCS, NF, C1, PB("k")))],
               "( %s e. %s <-> E. k e. %s %s = %s )" % (C1, PCS, NF, C1, PB("k")))
    ex1 = c4.st("sylib", [c4.get("%s e. %s" % (C1, PCS)), erm], "E. k e. %s %s = %s" % (NF, C1, PB("k")))
    ex1b = c4.st("sylib", [ex1, p.st("cbvrexvw", [p.st("!cong", [], "( k = h' -> ( %s = %s <-> %s = %s ) )" % (C1, PB("k"), C1, PB("h'")))],
                                     "( E. k e. %s %s = %s <-> E. h' e. %s %s = %s )" % (NF, C1, PB("k"), NF, C1, PB("h'")))], "E. h' e. %s %s = %s" % (NF, C1, PB("h'")))
    c5 = Ctx(p, (c4.t, "h' e. %s" % NF))
    c6 = Ctx(p, (c5.t, "%s = %s" % (C1, PB("h'"))))
    ch6 = [c.H, c1.H, c2.H, c3.H, c4.H, c5.H, c6.H]
    o1 = opth2(p, c6, "p", "<. q , r >.", p.st("vex", [], "p e. _V"), p.st("opex", [], "<. q , r >. e. _V"), "( N ` h' )", "<. L , %s >." % PYJ("h'"), c6.get("%s = %s" % (C1, PB("h'"))))
    pe = c6.st("simpld", [o1], "p = ( N ` h' )")
    o2 = opth2(p, c6, "q", "r", p.st("vex", [], "q e. _V"), p.st("vex", [], "r e. _V"), "L", PYJ("h'"), c6.st("simprd", [o1], "<. q , r >. = <. L , %s >." % PYJ("h'")))
    re_ = c6.st("simprd", [o2], "r = %s" % PYJ("h'"))
    BODY1 = lambda k: "A. s e. %s A. f e. %s %s" % (D1, D2, KMPYB(k, "s", "f"))
    mk = rsp_at(p, c6, "k", "h'", NF, BODY1, up(p, m1, KMPY, ch6), up(p, c5.get("h' e. %s" % NF), "h' e. %s" % NF, [c5.H, c6.H]))
    r1, r1t = rw(p, c6, mk, BODY1("h'"), c6.st("eqcomd", [pe], "( N ` h' ) = p"), "( N ` h' )", "p")
    r2, r2t = rw(p, c6, r1, r1t, c6.st("eqcomd", [re_], "%s = r" % PYJ("h'")), PYJ("h'"), "r")
    assert r2t == G1, r2t
    i5 = p.st("ex", [r2], "( %s -> ( %s = %s -> %s ) )" % (c5.H, C1, PB("h'"), G1))
    r4 = p.st("rexlimdva", [i5], "( %s -> ( E. h' e. %s %s = %s -> %s ) )" % (c4.H, NF, C1, PB("h'"), G1))
    g4 = c4.st("mpd", [ex1b, r4], G1)
    I1 = "( %s e. %s -> %s )" % (C1, PCS, G1)
    i3 = p.st("ex", [g4], "( %s -> %s )" % (c3.H, I1))
    a3 = p.st("ralrimiva", [i3], "( %s -> A. r e. KEx %s )" % (c2.H, I1))
    a2 = p.st("ralrimiva", [a3], "( %s -> A. q e. _om A. r e. KEx %s )" % (c1.H, I1))
    H1X = "A. p e. _om A. q e. _om A. r e. KEx %s" % I1
    a1 = p.st("ralrimiva", [a2], "( %s -> %s )" % (c.H, H1X))
    pcsV = p.st("rnex", [p.st("mptex", [nfV], "%s e. _V" % MPT1)], "%s e. _V" % PCS)
    HK1 = "( ( U KMod %s /\\ %s e. _V ) /\\ %s )" % (EXT, PCS, H1X)
    km1 = c.st("syl", [c.st("jca", [c.st("jca", [g("U KMod %s" % EXT), c.st("a1i", [pcsV], "%s e. _V" % PCS)], "( U KMod %s /\\ %s e. _V )" % (EXT, PCS)), a1], HK1),
                       p.st("kmodx1", [], "( %s -> U KMod %s )" % (HK1, E1))], "U KMod %s" % E1)
    # ---- the entries
    RAN2 = "ran ( k e. %s |-> %s )" % (NF, PRE("k"))
    MPT2 = "( k e. %s |-> %s )" % (NF, PRE("k"))
    assert ENTS == "( { %s } u. %s )" % (ETA, RAN2)
    d1 = Ctx(p, (c.t, "q e. _om"))
    d2 = Ctx(p, (d1.t, "a e. KEx"))
    d3 = Ctx(p, (d2.t, "b e. KEx"))
    d4 = Ctx(p, (d3.t, "r e. KEx"))
    d5 = Ctx(p, (d4.t, "%s e. %s" % (C2, ENTS)))
    un = d5.st("sylib", [d5.get("%s e. %s" % (C2, ENTS)), p.st("elun", [], "( %s e. %s <-> ( %s e. { %s } \\/ %s e. %s ) )" % (C2, ENTS, C2, ETA, C2, RAN2))],
               "( %s e. { %s } \\/ %s e. %s )" % (C2, ETA, C2, RAN2))
    c2V = p.st("opex", [], "%s e. _V" % C2)

    def three(cc, X, Y_, Z_, eqlab):
        """( q = L , a = X , b = Y , r = Z ) from <. q , <. a , <. b , r >. >. >. = <. L , <. X , <. Y , Z >. >. >."""
        q1 = opth2(p, cc, "q", "<. a , <. b , r >. >.", p.st("vex", [], "q e. _V"), p.st("opex", [], "<. a , <. b , r >. >. e. _V"), "L", "<. %s , <. %s , %s >. >." % (X, Y_, Z_), eqlab)
        q2 = opth2(p, cc, "a", "<. b , r >.", p.st("vex", [], "a e. _V"), p.st("opex", [], "<. b , r >. e. _V"), X, "<. %s , %s >." % (Y_, Z_),
                   cc.st("simprd", [q1], "<. a , <. b , r >. >. = <. %s , <. %s , %s >. >." % (X, Y_, Z_)))
        q3 = opth2(p, cc, "b", "r", p.st("vex", [], "b e. _V"), p.st("vex", [], "r e. _V"), Y_, Z_, cc.st("simprd", [q2], "<. b , r >. = <. %s , %s >." % (Y_, Z_)))
        return cc.st("simpld", [q2], "a = %s" % X), cc.st("simpld", [q3], "b = %s" % Y_), cc.st("simprd", [q3], "r = %s" % Z_)

    def to_abr(cc, lab, X, Y_, Z_, ae, be, re2):
        st = "A. s e. %s A. f e. %s %s" % (D1, D2, ENB(X, Y_, Z_, "s", "f"))
        l1, st = rw(p, cc, lab, st, cc.st("eqcomd", [ae], "%s = a" % X), X, "a")
        l2, st = rw(p, cc, l1, st, cc.st("eqcomd", [be], "%s = b" % Y_), Y_, "b")
        l3, st = rw(p, cc, l2, st, cc.st("eqcomd", [re2], "%s = r" % Z_), Z_, "r")
        assert st == G2, st
        return l3
    # the eta entry
    e6 = Ctx(p, (d5.t, "%s e. { %s }" % (C2, ETA)))
    che6 = [c.H, d1.H, d2.H, d3.H, d4.H, d5.H, e6.H]
    sn = e6.st("sylib", [e6.get("%s e. { %s }" % (C2, ETA)), p.st("elsn", [c2V], "( %s e. { %s } <-> %s = %s )" % (C2, ETA, C2, ETA))], "%s = %s" % (C2, ETA))
    ae, be, re2 = three(e6, EL, ER, EY, sn)
    ge = to_abr(e6, up(p, m2, KMEE, che6), EL, ER, EY, ae, be, re2)
    i6 = p.st("ex", [ge], "( %s -> ( %s e. { %s } -> %s ) )" % (d5.H, C2, ETA, G2))
    # the reduction entries
    f6 = Ctx(p, (d5.t, "%s e. %s" % (C2, RAN2)))
    erm2 = p.st("ax-mp", [c2V, p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPT2, MPT2))], "( %s e. _V -> ( %s e. %s <-> E. k e. %s %s = %s ) )" % (C2, C2, RAN2, NF, C2, PRE("k")))],
                "( %s e. %s <-> E. k e. %s %s = %s )" % (C2, RAN2, NF, C2, PRE("k")))
    fx = f6.st("sylib", [f6.get("%s e. %s" % (C2, RAN2)), erm2], "E. k e. %s %s = %s" % (NF, C2, PRE("k")))
    fxb = f6.st("sylib", [fx, p.st("cbvrexvw", [p.st("!cong", [], "( k = h' -> ( %s = %s <-> %s = %s ) )" % (C2, PRE("k"), C2, PRE("h'")))],
                                   "( E. k e. %s %s = %s <-> E. h' e. %s %s = %s )" % (NF, C2, PRE("k"), NF, C2, PRE("h'")))], "E. h' e. %s %s = %s" % (NF, C2, PRE("h'")))
    f7 = Ctx(p, (f6.t, "h' e. %s" % NF))
    f8 = Ctx(p, (f7.t, "%s = %s" % (C2, PRE("h'"))))
    chf8 = [c.H, d1.H, d2.H, d3.H, d4.H, d5.H, f6.H, f7.H, f8.H]
    ae, be, re2 = three(f8, PRLk("h'"), PRRk("h'"), PRYk("h'"), f8.get("%s = %s" % (C2, PRE("h'"))))
    BODY3 = lambda k: "A. s e. %s A. f e. %s %s" % (D1, D2, ENB(PRLk(k), PRRk(k), PRYk(k), "s", "f"))
    m3h = rsp_at(p, f8, "k", "h'", NF, BODY3, up(p, m3, KMPR, chf8), up(p, f7.get("h' e. %s" % NF), "h' e. %s" % NF, [f7.H, f8.H]))
    gr = to_abr(f8, m3h, PRLk("h'"), PRRk("h'"), PRYk("h'"), ae, be, re2)
    i8 = p.st("ex", [gr], "( %s -> ( %s = %s -> %s ) )" % (f7.H, C2, PRE("h'"), G2))
    r7 = p.st("rexlimdva", [i8], "( %s -> ( E. h' e. %s %s = %s -> %s ) )" % (f6.H, NF, C2, PRE("h'"), G2))
    g6 = f6.st("mpd", [fxb, r7], G2)
    i6b = p.st("ex", [g6], "( %s -> ( %s e. %s -> %s ) )" % (d5.H, C2, RAN2, G2))
    g5 = d5.st("mpjaod", [i6, i6b, un], G2)
    I2 = "( %s e. %s -> %s )" % (C2, ENTS, G2)
    j4 = p.st("ex", [g5], "( %s -> %s )" % (d4.H, I2))
    b4 = p.st("ralrimiva", [j4], "( %s -> A. r e. KEx %s )" % (d3.H, I2))
    b3 = p.st("ralrimiva", [b4], "( %s -> A. b e. KEx A. r e. KEx %s )" % (d2.H, I2))
    b2 = p.st("ralrimiva", [b3], "( %s -> A. a e. KEx A. b e. KEx A. r e. KEx %s )" % (d1.H, I2))
    H2X = "A. q e. _om A. a e. KEx A. b e. KEx A. r e. KEx %s" % I2
    b1 = p.st("ralrimiva", [b2], "( %s -> %s )" % (c.H, H2X))
    entsV = p.st("unex", [p.st("snex", [], "{ %s } e. _V" % ETA), p.st("rnex", [p.st("mptex", [nfV], "%s e. _V" % MPT2)], "%s e. _V" % RAN2)], "%s e. _V" % ENTS)
    HK2 = "( ( U KMod %s /\\ %s e. _V ) /\\ %s )" % (E1, ENTS, H2X)
    R2 = "<. ( 1st ` %s ) , ( ( 2nd ` %s ) u. %s ) >." % (E1, E1, ENTS)
    km2 = c.st("syl", [c.st("jca", [c.st("jca", [km1, c.st("a1i", [entsV], "%s e. _V" % ENTS)], "( U KMod %s /\\ %s e. _V )" % (E1, ENTS)), b1], HK2),
                       p.st("kmodx2", [], "( %s -> U KMod %s )" % (HK2, R2))], "U KMod %s" % R2)
    A1S = "( ( 1st ` %s ) u. %s )" % (EXT, PCS)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` %s ) e. _V" % EXT), pcsV], "%s e. _V" % A1S)
    b1V = p.st("fvex", [], "( 2nd ` %s ) e. _V" % EXT)
    o1st = c.st("a1i", [p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (E1, A1S))], "( 1st ` %s ) = %s" % (E1, A1S))
    o2nd = c.st("a1i", [p.st("op2nd", [a1V, b1V], "( 2nd ` %s ) = ( 2nd ` %s )" % (E1, EXT))], "( 2nd ` %s ) = ( 2nd ` %s )" % (E1, EXT))
    k1, k1t = rw(p, c, km2, "U KMod %s" % R2, o1st, "( 1st ` %s )" % E1, A1S)
    k2, k2t = rw(p, c, k1, k1t, o2nd, "( 2nd ` %s )" % E1, "( 2nd ` %s )" % EXT)
    assert k2t == KMODSU, k2t
    p.done()


if __name__ == "__main__":
    gen_kmpy()
    gen_kmee()
    gen_kmpr()
    gen_kmodsu()
    open("k57t.msrc", "w").write("\n".join(kh.L) + "\n")
