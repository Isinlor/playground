#!/usr/bin/env python3
"""Step 4a (k18, closedness of the rule terms, first part): generic lemmas.
An expression with ` N ` leading binder types is closed below ` I ` iff its
binder domains are closed below ` I ` plus their depths and its body below
` I + N ` ( kcltel ); the same for a replaced body ( kclrc ); a closed head
applied to bound variables below ` I ` ( kclba ); an application spine with a
replaced head ( kclrs ); turning binder types into lambdas ( kclpl ).
Writes k18a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr, CL
from k13b import KPS, trep, rw, eq_sub, up
from k13c import TInd, Pi, ral_intro, rsp_at
from k14b import bd_pi, kps_sub
from k16a import BD, DM, RC, SPA, RS

BA = lambda h, c, s: "( ( KBa ` <. %s , %s >. ) ` %s )" % (h, c, s)
KPL = lambda e, n: "( ( KPl ` %s ) ` %s )" % (e, n)
CLv = lambda e, k: "( ( KCl ` %s ) ` %s )" % (e, k)
IF2 = lambda a, b: "if ( ( %s /\\ %s ) , 1o , (/) )" % (a, b)


def cl_eq(p, c, eqlab, a, b, k):
    """( H -> a = b ) gives ( H -> ( CL(a, k) <-> CL(b, k) ) )"""
    e = c.st("fveq1d", [c.st("fveq2d", [eqlab], "( KCl ` %s ) = ( KCl ` %s )" % (a, b))], "%s = %s" % (CLv(a, k), CLv(b, k)))
    return c.st("eqeq1d", [e], "( %s <-> %s )" % (CL(a, k), CL(b, k)))


def node_split(p, c, op, A_, B_, k, klab, va, vb):
    """( H -> ( CL(<. op , <. A , B >. >., k) <-> ( CL(A, k) /\\ CL(B, k or suc k) ) ) ) for op 3o, 4o, 5o"""
    X = "<. %s , <. %s , %s >. >." % (op, A_, B_)
    kb = k if op == "3o" else "suc %s" % k
    lem = {"3o": "kclav", "4o": "kcllv", "5o": "kclfv"}[op]
    IF = IF2(CL(A_, k), CL(B_, kb))
    e = c.st("syl", [klab, p.st(lem, [va, vb], "( %s e. _om -> %s = %s )" % (k, CLv(X, k), IF))], "%s = %s" % (CLv(X, k), IF))
    b = c.st("eqeq1d", [e], "( %s <-> %s = 1o )" % (CL(X, k), IF))
    return c.st("bitrd", [b, c.st("a1i", [p.st("kuif1o2", [], "( %s = 1o <-> ( %s /\\ %s ) )" % (IF, CL(A_, k), CL(B_, kb)))], "( %s = 1o <-> ( %s /\\ %s ) )" % (IF, CL(A_, k), CL(B_, kb)))],
                "( %s <-> ( %s /\\ %s ) )" % (CL(X, k), CL(A_, k), CL(B_, kb)))


def ral_suc(p, x, n, body):
    """|- ( A. x e. suc n body <-> ( A. x e. n body /\\ body[x:=n] ) ) (n a setvar)"""
    bn = trep(body, x, n)
    a = p.st("raleqi", [p.st("df-suc", [], "suc %s = ( %s u. { %s } )" % (n, n, n))], "( A. %s e. suc %s %s <-> A. %s e. ( %s u. { %s } ) %s )" % (x, n, body, x, n, n, body))
    b = p.st("ralunb", [], "( A. %s e. ( %s u. { %s } ) %s <-> ( A. %s e. %s %s /\\ A. %s e. { %s } %s ) )" % (x, n, n, body, x, n, body, x, n, body))
    s = p.st("ralsn", [p.st("vex", [], "%s e. _V" % n), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, n, body, bn))], "( A. %s e. { %s } %s <-> %s )" % (x, n, body, bn))
    s2 = p.st("anbi2i", [s], "( ( A. %s e. %s %s /\\ A. %s e. { %s } %s ) <-> ( A. %s e. %s %s /\\ %s ) )" % (x, n, body, x, n, body, x, n, body, bn))
    return p.st("bitri", [p.st("bitri", [a, b], "( A. %s e. suc %s %s <-> ( A. %s e. %s %s /\\ A. %s e. { %s } %s ) )" % (x, n, body, x, n, body, x, n, body)), s2],
                "( A. %s e. suc %s %s <-> ( A. %s e. %s %s /\\ %s ) )" % (x, n, body, x, n, body, bn))


def bd_suc(p, c, E, El, n, nl, kpsn, bp):
    """( H -> BD(E, suc n) = B' ) where bp = bd_pi(...) at n"""
    B_ = bp["B"]
    c1 = c.st("syl22anc", [El, kpsn, nl, c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"),
                           p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ 1o e. _om ) ) -> %s = %s )" % (E, KPS(E, n), n, BD(BD(E, n), "1o"), BD(E, "( %s +o 1o )" % n)))],
              "%s = %s" % (BD(BD(E, n), "1o"), BD(E, "( %s +o 1o )" % n)))
    no = c.st("syl", [nl, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (n, n))], "%s e. On" % n)
    s1 = c.st("syl", [no, p.st("oa1suc", [], "( %s e. On -> ( %s +o 1o ) = suc %s )" % (n, n, n))], "( %s +o 1o ) = suc %s" % (n, n))
    c2 = c.st("eqtrd", [c1, c.st("fveq2d", [s1], "%s = %s" % (BD(E, "( %s +o 1o )" % n), BD(E, "suc %s" % n)))], "%s = %s" % (BD(BD(E, n), "1o"), BD(E, "suc %s" % n)))
    d1 = c.st("fveq1d", [c.st("fveq2d", [bp["eq"]], "( KBd ` %s ) = ( KBd ` %s )" % (bp["BK"], bp["X5"]))], "%s = %s" % (BD(BD(E, n), "1o"), BD(bp["X5"], "1o")))
    d2 = c.st("a1i", [p.st("fveq2i", [p.st("df-1o", [], "1o = suc (/)")], "%s = %s" % (BD(bp["X5"], "1o"), BD(bp["X5"], "suc (/)")))], "%s = %s" % (BD(bp["X5"], "1o"), BD(bp["X5"], "suc (/)")))
    va, vb = p.st("fvex", [], "%s e. _V" % bp["A"]), p.st("fvex", [], "%s e. _V" % B_)
    d3 = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kbdsuc", [va, vb], "( (/) e. _om -> %s = %s )" % (BD(bp["X5"], "suc (/)"), BD(B_, "(/)")))], "%s = %s" % (BD(bp["X5"], "suc (/)"), BD(B_, "(/)")))],
                  "%s = %s" % (BD(bp["X5"], "suc (/)"), BD(B_, "(/)")))
    d4 = c.st("syl", [bp["bK"], p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (B_, BD(B_, "(/)"), B_))], "%s = %s" % (BD(B_, "(/)"), B_))
    d = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [d1, d2], "%s = %s" % (BD(BD(E, n), "1o"), BD(bp["X5"], "suc (/)"))), d3], "%s = %s" % (BD(BD(E, n), "1o"), BD(B_, "(/)"))), d4],
              "%s = %s" % (BD(BD(E, n), "1o"), B_))
    return c.st("eqtr3d", [c2, d], "%s = %s" % (BD(E, "suc %s" % n), B_))


# ------------------------------------------------------------------ kcltel
CLD = lambda E, I, o: CL(DM(E, o), "( %s +o %s )" % (I, o))
TELR = lambda E, I, N: "( A. o e. %s %s /\\ %s )" % (N, CLD(E, I, "o"), CL(BD(E, N), "( %s +o %s )" % (I, N)))
KCLTEL_H = lambda E, N, I: ("%s e. KEx" % E, ("%s e. _om" % N, KPS(E, N)), "%s e. _om" % I)
KCLTEL = lambda E, N, I: "( %s -> ( %s <-> %s ) )" % (tstr(KCLTEL_H(E, N, I)), CL(E, I), TELR(E, I, N))


def kcltel_at(p, c, E, El, N, Nl, kpl, I, Il):
    """( H -> ( CL(E, I) <-> TELR(E, I, N) ) )"""
    return c.st("syl3anc", [El, c.st("jca", [Nl, kpl], "( %s e. _om /\\ %s )" % (N, KPS(E, N))), Il, p.st("kcltel", [], KCLTEL(E, N, I))], "( %s <-> %s )" % (CL(E, I), TELR(E, I, N)))


def gen_kcltel():
    p = P("kcltel", "An expression with ` N ` leading binder types is closed below ` I ` iff the domain of each binder ` o ` is closed below ` I + o ` and the body after the ` N ` binders is closed below ` I + N ` .")
    TA_t = ("E e. KEx", "I e. _om")
    TA = tstr(TA_t)
    BDC = lambda m: CL(BD("E", m), "( I +o %s )" % m)
    BOD = lambda m: "( %s -> ( %s <-> %s ) )" % (KPS("E", m), CL("E", "I"), TELR("E", "I", m))
    PH = lambda m: "( %s -> %s )" % (TA, BOD(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    # base
    c0 = Ctx(p, TA_t)
    sE, sI = c0.get("E e. KEx"), c0.get("I e. _om")
    kb0 = c0.st("syl", [sE, p.st("kbd0", [], "( E e. KEx -> %s = E )" % BD("E", "(/)"))], "%s = E" % BD("E", "(/)"))
    n0 = c0.st("syl", [sI, p.st("nna0", [], "( I e. _om -> ( I +o (/) ) = I )")], "( I +o (/) ) = I")
    e1 = c0.st("fveq1d", [c0.st("fveq2d", [kb0], "( KCl ` %s ) = ( KCl ` E )" % BD("E", "(/)"))], "%s = %s" % (CLv(BD("E", "(/)"), "( I +o (/) )"), CLv("E", "( I +o (/) )")))
    e2 = c0.st("fveq2d", [n0], "%s = %s" % (CLv("E", "( I +o (/) )"), CLv("E", "I")))
    e3 = c0.st("eqtrd", [e1, e2], "%s = %s" % (CLv(BD("E", "(/)"), "( I +o (/) )"), CLv("E", "I")))
    b1 = c0.st("eqeq1d", [e3], "( %s <-> %s )" % (BDC("(/)"), CL("E", "I")))
    r0 = p.st("ral0", [], "A. o e. (/) %s" % CLD("E", "I", "o"))
    bt = p.st("biantrur", [r0], "( %s <-> %s )" % (BDC("(/)"), TELR("E", "I", "(/)")))
    b2 = c0.st("bitr3d", [b1, c0.st("a1i", [bt], "( %s <-> %s )" % (BDC("(/)"), TELR("E", "I", "(/)")))], "( %s <-> %s )" % (CL("E", "I"), TELR("E", "I", "(/)")))
    base = c0.st("a1d", [b2], BOD("(/)"))
    # step
    c = Ctx(p, ((("n e. _om", PH("n")), TA_t), KPS("E", "suc n")))
    sN, sE, sI, kps1 = c.get("n e. _om"), c.get("E e. KEx"), c.get("I e. _om"), c.get(KPS("E", "suc n"))
    kpn = kps_sub(p, c, "E", "n", kps1)
    ih0 = c.st("mpd", [c.get(TA), c.get(PH("n"))], BOD("n"))
    ih = c.st("mpd", [kpn, ih0], "( %s <-> %s )" % (CL("E", "I"), TELR("E", "I", "n")))
    bp = bd_pi(p, c, "E", sE, "n", sN, kps1)
    assert bp["A"] == DM("E", "n")
    bsuc = bd_suc(p, c, "E", sE, "n", sN, kpn, bp)
    In = "( I +o n )"
    iN = c.st("syl2anc", [sI, sN, p.st("nnacl", [], "( ( I e. _om /\\ n e. _om ) -> %s e. _om )" % In)], "%s e. _om" % In)
    va, vb = p.st("fvex", [], "%s e. _V" % bp["A"]), p.st("fvex", [], "%s e. _V" % bp["B"])
    x1 = cl_eq(p, c, bp["eq"], bp["BK"], bp["X5"], In)
    x2 = node_split(p, c, "5o", bp["A"], bp["B"], In, iN, va, vb)
    x12 = c.st("bitrd", [x1, x2], "( %s <-> ( %s /\\ %s ) )" % (BDC("n"), CL(bp["A"], In), CL(bp["B"], "suc %s" % In)))
    sa = c.st("syl2anc", [sI, sN, p.st("nnasuc", [], "( ( I e. _om /\\ n e. _om ) -> ( I +o suc n ) = suc %s )" % In)], "( I +o suc n ) = suc %s" % In)
    y1, y1t = rw(p, c, x12, "( %s <-> ( %s /\\ %s ) )" % (BDC("n"), CL(bp["A"], In), CL(bp["B"], "suc %s" % In)), c.st("eqcomd", [sa], "suc %s = ( I +o suc n )" % In), "suc %s" % In, "( I +o suc n )")
    # rewrite B' into BD(E, suc n)
    y2, y2t = rw(p, c, y1, y1t, c.st("eqcomd", [bsuc], "%s = %s" % (bp["B"], BD("E", "suc n"))), bp["B"], BD("E", "suc n"))
    assert y2t == "( %s <-> ( %s /\\ %s ) )" % (BDC("n"), CLD("E", "I", "n"), BDC("suc n")), y2t
    AN = "A. o e. n %s" % CLD("E", "I", "o")
    t2 = c.st("anbi2d", [y2], "( ( %s /\\ %s ) <-> ( %s /\\ ( %s /\\ %s ) ) )" % (AN, BDC("n"), AN, CLD("E", "I", "n"), BDC("suc n")))
    t12 = c.st("bitrd", [ih, t2], "( %s <-> ( %s /\\ ( %s /\\ %s ) ) )" % (CL("E", "I"), AN, CLD("E", "I", "n"), BDC("suc n")))
    rs = ral_suc(p, "o", "n", CLD("E", "I", "o"))
    t3 = p.st("anass", [], "( ( ( %s /\\ %s ) /\\ %s ) <-> ( %s /\\ ( %s /\\ %s ) ) )" % (AN, CLD("E", "I", "n"), BDC("suc n"), AN, CLD("E", "I", "n"), BDC("suc n")))
    t4 = p.st("anbi1i", [rs], "( %s <-> ( ( %s /\\ %s ) /\\ %s ) )" % (TELR("E", "I", "suc n"), AN, CLD("E", "I", "n"), BDC("suc n")))
    t34 = p.st("bitri", [t4, t3], "( %s <-> ( %s /\\ ( %s /\\ %s ) ) )" % (TELR("E", "I", "suc n"), AN, CLD("E", "I", "n"), BDC("suc n")))
    fin0 = c.st("bitr4d", [t12, c.st("a1i", [t34], "( %s <-> ( %s /\\ ( %s /\\ %s ) ) )" % (TELR("E", "I", "suc n"), AN, CLD("E", "I", "n"), BDC("suc n")))],
                "( %s <-> %s )" % (CL("E", "I"), TELR("E", "I", "suc n")))
    H0 = "( ( n e. _om /\\ %s ) /\\ %s )" % (PH("n"), TA)
    s1 = p.st("ex", [fin0], "( %s -> %s )" % (H0, BOD("suc n")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s3 = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PH("N"))
    c = Ctx(p, KCLTEL_H("E", "N", "I"))
    a = c.st("syl", [c.get("N e. _om"), fin], PH("N"))
    b = c.st("mpd", [c.st("jca", [c.get("E e. KEx"), c.get("I e. _om")], TA), a], BOD("N"))
    c.st("mpd", [c.get(KPS("E", "N")), b], "( %s <-> %s )" % (CL("E", "I"), TELR("E", "I", "N")))
    p.done()


# ------------------------------------------------------------------ kclrc
KCLRC_H = lambda E, N, X, I: (("%s e. KEx" % E, "%s e. _om" % N, KPS(E, N)), "%s e. KEx" % X, "%s e. _om" % I)
RCR = lambda E, N, X, I: "( A. o e. %s %s /\\ %s )" % (N, CLD(E, I, "o"), CL(X, "( %s +o %s )" % (I, N)))
KCLRC = lambda E, N, X, I: "( %s -> ( %s <-> %s ) )" % (tstr(KCLRC_H(E, N, X, I)), CL(RC(E, N, X), I), RCR(E, N, X, I))


def kclrc_at(p, c, E, El, N, Nl, kpl, X, Xl, I, Il):
    """( H -> ( CL(RC(E, N, X), I) <-> RCR ) )"""
    return c.st("syl3anc", [c.st("3jca", [El, Nl, kpl], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))), Xl, Il, p.st("kclrc", [], KCLRC(E, N, X, I))],
                "( %s <-> %s )" % (CL(RC(E, N, X), I), RCR(E, N, X, I)))


def gen_kclrc():
    p = P("kclrc", "Replacing the body after ` N ` binder types by ` X ` gives an expression closed below ` I ` iff the binder domains are closed below ` I ` plus their depths and ` X ` below ` I + N ` .")
    HY = KCLRC_H("E", "N", "X", "I")
    c = Ctx(p, HY)
    sE, sN, kp, sX, sI = c.get("E e. KEx"), c.get("N e. _om"), c.get(KPS("E", "N")), c.get("X e. KEx"), c.get("I e. _om")
    R_ = RC("E", "N", "X")
    KD = "( %s e. KEx /\\ %s /\\ ( A. k e. N %s = %s /\\ %s = X ) )" % (R_, KPS(R_, "N"), DM(R_, "k"), DM("E", "k"), BD(R_, "N"))
    kd = c.st("syl2anc", [c.get(tstr(HY[0])), sX, p.st("kdmrc", [], "( ( ( E e. KEx /\\ N e. _om /\\ %s ) /\\ X e. KEx ) -> %s )" % (KPS("E", "N"), KD))], KD)
    rK, rkp = c.st("simp1d", [kd], "%s e. KEx" % R_), c.st("simp2d", [kd], KPS(R_, "N"))
    r3 = c.st("simp3d", [kd], "( A. k e. N %s = %s /\\ %s = X )" % (DM(R_, "k"), DM("E", "k"), BD(R_, "N")))
    rdm, rbd = c.st("simpld", [r3], "A. k e. N %s = %s" % (DM(R_, "k"), DM("E", "k"))), c.st("simprd", [r3], "%s = X" % BD(R_, "N"))
    tel = kcltel_at(p, c, R_, rK, "N", sN, rkp, "I", sI)
    c2 = Ctx(p, (c.t, "o e. N"))
    e = rsp_at(p, c2, "k", "o", "N", lambda k: "%s = %s" % (DM(R_, k), DM("E", k)), up(p, rdm, "A. k e. N %s = %s" % (DM(R_, "k"), DM("E", "k")), [c.H, c2.H]), c2.get("o e. N"))
    d1 = cl_eq(p, c2, e, DM(R_, "o"), DM("E", "o"), "( I +o o )")
    d = p.st("ralbidva", [d1], "( %s -> ( A. o e. N %s <-> A. o e. N %s ) )" % (c.H, CLD(R_, "I", "o"), CLD("E", "I", "o")))
    b = cl_eq(p, c, rbd, BD(R_, "N"), "X", "( I +o N )")
    ab = c.st("anbi12d", [d, b], "( %s <-> %s )" % (TELR(R_, "I", "N"), RCR("E", "N", "X", "I")))
    c.st("bitrd", [tel, ab], "( %s <-> %s )" % (CL(R_, "I"), RCR("E", "N", "X", "I")))
    p.done()


# ------------------------------------------------------------------ kclba
KCLBA_H = lambda H, C, S, I: (("%s e. KEx" % H, "%s e. _om" % C, "%s e. _om" % S), ("%s e. _om" % I, CL(H, I), "( %s +o %s ) C_ %s" % (S, C, I)))
KCLBA = lambda H, C, S, I: "( %s -> %s )" % (tstr(KCLBA_H(H, C, S, I)), CL(BA(H, C, S), I))


def kclba_at(p, c, H, Hl, C, Cl, S, Sl, I, Il, clH, ssl):
    return c.st("syl2anc", [c.st("3jca", [Hl, Cl, Sl], "( %s e. KEx /\\ %s e. _om /\\ %s e. _om )" % (H, C, S)),
                            c.st("3jca", [Il, clH, ssl], "( %s e. _om /\\ %s /\\ ( %s +o %s ) C_ %s )" % (I, CL(H, I), S, C, I)), p.st("kclba", [], KCLBA(H, C, S, I))], CL(BA(H, C, S), I))


def gen_kclba():
    p = P("kclba", "A closed head applied to a run of bound variables below ` I ` is closed below ` I ` .")
    BOD = lambda h, s, m: "( ( %s /\\ ( %s +o %s ) C_ I ) -> %s )" % (CL(h, "I"), s, m, CL(BA(h, m, s), "I"))
    ALL = lambda m: "A. h e. KEx A. s e. _om %s" % BOD("h", "s", m)
    PH = lambda m: "( I e. _om -> %s )" % ALL(m)
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "C")]
    # base
    c0 = Ctx(p, (("I e. _om", ("h e. KEx", "s e. _om")), (CL("h", "I"), "( s +o (/) ) C_ I")))
    k0 = c0.st("syl", [c0.get("s e. _om"), p.st("kba0", [p.st("vex", [], "h e. _V")], "( s e. _om -> %s = h )" % BA("h", "(/)", "s"))], "%s = h" % BA("h", "(/)", "s"))
    b0 = c0.st("mpbird", [c0.get(CL("h", "I")), cl_eq(p, c0, k0, BA("h", "(/)", "s"), "h", "I")], CL(BA("h", "(/)", "s"), "I"))
    b1 = p.st("ex", [b0], "( ( I e. _om /\\ ( h e. KEx /\\ s e. _om ) ) -> %s )" % BOD("h", "s", "(/)"))
    base = p.st("ralrimivva", [b1], PH("(/)"))
    # step (the context's variable is t; the hypothesis is used at suc t)
    H0_t = (("n e. _om", PH("n")), "I e. _om")
    c = Ctx(p, ((H0_t, ("g e. KEx", "t e. _om")), (CL("g", "I"), "( t +o suc n ) C_ I")))
    sN, sI, sH, sS = c.get("n e. _om"), c.get("I e. _om"), c.get("g e. KEx"), c.get("t e. _om")
    clh, ss = c.get(CL("g", "I")), c.get("( t +o suc n ) C_ I")
    ss1 = c.st("syl", [sS, p.st("peano2", [], "( t e. _om -> suc t e. _om )")], "suc t e. _om")
    ad = c.st("syl2anc", [sS, sN, p.st("nnsucadd", [], "( ( t e. _om /\\ n e. _om ) -> ( suc t +o n ) = ( t +o suc n ) )")], "( suc t +o n ) = ( t +o suc n )")
    ss2, _ = rw(p, c, ss, "( t +o suc n ) C_ I", c.st("eqcomd", [ad], "( t +o suc n ) = ( suc t +o n )"), "( t +o suc n )", "( suc t +o n )")
    ih0 = c.st("mpd", [sI, c.get(PH("n"))], ALL("n"))
    i2 = rsp_at(p, c, "h", "g", "KEx", lambda h: "A. s e. _om %s" % BOD(h, "s", "n"), ih0, sH)
    i3 = rsp_at(p, c, "s", "suc t", "_om", lambda s: BOD("g", s, "n"), i2, ss1)
    clb = c.st("mpd", [c.st("jca", [clh, ss2], "( %s /\\ ( suc t +o n ) C_ I )" % CL("g", "I")), i3], CL(BA("g", "n", "suc t"), "I"))
    # t e. I
    on = c.st("syl", [sN, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
    z = c.st("syl", [on, p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
    sno = c.st("syl", [sN, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
    no = c.st("syl3anc", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), sno, sS,
                          p.st("nnaord", [], "( ( (/) e. _om /\\ suc n e. _om /\\ t e. _om ) -> ( (/) e. suc n <-> ( t +o (/) ) e. ( t +o suc n ) ) )")],
              "( (/) e. suc n <-> ( t +o (/) ) e. ( t +o suc n ) )")
    sx0 = c.st("mpbid", [z, no], "( t +o (/) ) e. ( t +o suc n )")
    sx, _ = rw(p, c, sx0, "( t +o (/) ) e. ( t +o suc n )", c.st("syl", [sS, p.st("nna0", [], "( t e. _om -> ( t +o (/) ) = t )")], "( t +o (/) ) = t"), "( t +o (/) )", "t")
    sI2 = c.st("sseldd", [ss, sx], "t e. I")
    bv = c.st("eqtrd", [c.st("syl", [sI, p.st("kclbv", [p.st("vex", [], "t e. _V")], "( I e. _om -> %s = if ( t e. I , 1o , (/) ) )" % CLv("<. (/) , t >.", "I"))], "%s = if ( t e. I , 1o , (/) )" % CLv("<. (/) , t >.", "I")),
                        c.st("syl", [sI2, p.st("iftrue", [], "( t e. I -> if ( t e. I , 1o , (/) ) = 1o )")], "if ( t e. I , 1o , (/) ) = 1o")], CL("<. (/) , t >.", "I"))
    NODE = "<. 3o , <. %s , <. (/) , t >. >. >." % BA("g", "n", "suc t")
    sp = node_split(p, c, "3o", BA("g", "n", "suc t"), "<. (/) , t >.", "I", sI, p.st("fvex", [], "%s e. _V" % BA("g", "n", "suc t")), p.st("opex", [], "<. (/) , t >. e. _V"))
    cn = c.st("mpbird", [c.st("jca", [clb, bv], "( %s /\\ %s )" % (CL(BA("g", "n", "suc t"), "I"), CL("<. (/) , t >.", "I"))), sp], CL(NODE, "I"))
    kb = c.st("syl2anc", [sN, sS, p.st("kbas", [p.st("vex", [], "g e. _V")], "( ( n e. _om /\\ t e. _om ) -> %s = %s )" % (BA("g", "suc n", "t"), NODE))], "%s = %s" % (BA("g", "suc n", "t"), NODE))
    st = c.st("mpbird", [cn, cl_eq(p, c, kb, BA("g", "suc n", "t"), NODE, "I")], CL(BA("g", "suc n", "t"), "I"))
    H0 = tstr(H0_t)
    s1 = p.st("ex", [st], "( ( %s /\\ ( g e. KEx /\\ t e. _om ) ) -> %s )" % (H0, BOD("g", "t", "suc n")))
    s2 = p.st("ralrimivva", [s1], "( %s -> A. g e. KEx A. t e. _om %s )" % (H0, BOD("g", "t", "suc n")))
    cv2 = p.st("cbvral2vw", [p.st("!cong", [], "( g = h -> ( %s <-> %s ) )" % (BOD("g", "t", "suc n"), BOD("h", "t", "suc n"))),
                             p.st("!cong", [], "( t = s -> ( %s <-> %s ) )" % (BOD("h", "t", "suc n"), BOD("h", "s", "suc n")))],
               "( A. g e. KEx A. t e. _om %s <-> %s )" % (BOD("g", "t", "suc n"), ALL("suc n")))
    s2b = p.st("sylib", [s2, cv2], "( %s -> %s )" % (H0, ALL("suc n")))
    s3 = p.st("ex", [s2b], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s4 = p.st("ex", [s3], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, s4], "( C e. _om -> %s )" % PH("C"))
    HY = KCLBA_H("H", "C", "S", "I")
    c = Ctx(p, HY)
    a = c.st("mpd", [c.get("I e. _om"), c.st("syl", [c.get("C e. _om"), fin], PH("C"))], ALL("C"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( h = H -> ( %s <-> %s ) )" % (BOD("h", "s", "C"), BOD("H", "s", "C"))),
                          p.st("!cong", [], "( s = S -> ( %s <-> %s ) )" % (BOD("H", "s", "C"), BOD("H", "S", "C")))],
               "( ( H e. KEx /\\ S e. _om ) -> ( %s -> %s ) )" % (ALL("C"), BOD("H", "S", "C")))
    b = c.st("sylc", [c.st("jca", [c.get("H e. KEx"), c.get("S e. _om")], "( H e. KEx /\\ S e. _om )"), a, r2s], BOD("H", "S", "C"))
    c.st("mpd", [c.st("jca", [c.get(CL("H", "I")), c.get("( S +o C ) C_ I")], "( %s /\\ ( S +o C ) C_ I )" % CL("H", "I")), b], CL(BA("H", "C", "S"), "I"))
    p.done()


# ------------------------------------------------------------------ kclrs
KCLRS_H = lambda X, N, H, I: ((("%s e. KEx" % X, "%s e. _om" % N, SPA(X, N)), "%s e. KEx" % H, "%s e. _om" % I), (CL(X, I), CL(H, I)))
KCLRS = lambda X, N, H, I: "( %s -> %s )" % (tstr(KCLRS_H(X, N, H, I)), CL(RS(X, N, H), I))


def kclrs_at(p, c, X, Xl, N, Nl, spl, H, Hl, I, Il, clX, clH):
    return c.st("syl2anc", [c.st("3jca", [c.st("3jca", [Xl, Nl, spl], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (X, N, SPA(X, N))), Hl, Il], tstr(KCLRS_H(X, N, H, I)[0])),
                            c.st("jca", [clX, clH], "( %s /\\ %s )" % (CL(X, I), CL(H, I))), p.st("kclrs", [], KCLRS(X, N, H, I))], CL(RS(X, N, H), I))


def gen_kclrs():
    p = P("kclrs", "An application spine closed below ` I ` with its head (after ` N ` arguments) replaced by an expression closed below ` I ` is closed below ` I ` .")
    TA_t = ("H e. KEx", "I e. _om", CL("H", "I"))
    TA = tstr(TA_t)
    BOD = lambda x, m: "( ( %s /\\ %s ) -> %s )" % (SPA(x, m), CL(x, "I"), CL(RS(x, m, "H"), "I"))
    PH = lambda m: "( %s -> A. x e. KEx %s )" % (TA, BOD("x", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    # base
    c0 = Ctx(p, ((TA_t, "x e. KEx"), (SPA("x", "(/)"), CL("x", "I"))))
    hL = c0.st("syl", [c0.get("H e. KEx"), p.st("sseli", [p.st("kexss", [], "KEx C_ LW")], "( H e. KEx -> H e. LW )")], "H e. LW")
    r0 = c0.st("syl2anc", [hL, c0.get("x e. KEx"), p.st("krs0", [], "( ( H e. LW /\\ x e. KEx ) -> %s = H )" % RS("x", "(/)", "H"))], "%s = H" % RS("x", "(/)", "H"))
    b0 = c0.st("mpbird", [c0.get(CL("H", "I")), cl_eq(p, c0, r0, RS("x", "(/)", "H"), "H", "I")], CL(RS("x", "(/)", "H"), "I"))
    b1 = p.st("ex", [b0], "( ( %s /\\ x e. KEx ) -> %s )" % (TA, BOD("x", "(/)")))
    base = p.st("ralrimiva", [b1], PH("(/)"))
    # step through y
    c1 = Ctx(p, (("n e. _om", PH("n")), TA_t))

    def prove(c2):
        ch2 = [c1.H, c2.H]
        c = Ctx(p, (c2.t, (SPA("y", "suc n"), CL("y", "I"))))
        sn, spa, cly = c.get("n e. _om"), c.get(SPA("y", "suc n")), c.get(CL("y", "I"))
        on = c.st("syl", [sn, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
        z = c.st("syl", [on, p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
        t0 = rsp_at(p, c, "o", "(/)", "suc n", lambda o: "( 1st ` ( y KSp %s ) ) = 3o" % o, spa, z)
        k0y = p.st("ksp0", [p.st("vex", [], "y e. _V")], "( y KSp (/) ) = y")
        t1, _ = rw(p, c, t0, "( 1st ` ( y KSp (/) ) ) = 3o", c.st("a1i", [k0y], "( y KSp (/) ) = y"), "( y KSp (/) )", "y")
        F, A = "( 1st ` ( 2nd ` y ) )", "( 2nd ` ( 2nd ` y ) )"
        Y3 = "<. 3o , <. %s , %s >. >." % (F, A)
        cj = c.st("sylc", [c.get("y e. KEx"), t1, p.st("kex3", [], "( y e. KEx -> ( ( 1st ` y ) = 3o -> ( y = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (Y3, F, A))], "( y = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (Y3, F, A))
        yX, fK = c.st("simpld", [cj], "y = %s" % Y3), c.st("simprld", [cj], "%s e. KEx" % F)
        hL = c.st("syl", [c.get("H e. KEx"), p.st("sseli", [p.st("kexss", [], "KEx C_ LW")], "( H e. KEx -> H e. LW )")], "H e. LW")
        sno = c.st("syl", [sn, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
        RSn = RS(F, "n", "H")
        NODE = "<. 3o , <. %s , %s >. >." % (RSn, A)
        r1 = c.st("syl", [yX, p.st("!cong", [], "( y = %s -> %s = %s )" % (Y3, RS("y", "suc n", "H"), RS(Y3, "suc n", "H")))], "%s = %s" % (RS("y", "suc n", "H"), RS(Y3, "suc n", "H")))
        IFT = "if ( suc n = (/) , H , <. 3o , <. %s , %s >. >. )" % (RS(F, "U. suc n", "H"), A)
        vF, vA = p.st("fvex", [], "%s e. _V" % F), p.st("fvex", [], "%s e. _V" % A)
        r2 = c.st("syl2anc", [sno, hL, p.st("krsap", [vF, vA], "( ( suc n e. _om /\\ H e. LW ) -> %s = %s )" % (RS(Y3, "suc n", "H"), IFT))], "%s = %s" % (RS(Y3, "suc n", "H"), IFT))
        r3 = c.st("a1i", [p.st("ax-mp", [p.st("nsuceq0", [], "suc n =/= (/)"), p.st("ifnefalse", [], "( suc n =/= (/) -> %s = <. 3o , <. %s , %s >. >. )" % (IFT, RS(F, "U. suc n", "H"), A))],
                                 "%s = <. 3o , <. %s , %s >. >." % (IFT, RS(F, "U. suc n", "H"), A))], "%s = <. 3o , <. %s , %s >. >." % (IFT, RS(F, "U. suc n", "H"), A))
        un = c.st("syl", [on, p.st("ordunisuc", [], "( Ord n -> U. suc n = n )")], "U. suc n = n")
        r4 = c.st("syl", [un, p.st("!cong", [], "( U. suc n = n -> <. 3o , <. %s , %s >. >. = %s )" % (RS(F, "U. suc n", "H"), A, NODE))], "<. 3o , <. %s , %s >. >. = %s" % (RS(F, "U. suc n", "H"), A, NODE))
        rr = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [r1, r2], "%s = %s" % (RS("y", "suc n", "H"), IFT)), r3], "%s = <. 3o , <. %s , %s >. >." % (RS("y", "suc n", "H"), RS(F, "U. suc n", "H"), A)), r4],
                   "%s = %s" % (RS("y", "suc n", "H"), NODE))

        def fsp(c3):
            ch3 = [c.H, c3.H]
            an = c3.get("a e. n")
            ao = c3.st("syl2anc", [an, up(p, sn, "n e. _om", ch3), p.st("elnn", [], "( ( a e. n /\\ n e. _om ) -> a e. _om )")], "a e. _om")
            sa = c3.st("mpbid", [an, c3.st("syl", [up(p, on, "Ord n", ch3), p.st("ordsucelsuc", [], "( Ord n -> ( a e. n <-> suc a e. suc n ) )")], "( a e. n <-> suc a e. suc n )")], "suc a e. suc n")
            g0 = rsp_at(p, c3, "o", "suc a", "suc n", lambda o: "( 1st ` ( y KSp %s ) ) = 3o" % o, up(p, spa, SPA("y", "suc n"), ch3), sa)
            ya = c3.st("syl", [ao, p.st("kspsuc", [p.st("vex", [], "y e. _V")], "( a e. _om -> ( y KSp suc a ) = ( %s KSp a ) )" % F)], "( y KSp suc a ) = ( %s KSp a )" % F)
            g1, _ = rw(p, c3, g0, "( 1st ` ( y KSp suc a ) ) = 3o", ya, "( y KSp suc a )", "( %s KSp a )" % F)
            return g1
        fs = ral_intro(p, c, "o", "a", "n", lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (F, o), fsp)
        sI = c.get("I e. _om")
        cy3 = c.st("mpbid", [cly, cl_eq(p, c, yX, "y", Y3, "I")], CL(Y3, "I"))
        cfa = c.st("mpbid", [cy3, node_split(p, c, "3o", F, A, "I", sI, vF, vA)], "( %s /\\ %s )" % (CL(F, "I"), CL(A, "I")))
        clF, clA = c.st("simpld", [cfa], CL(F, "I")), c.st("simprd", [cfa], CL(A, "I"))
        ih0 = c.st("mpd", [c.get(TA), c.get(PH("n"))], "A. x e. KEx %s" % BOD("x", "n"))
        ih1 = rsp_at(p, c, "x", F, "KEx", lambda x: BOD(x, "n"), ih0, fK)
        ih = c.st("mpd", [c.st("jca", [fs, clF], "( %s /\\ %s )" % (SPA(F, "n"), CL(F, "I"))), ih1], CL(RSn, "I"))
        cn = c.st("mpbird", [c.st("jca", [ih, clA], "( %s /\\ %s )" % (CL(RSn, "I"), CL(A, "I"))), node_split(p, c, "3o", RSn, A, "I", sI, p.st("fvex", [], "%s e. _V" % RSn), vA)], CL(NODE, "I"))
        st = c.st("mpbird", [cn, cl_eq(p, c, rr, RS("y", "suc n", "H"), NODE, "I")], CL(RS("y", "suc n", "H"), "I"))
        return p.st("ex", [st], "( %s -> %s )" % (c2.H, BOD("y", "suc n")))
    s2 = ral_intro(p, c1, "x", "y", "KEx", lambda v: BOD(v, "suc n"), prove)
    s3 = p.st("ex", [s2], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s4 = p.st("ex", [s3], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, s4], "( N e. _om -> %s )" % PH("N"))
    HY = KCLRS_H("X", "N", "H", "I")
    c = Ctx(p, HY)
    ta = c.st("3jca", [c.get("H e. KEx"), c.get("I e. _om"), c.get(CL("H", "I"))], TA)
    a = c.st("mpd", [ta, c.st("syl", [c.get("N e. _om"), fin], PH("N"))], "A. x e. KEx %s" % BOD("x", "N"))
    b = rsp_at(p, c, "x", "X", "KEx", lambda x: BOD(x, "N"), a, c.get("X e. KEx"))
    c.st("mpd", [c.st("jca", [c.get(SPA("X", "N")), c.get(CL("X", "I"))], "( %s /\\ %s )" % (SPA("X", "N"), CL("X", "I"))), b], CL(RS("X", "N", "H"), "I"))
    p.done()


# ------------------------------------------------------------------ kclpl
KCLPL_H = lambda E, N, I: (("%s e. KEx" % E, "%s e. _om" % N, KPS(E, N)), "%s e. _om" % I)
KCLPL = lambda E, N, I: "( %s -> %s = %s )" % (tstr(KCLPL_H(E, N, I)), CLv(KPL(E, N), I), CLv(E, I))


def kclpl_at(p, c, E, El, N, Nl, kpl, I, Il):
    return c.st("syl2anc", [c.st("3jca", [El, Nl, kpl], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))), Il, p.st("kclpl", [], KCLPL(E, N, I))], "%s = %s" % (CLv(KPL(E, N), I), CLv(E, I)))


def gen_kclpl():
    p = P("kclpl", "Turning the first ` N ` binder types into lambdas does not change closedness.")
    concl = lambda e, i, N: "%s = %s" % (CLv(KPL(e, N), i), CLv(e, i))
    ti = TInd(p, None, lambda e, i, N: KPS(e, N), concl, vs=("e", "i"), ivs=("s", "t"), doms=("KEx", "_om"))
    c = ti.base_ctx()
    sE = c.get("e e. KEx")
    kp = c.st("syl", [sE, p.st("kpl0", [], "( e e. KEx -> %s = e )" % KPL("e", "(/)"))], "%s = e" % KPL("e", "(/)"))
    b = c.st("fveq1d", [c.st("fveq2d", [kp], "( KCl ` %s ) = ( KCl ` e )" % KPL("e", "(/)"))], concl("e", "i", "(/)"))
    b2 = ti.base_close(b)
    c = ti.step_ctx()
    pi = Pi(ti, c)
    si = c.get("i e. _om")
    e0, plX = pi.eqX(KPL("e", "suc n"), "KPl")
    LM = "<. 4o , <. %s , %s >. >." % (pi.A1, KPL(pi.B1, "n"))
    e1 = c.st("syl", [pi.sN, p.st("kplsuc", [pi.vA, pi.vB], "( n e. _om -> %s = %s )" % (plX, LM))], "%s = %s" % (plX, LM))
    e2 = c.st("eqtrd", [e0, e1], "%s = %s" % (KPL("e", "suc n"), LM))
    l1 = c.st("fveq1d", [c.st("fveq2d", [e2], "( KCl ` %s ) = ( KCl ` %s )" % (KPL("e", "suc n"), LM))], "%s = %s" % (CLv(KPL("e", "suc n"), "i"), CLv(LM, "i")))
    I1 = IF2(CL(pi.A1, "i"), CL(KPL(pi.B1, "n"), "suc i"))
    l2 = c.st("syl", [si, p.st("kcllv", [pi.vA, p.st("fvex", [], "%s e. _V" % KPL(pi.B1, "n"))], "( i e. _om -> %s = %s )" % (CLv(LM, "i"), I1))], "%s = %s" % (CLv(LM, "i"), I1))
    ssi = c.st("syl", [si, p.st("peano2", [], "( i e. _om -> suc i e. _om )")], "suc i e. _om")
    ihl = pi.ih(c, [c.H], "suc i", ssi, [])
    I2 = IF2(CL(pi.A1, "i"), CL(pi.B1, "suc i"))
    ib = c.st("ifbid", [c.st("anbi2d", [c.st("eqeq1d", [ihl], "( %s <-> %s )" % (CL(KPL(pi.B1, "n"), "suc i"), CL(pi.B1, "suc i")))],
                                  "( ( %s /\\ %s ) <-> ( %s /\\ %s ) )" % (CL(pi.A1, "i"), CL(KPL(pi.B1, "n"), "suc i"), CL(pi.A1, "i"), CL(pi.B1, "suc i")))], "%s = %s" % (I1, I2))
    r0, clX = pi.eqX(CLv("e", "i"), "KCl")
    r1 = c.st("syl", [si, p.st("kclfv", [pi.vA, pi.vB], "( i e. _om -> %s = %s )" % (clX, I2))], "%s = %s" % (clX, I2))
    R = c.st("eqtrd", [r0, r1], "%s = %s" % (CLv("e", "i"), I2))
    L = c.st("eqtrd", [c.st("eqtrd", [l1, l2], "%s = %s" % (CLv(KPL("e", "suc n"), "i"), I1)), ib], "%s = %s" % (CLv(KPL("e", "suc n"), "i"), I2))
    st = c.st("eqtr4d", [L, R], concl("e", "i", "suc n"))
    fin = ti.finish(b2, ti.step_close(st), "N")
    c = Ctx(p, KCLPL_H("E", "N", "I"))
    al = c.st("syl", [c.get("N e. _om"), fin], ti.PH("N"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (ti.body("e", "i", "N"), ti.body("E", "i", "N"))),
                          p.st("!cong", [], "( i = I -> ( %s <-> %s ) )" % (ti.body("E", "i", "N"), ti.body("E", "I", "N")))],
               "( ( E e. KEx /\\ I e. _om ) -> ( %s -> %s ) )" % (ti.PH("N"), ti.body("E", "I", "N")))
    b = c.st("sylc", [c.st("jca", [c.get("E e. KEx"), c.get("I e. _om")], "( E e. KEx /\\ I e. _om )"), al, r2s], ti.body("E", "I", "N"))
    c.st("mpd", [c.get(KPS("E", "N")), b], concl("E", "I", "N"))
    p.done()


# ------------------------------------------------------------------ kplex
KPLEX = lambda E, N: "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (E, N, KPS(E, N), KPL(E, N))


def kplex_at(p, c, E, El, N, Nl, kpl):
    return c.st("syl3anc", [El, Nl, kpl, p.st("kplex", [], KPLEX(E, N))], "%s e. KEx" % KPL(E, N))


def gen_kplex():
    p = P("kplex", "Turning the first ` N ` binder types of an expression into lambdas gives an expression.")
    concl = lambda e, i, N: "%s e. KEx" % KPL(e, N)
    ti = TInd(p, None, lambda e, i, N: KPS(e, N), concl, vs=("e", "i"), ivs=("s", "t"), doms=("KEx", "_om"))
    c = ti.base_ctx()
    sE = c.get("e e. KEx")
    kp = c.st("syl", [sE, p.st("kpl0", [], "( e e. KEx -> %s = e )" % KPL("e", "(/)"))], "%s = e" % KPL("e", "(/)"))
    b2 = ti.base_close(c.st("eqeltrd", [kp, sE], concl("e", "i", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    si = c.get("i e. _om")
    e0, plX = pi.eqX(KPL("e", "suc n"), "KPl")
    LM = "<. 4o , <. %s , %s >. >." % (pi.A1, KPL(pi.B1, "n"))
    e1 = c.st("syl", [pi.sN, p.st("kplsuc", [pi.vA, pi.vB], "( n e. _om -> %s = %s )" % (plX, LM))], "%s = %s" % (plX, LM))
    e2 = c.st("eqtrd", [e0, e1], "%s = %s" % (KPL("e", "suc n"), LM))
    ihl = pi.ih(c, [c.H], "i", si, [])
    A_, B_ = pi.A1, KPL(pi.B1, "n")
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ %s e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (A_, B_, LM, A_, B_)
    lk = c.st("simp2d", [c.st("syl2anc", [pi.aK, ihl, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (A_, B_, BIN))], BIN)], "%s e. KEx" % LM)
    st = c.st("eqeltrd", [e2, lk], concl("e", "i", "suc n"))
    fin = ti.finish(b2, ti.step_close(st), "N")
    c = Ctx(p, ("E e. KEx", "N e. _om", KPS("E", "N")))
    al = c.st("syl", [c.get("N e. _om"), fin], ti.PH("N"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (ti.body("e", "i", "N"), ti.body("E", "i", "N"))),
                          p.st("!cong", [], "( i = (/) -> ( %s <-> %s ) )" % (ti.body("E", "i", "N"), ti.body("E", "(/)", "N")))],
               "( ( E e. KEx /\\ (/) e. _om ) -> ( %s -> %s ) )" % (ti.PH("N"), ti.body("E", "(/)", "N")))
    b = c.st("sylc", [c.st("jca", [c.get("E e. KEx"), c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( E e. KEx /\\ (/) e. _om )"), al, r2s], ti.body("E", "(/)", "N"))
    c.st("mpd", [c.get(KPS("E", "N")), b], concl("E", "(/)", "N"))
    p.done()


if __name__ == "__main__":
    gen_kcltel()
    gen_kclrc()
    gen_kclba()
    gen_kclrs()
    gen_kclpl()
    gen_kplex()
    open("k18a.msrc", "w").write("\n".join(kh.L) + "\n")
