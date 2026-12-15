#!/usr/bin/env python3
"""Step 4a (k19, names of the recursor's terms, first part): generic lemmas
on the constant names of an expression ( KNm ` e ) ` M = 1o (every constant
of e is in M): through a telescope ( knmtel ), a replaced body ( knmrc ),
a run of bound variables ( knmba ), a spine with a replaced head ( knmrs ),
binder types turned into lambdas ( knmpl ).  Writes k19a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import KPS, trep, rw, up
from k13c import TInd, Pi, ral_intro, rsp_at
from k14b import bd_pi, kps_sub
from k16a import BD, DM, RC, SPA, RS
from k18a import BA, KPL, ral_suc, bd_suc

NM = lambda e, M: "( ( KNm ` %s ) ` %s ) = 1o" % (e, M)
NMv = lambda e, M: "( ( KNm ` %s ) ` %s )" % (e, M)
IF2 = lambda a, b: "if ( ( %s /\\ %s ) , 1o , (/) )" % (a, b)
PM = "~P _om"


def nm_eq(p, c, eqlab, a, b, M):
    """( H -> a = b ) gives ( H -> ( NM(a, M) <-> NM(b, M) ) )"""
    e = c.st("fveq1d", [c.st("fveq2d", [eqlab], "( KNm ` %s ) = ( KNm ` %s )" % (a, b))], "%s = %s" % (NMv(a, M), NMv(b, M)))
    return c.st("eqeq1d", [e], "( %s <-> %s )" % (NM(a, M), NM(b, M)))


def nm_split(p, c, op, A_, B_, M, Ml, va, vb):
    """( H -> ( NM(<. op , <. A , B >. >., M) <-> ( NM(A, M) /\\ NM(B, M) ) ) )"""
    X = "<. %s , <. %s , %s >. >." % (op, A_, B_)
    lem = {"3o": "knmav", "4o": "knmlv", "5o": "knmfv"}[op]
    IF = IF2(NM(A_, M), NM(B_, M))
    e = c.st("syl", [Ml, p.st(lem, [va, vb], "( %s e. %s -> %s = %s )" % (M, PM, NMv(X, M), IF))], "%s = %s" % (NMv(X, M), IF))
    b = c.st("eqeq1d", [e], "( %s <-> %s = 1o )" % (NM(X, M), IF))
    return c.st("bitrd", [b, c.st("a1i", [p.st("kuif1o2", [], "( %s = 1o <-> ( %s /\\ %s ) )" % (IF, NM(A_, M), NM(B_, M)))], "( %s = 1o <-> ( %s /\\ %s ) )" % (IF, NM(A_, M), NM(B_, M)))],
                "( %s <-> ( %s /\\ %s ) )" % (NM(X, M), NM(A_, M), NM(B_, M)))


# ------------------------------------------------------------------ knmtel
NMD = lambda E, M, o: NM(DM(E, o), M)
NTELR = lambda E, M, N: "( A. o e. %s %s /\\ %s )" % (N, NMD(E, M, "o"), NM(BD(E, N), M))
KNMTEL_H = lambda E, N, M: ("%s e. KEx" % E, ("%s e. _om" % N, KPS(E, N)), "%s e. %s" % (M, PM))
KNMTEL = lambda E, N, M: "( %s -> ( %s <-> %s ) )" % (tstr(KNMTEL_H(E, N, M)), NM(E, M), NTELR(E, M, N))


def knmtel_at(p, c, E, El, N, Nl, kpl, M, Ml):
    return c.st("syl3anc", [El, c.st("jca", [Nl, kpl], "( %s e. _om /\\ %s )" % (N, KPS(E, N))), Ml, p.st("knmtel", [], KNMTEL(E, N, M))], "( %s <-> %s )" % (NM(E, M), NTELR(E, M, N)))


def gen_knmtel():
    p = P("knmtel", "The constants of an expression with ` N ` leading binder types are in ` M ` iff those of its binder domains and of its body after the ` N ` binders are.")
    TA_t = ("E e. KEx", "M e. %s" % PM)
    TA = tstr(TA_t)
    BOD = lambda m: "( %s -> ( %s <-> %s ) )" % (KPS("E", m), NM("E", "M"), NTELR("E", "M", m))
    PH = lambda m: "( %s -> %s )" % (TA, BOD(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    c0 = Ctx(p, TA_t)
    sE = c0.get("E e. KEx")
    kb0 = c0.st("syl", [sE, p.st("kbd0", [], "( E e. KEx -> %s = E )" % BD("E", "(/)"))], "%s = E" % BD("E", "(/)"))
    b1 = nm_eq(p, c0, kb0, BD("E", "(/)"), "E", "M")
    r0 = p.st("ral0", [], "A. o e. (/) %s" % NMD("E", "M", "o"))
    bt = p.st("biantrur", [r0], "( %s <-> %s )" % (NM(BD("E", "(/)"), "M"), NTELR("E", "M", "(/)")))
    b2 = c0.st("bitr3d", [b1, c0.st("a1i", [bt], "( %s <-> %s )" % (NM(BD("E", "(/)"), "M"), NTELR("E", "M", "(/)")))], "( %s <-> %s )" % (NM("E", "M"), NTELR("E", "M", "(/)")))
    base = c0.st("a1d", [b2], BOD("(/)"))
    c = Ctx(p, ((("n e. _om", PH("n")), TA_t), KPS("E", "suc n")))
    sN, sE, sM, kps1 = c.get("n e. _om"), c.get("E e. KEx"), c.get("M e. %s" % PM), c.get(KPS("E", "suc n"))
    kpn = kps_sub(p, c, "E", "n", kps1)
    ih0 = c.st("mpd", [c.get(TA), c.get(PH("n"))], BOD("n"))
    ih = c.st("mpd", [kpn, ih0], "( %s <-> %s )" % (NM("E", "M"), NTELR("E", "M", "n")))
    bp = bd_pi(p, c, "E", sE, "n", sN, kps1)
    bsuc = bd_suc(p, c, "E", sE, "n", sN, kpn, bp)
    va, vb = p.st("fvex", [], "%s e. _V" % bp["A"]), p.st("fvex", [], "%s e. _V" % bp["B"])
    x12 = c.st("bitrd", [nm_eq(p, c, bp["eq"], bp["BK"], bp["X5"], "M"), nm_split(p, c, "5o", bp["A"], bp["B"], "M", sM, va, vb)],
               "( %s <-> ( %s /\\ %s ) )" % (NM(BD("E", "n"), "M"), NM(bp["A"], "M"), NM(bp["B"], "M")))
    y2, y2t = rw(p, c, x12, "( %s <-> ( %s /\\ %s ) )" % (NM(BD("E", "n"), "M"), NM(bp["A"], "M"), NM(bp["B"], "M")), c.st("eqcomd", [bsuc], "%s = %s" % (bp["B"], BD("E", "suc n"))), bp["B"], BD("E", "suc n"))
    assert y2t == "( %s <-> ( %s /\\ %s ) )" % (NM(BD("E", "n"), "M"), NMD("E", "M", "n"), NM(BD("E", "suc n"), "M")), y2t
    AN = "A. o e. n %s" % NMD("E", "M", "o")
    BS = NM(BD("E", "suc n"), "M")
    t2 = c.st("anbi2d", [y2], "( ( %s /\\ %s ) <-> ( %s /\\ ( %s /\\ %s ) ) )" % (AN, NM(BD("E", "n"), "M"), AN, NMD("E", "M", "n"), BS))
    t12 = c.st("bitrd", [ih, t2], "( %s <-> ( %s /\\ ( %s /\\ %s ) ) )" % (NM("E", "M"), AN, NMD("E", "M", "n"), BS))
    rs = ral_suc(p, "o", "n", NMD("E", "M", "o"))
    t3 = p.st("anass", [], "( ( ( %s /\\ %s ) /\\ %s ) <-> ( %s /\\ ( %s /\\ %s ) ) )" % (AN, NMD("E", "M", "n"), BS, AN, NMD("E", "M", "n"), BS))
    t4 = p.st("anbi1i", [rs], "( %s <-> ( ( %s /\\ %s ) /\\ %s ) )" % (NTELR("E", "M", "suc n"), AN, NMD("E", "M", "n"), BS))
    t34 = p.st("bitri", [t4, t3], "( %s <-> ( %s /\\ ( %s /\\ %s ) ) )" % (NTELR("E", "M", "suc n"), AN, NMD("E", "M", "n"), BS))
    fin0 = c.st("bitr4d", [t12, c.st("a1i", [t34], "( %s <-> ( %s /\\ ( %s /\\ %s ) ) )" % (NTELR("E", "M", "suc n"), AN, NMD("E", "M", "n"), BS))],
                "( %s <-> %s )" % (NM("E", "M"), NTELR("E", "M", "suc n")))
    H0 = "( ( n e. _om /\\ %s ) /\\ %s )" % (PH("n"), TA)
    s1 = p.st("ex", [fin0], "( %s -> %s )" % (H0, BOD("suc n")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s3 = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PH("N"))
    c = Ctx(p, KNMTEL_H("E", "N", "M"))
    a = c.st("syl", [c.get("N e. _om"), fin], PH("N"))
    b = c.st("mpd", [c.st("jca", [c.get("E e. KEx"), c.get("M e. %s" % PM)], TA), a], BOD("N"))
    c.st("mpd", [c.get(KPS("E", "N")), b], "( %s <-> %s )" % (NM("E", "M"), NTELR("E", "M", "N")))
    p.done()


# ------------------------------------------------------------------ knmrc
KNMRC_H = lambda E, N, X, M: (("%s e. KEx" % E, "%s e. _om" % N, KPS(E, N)), "%s e. KEx" % X, "%s e. %s" % (M, PM))
NRCR = lambda E, N, X, M: "( A. o e. %s %s /\\ %s )" % (N, NMD(E, M, "o"), NM(X, M))
KNMRC = lambda E, N, X, M: "( %s -> ( %s <-> %s ) )" % (tstr(KNMRC_H(E, N, X, M)), NM(RC(E, N, X), M), NRCR(E, N, X, M))


def knmrc_at(p, c, E, El, N, Nl, kpl, X, Xl, M, Ml):
    return c.st("syl3anc", [c.st("3jca", [El, Nl, kpl], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))), Xl, Ml, p.st("knmrc", [], KNMRC(E, N, X, M))],
                "( %s <-> %s )" % (NM(RC(E, N, X), M), NRCR(E, N, X, M)))


def gen_knmrc():
    p = P("knmrc", "Replacing the body after ` N ` binder types by ` X ` gives an expression whose constants are in ` M ` iff those of the binder domains and of ` X ` are.")
    HY = KNMRC_H("E", "N", "X", "M")
    c = Ctx(p, HY)
    sN, sX, sM = c.get("N e. _om"), c.get("X e. KEx"), c.get("M e. %s" % PM)
    R_ = RC("E", "N", "X")
    KD = "( %s e. KEx /\\ %s /\\ ( A. k e. N %s = %s /\\ %s = X ) )" % (R_, KPS(R_, "N"), DM(R_, "k"), DM("E", "k"), BD(R_, "N"))
    kd = c.st("syl2anc", [c.get(tstr(HY[0])), sX, p.st("kdmrc", [], "( ( ( E e. KEx /\\ N e. _om /\\ %s ) /\\ X e. KEx ) -> %s )" % (KPS("E", "N"), KD))], KD)
    rK, rkp = c.st("simp1d", [kd], "%s e. KEx" % R_), c.st("simp2d", [kd], KPS(R_, "N"))
    r3 = c.st("simp3d", [kd], "( A. k e. N %s = %s /\\ %s = X )" % (DM(R_, "k"), DM("E", "k"), BD(R_, "N")))
    rdm, rbd = c.st("simpld", [r3], "A. k e. N %s = %s" % (DM(R_, "k"), DM("E", "k"))), c.st("simprd", [r3], "%s = X" % BD(R_, "N"))
    tel = knmtel_at(p, c, R_, rK, "N", sN, rkp, "M", sM)
    c2 = Ctx(p, (c.t, "o e. N"))
    e = rsp_at(p, c2, "k", "o", "N", lambda k: "%s = %s" % (DM(R_, k), DM("E", k)), up(p, rdm, "A. k e. N %s = %s" % (DM(R_, "k"), DM("E", "k")), [c.H, c2.H]), c2.get("o e. N"))
    d = p.st("ralbidva", [nm_eq(p, c2, e, DM(R_, "o"), DM("E", "o"), "M")], "( %s -> ( A. o e. N %s <-> A. o e. N %s ) )" % (c.H, NMD(R_, "M", "o"), NMD("E", "M", "o")))
    ab = c.st("anbi12d", [d, nm_eq(p, c, rbd, BD(R_, "N"), "X", "M")], "( %s <-> %s )" % (NTELR(R_, "M", "N"), NRCR("E", "N", "X", "M")))
    c.st("bitrd", [tel, ab], "( %s <-> %s )" % (NM(R_, "M"), NRCR("E", "N", "X", "M")))
    p.done()


# ------------------------------------------------------------------ knmba
KNMBA_H = lambda H, C, S, M: (("%s e. KEx" % H, "%s e. _om" % C, "%s e. _om" % S), ("%s e. %s" % (M, PM), NM(H, M)))
KNMBA = lambda H, C, S, M: "( %s -> %s )" % (tstr(KNMBA_H(H, C, S, M)), NM(BA(H, C, S), M))


def knmba_at(p, c, H, Hl, C, Cl, S, Sl, M, Ml, nmH):
    return c.st("syl2anc", [c.st("3jca", [Hl, Cl, Sl], "( %s e. KEx /\\ %s e. _om /\\ %s e. _om )" % (H, C, S)), c.st("jca", [Ml, nmH], "( %s e. %s /\\ %s )" % (M, PM, NM(H, M))),
                            p.st("knmba", [], KNMBA(H, C, S, M))], NM(BA(H, C, S), M))


def gen_knmba():
    p = P("knmba", "Applying an expression to bound variables adds no constants.")
    BOD = lambda h, s, m: "( %s -> %s )" % (NM(h, "M"), NM(BA(h, m, s), "M"))
    ALL = lambda m: "A. h e. KEx A. s e. _om %s" % BOD("h", "s", m)
    PH = lambda m: "( M e. %s -> %s )" % (PM, ALL(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "C")]
    c0 = Ctx(p, (("M e. %s" % PM, ("h e. KEx", "s e. _om")), NM("h", "M")))
    k0 = c0.st("syl", [c0.get("s e. _om"), p.st("kba0", [p.st("vex", [], "h e. _V")], "( s e. _om -> %s = h )" % BA("h", "(/)", "s"))], "%s = h" % BA("h", "(/)", "s"))
    b0 = c0.st("mpbird", [c0.get(NM("h", "M")), nm_eq(p, c0, k0, BA("h", "(/)", "s"), "h", "M")], NM(BA("h", "(/)", "s"), "M"))
    base = p.st("ralrimivva", [p.st("ex", [b0], "( ( M e. %s /\\ ( h e. KEx /\\ s e. _om ) ) -> %s )" % (PM, BOD("h", "s", "(/)")))], PH("(/)"))
    H0_t = (("n e. _om", PH("n")), "M e. %s" % PM)
    c = Ctx(p, ((H0_t, ("g e. KEx", "t e. _om")), NM("g", "M")))
    sN, sM, sH, sS = c.get("n e. _om"), c.get("M e. %s" % PM), c.get("g e. KEx"), c.get("t e. _om")
    ss1 = c.st("syl", [sS, p.st("peano2", [], "( t e. _om -> suc t e. _om )")], "suc t e. _om")
    ih0 = c.st("mpd", [sM, c.get(PH("n"))], ALL("n"))
    i2 = rsp_at(p, c, "h", "g", "KEx", lambda h: "A. s e. _om %s" % BOD(h, "s", "n"), ih0, sH)
    i3 = rsp_at(p, c, "s", "suc t", "_om", lambda s: BOD("g", s, "n"), i2, ss1)
    clb = c.st("mpd", [c.get(NM("g", "M")), i3], NM(BA("g", "n", "suc t"), "M"))
    bv = c.st("syl", [sM, p.st("knmbv", [p.st("vex", [], "t e. _V")], "( M e. %s -> %s = 1o )" % (PM, NMv("<. (/) , t >.", "M")))], NM("<. (/) , t >.", "M"))
    NODE = "<. 3o , <. %s , <. (/) , t >. >. >." % BA("g", "n", "suc t")
    sp = nm_split(p, c, "3o", BA("g", "n", "suc t"), "<. (/) , t >.", "M", sM, p.st("fvex", [], "%s e. _V" % BA("g", "n", "suc t")), p.st("opex", [], "<. (/) , t >. e. _V"))
    cn = c.st("mpbird", [c.st("jca", [clb, bv], "( %s /\\ %s )" % (NM(BA("g", "n", "suc t"), "M"), NM("<. (/) , t >.", "M"))), sp], NM(NODE, "M"))
    kb = c.st("syl2anc", [sN, sS, p.st("kbas", [p.st("vex", [], "g e. _V")], "( ( n e. _om /\\ t e. _om ) -> %s = %s )" % (BA("g", "suc n", "t"), NODE))], "%s = %s" % (BA("g", "suc n", "t"), NODE))
    st = c.st("mpbird", [cn, nm_eq(p, c, kb, BA("g", "suc n", "t"), NODE, "M")], NM(BA("g", "suc n", "t"), "M"))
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
    c = Ctx(p, KNMBA_H("H", "C", "S", "M"))
    a = c.st("mpd", [c.get("M e. %s" % PM), c.st("syl", [c.get("C e. _om"), fin], PH("C"))], ALL("C"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( h = H -> ( %s <-> %s ) )" % (BOD("h", "s", "C"), BOD("H", "s", "C"))),
                          p.st("!cong", [], "( s = S -> ( %s <-> %s ) )" % (BOD("H", "s", "C"), BOD("H", "S", "C")))],
               "( ( H e. KEx /\\ S e. _om ) -> ( %s -> %s ) )" % (ALL("C"), BOD("H", "S", "C")))
    b = c.st("sylc", [c.st("jca", [c.get("H e. KEx"), c.get("S e. _om")], "( H e. KEx /\\ S e. _om )"), a, r2s], BOD("H", "S", "C"))
    c.st("mpd", [c.get(NM("H", "M")), b], NM(BA("H", "C", "S"), "M"))
    p.done()


# ------------------------------------------------------------------ knmrs
KNMRS_H = lambda X, N, H, M: ((("%s e. KEx" % X, "%s e. _om" % N, SPA(X, N)), "%s e. KEx" % H, "%s e. %s" % (M, PM)), (NM(X, M), NM(H, M)))
KNMRS = lambda X, N, H, M: "( %s -> %s )" % (tstr(KNMRS_H(X, N, H, M)), NM(RS(X, N, H), M))


def knmrs_at(p, c, X, Xl, N, Nl, spl, H, Hl, M, Ml, nX, nH):
    return c.st("syl2anc", [c.st("3jca", [c.st("3jca", [Xl, Nl, spl], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (X, N, SPA(X, N))), Hl, Ml], tstr(KNMRS_H(X, N, H, M)[0])),
                            c.st("jca", [nX, nH], "( %s /\\ %s )" % (NM(X, M), NM(H, M))), p.st("knmrs", [], KNMRS(X, N, H, M))], NM(RS(X, N, H), M))


def gen_knmrs():
    p = P("knmrs", "An application spine whose constants are in ` M ` with its head replaced by an expression whose constants are in ` M ` has its constants in ` M ` .")
    TA_t = ("H e. KEx", "M e. %s" % PM, NM("H", "M"))
    TA = tstr(TA_t)
    BOD = lambda x, m: "( ( %s /\\ %s ) -> %s )" % (SPA(x, m), NM(x, "M"), NM(RS(x, m, "H"), "M"))
    PH = lambda m: "( %s -> A. x e. KEx %s )" % (TA, BOD("x", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    c0 = Ctx(p, ((TA_t, "x e. KEx"), (SPA("x", "(/)"), NM("x", "M"))))
    hL = c0.st("syl", [c0.get("H e. KEx"), p.st("sseli", [p.st("kexss", [], "KEx C_ LW")], "( H e. KEx -> H e. LW )")], "H e. LW")
    r0 = c0.st("syl2anc", [hL, c0.get("x e. KEx"), p.st("krs0", [], "( ( H e. LW /\\ x e. KEx ) -> %s = H )" % RS("x", "(/)", "H"))], "%s = H" % RS("x", "(/)", "H"))
    b0 = c0.st("mpbird", [c0.get(NM("H", "M")), nm_eq(p, c0, r0, RS("x", "(/)", "H"), "H", "M")], NM(RS("x", "(/)", "H"), "M"))
    base = p.st("ralrimiva", [p.st("ex", [b0], "( ( %s /\\ x e. KEx ) -> %s )" % (TA, BOD("x", "(/)")))], PH("(/)"))
    c1 = Ctx(p, (("n e. _om", PH("n")), TA_t))

    def prove(c2):
        c = Ctx(p, (c2.t, (SPA("y", "suc n"), NM("y", "M"))))
        sn, spa, cly = c.get("n e. _om"), c.get(SPA("y", "suc n")), c.get(NM("y", "M"))
        on = c.st("syl", [sn, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
        z = c.st("syl", [on, p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
        t0 = rsp_at(p, c, "o", "(/)", "suc n", lambda o: "( 1st ` ( y KSp %s ) ) = 3o" % o, spa, z)
        t1, _ = rw(p, c, t0, "( 1st ` ( y KSp (/) ) ) = 3o", c.st("a1i", [p.st("ksp0", [p.st("vex", [], "y e. _V")], "( y KSp (/) ) = y")], "( y KSp (/) ) = y"), "( y KSp (/) )", "y")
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
        sM = c.get("M e. %s" % PM)
        cy3 = c.st("mpbid", [cly, nm_eq(p, c, yX, "y", Y3, "M")], NM(Y3, "M"))
        cfa = c.st("mpbid", [cy3, nm_split(p, c, "3o", F, A, "M", sM, vF, vA)], "( %s /\\ %s )" % (NM(F, "M"), NM(A, "M")))
        clF, clA = c.st("simpld", [cfa], NM(F, "M")), c.st("simprd", [cfa], NM(A, "M"))
        ih0 = c.st("mpd", [c.get(TA), c.get(PH("n"))], "A. x e. KEx %s" % BOD("x", "n"))
        ih1 = rsp_at(p, c, "x", F, "KEx", lambda x: BOD(x, "n"), ih0, fK)
        ih = c.st("mpd", [c.st("jca", [fs, clF], "( %s /\\ %s )" % (SPA(F, "n"), NM(F, "M"))), ih1], NM(RSn, "M"))
        cn = c.st("mpbird", [c.st("jca", [ih, clA], "( %s /\\ %s )" % (NM(RSn, "M"), NM(A, "M"))), nm_split(p, c, "3o", RSn, A, "M", sM, p.st("fvex", [], "%s e. _V" % RSn), vA)], NM(NODE, "M"))
        st = c.st("mpbird", [cn, nm_eq(p, c, rr, RS("y", "suc n", "H"), NODE, "M")], NM(RS("y", "suc n", "H"), "M"))
        return p.st("ex", [st], "( %s -> %s )" % (c2.H, BOD("y", "suc n")))
    s2 = ral_intro(p, c1, "x", "y", "KEx", lambda v: BOD(v, "suc n"), prove)
    s3 = p.st("ex", [s2], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s4 = p.st("ex", [s3], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, s4], "( N e. _om -> %s )" % PH("N"))
    c = Ctx(p, KNMRS_H("X", "N", "H", "M"))
    ta = c.st("3jca", [c.get("H e. KEx"), c.get("M e. %s" % PM), c.get(NM("H", "M"))], TA)
    a = c.st("mpd", [ta, c.st("syl", [c.get("N e. _om"), fin], PH("N"))], "A. x e. KEx %s" % BOD("x", "N"))
    b = rsp_at(p, c, "x", "X", "KEx", lambda x: BOD(x, "N"), a, c.get("X e. KEx"))
    c.st("mpd", [c.st("jca", [c.get(SPA("X", "N")), c.get(NM("X", "M"))], "( %s /\\ %s )" % (SPA("X", "N"), NM("X", "M"))), b], NM(RS("X", "N", "H"), "M"))
    p.done()


# ------------------------------------------------------------------ knmpl
KNMPL_H = lambda E, N, M: (("%s e. KEx" % E, "%s e. _om" % N, KPS(E, N)), "%s e. %s" % (M, PM))
KNMPL = lambda E, N, M: "( %s -> %s = %s )" % (tstr(KNMPL_H(E, N, M)), NMv(KPL(E, N), M), NMv(E, M))


def knmpl_at(p, c, E, El, N, Nl, kpl, M, Ml):
    return c.st("syl2anc", [c.st("3jca", [El, Nl, kpl], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))), Ml, p.st("knmpl", [], KNMPL(E, N, M))], "%s = %s" % (NMv(KPL(E, N), M), NMv(E, M)))


def gen_knmpl():
    p = P("knmpl", "Turning the first ` N ` binder types into lambdas does not change the constants.")
    concl = lambda e, g, N: "%s = %s" % (NMv(KPL(e, N), g), NMv(e, g))
    ti = TInd(p, None, lambda e, g, N: KPS(e, N), concl, vs=("e", "g"), ivs=("s", "t"), doms=("KEx", PM))
    c = ti.base_ctx()
    kp = c.st("syl", [c.get("e e. KEx"), p.st("kpl0", [], "( e e. KEx -> %s = e )" % KPL("e", "(/)"))], "%s = e" % KPL("e", "(/)"))
    b2 = ti.base_close(c.st("fveq1d", [c.st("fveq2d", [kp], "( KNm ` %s ) = ( KNm ` e )" % KPL("e", "(/)"))], concl("e", "g", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sg = c.get("g e. %s" % PM)
    e0, plX = pi.eqX(KPL("e", "suc n"), "KPl")
    LM = "<. 4o , <. %s , %s >. >." % (pi.A1, KPL(pi.B1, "n"))
    e1 = c.st("syl", [pi.sN, p.st("kplsuc", [pi.vA, pi.vB], "( n e. _om -> %s = %s )" % (plX, LM))], "%s = %s" % (plX, LM))
    e2 = c.st("eqtrd", [e0, e1], "%s = %s" % (KPL("e", "suc n"), LM))
    l1 = c.st("fveq1d", [c.st("fveq2d", [e2], "( KNm ` %s ) = ( KNm ` %s )" % (KPL("e", "suc n"), LM))], "%s = %s" % (NMv(KPL("e", "suc n"), "g"), NMv(LM, "g")))
    I1 = IF2(NM(pi.A1, "g"), NM(KPL(pi.B1, "n"), "g"))
    l2 = c.st("syl", [sg, p.st("knmlv", [pi.vA, p.st("fvex", [], "%s e. _V" % KPL(pi.B1, "n"))], "( g e. %s -> %s = %s )" % (PM, NMv(LM, "g"), I1))], "%s = %s" % (NMv(LM, "g"), I1))
    ihl = pi.ih(c, [c.H], "g", sg, [])
    I2 = IF2(NM(pi.A1, "g"), NM(pi.B1, "g"))
    ib = c.st("ifbid", [c.st("anbi2d", [c.st("eqeq1d", [ihl], "( %s <-> %s )" % (NM(KPL(pi.B1, "n"), "g"), NM(pi.B1, "g")))],
                                  "( ( %s /\\ %s ) <-> ( %s /\\ %s ) )" % (NM(pi.A1, "g"), NM(KPL(pi.B1, "n"), "g"), NM(pi.A1, "g"), NM(pi.B1, "g")))], "%s = %s" % (I1, I2))
    r0, nX = pi.eqX(NMv("e", "g"), "KNm")
    r1 = c.st("syl", [sg, p.st("knmfv", [pi.vA, pi.vB], "( g e. %s -> %s = %s )" % (PM, nX, I2))], "%s = %s" % (nX, I2))
    R = c.st("eqtrd", [r0, r1], "%s = %s" % (NMv("e", "g"), I2))
    L = c.st("eqtrd", [c.st("eqtrd", [l1, l2], "%s = %s" % (NMv(KPL("e", "suc n"), "g"), I1)), ib], "%s = %s" % (NMv(KPL("e", "suc n"), "g"), I2))
    fin = ti.finish(b2, ti.step_close(c.st("eqtr4d", [L, R], concl("e", "g", "suc n"))), "N")
    c = Ctx(p, KNMPL_H("E", "N", "M"))
    al = c.st("syl", [c.get("N e. _om"), fin], ti.PH("N"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (ti.body("e", "g", "N"), ti.body("E", "g", "N"))),
                          p.st("!cong", [], "( g = M -> ( %s <-> %s ) )" % (ti.body("E", "g", "N"), ti.body("E", "M", "N")))],
               "( ( E e. KEx /\\ M e. %s ) -> ( %s -> %s ) )" % (PM, ti.PH("N"), ti.body("E", "M", "N")))
    b = c.st("sylc", [c.st("jca", [c.get("E e. KEx"), c.get("M e. %s" % PM)], "( E e. KEx /\\ M e. %s )" % PM), al, r2s], ti.body("E", "M", "N"))
    c.st("mpd", [c.get(KPS("E", "N")), b], concl("E", "M", "N"))
    p.done()


if __name__ == "__main__":
    gen_knmtel()
    gen_knmrc()
    gen_knmba()
    gen_knmrs()
    gen_knmpl()
    open("k19a.msrc", "w").write("\n".join(kh.L) + "\n")
