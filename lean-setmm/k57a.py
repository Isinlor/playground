#!/usr/bin/env python3
"""Step 4e (k57, first part): values of the spines that the entries of a
structure use.  kvapp1: a constant with the identity level list applied to
` N ` bound variables, when its value is an iterated lambda over ` N `
binders, is the body at the valuation of the arguments.  ktucmp: the
` K ` -th component of ` ( Z KTu N ) ` (the first component after ` K `
steps of ` 2nd ` ) is ` ( Z ` ( N - ( K + 1 ) ) ) ` ; ktucmp0: every
component of ` (/) ` is ` (/) ` .  Writes k57a.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import FD, W, KI, KPS, up
from k13c import AW, ral_intro, rsp_at
from k15b import R0
from k16c import XTl
from k16b import US1
import k16d as V
from kasm import apply
del kh.L[:]

H1 = "<. 2o , <. H , %s >. >." % US1
OUT = "( ( KBa ` <. %s , N >. ) ` K )" % H1
U1o = "( i e. _om |-> <. 4o , i >. )"
LVn = lambda U_: "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) )" % U_
KVAPP1_H = (("S e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3),
            ("( ( U ` H ) ` S ) = %s" % V.CUl("E", "N", "F", R0, "S", "V"), ("N e. _om", "E e. KEx", KPS("E", "N")), ("F e. %s" % FD, "Z e. %s" % XTl("E", "N", R0, "S", "V"))),
            ("R e. %s" % D2, "K e. _om", "A. o e. N ( R ` ( K +o o ) ) = ( Z ` o )"))
KVAPP1 = "%s = ( F ` Z )" % KI(OUT, W("S", "R", "U"))


def gen_kvapp1():
    p = P("kvapp1", "The value of a constant with the identity level list applied to ` N ` bound variables, when the constant's value is an iterated lambda over ` N ` binders, is its body at the valuation of the arguments.",
          ["kvapp1.1 |- H e. _V"])
    c = Ctx(p, KVAPP1_H)
    g = c.get
    sS, sU, sV, hv, sN, sE, kpE, sF, zX, sR, sK, ag = [g(x) for x in leaves_of(KVAPP1_H)]
    WR = W("S", "R", "U")
    us1V = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % US1)
    e1 = V.kiba_inst(p, c, H1, p.st("opex", [], "%s e. _V" % H1), "N", sN, "K", sK, "R", sR)
    SRU = "( S e. %s /\\ R e. %s /\\ U e. %s )" % (D1, D2, D3)
    sru = c.st("3jca", [sS, sR, sU], SRU)
    k0 = c.st("syl", [sru, p.st("kict", ["kvapp1.1", us1V], "( %s -> %s = ( ( U ` H ) ` %s ) )" % (SRU, KI(H1, WR), LVn(US1)))], "%s = ( ( U ` H ) ` %s )" % (KI(H1, WR), LVn(US1)))
    cb = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , i >. = <. 4o , i' >. )")], "%s = %s" % (U1o, US1))
    lv0 = c.st("syl", [sS, p.st("klvid", [], "( S e. %s -> %s = S )" % (D1, LVn(U1o)))], "%s = S" % LVn(U1o))
    m1 = p.st("fveq1i", [cb], "( %s ` n ) = ( %s ` n )" % (U1o, US1))
    m2 = p.st("fveq2i", [m1], "( KEv ` ( %s ` n ) ) = ( KEv ` ( %s ` n ) )" % (U1o, US1))
    m3 = p.st("fveq1i", [m2], "( ( KEv ` ( %s ` n ) ) ` S ) = ( ( KEv ` ( %s ` n ) ) ` S )" % (U1o, US1))
    m4 = p.st("mpteq2i", [m3], "%s = %s" % (LVn(U1o), LVn(US1)))
    lv = c.st("eqtr3d", [c.st("a1i", [m4], "%s = %s" % (LVn(U1o), LVn(US1))), lv0], "%s = S" % LVn(US1))
    k1 = c.st("eqtrd", [k0, c.st("fveq2d", [lv], "( ( U ` H ) ` %s ) = ( ( U ` H ) ` S )" % LVn(US1))], "%s = ( ( U ` H ) ` S )" % KI(H1, WR))
    CUV = V.CUl("E", "N", "F", R0, "S", "V")
    k2 = c.st("eqtrd", [k1, hv], "%s = %s" % (KI(H1, WR), CUV))
    RKw = "( w e. _om |-> ( R ` ( K +o w ) ) )"
    e2 = c.st("eqtrd", [e1, c.st("syl", [k2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI(H1, WR), CUV, AW(KI(H1, WR), "N", RKw), AW(CUV, "N", RKw)))],
                                 "%s = %s" % (AW(KI(H1, WR), "N", RKw), AW(CUV, "N", RKw)))], "%s = %s" % (KI(OUT, WR), AW(CUV, "N", RKw)))
    rkd = c.st("syl2anc", [sR, sK, p.st("kshncl", [], "( ( R e. %s /\\ K e. _om ) -> %s e. %s )" % (D2, RKw, D2))], "%s e. %s" % (RKw, D2))
    zsh = c.st("syl2anc", [c.st("jca", [c.st("3jca", [sS, c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), sV], "( S e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, R0, D2, D3)),
                                        c.st("3jca", [sE, sN, kpE], "( E e. KEx /\\ N e. _om /\\ %s )" % KPS("E", "N"))],
                                  "( ( S e. %s /\\ %s e. %s /\\ V e. %s ) /\\ ( E e. KEx /\\ N e. _om /\\ %s ) )" % (D1, R0, D2, D3, KPS("E", "N"))), zX,
                            p.st("kxtshr", [], "( ( ( ( S e. %s /\\ %s e. %s /\\ V e. %s ) /\\ ( E e. KEx /\\ N e. _om /\\ %s ) ) /\\ Z e. %s ) -> ( Z e. %s /\\ A. v e. _om ( Z ` ( N +o v ) ) = ( %s ` v ) ) )" % (
                                D1, R0, D2, D3, KPS("E", "N"), XTl("E", "N", R0, "S", "V"), D2, R0))], "( Z e. %s /\\ A. v e. _om ( Z ` ( N +o v ) ) = ( %s ` v ) )" % (D2, R0))
    zD = c.st("simpld", [zsh], "Z e. %s" % D2)

    def q1(c2):
        ch = [c.H, c2.H]
        bN = c2.get("b e. N")
        bo = c2.st("syl2anc", [bN, up(p, sN, "N e. _om", ch), p.st("elnn", [], "( ( b e. N /\\ N e. _om ) -> b e. _om )")], "b e. _om")
        f1 = V.fvmpt_at(p, c2, "w", RKw, lambda w: "( R ` ( K +o %s ) )" % w, "b", bo, p.st("fvex", [], "( R ` ( K +o b ) ) e. _V"))
        f3 = rsp_at(p, c2, "o", "b", "N", lambda o: "( R ` ( K +o %s ) ) = ( Z ` %s )" % (o, o), up(p, ag, "A. o e. N ( R ` ( K +o o ) ) = ( Z ` o )", ch), bN)
        return c2.st("eqtrd", [f1, f3], "( %s ` b ) = ( Z ` b )" % RKw)
    pr = ral_intro(p, c, "o", "b", "N", lambda o: "( %s ` %s ) = ( Z ` %s )" % (RKw, o, o), q1)
    x1 = V.kawext_inst(p, c, "N", sN, "Z", zD, CUV, c.st("a1i", [p.st("fvex", [], "%s e. _V" % CUV)], "%s e. _V" % CUV), RKw, rkd, pr)
    ka = V.kcuapp_inst(p, c, "E", sE, "N", sN, "F", sF, R0, c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), kpE, "Z", zX, "S", sS, "V", sV)
    c.st("eqtrd", [c.st("eqtrd", [e2, x1], "%s = %s" % (KI(OUT, WR), AW(CUV, "N", "Z"))), ka], KVAPP1)
    p.done()


def leaves_of(t):
    if isinstance(t, str):
        return [t]
    out = []
    for x in t:
        out += leaves_of(x)
    return out


# ------------------------------------------------------------------ components of KTu
ST2 = "( i' e. _om , y' e. _V |-> ( 2nd ` y' ) )"
SQ2 = lambda t, k: "( seqom ( %s , %s ) ` %s )" % (ST2, t, k)
KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)


def sq2suc(p, c, t, tl, k, kl):
    """( H -> SQ2(t, suc k) = ( 2nd ` SQ2(t, k) ) )"""
    a = c.st("syl", [kl, p.st("seqomsuc", [p.st("eqid", [], "seqom ( %s , %s ) = seqom ( %s , %s )" % (ST2, t, ST2, t))], "( %s e. _om -> %s = ( %s %s %s ) )" % (k, SQ2(t, "suc " + k), k, ST2, SQ2(t, k)))],
             "%s = ( %s %s %s )" % (SQ2(t, "suc " + k), k, ST2, SQ2(t, k)))
    G2 = "( a e. _om , b e. _V |-> ( 2nd ` b ) )"
    cbg = p.st("cbvmpov", [p.st("!cong", [], "( i' = a -> ( 2nd ` y' ) = ( 2nd ` y' ) )"), p.st("!cong", [], "( y' = b -> ( 2nd ` y' ) = ( 2nd ` b ) )")], "%s = %s" % (ST2, G2))
    ov1 = c.st("a1i", [p.st("oveqi", [cbg], "( %s %s %s ) = ( %s %s %s )" % (k, ST2, SQ2(t, k), k, G2, SQ2(t, k)))], "( %s %s %s ) = ( %s %s %s )" % (k, ST2, SQ2(t, k), k, G2, SQ2(t, k)))
    ov2 = c.st("syl2anc", [kl, c.st("a1i", [p.st("fvex", [], "%s e. _V" % SQ2(t, k))], "%s e. _V" % SQ2(t, k)),
                           p.st("ovmpo", [p.st("!cong", [], "( a = %s -> ( 2nd ` b ) = ( 2nd ` b ) )" % k), p.st("!cong", [], "( b = %s -> ( 2nd ` b ) = ( 2nd ` %s ) )" % (SQ2(t, k), SQ2(t, k))),
                                          p.st("eqid", [], "%s = %s" % (G2, G2)), p.st("fvex", [], "( 2nd ` %s ) e. _V" % SQ2(t, k))],
                                "( ( %s e. _om /\\ %s e. _V ) -> ( %s %s %s ) = ( 2nd ` %s ) )" % (k, SQ2(t, k), k, G2, SQ2(t, k), SQ2(t, k)))],
               "( %s %s %s ) = ( 2nd ` %s )" % (k, G2, SQ2(t, k), SQ2(t, k)))
    return c.st("eqtrd", [c.st("eqtrd", [a, ov1], "%s = ( %s %s %s )" % (SQ2(t, "suc " + k), k, G2, SQ2(t, k))), ov2], "%s = ( 2nd ` %s )" % (SQ2(t, "suc " + k), SQ2(t, k)))


def gen_ksb():
    p = P("ksb0", "Subtracting zero.")
    c = Ctx(p, "N e. _om")
    sN = c.get("N e. _om")
    a = c.st("syl2anc", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), sN, p.st("ksbadd", [], "( ( (/) e. _om /\\ N e. _om ) -> %s = N )" % KSB("( (/) +o N )", "(/)"))], "%s = N" % KSB("( (/) +o N )", "(/)"))
    b = c.st("syl", [sN, p.st("nna0r", [], "( N e. _om -> ( (/) +o N ) = N )")], "( (/) +o N ) = N")
    e = c.st("fveq2d", [c.st("opeq1d", [b], "<. ( (/) +o N ) , (/) >. = <. N , (/) >.")], "%s = %s" % (KSB("( (/) +o N )", "(/)"), KSB("N", "(/)")))
    c.st("eqtr3d", [e, a], "%s = N" % KSB("N", "(/)"))
    p.done()
    p = P("ksbsucg", "Subtracting ` A ` from ` N ` , ` A < N ` , gives the successor of subtracting ` A + 1 ` .")
    c = Ctx(p, ("N e. _om", "A e. N"))
    sN, aN = c.get("N e. _om"), c.get("A e. N")
    M = KSB("N", "suc A")
    rg = c.st("syl2anc", [sN, aN, p.st("ksbreg", [], "( ( N e. _om /\\ A e. N ) -> ( %s e. N /\\ %s = A ) )" % (M, KSB("N", "suc %s" % M)))], "( %s e. N /\\ %s = A )" % (M, KSB("N", "suc %s" % M)))
    mo = c.st("syl2anc", [c.st("simpld", [rg], "%s e. N" % M), sN, p.st("elnn", [], "( ( %s e. N /\\ N e. _om ) -> %s e. _om )" % (M, M))], "%s e. _om" % M)
    ao = c.st("syl2anc", [aN, sN, p.st("elnn", [], "( ( A e. N /\\ N e. _om ) -> A e. _om )")], "A e. _om")
    iv = c.st("syl2anc", [sN, aN, p.st("ksbinvg", [], "( ( N e. _om /\\ A e. N ) -> ( suc A +o %s ) = N )" % M)], "( suc A +o %s ) = N" % M)
    s1 = c.st("syl2anc", [ao, mo, p.st("nnsucadd2", [], "( ( A e. _om /\\ %s e. _om ) -> ( suc A +o %s ) = suc ( A +o %s ) )" % (M, M, M))], "( suc A +o %s ) = suc ( A +o %s )" % (M, M))
    s2 = c.st("syl2anc", [ao, mo, p.st("nnasuc", [], "( ( A e. _om /\\ %s e. _om ) -> ( A +o suc %s ) = suc ( A +o %s ) )" % (M, M, M))], "( A +o suc %s ) = suc ( A +o %s )" % (M, M))
    nq = c.st("eqtr3d", [c.st("eqtr4d", [s1, s2], "( suc A +o %s ) = ( A +o suc %s )" % (M, M)), iv], "( A +o suc %s ) = N" % M)
    ad = c.st("syl2anc", [ao, c.st("syl", [mo, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (M, M))], "suc %s e. _om" % M),
                          p.st("ksbadd", [], "( ( A e. _om /\\ suc %s e. _om ) -> %s = suc %s )" % (M, KSB("( A +o suc %s )" % M, "A"), M))], "%s = suc %s" % (KSB("( A +o suc %s )" % M, "A"), M))
    e = c.st("fveq2d", [c.st("opeq1d", [nq], "<. ( A +o suc %s ) , A >. = <. N , A >." % M)], "%s = %s" % (KSB("( A +o suc %s )" % M, "A"), KSB("N", "A")))
    c.st("eqtr3d", [e, ad], "%s = suc %s" % (KSB("N", "A"), M))
    p.done()


def ksb_om(p, c, N, sN, A, aN):
    """( H -> KSb(N, suc A) e. _om ) from A e. N"""
    M = KSB(N, "suc %s" % A)
    rg = c.st("syl2anc", [sN, aN, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ %s = %s ) )" % (N, A, N, M, N, KSB(N, "suc %s" % M), A))], "( %s e. %s /\\ %s = %s )" % (M, N, KSB(N, "suc %s" % M), A))
    return c.st("syl2anc", [c.st("simpld", [rg], "%s e. %s" % (M, N)), sN, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (M, N, N, M))], "%s e. _om" % M)


def gen_ktucmp():
    """for K C_ N : SQ2( ( Z KTu N ) , K ) = ( Z KTu ( N - K ) ) ; then the component"""
    p = P("ktusq", "Taking ` K ` times the second component of ` ( Z KTu N ) ` , ` K <_ N ` , gives ` ( Z KTu ( N - K ) ) ` .")
    TU = lambda m: "( Z KTu %s )" % m
    PH = lambda m: "( ( Z e. _V /\\ N e. _om ) -> ( %s C_ N -> %s = %s ) )" % (m, SQ2(TU("N"), m), TU(KSB("N", m)))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "K")]
    c = Ctx(p, ("Z e. _V", "N e. _om"))
    s0 = c.st("a1i", [p.st("seqom0g", [p.st("eqid", [], "seqom ( %s , %s ) = seqom ( %s , %s )" % (ST2, TU("N"), ST2, TU("N")))], "( %s e. _V -> %s = %s )" % (TU("N"), SQ2(TU("N"), "(/)"), TU("N")))], "( %s e. _V -> %s = %s )" % (TU("N"), SQ2(TU("N"), "(/)"), TU("N")))
    s0b = c.st("mpd", [c.st("a1i", [p.st("ovex", [], "%s e. _V" % TU("N"))], "%s e. _V" % TU("N")), s0], "%s = %s" % (SQ2(TU("N"), "(/)"), TU("N")))
    sb = c.st("syl", [c.get("N e. _om"), p.st("ksb0", [], "( N e. _om -> %s = N )" % KSB("N", "(/)"))], "%s = N" % KSB("N", "(/)"))
    b1 = c.st("eqtr4d", [s0b, c.st("oveq2d", [sb], "%s = %s" % (TU(KSB("N", "(/)")), TU("N")))], "%s = %s" % (SQ2(TU("N"), "(/)"), TU(KSB("N", "(/)"))))
    base = p.st("a1d", [b1], PH("(/)"))
    c1 = Ctx(p, ("n e. _om", PH("n")))
    c2 = Ctx(p, (c1.t, ("Z e. _V", "N e. _om")))
    c3 = Ctx(p, (c2.t, "suc n C_ N"))
    ch3 = [c1.H, c2.H, c3.H]
    sn = up(p, c1.get("n e. _om"), "n e. _om", ch3)
    sN = up(p, c2.get("N e. _om"), "N e. _om", [c2.H, c3.H])
    sZ = up(p, c2.get("Z e. _V"), "Z e. _V", [c2.H, c3.H])
    ss = c3.get("suc n C_ N")
    nN = c3.st("syl", [ss, p.st("ax-mp", [p.st("vex", [], "n e. _V"), p.st("sucssel", [], "( n e. _V -> ( suc n C_ N -> n e. N ) )")], "( suc n C_ N -> n e. N )")], "n e. N")
    nsN = c3.st("sstrd", [c3.st("a1i", [p.st("sssucid", [], "n C_ suc n")], "n C_ suc n"), ss], "n C_ N")
    ih = c3.st("mpd", [nsN, c3.st("mpd", [up(p, c2.get("( Z e. _V /\\ N e. _om )"), "( Z e. _V /\\ N e. _om )", [c2.H, c3.H]), up(p, c1.get(PH("n")), PH("n"), ch3)],
                                  "( n C_ N -> %s = %s )" % (SQ2(TU("N"), "n"), TU(KSB("N", "n"))))], "%s = %s" % (SQ2(TU("N"), "n"), TU(KSB("N", "n"))))
    tv = c3.st("a1i", [p.st("ovex", [], "%s e. _V" % TU("N"))], "%s e. _V" % TU("N"))
    a = sq2suc(p, c3, TU("N"), tv, "n", sn)
    b = c3.st("fveq2d", [ih], "( 2nd ` %s ) = ( 2nd ` %s )" % (SQ2(TU("N"), "n"), TU(KSB("N", "n"))))
    # N - n = suc ( N - suc n )
    ks = c3.st("syl2anc", [sN, nN, p.st("ksbsucg", [], "( ( N e. _om /\\ n e. N ) -> %s = suc %s )" % (KSB("N", "n"), KSB("N", "suc n")))], "%s = suc %s" % (KSB("N", "n"), KSB("N", "suc n")))
    t2 = c3.st("oveq2d", [ks], "%s = %s" % (TU(KSB("N", "n")), TU("suc " + KSB("N", "suc n"))))
    ksn = ksb_om(p, c3, "N", sN, "n", nN)
    tsuc = c3.st("syl2anc", [sZ, ksn, p.st("ktusuc", [], "( ( Z e. _V /\\ %s e. _om ) -> %s = <. ( Z ` %s ) , %s >. )" % (KSB("N", "suc n"), TU("suc " + KSB("N", "suc n")), KSB("N", "suc n"), TU(KSB("N", "suc n"))))],
                 "%s = <. ( Z ` %s ) , %s >." % (TU("suc " + KSB("N", "suc n")), KSB("N", "suc n"), TU(KSB("N", "suc n"))))
    t3 = c3.st("eqtrd", [t2, tsuc], "%s = <. ( Z ` %s ) , %s >." % (TU(KSB("N", "n")), KSB("N", "suc n"), TU(KSB("N", "suc n"))))
    t4 = c3.st("fveq2d", [t3], "( 2nd ` %s ) = ( 2nd ` <. ( Z ` %s ) , %s >. )" % (TU(KSB("N", "n")), KSB("N", "suc n"), TU(KSB("N", "suc n"))))
    o2 = c3.st("a1i", [p.st("op2nd", [p.st("fvex", [], "( Z ` %s ) e. _V" % KSB("N", "suc n")), p.st("ovex", [], "%s e. _V" % TU(KSB("N", "suc n")))],
                            "( 2nd ` <. ( Z ` %s ) , %s >. ) = %s" % (KSB("N", "suc n"), TU(KSB("N", "suc n")), TU(KSB("N", "suc n"))))],
               "( 2nd ` <. ( Z ` %s ) , %s >. ) = %s" % (KSB("N", "suc n"), TU(KSB("N", "suc n")), TU(KSB("N", "suc n"))))
    fin = c3.st("eqtrd", [c3.st("eqtrd", [c3.st("eqtrd", [a, b], "%s = ( 2nd ` %s )" % (SQ2(TU("N"), "suc n"), TU(KSB("N", "n")))), t4],
                                          "%s = ( 2nd ` <. ( Z ` %s ) , %s >. )" % (SQ2(TU("N"), "suc n"), KSB("N", "suc n"), TU(KSB("N", "suc n")))), o2],
                  "%s = %s" % (SQ2(TU("N"), "suc n"), TU(KSB("N", "suc n"))))
    s1 = p.st("ex", [fin], "( %s -> ( suc n C_ N -> %s = %s ) )" % (c2.H, SQ2(TU("N"), "suc n"), TU(KSB("N", "suc n"))))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s3 = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fn = p.st("finds", f + [base, s3], "( K e. _om -> %s )" % PH("K"))
    cf = Ctx(p, (("Z e. _V", "N e. _om"), ("K e. _om", "K C_ N")))
    r = cf.st("mpd", [cf.get("( Z e. _V /\\ N e. _om )"), cf.st("syl", [cf.get("K e. _om"), fn], PH("K"))], "( K C_ N -> %s = %s )" % (SQ2(TU("N"), "K"), TU(KSB("N", "K"))))
    cf.st("mpd", [cf.get("K C_ N"), r], "%s = %s" % (SQ2(TU("N"), "K"), TU(KSB("N", "K"))))
    p.done()
    # the component
    p = P("ktucmp", "The ` K ` -th component of ` ( Z KTu N ) ` , ` K < N ` , is ` ( Z ` ( N - ( K + 1 ) ) ) ` .")
    c = Ctx(p, (("Z e. _V", "N e. _om"), ("K e. _om", "K e. N")))
    sZ, sN, sK, kN = [c.get(x) for x in ("Z e. _V", "N e. _om", "K e. _om", "K e. N")]
    on = c.st("syl", [sN, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
    kss = c.st("syl2anc", [on, kN, p.st("ordelss", [], "( ( Ord N /\\ K e. N ) -> K C_ N )")], "K C_ N")
    q = apply(p, c, "ktusq", (("Z e. _V", "N e. _om"), ("K e. _om", "K C_ N")), "%s = %s" % (SQ2(TU("N"), "K"), TU(KSB("N", "K"))), {"K C_ N": kss})
    ks = c.st("syl2anc", [sN, kN, p.st("ksbsucg", [], "( ( N e. _om /\\ K e. N ) -> %s = suc %s )" % (KSB("N", "K"), KSB("N", "suc K")))], "%s = suc %s" % (KSB("N", "K"), KSB("N", "suc K")))
    ksn = ksb_om(p, c, "N", sN, "K", kN)
    tsuc = c.st("syl2anc", [sZ, ksn, p.st("ktusuc", [], "( ( Z e. _V /\\ %s e. _om ) -> %s = <. ( Z ` %s ) , %s >. )" % (KSB("N", "suc K"), TU("suc " + KSB("N", "suc K")), KSB("N", "suc K"), TU(KSB("N", "suc K"))))],
                "%s = <. ( Z ` %s ) , %s >." % (TU("suc " + KSB("N", "suc K")), KSB("N", "suc K"), TU(KSB("N", "suc K"))))
    t = c.st("eqtrd", [c.st("eqtrd", [q, c.st("oveq2d", [ks], "%s = %s" % (TU(KSB("N", "K")), TU("suc " + KSB("N", "suc K"))))], "%s = %s" % (SQ2(TU("N"), "K"), TU("suc " + KSB("N", "suc K")))), tsuc],
             "%s = <. ( Z ` %s ) , %s >." % (SQ2(TU("N"), "K"), KSB("N", "suc K"), TU(KSB("N", "suc K"))))
    o1 = c.st("a1i", [p.st("op1st", [p.st("fvex", [], "( Z ` %s ) e. _V" % KSB("N", "suc K")), p.st("ovex", [], "%s e. _V" % TU(KSB("N", "suc K")))],
                           "( 1st ` <. ( Z ` %s ) , %s >. ) = ( Z ` %s )" % (KSB("N", "suc K"), TU(KSB("N", "suc K")), KSB("N", "suc K")))],
              "( 1st ` <. ( Z ` %s ) , %s >. ) = ( Z ` %s )" % (KSB("N", "suc K"), TU(KSB("N", "suc K")), KSB("N", "suc K")))
    c.st("eqtrd", [c.st("fveq2d", [t], "( 1st ` %s ) = ( 1st ` <. ( Z ` %s ) , %s >. )" % (SQ2(TU("N"), "K"), KSB("N", "suc K"), TU(KSB("N", "suc K")))), o1],
         "( 1st ` %s ) = ( Z ` %s )" % (SQ2(TU("N"), "K"), KSB("N", "suc K")))
    p.done()
    # components of (/)
    p = P("ktucmp0", "Every component of ` (/) ` is ` (/) ` .")
    PH0 = lambda m: "%s = (/)" % SQ2("(/)", m)
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH0("m"), PH0(v))) for v in ("(/)", "n", "suc n", "K")]
    base = p.st("ax-mp", [p.st("0ex", [], "(/) e. _V"), p.st("seqom0g", [p.st("eqid", [], "seqom ( %s , (/) ) = seqom ( %s , (/) )" % (ST2, ST2))], "( (/) e. _V -> %s = (/) )" % SQ2("(/)", "(/)"))], PH0("(/)"))
    c = Ctx(p, ("n e. _om", PH0("n")))
    a = sq2suc(p, c, "(/)", c.st("a1i", [p.st("0ex", [], "(/) e. _V")], "(/) e. _V"), "n", c.get("n e. _om"))
    b = c.st("fveq2d", [c.get(PH0("n"))], "( 2nd ` %s ) = ( 2nd ` (/) )" % SQ2("(/)", "n"))
    z = c.st("a1i", [p.st("2nd0", [], "( 2nd ` (/) ) = (/)")], "( 2nd ` (/) ) = (/)")
    st = c.st("eqtrd", [c.st("eqtrd", [a, b], "%s = ( 2nd ` (/) )" % SQ2("(/)", "suc n")), z], PH0("suc n"))
    s3 = p.st("ex", [st], "( n e. _om -> ( %s -> %s ) )" % (PH0("n"), PH0("suc n")))
    fn = p.st("finds", f + [base, s3], "( K e. _om -> %s )" % PH0("K"))
    c = Ctx(p, "K e. _om")
    e = c.st("fveq2d", [c.st("syl", [c.get("K e. _om"), fn], PH0("K"))], "( 1st ` %s ) = ( 1st ` (/) )" % SQ2("(/)", "K"))
    c.st("eqtrd", [e, c.st("a1i", [p.st("1st0", [], "( 1st ` (/) ) = (/)")], "( 1st ` (/) ) = (/)")], "( 1st ` %s ) = (/)" % SQ2("(/)", "K"))
    p.done()


if __name__ == "__main__":
    gen_kvapp1()
    gen_ksb()
    gen_ktucmp()
    open("k57a.msrc", "w").write("\n".join(kh.L) + "\n")
