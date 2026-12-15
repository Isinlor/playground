#!/usr/bin/env python3
"""Step 4e (k57, thirteenth part): keeta: the eta entry of a structure
holds at the tail ` R0 ` : ` fun params x => x ` and
` fun params x => mk params ( p_0 params x ) ... ` have the same value,
and that value lies in the value of ` forall params , S params -> S params ` .
Both sides are lambdas over the telescope of the parameters and ` x `
(kipl); their bodies agree at every valuation reached through it (the
valuation ` ( h KCons e ) ` gives ` e ` on the left, kmkab on the right),
so k17's kcurc identifies them after ktlpi rewrites the telescopes; the
typing is kcutyp, with ksps1 for the codomain.  Writes k57m.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import FD, W, KI, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, RC
from k16b import Pp, As, Is, Ks, Mm, US1, KLO, GC, GCo
from k16c import XTl
from k17c import us1_klo
from k15d import fd_of
from k20c import KVCALL
import k16d as V
import k56tpl as E
from k56a import tsub as ttok
import k57b
from k57c import NF, SPS
from k57e import G2_0
from k57h import STH, PRJH, sps_ex, st0
import k57j
import k57k
import k57l
from kasm import apply, tinst, tsub
del kh.L[:]

NS = "suc %s" % Pp
BV0 = "<. (/) , (/) >."
PI = lambda y, x: "<. 5o , <. %s , %s >. >." % (y, x)
MKA = k57l.MKA
MKC1 = k57l.MKC1
SPS1 = k57j.SPS1
TL0 = RC(As, Pp, PI(SPS, BV0))
TR0 = RC(As, Pp, PI(SPS, MKA))
EY = RC(As, Pp, PI(SPS, SPS1))
PL = lambda e: "( ( KPl ` %s ) ` %s )" % (e, NS)
EL, ER = PL(TL0), PL(TR0)
TT = lambda t: ttok(t.pr(), {"d": "D", "n": "N"})
assert (EL, ER, EY) == (TT(E.EL), TT(E.ER), TT(E.EY)), (EL, TT(E.EL))
W0 = W("S", R0, "U")
KEETA_H = (STH, (PRJH, KVCALL))
KEETA = "( %s = %s /\\ %s e. %s )" % (KI(EL, W0), KI(ER, W0), KI(EL, W0), KI(EY, W0))
GFn = lambda X: "( g e. %s |-> %s )" % (D2, KI(X, W("S", "g", "U")))
GL, GR = GFn(BV0), GFn(MKA)
XA = XTl(As, Pp, R0, "S", "U")
YB = lambda g_: "( %s i^i LW )" % KI(SPS, W("S", g_, "U"))
IY = lambda g_: "U_ y e. %s { ( %s KCons y ) }" % (YB(g_), g_)
UNI = "U_ g e. %s %s" % (XA, IY("g"))
ARG = lambda F: "<. %s , <. %s , <. S , <. %s , U >. >. >. >." % (NS, F, R0)
CUe = lambda e, F: "( ( KCu ` %s ) ` %s )" % (e, ARG(F))
KCURC_H = ((("S e. %s" % D1, "T e. %s" % D3), ("G e. %s" % FD, "H e. %s" % FD), ("Y e. KEx", "Z e. KEx")),
           (("E e. KEx", "N e. _om", KPS("E", "N")), "R e. %s" % D2, "A. q e. %s ( G ` q ) = ( H ` q )" % XTl("E", "N", "R", "S", "T")))
KCURC = "%s = %s" % (V.CUl(RC("E", "N", "Y"), "N", "G", "R", "S", "T"), V.CUl(RC("E", "N", "Z"), "N", "H", "R", "S", "T"))
assert V.CUl("e", NS, "F", R0, "S", "U") == CUe("e", "F")


def rc_facts(p, c, f, X, xK, spk, r0):
    """kxtrcpi at E = As , N = Pp , Y = SPS : ( RC e. KEx , KPS(RC, suc P) , BD(RC, suc P) = X , XT(RC, suc P, R0) = UNI )"""
    M = {"E": As, "N": Pp, "R": R0, "T": "U", "Y": SPS, "X": X}
    kx = apply(p, c, "kxtrcpi", tinst(k57b.KXTRCPI_H, M), tsub(k57b.KXTRCPI, M), {"%s e. %s" % (R0, D2): r0, KPS(As, Pp): f["kpP"], "%s e. KEx" % SPS: spk, "%s e. KEx" % X: xK})
    assert tsub(k57b.UNI, M) == UNI
    RCX = RC(As, Pp, PI(SPS, X))
    a = c.st("simpld", [kx], "( %s e. KEx /\\ %s /\\ %s = %s )" % (RCX, KPS(RCX, NS), BD(RCX, NS), X))
    return (c.st("simp1d", [a], "%s e. KEx" % RCX), c.st("simp2d", [a], KPS(RCX, NS)), c.st("simp3d", [a], "%s = %s" % (BD(RCX, NS), X)),
            c.st("simprd", [kx], "%s = %s" % (XTl(RCX, NS, R0, "S", "U"), UNI)))


def tl_at(p, c, f, X, xK, spk, bvK):
    """ktlpi: ( H -> RC(TL0, suc P, X) = RC(As, P, PI(SPS, X)) )"""
    M = {"E": As, "N": Pp, "Y": SPS, "B": BV0, "X": X}
    return apply(p, c, "ktlpi", tinst(k57j.KTLPI_H, M), tsub(k57j.KTLPI, M), {KPS(As, Pp): f["kpP"], "%s e. KEx" % SPS: spk, "%s e. KEx" % BV0: bvK, "%s e. KEx" % X: xK})


def kipl_at(p, c, e, eK, kpe, X, bdl, sp, r0):
    """( H -> KI(PL(e))(W0) = CUe(e, GFn(X)) ) from kipl and BD(e, suc P) = X"""
    GF = lambda e_: "( g e. %s |-> %s )" % (D2, KI(BD(e_, NS), W("S", "g", "U")))
    BODY = lambda e_, r_: "( %s -> %s = %s )" % (KPS(e_, NS), KI("( ( KPl ` %s ) ` %s )" % (e_, NS), W("S", r_, "U")), V.CUl(e_, NS, GF(e_), r_, "S", "U"))
    k = p.st("kipl", [], "( %s e. _om -> ( ( S e. %s /\\ U e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NS, D1, D3, D2, BODY("e", "r")))
    k1 = c.st("sylc", [sp, c.st("jca", [c.get("S e. %s" % D1), c.get("U e. %s" % D3)], "( S e. %s /\\ U e. %s )" % (D1, D3)), k], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (e, BODY("e", "r"), BODY(e, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, BODY(e, "r"), BODY(e, R0)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (e, R0, D2, D2, BODY("e", "r"), BODY(e, R0)))
    k2 = c.st("sylc", [c.st("jca", [eK, r0], "( %s e. KEx /\\ %s e. %s )" % (e, R0, D2)), k1, r2], BODY(e, R0))
    ST = "%s = %s" % (KI(PL(e), W0), V.CUl(e, NS, GF(e), R0, "S", "U"))
    k3 = c.st("mpd", [kpe, k2], ST)
    k4, k4t = rw(p, c, k3, ST, bdl, BD(e, NS), X)
    assert k4t == "%s = %s" % (KI(PL(e), W0), CUe(e, GFn(X))), k4t
    return k4


def cu_eq(p, c, eqlab, e1, e2, F):
    """( H -> CUe(e1, F) = CUe(e2, F) ) from ( H -> e1 = e2 )"""
    return c.st("fveq1d", [c.st("fveq2d", [eqlab], "( KCu ` %s ) = ( KCu ` %s )" % (e1, e2))], "%s = %s" % (CUe(e1, F), CUe(e2, F)))


def kcurc_at(p, c, Y, Z, G, H, facts):
    M = {"S": "S", "T": "U", "G": G, "H": H, "Y": Y, "Z": Z, "E": TL0, "N": NS, "R": R0}
    return apply(p, c, "kcurc", tinst(KCURC_H, M), tsub(KCURC, M), facts)


def over_uni(p, c, f, BODY, prove):
    """( c.H -> A. q e. UNI BODY(q) ) ; prove(cc, L, hl, el) gives ( cc.H -> BODY(( h' KCons e' )) ),
    L lifting a label of c to cc, hl : h' e. XA , el : e' e. YB(h')"""
    def pq(c3):
        qU = c3.get("q e. %s" % UNI)
        e1 = c3.st("sylib", [qU, p.st("eliun", [], "( q e. %s <-> E. g e. %s q e. %s )" % (UNI, XA, IY("g")))], "E. g e. %s q e. %s" % (XA, IY("g")))
        e1b = c3.st("sylib", [e1, p.st("cbvrexvw", [p.st("!cong", [], "( g = h' -> ( q e. %s <-> q e. %s ) )" % (IY("g"), IY("h'")))], "( E. g e. %s q e. %s <-> E. h' e. %s q e. %s )" % (XA, IY("g"), XA, IY("h'")))],
                    "E. h' e. %s q e. %s" % (XA, IY("h'")))
        c4a = Ctx(p, (c3.t, "h' e. %s" % XA))
        c4 = Ctx(p, (c4a.t, "q e. %s" % IY("h'")))
        e2 = c4.st("sylib", [c4.get("q e. %s" % IY("h'")), p.st("eliun", [], "( q e. %s <-> E. y e. %s q e. { ( h' KCons y ) } )" % (IY("h'"), YB("h'")))], "E. y e. %s q e. { ( h' KCons y ) }" % YB("h'"))
        e2b = c4.st("sylib", [e2, p.st("cbvrexvw", [p.st("!cong", [], "( y = e' -> ( q e. { ( h' KCons y ) } <-> q e. { ( h' KCons e' ) } ) )")],
                                        "( E. y e. %s q e. { ( h' KCons y ) } <-> E. e' e. %s q e. { ( h' KCons e' ) } )" % (YB("h'"), YB("h'")))], "E. e' e. %s q e. { ( h' KCons e' ) }" % YB("h'"))
        c5a = Ctx(p, (c4.t, "e' e. %s" % YB("h'")))
        c5 = Ctx(p, (c5a.t, "q e. { ( h' KCons e' ) }"))
        qe = c5.st("sylib", [c5.get("q e. { ( h' KCons e' ) }"), p.st("velsn", [], "( q e. { ( h' KCons e' ) } <-> q = ( h' KCons e' ) )")], "q = ( h' KCons e' )")
        chx = [c.H, c3.H, c4a.H, c4.H, c5a.H, c5.H]
        L = lambda lab, st: up(p, lab, st, chx)
        hl = up(p, c4a.get("h' e. %s" % XA), "h' e. %s" % XA, [c4a.H, c4.H, c5a.H, c5.H])
        el = up(p, c5a.get("e' e. %s" % YB("h'")), "e' e. %s" % YB("h'"), [c5a.H, c5.H])
        QKE = "( h' KCons e' )"
        r = prove(c5, L, hl, el)
        r5 = c5.st("mpbird", [r, c5.st("syl", [qe, p.st("!cong", [], "( q = %s -> ( %s <-> %s ) )" % (QKE, BODY("q"), BODY(QKE)))], "( %s <-> %s )" % (BODY("q"), BODY(QKE)))], BODY("q"))
        r4 = c4.st("mpd", [e2b, p.st("rexlimdva", [p.st("ex", [r5], "( %s -> ( q e. { ( h' KCons e' ) } -> %s ) )" % (c5a.H, BODY("q")))], "( %s -> ( E. e' e. %s q e. { ( h' KCons e' ) } -> %s ) )" % (c4.H, YB("h'"), BODY("q")))], BODY("q"))
        return c3.st("mpd", [e1b, p.st("rexlimdva", [p.st("ex", [r4], "( %s -> ( q e. %s -> %s ) )" % (c4a.H, IY("h'"), BODY("q")))], "( %s -> ( E. h' e. %s q e. %s -> %s ) )" % (c3.H, XA, IY("h'"), BODY("q")))], BODY("q"))
    return ral_intro(p, c, "q", "q", UNI, BODY, pq)


def gen_keeta():
    p = P("keeta", "The eta entry of a structure holds at the tail ` R0 ` : the identity on the structure and the constructor applied to the parameters and the projections have the same value, which lies in the value of the entry's type.")
    c = Ctx(p, KEETA_H)
    g = c.get
    f = st0(p, c)
    sS, sU, sP = g("S e. %s" % D1), g("U e. %s" % D3), g("%s e. _om" % Pp)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    sp = c.st("syl", [sP, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)
    o1 = c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
    spk = sps_ex(p, c)
    bvK = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % BV0)], "%s e. KEx" % BV0)], "%s e. KEx" % BV0)
    klo = c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO))
    IC = k57j.IC
    ick = c.st("syl2anc", [g("%s e. _om" % Is), klo, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Is, US1, KLO, IC))], "%s e. KEx" % IC)
    s1K = c.st("syl3anc", [ick, sP, o1, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ 1o e. _om ) -> %s e. KEx )" % (IC, Pp, SPS1))], "%s e. KEx" % SPS1)
    K0 = Ks("(/)")
    gc0 = rsp_at(p, c, "j'", "(/)", Mm, GCo, g(GC), f["z1"])
    k0o = c.st("simp1d", [c.st("simprd", [gc0], G2_0)], "%s e. _om" % K0)
    MK0 = "<. 2o , <. %s , %s >. >." % (K0, US1)
    mk0 = c.st("syl2anc", [k0o, klo, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (K0, US1, KLO, MK0))], "%s e. KEx" % MK0)
    mk1 = c.st("syl3anc", [mk0, sP, o1, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ 1o e. _om ) -> %s e. KEx )" % (MK0, Pp, MKC1))], "%s e. KEx" % MKC1)
    MX = {"A": MKC1, "M": NF}
    mkaK = apply(p, c, "kmkex", tinst(k57k.KMKEX_H, MX), tsub(k57k.KMKEX, MX), {"%s e. KEx" % MKC1: mk1, "%s e. _om" % NF: f["sF"]})
    assert tsub(k57k.KMKEX, MX) == "%s e. KEx" % MKA
    tlK, kpL, bdL, xeL = rc_facts(p, c, f, BV0, bvK, spk, r0)
    trK, kpR, bdR, xeR = rc_facts(p, c, f, MKA, mkaK, spk, r0)
    eyK, kpY, bdY, xeY = rc_facts(p, c, f, SPS1, s1K, spk, r0)
    ipL = kipl_at(p, c, TL0, tlK, kpL, BV0, bdL, sp, r0)
    ipR = kipl_at(p, c, TR0, trK, kpR, MKA, bdR, sp, r0)
    # GL , GR e. FD
    cg = Ctx(p, (c.t, "g e. %s" % D2))
    SGU = "( S e. %s /\\ g e. %s /\\ U e. %s )" % (D1, D2, D3)
    sgu = cg.st("3jca", [cg.get("S e. %s" % D1), cg.get("g e. %s" % D2), cg.get("U e. %s" % D3)], SGU)
    LWg = lambda X, xK: cg.st("syl2anc", [up(p, xK, "%s e. KEx" % X, [c.H, cg.H]), sgu, p.st("kilw", [], "( ( %s e. KEx /\\ %s ) -> %s e. LW )" % (X, SGU, KI(X, W("S", "g", "U"))))], "%s e. LW" % KI(X, W("S", "g", "U")))
    glD = fd_of(p, c, GL, "g", KI(BV0, W("S", "g", "U")), LWg(BV0, bvK))
    grD = fd_of(p, c, GR, "g", KI(MKA, W("S", "g", "U")), LWg(MKA, mkaK))
    # the bodies at the valuations reached through the parameters and x
    SPQ = lambda q: KI(SPS1, W("S", q, "U"))
    BEQ = lambda q: "( %s ` %s ) = ( %s ` %s )" % (GL, q, GR, q)
    BTY = lambda q: "( %s ` %s ) e. %s" % (GL, q, SPQ(q))
    BODY = lambda q: "( %s /\\ %s )" % (BEQ(q), BTY(q))

    def prove(cc, L, hl, el):
        gg = cc.get
        QKE = "( h' KCons e' )"
        r0c = L(r0, "%s e. %s" % (R0, D2))
        SRTU = "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, As, Pp, KPS(As, Pp))
        srtu = cc.st("jca", [cc.st("3jca", [gg("S e. %s" % D1), r0c, gg("U e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)),
                             cc.st("3jca", [gg("%s e. KEx" % As), gg("%s e. _om" % Pp), L(f["kpP"], KPS(As, Pp))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp)))], SRTU)
        H3A = "A. v e. _om ( h' ` ( %s +o v ) ) = ( %s ` v )" % (Pp, R0)
        hD = cc.st("simpld", [cc.st("syl2anc", [srtu, hl, p.st("kxtshr", [], "( ( %s /\\ h' e. %s ) -> ( h' e. %s /\\ %s ) )" % (SRTU, XA, D2, H3A))], "( h' e. %s /\\ %s )" % (D2, H3A))], "h' e. %s" % D2)
        eL = cc.st("elin2d", [el], "e' e. LW")
        eS = cc.st("elin1d", [el], "e' e. %s" % KI(SPS, W("S", "h'", "U")))
        qkD = cc.st("syl2anc", [hD, eL, p.st("kconscl", [], "( ( h' e. %s /\\ e' e. LW ) -> %s e. %s )" % (D2, QKE, D2))], "%s e. %s" % (QKE, D2))
        WQ = W("S", QKE, "U")
        gv = lambda GF_, X: cc.st("syl", [qkD, p.st("fvmpt", [p.st("!cong", [], "( g = %s -> %s = %s )" % (QKE, KI(X, W("S", "g", "U")), KI(X, WQ))), p.st("eqid", [], "%s = %s" % (GF_, GF_)), p.st("fvex", [], "%s e. _V" % KI(X, WQ))],
                                                  "( %s e. %s -> ( %s ` %s ) = %s )" % (QKE, D2, GF_, QKE, KI(X, WQ)))], "( %s ` %s ) = %s" % (GF_, QKE, KI(X, WQ)))
        SQU = "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, QKE, D2, D3)
        kb = cc.st("syl", [cc.st("3jca", [gg("S e. %s" % D1), qkD, gg("U e. %s" % D3)], SQU), p.st("kibt", [p.st("0ex", [], "(/) e. _V")], "( %s -> %s = ( %s ` (/) ) )" % (SQU, KI(BV0, WQ), QKE))],
                   "%s = ( %s ` (/) )" % (KI(BV0, WQ), QKE))
        k0 = cc.st("syl2anc", [hD, eL, p.st("kconsv0", [], "( ( h' e. %s /\\ e' e. LW ) -> ( %s ` (/) ) = e' )" % (D2, QKE))], "( %s ` (/) ) = e'" % QKE)
        gl = cc.st("eqtrd", [cc.st("eqtrd", [gv(GL, BV0), kb], "( %s ` %s ) = ( %s ` (/) )" % (GL, QKE, QKE)), k0], "( %s ` %s ) = e'" % (GL, QKE))
        MQ = {"Q": "h'", "X": "e'"}
        mk = apply(p, cc, "kmkab", tinst(k57l.KMKAB_H, MQ), tsub(k57l.KMKAB, MQ), {tsub(k57l.QX_H[0], MQ): hl, tsub(k57l.QX_H[1], MQ): el})
        gr = cc.st("eqtrd", [gv(GR, MKA), mk], "( %s ` %s ) = e'" % (GR, QKE))
        beq = cc.st("eqtr4d", [gl, gr], BEQ(QKE))
        MS = {"G": "h'", "X": "e'"}
        s1 = apply(p, cc, "ksps1", tinst(k57j.KSPS1_H, MS), tsub(k57j.KSPS1, MS), {"h' e. %s" % D2: hD, "e' e. LW": eL})
        eS1 = cc.st("eleqtrrd", [eS, s1], "e' e. %s" % SPQ(QKE))
        bty = cc.st("eqeltrd", [gl, eS1], BTY(QKE))
        return cc.st("jca", [beq, bty], BODY(QKE))
    allU = over_uni(p, c, f, BODY, prove)
    aEq = c.st("syl", [allU, p.st("ralimi", [p.st("simpl", [], "( %s -> %s )" % (BODY("q"), BEQ("q")))], "( A. q e. %s %s -> A. q e. %s %s )" % (UNI, BODY("q"), UNI, BEQ("q")))], "A. q e. %s %s" % (UNI, BEQ("q")))
    aTy = c.st("syl", [allU, p.st("ralimi", [p.st("simpr", [], "( %s -> %s )" % (BODY("q"), BTY("q")))], "( A. q e. %s %s -> A. q e. %s %s )" % (UNI, BODY("q"), UNI, BTY("q")))], "A. q e. %s %s" % (UNI, BTY("q")))
    XL = XTl(TL0, NS, R0, "S", "U")
    XY = XTl(EY, NS, R0, "S", "U")
    aEq2, _ = rw(p, c, aEq, "A. q e. %s %s" % (UNI, BEQ("q")), c.st("eqcomd", [xeL], "%s = %s" % (UNI, XL)), UNI, XL)
    aTy2, aTy2t = rw(p, c, aTy, "A. q e. %s %s" % (UNI, BTY("q")), c.st("eqcomd", [bdY], "%s = %s" % (SPS1, BD(EY, NS))), SPS1, BD(EY, NS))
    aTy3, aTy3t = rw(p, c, aTy2, aTy2t, c.st("eqcomd", [xeY], "%s = %s" % (UNI, XY)), UNI, XY)
    TYQ = lambda q: "( %s ` %s ) e. %s" % (GL, q, KI(BD(EY, NS), W("S", q, "U")))
    assert aTy3t == "A. q e. %s %s" % (XY, TYQ("q")), aTy3t
    # the equation
    t1 = tl_at(p, c, f, BV0, bvK, spk, bvK)
    t2 = tl_at(p, c, f, MKA, mkaK, spk, bvK)
    t3 = tl_at(p, c, f, SPS1, s1K, spk, bvK)
    RB, RM, RS = RC(TL0, NS, BV0), RC(TL0, NS, MKA), RC(TL0, NS, SPS1)
    FACT = {"%s e. %s" % (GL, FD): glD, "%s e. %s" % (GR, FD): grD, "%s e. KEx" % BV0: bvK, "%s e. KEx" % MKA: mkaK, "%s e. KEx" % SPS1: s1K, "%s e. KEx" % TL0: tlK,
            "%s e. _om" % NS: sp, KPS(TL0, NS): kpL, "%s e. %s" % (R0, D2): r0}
    f1 = dict(FACT)
    f1["A. q e. %s %s" % (XL, BEQ("q"))] = aEq2
    rc1 = kcurc_at(p, c, BV0, MKA, GL, GR, f1)
    a1 = cu_eq(p, c, c.st("eqcomd", [t1], "%s = %s" % (TL0, RB)), TL0, RB, GL)
    a2 = cu_eq(p, c, t2, RM, TR0, GR)
    e1 = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [ipL, a1], "%s = %s" % (KI(EL, W0), CUe(RB, GL))), rc1], "%s = %s" % (KI(EL, W0), CUe(RM, GR))), a2], "%s = %s" % (KI(EL, W0), CUe(TR0, GR)))
    eqres = c.st("eqtr4d", [e1, ipR], "%s = %s" % (KI(EL, W0), KI(ER, W0)))
    # the typing
    triv = ral_intro(p, c, "q", "q", XL, lambda q: "( %s ` %s ) = ( %s ` %s )" % (GL, q, GL, q), lambda c2: c2.st("a1i", [p.st("eqid", [], "( %s ` q ) = ( %s ` q )" % (GL, GL))], "( %s ` q ) = ( %s ` q )" % (GL, GL)))
    f2 = dict(FACT)
    f2["A. q e. %s ( %s ` q ) = ( %s ` q )" % (XL, GL, GL)] = triv
    rc2 = kcurc_at(p, c, BV0, SPS1, GL, GL, f2)
    a3 = cu_eq(p, c, t3, RS, EY, GL)
    e2 = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [ipL, a1], "%s = %s" % (KI(EL, W0), CUe(RB, GL))), rc2], "%s = %s" % (KI(EL, W0), CUe(RS, GL))), a3], "%s = %s" % (KI(EL, W0), CUe(EY, GL)))
    TB = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> %s e. %s )" % (KPS(e, NS), XTl(e, NS, r, "S", "U"), GL, KI(BD(e, NS), W("S", "q", "U")), V.CUl(e, NS, GL, r, "S", "U"), KI(e, W("S", r, "U")))
    CT = "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, GL, FD)
    kt = p.st("kcutyp", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (NS, CT, D2, TB("e", "r")))
    al = c.st("sylc", [sp, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), glD], CT), kt], "A. e e. KEx A. r e. %s %s" % (D2, TB("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (EY, TB("e", "r"), TB(EY, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, TB(EY, "r"), TB(EY, R0)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (EY, R0, D2, D2, TB("e", "r"), TB(EY, R0)))
    b1 = c.st("sylc", [c.st("jca", [eyK, r0], "( %s e. KEx /\\ %s e. %s )" % (EY, R0, D2)), al, r2], TB(EY, R0))
    cu = c.st("mpd", [c.st("jca", [kpY, aTy3], "( %s /\\ A. q e. %s %s )" % (KPS(EY, NS), XY, TYQ("q"))), b1], "%s e. %s" % (CUe(EY, GL), KI(EY, W0)))
    tyres = c.st("eqeltrd", [e2, cu], "%s e. %s" % (KI(EL, W0), KI(EY, W0)))
    c.st("jca", [eqres, tyres], KEETA)
    p.done()


if __name__ == "__main__":
    gen_keeta()
    open("k57m.msrc", "w").write("\n".join(kh.L) + "\n")
