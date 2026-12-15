#!/usr/bin/env python3
"""Step 4e (k57, fifteenth part): kprred: the reduction entry of
projection ` K ` of a structure holds at the tail ` R0 ` :
` fun params fields => p_K params ( mk params fields ) ` and
` fun params fields => field_K ` have the same value, which lies in the
value of ` forall params fields , ( type of field K ) ` .  Both sides are
lambdas over the constructor's telescope (kipl); their bodies agree at
every valuation reached through it (kprb, kibt), so kcurc identifies
them; for the typing, kcurc moves the value to the type's telescope and
kcutyp applies: the field value lies in its binder type (kxtpt), which is
the lifted domain's value (kilift).  Writes k57o.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import FD, W, KI, KPS, up, rw, eq_sub
from k13c import ral_intro, rsp_at
from k15b import R0
from k15d import fd_of
from k16a import BD, DM, RC
from k16b import Pp, Ks, Mm, US1, KLO, GC, GCo
from k16c import XTl
from k17c import us1_klo
from k20c import KVCALL
import k16d as V
import k56tpl as E
from k56a import tsub as ttok
import k57a
import k57d
from k57c import C0, NF
from k57e import G2_0
from k57h import STH, PRJH, NPk, NPF, st0
import k57n
from k57n import PCK, MK0, PJP, MKN, BL, BR, PRL, PRR, K0
from kasm import apply, tinst, tsub
del kh.L[:]

KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
PK = NPk("K")
O = KSB(NF, "suc K")
KK = KSB(NF, "K")
DMK = DM(C0, PK)
LFk = "( ( KLift ` %s ) ` <. %s , (/) >. )" % (DMK, KK)
PRY = RC(C0, NPF, LFk)
assert PRY == ttok(E.PRY.pr(), {"d": "D", "n": "N", "k": "K"}), PRY
W0 = W("S", R0, "U")
XC = XTl(C0, NPF, R0, "S", "U")
KPRRED_H = (STH, (PRJH, KVCALL), "K e. %s" % NF)
KPRRED = "( %s = %s /\\ %s e. %s )" % (KI(PRL, W0), KI(PRR, W0), KI(PRL, W0), KI(PRY, W0))
GFn = lambda X: "( g e. %s |-> %s )" % (D2, KI(X, W("S", "g", "U")))
GBL, GBR = GFn(BL), GFn(BR)
CUe = lambda e, F: V.CUl(e, NPF, F, R0, "S", "U")
PLn = lambda e: "( ( KPl ` %s ) ` %s )" % (e, NPF)
assert (PLn(RC(C0, NPF, BL)), PLn(RC(C0, NPF, BR))) == (PRL, PRR)


def rcd(p, c, f, X, xK):
    """krcdm at E = C0 , N = NPF : ( RC e. KEx , KPS(RC, NPF) , A. k e. NPF DM(RC, k) = DM(C0, k) , BD(RC, NPF) = X )"""
    RCX = RC(C0, NPF, X)
    CON = "( ( %s e. KEx /\\ %s ) /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (RCX, KPS(RCX, NPF), NPF, DM(RCX, "k"), DM(C0, "k"), BD(RCX, NPF), X)
    r = apply(p, c, "krcdm", (("%s e. KEx" % C0, "%s e. _om" % NPF), (KPS(C0, NPF), "%s e. KEx" % X)), CON, {"%s e. KEx" % C0: f["cK"], "%s e. _om" % NPF: f["pn"], KPS(C0, NPF): f["kpC"], "%s e. KEx" % X: xK})
    a = c.st("simpld", [r], "( %s e. KEx /\\ %s )" % (RCX, KPS(RCX, NPF)))
    b = c.st("simprd", [r], "( A. k e. %s %s = %s /\\ %s = %s )" % (NPF, DM(RCX, "k"), DM(C0, "k"), BD(RCX, NPF), X))
    return (c.st("simpld", [a], "%s e. KEx" % RCX), c.st("simprd", [a], KPS(RCX, NPF)), c.st("simpld", [b], "A. k e. %s %s = %s" % (NPF, DM(RCX, "k"), DM(C0, "k"))),
            c.st("simprd", [b], "%s = %s" % (BD(RCX, NPF), X)))


def kipl_n(p, c, e, eK, kpe, X, bdl, r0, pn):
    """( H -> KI(PLn(e))(W0) = CUe(e, GFn(X)) ) from kipl and BD(e, NPF) = X"""
    GF = lambda e_: "( g e. %s |-> %s )" % (D2, KI(BD(e_, NPF), W("S", "g", "U")))
    BODY = lambda e_, r_: "( %s -> %s = %s )" % (KPS(e_, NPF), KI(PLn(e_), W("S", r_, "U")), V.CUl(e_, NPF, GF(e_), r_, "S", "U"))
    k = p.st("kipl", [], "( %s e. _om -> ( ( S e. %s /\\ U e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NPF, D1, D3, D2, BODY("e", "r")))
    k1 = c.st("sylc", [pn, c.st("jca", [c.get("S e. %s" % D1), c.get("U e. %s" % D3)], "( S e. %s /\\ U e. %s )" % (D1, D3)), k], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (e, BODY("e", "r"), BODY(e, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, BODY(e, "r"), BODY(e, R0)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (e, R0, D2, D2, BODY("e", "r"), BODY(e, R0)))
    k2 = c.st("sylc", [c.st("jca", [eK, r0], "( %s e. KEx /\\ %s e. %s )" % (e, R0, D2)), k1, r2], BODY(e, R0))
    ST = "%s = %s" % (KI(PLn(e), W0), V.CUl(e, NPF, GF(e), R0, "S", "U"))
    k3 = c.st("mpd", [kpe, k2], ST)
    k4, k4t = rw(p, c, k3, ST, bdl, BD(e, NPF), X)
    assert k4t == "%s = %s" % (KI(PLn(e), W0), CUe(e, GFn(X))), k4t
    return k4


def gen_kprred():
    p = P("kprred", "The reduction entry of projection ` K ` of a structure holds at the tail ` R0 ` : the projection applied to the constructor applied to the parameters and fields, and field ` K ` , have the same value, which lies in the value of the entry's type.")
    c = Ctx(p, KPRRED_H)
    g = c.get
    f = st0(p, c)
    sS, sU, sP = g("S e. %s" % D1), g("U e. %s" % D3), g("%s e. _om" % Pp)
    sF, pn, kN = f["sF"], f["pn"], g("K e. %s" % NF)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    ko = c.st("syl2anc", [kN, sF, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (NF, NF))], "K e. _om")
    klo = c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO))
    p0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    # the bodies are expressions
    nk = rsp_at(p, c, "j", "K", NF, lambda j: "( N ` %s ) e. _om" % j, g("A. j e. %s ( N ` j ) e. _om" % NF), kN)
    pcK = c.st("syl2anc", [nk, klo, p.st("kexco", [], "( ( ( N ` K ) e. _om /\\ %s e. %s ) -> %s e. KEx )" % (US1, KLO, PCK))], "%s e. KEx" % PCK)
    pjK = c.st("syl3anc", [pcK, sP, sF, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (PCK, Pp, NF, PJP))], "%s e. KEx" % PJP)
    gc0 = rsp_at(p, c, "j'", "(/)", Mm, GCo, g(GC), f["z1"])
    k0o = c.st("simp1d", [c.st("simprd", [gc0], G2_0)], "%s e. _om" % K0)
    mk0 = c.st("syl2anc", [k0o, klo, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (K0, US1, KLO, MK0))], "%s e. KEx" % MK0)
    mkn = c.st("syl3anc", [mk0, pn, p0, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (MK0, NPF, MKN))], "%s e. KEx" % MKN)
    BIN = "( %s e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (BL, PJP, MKN, PJP, MKN)
    blK = c.st("simp1d", [c.st("syl2anc", [pjK, mkn, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (PJP, MKN, BIN))], BIN)], "%s e. KEx" % BL)
    oo = k57a.ksb_om(p, c, NF, sF, "K", kN)
    brK = c.st("syl", [oo, p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (O, BR))], "%s e. KEx" % BR)
    pk = c.st("syl2anc", [sP, ko, p.st("nnacl", [], "( ( %s e. _om /\\ K e. _om ) -> %s e. _om )" % (Pp, PK))], "%s e. _om" % PK)
    pkN = c.st("mpbid", [kN, c.st("syl3anc", [ko, sF, sP, p.st("nnaord", [], "( ( K e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( K e. %s <-> %s e. %s ) )" % (NF, Pp, NF, PK, NPF))],
                                  "( K e. %s <-> %s e. %s )" % (NF, PK, NPF))], "%s e. %s" % (PK, NPF))
    pkss = c.st("syl2anc", [c.st("syl", [pn, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NPF, NPF))], "Ord %s" % NPF), pkN, p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (NPF, PK, NPF, PK, NPF))], "%s C_ %s" % (PK, NPF))
    kpPK = c.st("mpd", [f["kpC"], c.st("syl", [pkss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (PK, NPF, KPS(C0, NPF), KPS(C0, PK)))], "( %s -> %s )" % (KPS(C0, NPF), KPS(C0, PK)))], KPS(C0, PK))
    BK_ = BD(C0, PK)
    bdk = c.st("syl3anc", [f["cK"], pk, kpPK, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (C0, PK, KPS(C0, PK), BK_))], "%s e. KEx" % BK_)
    t5 = rsp_at(p, c, "k", PK, NPF, lambda k: "( 1st ` %s ) = 5o" % BD(C0, k), f["kpC"], pkN)
    A_, B_ = "( 1st ` ( 2nd ` %s ) )" % BK_, "( 2nd ` ( 2nd ` %s ) )" % BK_
    PIW = "<. 5o , <. %s , %s >. >." % (A_, B_)
    k5 = c.st("mpd", [t5, c.st("syl", [bdk, p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (BK_, BK_, BK_, PIW, A_, B_))],
                                 "( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) )" % (BK_, BK_, PIW, A_, B_))], "( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (BK_, PIW, A_, B_))
    dmK = c.st("simpld", [c.st("simprd", [k5], "( %s e. KEx /\\ %s e. KEx )" % (A_, B_))], "%s e. KEx" % DMK)
    kkg = c.st("syl2anc", [sF, kN, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (NF, NF, KK, KK, NF))], "( %s e. _om /\\ ( K +o %s ) = %s )" % (KK, KK, NF))
    kko = c.st("simpld", [kkg], "%s e. _om" % KK)
    lfK = c.st("syl3anc", [dmK, kko, p0, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (DMK, KK, LFk))], "%s e. KEx" % LFk)
    rlK, kpL, dmL, bdL = rcd(p, c, f, BL, blK)
    rrK, kpR, dmR, bdR = rcd(p, c, f, BR, brK)
    ryK, kpY, dmY, bdY = rcd(p, c, f, LFk, lfK)
    ipL = kipl_n(p, c, RC(C0, NPF, BL), rlK, kpL, BL, bdL, r0, pn)
    ipR = kipl_n(p, c, RC(C0, NPF, BR), rrK, kpR, BR, bdR, r0, pn)
    # GBL , GBR e. FD
    cg = Ctx(p, (c.t, "g e. %s" % D2))
    SGU = "( S e. %s /\\ g e. %s /\\ U e. %s )" % (D1, D2, D3)
    sgu = cg.st("3jca", [cg.get("S e. %s" % D1), cg.get("g e. %s" % D2), cg.get("U e. %s" % D3)], SGU)
    LWg = lambda X, xK: cg.st("syl2anc", [up(p, xK, "%s e. KEx" % X, [c.H, cg.H]), sgu, p.st("kilw", [], "( ( %s e. KEx /\\ %s ) -> %s e. LW )" % (X, SGU, KI(X, W("S", "g", "U"))))], "%s e. LW" % KI(X, W("S", "g", "U")))
    glD = fd_of(p, c, GBL, "g", KI(BL, W("S", "g", "U")), LWg(BL, blK))
    grD = fd_of(p, c, GBR, "g", KI(BR, W("S", "g", "U")), LWg(BR, brK))
    # the bodies at the valuations reached through the constructor's telescope
    SRUC = "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, C0, NPF, KPS(C0, NPF))
    sruc = c.st("jca", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [f["cK"], pn, f["kpC"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (C0, NPF, KPS(C0, NPF)))], SRUC)
    H3 = "A. v e. _om ( q ` ( %s +o v ) ) = ( %s ` v )" % (NPF, R0)
    YQ = "( q ` %s )" % O
    KN3 = tsub(k57d.KNNA3, {"P": Pp, "J": O, "M": "K"})
    kn3 = c.st("syl3anc", [sP, oo, ko, p.st("knna3", [], "( ( %s e. _om /\\ %s e. _om /\\ K e. _om ) -> %s )" % (Pp, O, KN3))], KN3)
    iv = c.st("syl2anc", [sF, kN, p.st("ksbinvg", [], "( ( %s e. _om /\\ K e. %s ) -> ( suc K +o %s ) = %s )" % (NF, NF, O, NF))], "( suc K +o %s ) = %s" % (O, NF))
    sk = c.st("syl", [ko, p.st("peano2", [], "( K e. _om -> suc K e. _om )")], "suc K e. _om")
    cm = c.st("syl2anc", [oo, sk, p.st("nnacom", [], "( ( %s e. _om /\\ suc K e. _om ) -> ( %s +o suc K ) = ( suc K +o %s ) )" % (O, O, O))], "( %s +o suc K ) = ( suc K +o %s )" % (O, O))
    oK = c.st("eqtrd", [cm, iv], "( %s +o suc K ) = %s" % (O, NF))
    n1 = c.st("eqtrd", [c.st("simpld", [kn3], "( %s +o suc %s ) = ( %s +o ( %s +o suc K ) )" % (O, PK, Pp, O)), c.st("oveq2d", [oK], "( %s +o ( %s +o suc K ) ) = %s" % (Pp, O, NPF))], "( %s +o suc %s ) = %s" % (O, PK, NPF))
    ks = c.st("syl2anc", [sF, kN, p.st("ksbsucg", [], "( ( %s e. _om /\\ K e. %s ) -> %s = suc %s )" % (NF, NF, KK, O))], "%s = suc %s" % (KK, O))
    SHO = "( w e. _om |-> ( q ` ( suc %s +o w ) ) )" % O
    SHK = "( w e. _om |-> ( q ` ( %s +o w ) ) )" % KK
    sho = c.st("syl", [c.st("eqcomd", [ks], "suc %s = %s" % (O, KK)), p.st("!cong", [], "( suc %s = %s -> %s = %s )" % (O, KK, SHO, SHK))], "%s = %s" % (SHO, SHK))
    SH0 = "( v e. _om |-> ( q ` if ( v e. (/) , v , ( %s +o v ) ) ) )" % KK
    i0 = p.st("ax-mp", [p.st("noel", [], "-. v e. (/)"), p.st("iffalse", [], "( -. v e. (/) -> if ( v e. (/) , v , ( %s +o v ) ) = ( %s +o v ) )" % (KK, KK))], "if ( v e. (/) , v , ( %s +o v ) ) = ( %s +o v )" % (KK, KK))
    m1 = p.st("mpteq2i", [p.st("fveq2i", [i0], "( q ` if ( v e. (/) , v , ( %s +o v ) ) ) = ( q ` ( %s +o v ) )" % (KK, KK))], "%s = ( v e. _om |-> ( q ` ( %s +o v ) ) )" % (SH0, KK))
    m2 = p.st("cbvmptv", [p.st("!cong", [], "( v = w -> ( q ` ( %s +o v ) ) = ( q ` ( %s +o w ) ) )" % (KK, KK))], "( v e. _om |-> ( q ` ( %s +o v ) ) ) = %s" % (KK, SHK))
    m3 = p.st("eqtri", [m1, m2], "%s = %s" % (SH0, SHK))
    BEQ = lambda q: "( %s ` %s ) = ( %s ` %s )" % (GBL, q, GBR, q)
    BTY = lambda q: "( %s ` %s ) e. %s" % (GBL, q, KI(BD(PRY, NPF), W("S", q, "U")))
    BODY = lambda q: "( %s /\\ %s )" % (BEQ(q), BTY(q))

    def pq(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        qX = c2.get("q e. %s" % XC)
        qD = c2.st("simpld", [c2.st("syl2anc", [L(sruc, SRUC), qX, p.st("kxtshr", [], "( ( %s /\\ q e. %s ) -> ( q e. %s /\\ %s ) )" % (SRUC, XC, D2, H3))], "( q e. %s /\\ %s )" % (D2, H3))], "q e. %s" % D2)
        WQ = W("S", "q", "U")
        gv = lambda GF_, X: c2.st("syl", [qD, p.st("fvmpt", [p.st("!cong", [], "( g = q -> %s = %s )" % (KI(X, W("S", "g", "U")), KI(X, WQ))), p.st("eqid", [], "%s = %s" % (GF_, GF_)), p.st("fvex", [], "%s e. _V" % KI(X, WQ))],
                                                  "( q e. %s -> ( %s ` q ) = %s )" % (D2, GF_, KI(X, WQ)))], "( %s ` q ) = %s" % (GF_, KI(X, WQ)))
        pb = apply(p, c2, "kprb", k57n.KPRB_H, k57n.KPRB, {})
        gl = c2.st("eqtrd", [gv(GBL, BL), pb], "( %s ` q ) = %s" % (GBL, YQ))
        SQU = "( S e. %s /\\ q e. %s /\\ U e. %s )" % (D1, D2, D3)
        kb = c2.st("syl", [c2.st("3jca", [c2.get("S e. %s" % D1), qD, c2.get("U e. %s" % D3)], SQU), p.st("kibt", [p.st("fvex", [], "%s e. _V" % O)], "( %s -> %s = %s )" % (SQU, KI(BR, WQ), YQ))], "%s = %s" % (KI(BR, WQ), YQ))
        gr = c2.st("eqtrd", [gv(GBR, BR), kb], "( %s ` q ) = %s" % (GBR, YQ))
        beq = c2.st("eqtr4d", [gl, gr], BEQ("q"))
        # the field value lies in the lifted domain's value
        SRU = "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)
        HPT = "( ( %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) /\\ ( q e. %s /\\ ( %s e. _om /\\ %s e. _om ) /\\ ( %s +o suc %s ) = %s ) )" % (SRU, C0, NPF, KPS(C0, NPF), XC, O, PK, O, PK, NPF)
        hpt = c2.st("jca", [L(sruc, SRUC), c2.st("3jca", [qX, c2.st("jca", [L(oo, "%s e. _om" % O), L(pk, "%s e. _om" % PK)], "( %s e. _om /\\ %s e. _om )" % (O, PK)), L(n1, "( %s +o suc %s ) = %s" % (O, PK, NPF))],
                                                    "( q e. %s /\\ ( %s e. _om /\\ %s e. _om ) /\\ ( %s +o suc %s ) = %s )" % (XC, O, PK, O, PK, NPF))], HPT)
        VT = lambda sh: KI(DMK, W("S", sh, "U"))
        pt = c2.st("syl", [hpt, p.st("kxtpt", [], "( %s -> %s e. ( %s i^i LW ) )" % (HPT, YQ, VT(SHO)))], "%s e. ( %s i^i LW )" % (YQ, VT(SHO)))
        m4 = c2.st("elin1d", [pt], "%s e. %s" % (YQ, VT(SHO)))
        m5, m5t = rw(p, c2, m4, "%s e. %s" % (YQ, VT(SHO)), L(sho, "%s = %s" % (SHO, SHK)), SHO, SHK)
        SKU = "( %s e. KEx /\\ ( %s e. _om /\\ (/) e. _om ) /\\ ( S e. %s /\\ q e. %s /\\ U e. %s ) )" % (DMK, KK, D1, D2, D3)
        il = c2.st("syl", [c2.st("3jca", [L(dmK, "%s e. KEx" % DMK), c2.st("jca", [L(kko, "%s e. _om" % KK), L(p0, "(/) e. _om")], "( %s e. _om /\\ (/) e. _om )" % KK),
                                          c2.st("3jca", [c2.get("S e. %s" % D1), qD, c2.get("U e. %s" % D3)], SQU)], SKU),
                           p.st("kilift", [], "( %s -> %s = %s )" % (SKU, KI(LFk, WQ), VT(SH0)))], "%s = %s" % (KI(LFk, WQ), VT(SH0)))
        il2, il2t = eq_sub(p, c2, c2.st("a1i", [m3], "%s = %s" % (SH0, SHK)), SH0, SHK, VT(SH0))
        ilf = c2.st("eqtrd", [il, il2], "%s = %s" % (KI(LFk, WQ), VT(SHK)))
        m6 = c2.st("eleqtrrd", [m5, ilf], "%s e. %s" % (YQ, KI(LFk, WQ)))
        m7 = c2.st("eqeltrd", [gl, m6], "( %s ` q ) e. %s" % (GBL, KI(LFk, WQ)))
        bty, btyt = rw(p, c2, m7, "( %s ` q ) e. %s" % (GBL, KI(LFk, WQ)), L(c.st("eqcomd", [bdY], "%s = %s" % (LFk, BD(PRY, NPF))), "%s = %s" % (LFk, BD(PRY, NPF))), LFk, BD(PRY, NPF))
        assert btyt == BTY("q"), btyt
        return c2.st("jca", [beq, bty], BODY("q"))
    allq = ral_intro(p, c, "q", "q", XC, BODY, pq)
    aEq = c.st("syl", [allq, p.st("ralimi", [p.st("simpl", [], "( %s -> %s )" % (BODY("q"), BEQ("q")))], "( A. q e. %s %s -> A. q e. %s %s )" % (XC, BODY("q"), XC, BEQ("q")))], "A. q e. %s %s" % (XC, BEQ("q")))
    aTy = c.st("syl", [allq, p.st("ralimi", [p.st("simpr", [], "( %s -> %s )" % (BODY("q"), BTY("q")))], "( A. q e. %s %s -> A. q e. %s %s )" % (XC, BODY("q"), XC, BTY("q")))], "A. q e. %s %s" % (XC, BTY("q")))
    # the equation
    KCURC_H = ((("S e. %s" % D1, "T e. %s" % D3), ("G e. %s" % FD, "H e. %s" % FD), ("Y e. KEx", "Z e. KEx")),
               (("E e. KEx", "N e. _om", KPS("E", "N")), "R e. %s" % D2, "A. q e. %s ( G ` q ) = ( H ` q )" % XTl("E", "N", "R", "S", "T")))
    KCURC = "%s = %s" % (V.CUl(RC("E", "N", "Y"), "N", "G", "R", "S", "T"), V.CUl(RC("E", "N", "Z"), "N", "H", "R", "S", "T"))
    FACT = {"%s e. %s" % (GBL, FD): glD, "%s e. %s" % (GBR, FD): grD, "%s e. KEx" % BL: blK, "%s e. KEx" % BR: brK, "%s e. KEx" % LFk: lfK, "%s e. KEx" % C0: f["cK"],
            "%s e. _om" % NPF: pn, KPS(C0, NPF): f["kpC"], "%s e. %s" % (R0, D2): r0}
    f1 = dict(FACT)
    f1["A. q e. %s %s" % (XC, BEQ("q"))] = aEq
    M1 = {"S": "S", "T": "U", "G": GBL, "H": GBR, "Y": BL, "Z": BR, "E": C0, "N": NPF, "R": R0}
    rc1 = apply(p, c, "kcurc", tinst(KCURC_H, M1), tsub(KCURC, M1), f1)
    e1 = c.st("eqtrd", [ipL, rc1], "%s = %s" % (KI(PRL, W0), CUe(RC(C0, NPF, BR), GBR)))
    eqres = c.st("eqtr4d", [e1, ipR], "%s = %s" % (KI(PRL, W0), KI(PRR, W0)))
    # the typing
    triv = ral_intro(p, c, "q", "q", XC, lambda q: "( %s ` %s ) = ( %s ` %s )" % (GBL, q, GBL, q), lambda c2: c2.st("a1i", [p.st("eqid", [], "( %s ` q ) = ( %s ` q )" % (GBL, GBL))], "( %s ` q ) = ( %s ` q )" % (GBL, GBL)))
    f2 = dict(FACT)
    f2["A. q e. %s ( %s ` q ) = ( %s ` q )" % (XC, GBL, GBL)] = triv
    M2 = {"S": "S", "T": "U", "G": GBL, "H": GBL, "Y": BL, "Z": LFk, "E": C0, "N": NPF, "R": R0}
    rc2 = apply(p, c, "kcurc", tinst(KCURC_H, M2), tsub(KCURC, M2), f2)
    e2 = c.st("eqtrd", [ipL, rc2], "%s = %s" % (KI(PRL, W0), CUe(PRY, GBL)))
    SRU0 = "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)
    HD = "( %s /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s /\\ A. k e. %s %s = %s ) )" % (SRU0, PRY, C0, NPF, KPS(PRY, NPF), KPS(C0, NPF), NPF, DM(PRY, "k"), DM(C0, "k"))
    XY = XTl(PRY, NPF, R0, "S", "U")
    xd = c.st("syl3anc", [c.st("3jca", [sS, r0, sU], SRU0), c.st("3jca", [ryK, f["cK"], pn], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (PRY, C0, NPF)),
                          c.st("3jca", [kpY, f["kpC"], dmY], "( %s /\\ %s /\\ A. k e. %s %s = %s )" % (KPS(PRY, NPF), KPS(C0, NPF), NPF, DM(PRY, "k"), DM(C0, "k"))),
                          p.st("kxtdm", [], "( %s -> %s = %s )" % (HD, XY, XC))], "%s = %s" % (XY, XC))
    aTy2, aTy2t = rw(p, c, aTy, "A. q e. %s %s" % (XC, BTY("q")), c.st("eqcomd", [xd], "%s = %s" % (XC, XY)), XC, XY)
    TB = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> %s e. %s )" % (KPS(e, NPF), XTl(e, NPF, r, "S", "U"), GBL, KI(BD(e, NPF), W("S", "q", "U")), V.CUl(e, NPF, GBL, r, "S", "U"), KI(e, W("S", r, "U")))
    assert aTy2t == "A. q e. %s ( %s ` q ) e. %s" % (XY, GBL, KI(BD(PRY, NPF), W("S", "q", "U"))), aTy2t
    CT = "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, GBL, FD)
    kt = p.st("kcutyp", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (NPF, CT, D2, TB("e", "r")))
    al = c.st("sylc", [pn, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), glD], CT), kt], "A. e e. KEx A. r e. %s %s" % (D2, TB("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (PRY, TB("e", "r"), TB(PRY, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, TB(PRY, "r"), TB(PRY, R0)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (PRY, R0, D2, D2, TB("e", "r"), TB(PRY, R0)))
    b1 = c.st("sylc", [c.st("jca", [ryK, r0], "( %s e. KEx /\\ %s e. %s )" % (PRY, R0, D2)), al, r2], TB(PRY, R0))
    cu = c.st("mpd", [c.st("jca", [kpY, aTy2], "( %s /\\ %s )" % (KPS(PRY, NPF), aTy2t)), b1], "%s e. %s" % (CUe(PRY, GBL), KI(PRY, W0)))
    tyres = c.st("eqeltrd", [e2, cu], "%s e. %s" % (KI(PRL, W0), KI(PRY, W0)))
    c.st("jca", [eqres, tyres], KPRRED)
    p.done()


if __name__ == "__main__":
    gen_kprred()
    open("k57o.msrc", "w").write("\n".join(kh.L) + "\n")
