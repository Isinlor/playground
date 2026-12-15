#!/usr/bin/env python3
"""Step 4e (k57, eighth part): kpyt1: at a valuation ` ( Q KCons X ) ` of
the parameters and an element ` X ` of the structure, the body of the value
of projection ` K ` lies in the codomain of its type ` KPy ` : the body is
the field value ` ( q ` ( f - ( K + 1 ) ) ) ` (kstfp), the codomain is the
domain of field ` K ` of the constructor read at the parameters and the
earlier projections' values (k14's kity0), that valuation is ` q ` shifted
past the later fields (kppsh), and a reached valuation's value lies in its
binder type (kxtpt).  Writes k57h.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import FD, W, KI, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM
from k16b import Pp, Qq, Mm, Cs, Fs, Is, As, US1, KLO
from k16c import XTl
from k17c import us1_klo
import k14e
import k56a
from k56a import FPf
import k57a
import k57b
import k57c as K7
from k57c import C0, NF, BC, SPS, CV, PQ
import k57d
import k57e as K8
from k57e import STH, KSTFP_H, KSTFP, st0
import k57f
import k57g as KG
from k57g import GQ, PJs, gq_at
from kasm import apply, build, tinst
del kh.L[:]

NPk = k57d.NPk
NPF = NPk(NF)
KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
QKX = "( Q KCons X )"
TYJ = lambda J: "( <. %s , %s >. KTy %s )" % (C0, GQ, J)
XK = lambda J: "( 1st ` ( 2nd ` %s ) )" % TYJ(J)
VVR = lambda R: "( k e. _om |-> if ( ( %s ` k ) e. KEx , ( ( KI ` ( %s ` k ) ) ` <. S , <. %s , U >. >. ) , (/) ) )" % (GQ, GQ, R)
SHK = lambda K: "( w e. _om |-> ( q ` ( %s +o w ) ) )" % KSB(NF, K)
PYJ = lambda J: "( ( D KPy N ) ` %s )" % J
KVPJ = lambda J: "( KVp ` <. D , <. N , <. %s , U >. >. >. )" % J
NMA = "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (Pp, DM(As, "k"))
NMB = "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (NF, DM(BC, "k"))
AGR = "A. o e. Y ( T ` o ) = ( U ` o )"
PRJH = (("%s e. _om" % Is, CL(C0, "(/)")), ("N e. _V", "A. j e. %s ( N ` j ) e. _om" % NF, "A. j e. %s ( U ` ( N ` j ) ) = %s" % (NF, KVPJ("j"))), ("Y e. ~P _om", AGR, (NMA, NMB)))
KPYT1_H = (STH, PRJH, ("K e. %s" % NF, "Q e. %s" % XTl(As, Pp, R0, "S", "U"), "X e. ( %s i^i LW )" % KI(SPS, W("S", "Q", "U"))))
KPYT1 = "( %s ` %s ) e. %s" % (FPf("K"), QKX, KI(XK(NPk("K")), W("S", QKX, "U")))


def vv_d2(p, c, R, Rl):
    """( H -> VVR(R) e. D2 ) from ( H -> R e. D2 ), with S e. D1 and U e. D3 in the context"""
    c2 = Ctx(p, (c.t, "w e. _om"))
    c3 = Ctx(p, (c2.t, "( %s ` w ) e. KEx" % GQ))
    srt = c3.st("3jca", [c3.get("S e. %s" % D1), up(p, Rl, "%s e. %s" % (R, D2), [c.H, c2.H, c3.H]), c3.get("U e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R, D2, D3))
    VW = "( ( KI ` ( %s ` w ) ) ` <. S , <. %s , U >. >. )" % (GQ, R)
    v = c3.st("syl2anc", [c3.get("( %s ` w ) e. KEx" % GQ), srt, p.st("kilw", [], "( ( ( %s ` w ) e. KEx /\\ ( S e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s e. LW )" % (GQ, D1, R, D2, D3, VW))], "%s e. LW" % VW)
    w0 = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. ( %s ` w ) e. KEx ) -> (/) e. LW )" % (c2.H, GQ))
    ITw = "if ( ( %s ` w ) e. KEx , %s , (/) )" % (GQ, VW)
    ic = p.st("ifclda", [v, w0], "( %s -> %s e. LW )" % (c2.H, ITw))
    VW2 = "( w e. _om |-> %s )" % ITw
    f = p.st("fmptd", [ic, p.st("eqid", [], "%s = %s" % (VW2, VW2))], "( %s -> %s : _om --> LW )" % (c.H, VW2))
    m = c.st("a1i", [p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (VW2, D2, VW2))],
                                 "( %s e. %s <-> %s : _om --> LW )" % (VW2, D2, VW2))], "( %s e. %s <-> %s : _om --> LW )" % (VW2, D2, VW2))
    mm = c.st("mpbird", [f, m], "%s e. %s" % (VW2, D2))
    cb = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = k -> %s = if ( ( %s ` k ) e. KEx , ( ( KI ` ( %s ` k ) ) ` <. S , <. %s , U >. >. ) , (/) ) )" % (ITw, GQ, GQ, R))], "%s = %s" % (VW2, VVR(R)))], "%s = %s" % (VW2, VVR(R)))
    return c.st("eqeltrrd", [cb, mm], "%s e. %s" % (VVR(R), D2))


def kity_at(p, c, J, Jo, Jsub, JN, R, Rl, f, gqex):
    """kity0 at the head C0 with the arguments GQ, J binders, the valuation R of the context and the model U:
    returns ( TYJ e. KEx , KI(XK(J))(W(S, R, U)) = KI(DM(C0, J))(W(S, KPV(R0, VVR(R), J), U)) )"""
    M = {"A": C0, "G": GQ, "R": R, "T": "U", "Q": R0, "N": NPF, "J": J}
    HK = tinst(k14e.H_t, M)
    CLM = k57a_tsub(k14e.CLAIM("J"), M)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    gqV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % GQ)], "%s e. _V" % GQ)
    GA, GK = "A. a e. %s ( %s ` a ) e. KEx" % (NPF, GQ), "A. k e. %s ( %s ` k ) e. KEx" % (NPF, GQ)
    gqk = c.st("sylib", [gqex, p.st("cbvralvw", [p.st("!cong", [], "( a = k -> ( ( %s ` a ) e. KEx <-> ( %s ` k ) e. KEx ) )" % (GQ, GQ))], "( %s <-> %s )" % (GA, GK))], GK)
    facts = {"%s e. %s" % (R, D2): Rl, "%s e. %s" % (R0, D2): r0, "%s e. _V" % GQ: gqV, "%s e. KEx" % C0: f["cK"], "%s e. _om" % NPF: f["pn"], KPS(C0, NPF): f["kpC"], GK: gqk}
    hk = build(p, c, HK, facts)
    k = c.st("sylc", [Jo, hk, p.st("kity0", [], "( %s e. _om -> ( %s -> %s ) )" % (J, tstr(HK), CLM))], CLM)
    CON = CLM.split(" -> ", 1)[1][:-2]
    con = c.st("mpd", [Jsub, k], CON)
    tyK = c.st("simpld", [con], "%s e. KEx" % TYJ(J))
    ALL = k57a_tsub(k14e.ALL("J"), M)
    assert CON == "( %s e. KEx /\\ %s )" % (TYJ(J), ALL), CON
    al = c.st("simprd", [con], ALL)
    BOD = lambda mm, zz: k57a_tsub("( ( J +o %s ) e. N -> ( %s /\\ %s ) )" % (mm, k14e.P1("J", mm), k14e.P2("J", mm, zz)), M)
    assert ALL == "A. m e. _om A. z e. %s %s" % (D2, BOD("m", "z")), ALL
    r2 = p.st("rspc2v", [p.st("!cong", [], "( m = (/) -> ( %s <-> %s ) )" % (BOD("m", "z"), BOD("(/)", "z"))), p.st("!cong", [], "( z = %s -> ( %s <-> %s ) )" % (R0, BOD("(/)", "z"), BOD("(/)", R0)))],
               "( ( (/) e. _om /\\ %s e. %s ) -> ( %s -> %s ) )" % (R0, D2, ALL, BOD("(/)", R0)))
    b0 = c.st("sylc", [c.st("jca", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), r0], "( (/) e. _om /\\ %s e. %s )" % (R0, D2)), al, r2], BOD("(/)", R0))
    j0 = c.st("syl", [Jo, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (J, J, J))], "( %s +o (/) ) = %s" % (J, J))
    jn0 = c.st("eqeltrd", [j0, JN], "( %s +o (/) ) e. %s" % (J, NPF))
    pp = c.st("mpd", [jn0, b0], "( %s /\\ %s )" % (k57a_tsub(k14e.P1("J", "(/)"), M), k57a_tsub(k14e.P2("J", "(/)", R0), M)))
    P2 = k57a_tsub(k14e.P2("J", "(/)", R0), M)
    p2 = c.st("simprd", [pp], P2)
    # simplify: KPv at no values, the body after no binders, J + 0
    KP = lambda X: "( KPv ` <. %s , <. %s , (/) >. >. )" % (X, R0)
    a1 = c.st("syl2anc", [Rl, r0, p.st("kpp0", [], "( ( %s e. %s /\\ %s e. %s ) -> %s = %s )" % (R, D2, R0, D2, KP(R), R))], "%s = %s" % (KP(R), R))
    KPJ = "( KPv ` <. %s , <. %s , %s >. >. )" % (R0, VVR(R), J)
    vd = vv_d2(p, c, R, Rl)
    kpd = c.st("syl3anc", [r0, vd, Jo, p.st("kppcl", [], "( ( %s e. %s /\\ %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (R0, D2, VVR(R), D2, J, KPJ, D2))], "%s e. %s" % (KPJ, D2))
    a2 = c.st("syl2anc", [kpd, r0, p.st("kpp0", [], "( ( %s e. %s /\\ %s e. %s ) -> %s = %s )" % (KPJ, D2, R0, D2, KP(KPJ), KPJ))], "%s = %s" % (KP(KPJ), KPJ))
    a3 = c.st("syl", [tyK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (TYJ(J), BD(TYJ(J), "(/)"), TYJ(J)))], "%s = %s" % (BD(TYJ(J), "(/)"), TYJ(J)))
    st = P2
    e1, st = rw(p, c, p2, st, a1, KP(R), R)
    e2, st = rw(p, c, e1, st, a2, KP(KPJ), KPJ)
    e3, st = rw(p, c, e2, st, a3, BD(TYJ(J), "(/)"), TYJ(J))
    e4, st = rw(p, c, e3, st, j0, "( %s +o (/) )" % J, J)
    GOAL = "%s = %s" % (KI(XK(J), W("S", R, "U")), KI(DM(C0, J), W("S", KPJ, "U")))
    assert st == GOAL, (st, GOAL)
    p1 = c.st("simpld", [pp], k57a_tsub(k14e.P1("J", "(/)"), M))
    top, tst = rw(p, c, p1, k57a_tsub(k14e.P1("J", "(/)"), M), a3, BD(TYJ(J), "(/)"), TYJ(J))
    assert tst == "( 1st ` %s ) = 5o" % TYJ(J), tst
    return tyK, top, e4


def k57a_tsub(s, m):
    from kasm import tsub
    return tsub(s, m)


def xk_ex(p, c, J, tyK, top):
    """( H -> XK(J) e. KEx ) from TYJ e. KEx and ( 1st ` TYJ ) = 5o"""
    T_ = TYJ(J)
    A_, B_ = "( 1st ` ( 2nd ` %s ) )" % T_, "( 2nd ` ( 2nd ` %s ) )" % T_
    PIW = "<. 5o , <. %s , %s >. >." % (A_, B_)
    k5 = c.st("mpd", [top, c.st("syl", [tyK, p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (T_, T_, T_, PIW, A_, B_))],
                                 "( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) )" % (T_, T_, PIW, A_, B_))], "( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (T_, PIW, A_, B_))
    return c.st("simpld", [c.st("simprd", [k5], "( %s e. KEx /\\ %s e. KEx )" % (A_, B_))], "%s e. KEx" % A_)


def sps_ex(p, c):
    """( H -> SPS e. KEx ) from ( 1st ` ( 1st ` D ) ) e. _om and Pp e. _om"""
    IC = "<. 2o , <. %s , %s >. >." % (Is, US1)
    ick = c.st("syl2anc", [c.get("%s e. _om" % Is), c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Is, US1, KLO, IC))], "%s e. KEx" % IC)
    return c.st("syl3anc", [ick, c.get("%s e. _om" % Pp), c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (IC, Pp, SPS))],
                "%s e. KEx" % SPS)


def py_facts(p, c, J, Jo, tyK, top, spk, kpP):
    """from kpyval and kxtrcpi: ( PYJ(J) e. KEx , KPS(PYJ, suc P) , XT(PYJ, suc P, R0, S, U) = UNI )"""
    xk = xk_ex(p, c, NPk(J), tyK, top)
    ZP = "<. 5o , <. %s , %s >. >." % (SPS, XK(NPk(J)))
    RCJ = "( ( KRc ` %s ) ` <. %s , %s >. )" % (As, Pp, ZP)
    assert k56a.PY("D", "N", J) == RCJ, (k56a.PY("D", "N", J), RCJ)
    pv = c.st("syl3anc", [c.get("D e. _V"), c.get("N e. _V"), Jo, p.st("kpyval", [], "( ( D e. _V /\\ N e. _V /\\ %s e. _om ) -> %s = %s )" % (J, PYJ(J), RCJ))], "%s = %s" % (PYJ(J), RCJ))
    M = {"E": As, "N": Pp, "R": R0, "T": "U", "Y": SPS, "X": XK(NPk(J))}
    H = tinst(k57b.KXTRCPI_H, M)
    CON = k57a_tsub(k57b.KXTRCPI, M)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    kx = apply(p, c, "kxtrcpi", H, CON, {"%s e. %s" % (R0, D2): r0, KPS(As, Pp): kpP, "%s e. KEx" % SPS: spk, "%s e. KEx" % XK(NPk(J)): xk})
    UNI = k57a_tsub(k57b.UNI, M)
    a = c.st("simpld", [kx], "( %s e. KEx /\\ %s /\\ %s = %s )" % (RCJ, KPS(RCJ, "suc %s" % Pp), BD(RCJ, "suc %s" % Pp), XK(NPk(J))))
    xeq = c.st("simprd", [kx], "%s = %s" % (XTl(RCJ, "suc %s" % Pp, R0, "S", "U"), UNI))
    pk, _ = rw(p, c, c.st("simp1d", [a], "%s e. KEx" % RCJ), "%s e. KEx" % RCJ, c.st("eqcomd", [pv], "%s = %s" % (RCJ, PYJ(J))), RCJ, PYJ(J))
    kp, _ = rw(p, c, c.st("simp2d", [a], KPS(RCJ, "suc %s" % Pp)), KPS(RCJ, "suc %s" % Pp), c.st("eqcomd", [pv], "%s = %s" % (RCJ, PYJ(J))), RCJ, PYJ(J))
    bd, _ = rw(p, c, c.st("simp3d", [a], "%s = %s" % (BD(RCJ, "suc %s" % Pp), XK(NPk(J)))), "%s = %s" % (BD(RCJ, "suc %s" % Pp), XK(NPk(J))), c.st("eqcomd", [pv], "%s = %s" % (RCJ, PYJ(J))), RCJ, PYJ(J))
    xe, _ = rw(p, c, xeq, "%s = %s" % (XTl(RCJ, "suc %s" % Pp, R0, "S", "U"), UNI), c.st("eqcomd", [pv], "%s = %s" % (RCJ, PYJ(J))), RCJ, PYJ(J))
    return pk, kp, bd, xe, UNI


def in_uni(p, c, UNI, Ql, Xl):
    """( H -> ( Q KCons X ) e. UNI ) from ( H -> Q e. XT(As, Pp, R0, S, U) ) and ( H -> X e. ( [[SPS]](Q) i^i LW ) )"""
    XA = XTl(As, Pp, R0, "S", "U")
    YB = lambda g_: "( %s i^i LW )" % KI(SPS, W("S", g_, "U"))
    sn = c.st("syl", [c.st("a1i", [p.st("ovex", [], "%s e. _V" % QKX)], "%s e. _V" % QKX), p.st("snidg", [], "( %s e. _V -> %s e. { %s } )" % (QKX, QKX, QKX))], "%s e. { %s }" % (QKX, QKX))
    e1 = c.st("syl2anc", [Xl, sn, p.st("rspcev", [p.st("!cong", [], "( y = X -> ( %s e. { ( Q KCons y ) } <-> %s e. { %s } ) )" % (QKX, QKX, QKX))],
                                         "( ( X e. %s /\\ %s e. { %s } ) -> E. y e. %s %s e. { ( Q KCons y ) } )" % (YB("Q"), QKX, QKX, YB("Q"), QKX))], "E. y e. %s %s e. { ( Q KCons y ) }" % (YB("Q"), QKX))
    IY = lambda g_: "U_ y e. %s { ( %s KCons y ) }" % (YB(g_), g_)
    e2 = c.st("sylibr", [e1, p.st("eliun", [], "( %s e. %s <-> E. y e. %s %s e. { ( Q KCons y ) } )" % (QKX, IY("Q"), YB("Q"), QKX))], "%s e. %s" % (QKX, IY("Q")))
    e3 = c.st("syl2anc", [Ql, e2, p.st("rspcev", [p.st("!cong", [], "( g = Q -> ( %s e. %s <-> %s e. %s ) )" % (QKX, IY("g"), QKX, IY("Q")))],
                                         "( ( Q e. %s /\\ %s e. %s ) -> E. g e. %s %s e. %s )" % (XA, QKX, IY("Q"), XA, QKX, IY("g")))], "E. g e. %s %s e. %s" % (XA, QKX, IY("g")))
    assert UNI == "U_ g e. %s %s" % (XA, IY("g")), UNI
    return c.st("sylibr", [e3, p.st("eliun", [], "( %s e. %s <-> E. g e. %s %s e. %s )" % (QKX, UNI, XA, QKX, IY("g")))], "%s e. %s" % (QKX, UNI))


def gen_kpyt1():
    p = P("kpyt1", "At a valuation of the parameters and an element of a structure, the body of the value of projection ` K ` lies in the codomain of the projection's type.")
    c = Ctx(p, KPYT1_H)
    g = c.get
    f = st0(p, c)
    sS, sT, sU, sP = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("%s e. _om" % Pp)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    gU = g("Q e. %s" % XTl(As, Pp, R0, "S", "U"))
    HNMl = "( ( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) )" % (
        D1, R0, D2, D3, D3, As, Pp, KPS(As, Pp), AGR, NMA)
    hnm = c.st("jca", [c.st("jca", [c.st("jca", [sS, r0], "( S e. %s /\\ %s e. %s )" % (D1, R0, D2)), c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3))],
                                    "( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (D1, R0, D2, D3, D3)),
                       c.st("jca", [c.st("3jca", [g("%s e. KEx" % As), sP, f["kpP"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp))),
                                    c.st("3jca", [g("Y e. ~P _om"), g(AGR), g(NMA)], "( Y e. ~P _om /\\ %s /\\ %s )" % (AGR, NMA))],
                            "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (As, Pp, KPS(As, Pp), AGR, NMA))], HNMl)
    xeq = c.st("syl", [hnm, p.st("kxtnm", [], "( %s -> %s = %s )" % (HNMl, XTl(As, Pp, R0, "S", "T"), XTl(As, Pp, R0, "S", "U")))], "%s = %s" % (XTl(As, Pp, R0, "S", "T"), XTl(As, Pp, R0, "S", "U")))
    gT = c.st("eleqtrrd", [gU, xeq], "Q e. %s" % XTl(As, Pp, R0, "S", "T"))
    SRTU = "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, As, Pp, KPS(As, Pp))
    srtu = c.st("jca", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [g("%s e. KEx" % As), sP, f["kpP"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp)))], SRTU)
    H3A = "A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v )" % (Pp, R0)
    qsh = c.st("syl2anc", [srtu, gU, p.st("kxtshr", [], "( ( %s /\\ Q e. %s ) -> ( Q e. %s /\\ %s ) )" % (SRTU, XTl(As, Pp, R0, "S", "U"), D2, H3A))], "( Q e. %s /\\ %s )" % (D2, H3A))
    qD, h3a = c.st("simpld", [qsh], "Q e. %s" % D2), c.st("simprd", [qsh], H3A)
    fp = apply(p, c, "kstfp", KSTFP_H, KSTFP, {"Q e. %s" % XTl(As, Pp, R0, "S", "T"): gT})
    XQ = K7.XQ
    CONJ = "( X = %s /\\ A. j e. %s %s )" % (CV("q"), NF, K8.FPV("j"))
    c2 = Ctx(p, (c.t, "q e. %s" % XQ))
    c3 = Ctx(p, (c2.t, CONJ))
    ch3 = [c.H, c2.H, c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    g3 = c3.get
    f3 = st0(p, c3)
    qX3 = up(p, c2.get("q e. %s" % XQ), "q e. %s" % XQ, [c2.H, c3.H])
    allj = c3.st("simprd", [g3(CONJ)], "A. j e. %s %s" % (NF, K8.FPV("j")))
    kN = g3("K e. %s" % NF)
    sF3, sP3, sS3, sT3, sU3 = f3["sF"], g3("%s e. _om" % Pp), g3("S e. %s" % D1), g3("T e. %s" % D3), g3("U e. %s" % D3)
    r03 = c3.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    ko = c3.st("syl2anc", [kN, sF3, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (NF, NF))], "K e. _om")
    O = KSB(NF, "suc K")
    rg = c3.st("syl2anc", [sF3, kN, p.st("ksbreg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. %s /\\ %s = K ) )" % (NF, NF, O, NF, KSB(NF, "suc %s" % O)))], "( %s e. %s /\\ %s = K )" % (O, NF, KSB(NF, "suc %s" % O)))
    oo = c3.st("syl2anc", [c3.st("simpld", [rg], "%s e. %s" % (O, NF)), sF3, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (O, NF, NF, O))], "%s e. _om" % O)
    fpk = rsp_at(p, c3, "j", "K", NF, K8.FPV, allj, kN)
    gT3 = L3(gT, "Q e. %s" % XTl(As, Pp, R0, "S", "T"))
    qc0, srt = K8.q_c0(p, c3, f3, gT3)
    qj = K8.join(p, c3, f3, qc0, qX3, srt)
    PK = NPk("K")
    KN3 = k57d.KNNA3.replace("P", Pp).replace("J", O).replace("M", "K")
    kn3 = c3.st("syl3anc", [sP3, oo, ko, p.st("knna3", [], "( ( %s e. _om /\\ %s e. _om /\\ K e. _om ) -> %s )" % (Pp, O, KN3))], KN3)
    iv = c3.st("syl2anc", [sF3, kN, p.st("ksbinvg", [], "( ( %s e. _om /\\ K e. %s ) -> ( suc K +o %s ) = %s )" % (NF, NF, O, NF))], "( suc K +o %s ) = %s" % (O, NF))
    sk = c3.st("syl", [ko, p.st("peano2", [], "( K e. _om -> suc K e. _om )")], "suc K e. _om")
    cm = c3.st("syl2anc", [oo, sk, p.st("nnacom", [], "( ( %s e. _om /\\ suc K e. _om ) -> ( %s +o suc K ) = ( suc K +o %s ) )" % (O, O, O))], "( %s +o suc K ) = ( suc K +o %s )" % (O, O))
    oK = c3.st("eqtrd", [cm, iv], "( %s +o suc K ) = %s" % (O, NF))
    n1 = c3.st("eqtrd", [c3.st("simpld", [kn3], "( %s +o suc %s ) = ( %s +o ( %s +o suc K ) )" % (O, PK, Pp, O)), c3.st("oveq2d", [oK], "( %s +o ( %s +o suc K ) ) = %s" % (Pp, O, NPF))],
                "( %s +o suc %s ) = %s" % (O, PK, NPF))
    pk = c3.st("syl2anc", [sP3, ko, p.st("nnacl", [], "( ( %s e. _om /\\ K e. _om ) -> %s e. _om )" % (Pp, PK))], "%s e. _om" % PK)
    SRT = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)
    SHO = "( w e. _om |-> ( q ` ( suc %s +o w ) ) )" % O
    HPT = "( ( %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) /\\ ( q e. %s /\\ ( %s e. _om /\\ %s e. _om ) /\\ ( %s +o suc %s ) = %s ) )" % (
        SRT, C0, NPF, KPS(C0, NPF), XTl(C0, NPF, R0, "S", "T"), O, PK, O, PK, NPF)
    hpt = c3.st("jca", [c3.st("jca", [srt, c3.st("3jca", [f3["cK"], f3["pn"], f3["kpC"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (C0, NPF, KPS(C0, NPF)))], "( %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (SRT, C0, NPF, KPS(C0, NPF))),
                        c3.st("3jca", [qj, c3.st("jca", [oo, pk], "( %s e. _om /\\ %s e. _om )" % (O, PK)), n1], "( q e. %s /\\ ( %s e. _om /\\ %s e. _om ) /\\ ( %s +o suc %s ) = %s )" % (XTl(C0, NPF, R0, "S", "T"), O, PK, O, PK, NPF))], HPT)
    VT = lambda sh, t: KI(DM(C0, PK), W("S", sh, t))
    pt = c3.st("syl", [hpt, p.st("kxtpt", [], "( %s -> ( q ` %s ) e. ( %s i^i LW ) )" % (HPT, O, VT(SHO, "T")))], "( q ` %s ) e. ( %s i^i LW )" % (O, VT(SHO, "T")))
    m1 = c3.st("elin1d", [pt], "( q ` %s ) e. %s" % (O, VT(SHO, "T")))
    ks = c3.st("syl2anc", [sF3, kN, p.st("ksbsucg", [], "( ( %s e. _om /\\ K e. %s ) -> %s = suc %s )" % (NF, NF, KSB(NF, "K"), O))], "%s = suc %s" % (KSB(NF, "K"), O))
    sho = c3.st("syl", [c3.st("eqcomd", [ks], "suc %s = %s" % (O, KSB(NF, "K"))), p.st("!cong", [], "( suc %s = %s -> %s = %s )" % (O, KSB(NF, "K"), SHO, SHK("K")))], "%s = %s" % (SHO, SHK("K")))
    m2, _ = rw(p, c3, m1, "( q ` %s ) e. %s" % (O, VT(SHO, "T")), sho, SHO, SHK("K"))
    # q e. D2, the shifted valuation e. D2
    qD3 = L3(qD, "Q e. %s" % D2)
    SRB = "( ( S e. %s /\\ Q e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, D2, D3, BC, NF, KPS(BC, NF))
    srb = c3.st("jca", [c3.st("3jca", [sS3, qD3, sT3], "( S e. %s /\\ Q e. %s /\\ T e. %s )" % (D1, D2, D3)), c3.st("3jca", [f3["bK"], sF3, f3["kpB"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BC, NF, KPS(BC, NF)))], SRB)
    H3B = "A. v e. _om ( q ` ( %s +o v ) ) = ( Q ` v )" % NF
    qsh2 = c3.st("syl2anc", [srb, qX3, p.st("kxtshr", [], "( ( %s /\\ q e. %s ) -> ( q e. %s /\\ %s ) )" % (SRB, XQ, D2, H3B))], "( q e. %s /\\ %s )" % (D2, H3B))
    qd2, h3b = c3.st("simpld", [qsh2], "q e. %s" % D2), c3.st("simprd", [qsh2], H3B)
    qf = c3.st("syl", [qd2, p.st("elmapi", [], "( q e. %s -> q : _om --> LW )" % D2)], "q : _om --> LW")
    KK = KSB(NF, "K")
    kko = c3.st("simpld", [c3.st("syl2anc", [sF3, kN, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (NF, NF, KK, KK, NF))], "( %s e. _om /\\ ( K +o %s ) = %s )" % (KK, KK, NF))], "%s e. _om" % KK)
    c4 = Ctx(p, (c3.t, "w e. _om"))
    a4 = c4.st("syl2anc", [up(p, kko, "%s e. _om" % KK, [c3.H, c4.H]), c4.get("w e. _om"), p.st("nnacl", [], "( ( %s e. _om /\\ w e. _om ) -> ( %s +o w ) e. _om )" % (KK, KK))], "( %s +o w ) e. _om" % KK)
    v4 = c4.st("syl2anc", [up(p, qf, "q : _om --> LW", [c3.H, c4.H]), a4, p.st("ffvelcdm", [], "( ( q : _om --> LW /\\ ( %s +o w ) e. _om ) -> ( q ` ( %s +o w ) ) e. LW )" % (KK, KK))], "( q ` ( %s +o w ) ) e. LW" % KK)
    fm = p.st("fmptd", [v4, p.st("eqid", [], "%s = %s" % (SHK("K"), SHK("K")))], "( %s -> %s : _om --> LW )" % (c3.H, SHK("K")))
    em = c3.st("a1i", [p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (SHK("K"), D2, SHK("K")))],
                                   "( %s e. %s <-> %s : _om --> LW )" % (SHK("K"), D2, SHK("K")))], "( %s e. %s <-> %s : _om --> LW )" % (SHK("K"), D2, SHK("K")))
    shD = c3.st("mpbird", [fm, em], "%s e. %s" % (SHK("K"), D2))
    # the domain of field K mentions only old names: from T to U
    pkN = c3.st("mpbid", [kN, c3.st("syl3anc", [ko, sF3, sP3, p.st("nnaord", [], "( ( K e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( K e. %s <-> %s e. %s ) )" % (NF, Pp, NF, PK, NPF))],
                                    "( K e. %s <-> %s e. %s )" % (NF, PK, NPF))], "%s e. %s" % (PK, NPF))
    pkss = c3.st("syl2anc", [c3.st("syl", [f3["pn"], p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NPF, NPF))], "Ord %s" % NPF), pkN, p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (NPF, PK, NPF, PK, NPF))], "%s C_ %s" % (PK, NPF))
    kpPK = c3.st("mpd", [f3["kpC"], c3.st("syl", [pkss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (PK, NPF, KPS(C0, NPF), KPS(C0, PK)))], "( %s -> %s )" % (KPS(C0, NPF), KPS(C0, PK)))], KPS(C0, PK))
    BK_ = BD(C0, PK)
    bdk = c3.st("syl3anc", [f3["cK"], pk, kpPK, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (C0, PK, KPS(C0, PK), BK_))], "%s e. KEx" % BK_)
    t5 = rsp_at(p, c3, "k", PK, NPF, lambda k: "( 1st ` %s ) = 5o" % BD(C0, k), f3["kpC"], pkN)
    A_, B_ = "( 1st ` ( 2nd ` %s ) )" % BK_, "( 2nd ` ( 2nd ` %s ) )" % BK_
    PIW = "<. 5o , <. %s , %s >. >." % (A_, B_)
    k5 = c3.st("mpd", [t5, c3.st("syl", [bdk, p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (BK_, BK_, BK_, PIW, A_, B_))],
                                   "( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) )" % (BK_, BK_, PIW, A_, B_))], "( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (BK_, PIW, A_, B_))
    dmK = c3.st("simpld", [c3.st("simprd", [k5], "( %s e. KEx /\\ %s e. KEx )" % (A_, B_))], "%s e. KEx" % DM(C0, PK))
    nmb = rsp_at(p, c3, "k", "K", NF, lambda k: "( ( KNm ` %s ) ` Y ) = 1o" % DM(BC, k), g3(NMB), kN)
    HBC = "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ K e. _om ) ) -> %s = %s )" % (C0, KPS(C0, Pp), Pp, BD(BC, "K"), BD(C0, PK))
    bc = c3.st("syl", [c3.st("jca", [c3.st("jca", [f3["cK"], f3["kpCP"]], "( %s e. KEx /\\ %s )" % (C0, KPS(C0, Pp))), c3.st("jca", [sP3, ko], "( %s e. _om /\\ K e. _om )" % Pp)],
                                     HBC.split(" -> ")[0][2:]), p.st("kbdcmp", [], HBC)], "%s = %s" % (BD(BC, "K"), BD(C0, PK)))
    nm2, _ = rw(p, c3, nmb, "( ( KNm ` %s ) ` Y ) = 1o" % DM(BC, "K"), bc, BD(BC, "K"), BD(C0, PK))
    HIN = "( ( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o ) /\\ ( S e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) )" % (
        DM(C0, PK), DM(C0, PK), D1, SHK("K"), D2, D3, D3, AGR)
    hin = c3.st("3jca", [c3.st("3jca", [dmK, g3("Y e. ~P _om"), nm2], "( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o )" % (DM(C0, PK), DM(C0, PK))),
                         c3.st("jca", [sS3, shD], "( S e. %s /\\ %s e. %s )" % (D1, SHK("K"), D2)),
                         c3.st("jca", [c3.st("jca", [sT3, sU3], "( T e. %s /\\ U e. %s )" % (D3, D3)), g3(AGR)], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGR))], HIN)
    im_ = c3.st("syl", [hin, p.st("kinmo", [], "( %s -> %s = %s )" % (HIN, VT(SHK("K"), "T"), VT(SHK("K"), "U")))], "%s = %s" % (VT(SHK("K"), "T"), VT(SHK("K"), "U")))
    m3 = c3.st("eleqtrd", [m2, im_], "( q ` %s ) e. %s" % (O, VT(SHK("K"), "U")))
    # the valuation of kity0 is the shifted one (kppsh)
    xL3 = c3.st("elin2d", [g3("X e. ( %s i^i LW )" % KI(SPS, W("S", "Q", "U")))], "X e. LW")
    xS3 = c3.st("elin1d", [g3("X e. ( %s i^i LW )" % KI(SPS, W("S", "Q", "U")))], "X e. %s" % KI(SPS, W("S", "Q", "U")))
    qkd = c3.st("syl2anc", [qD3, xL3, p.st("kconscl", [], "( ( Q e. %s /\\ X e. LW ) -> %s e. %s )" % (D2, QKX, D2))], "%s e. %s" % (QKX, D2))
    vvd = vv_d2(p, c3, QKX, qkd)
    gqx = apply(p, c3, "kgqex", KG.KGQEX_H, KG.KGQEX, {"%s e. _om" % NF: sF3})
    spk = sps_ex(p, c3)
    VVQ = VVR(QKX)
    ITb = lambda b: "if ( ( %s ` %s ) e. KEx , ( ( KI ` ( %s ` %s ) ) ` <. S , <. %s , U >. >. ) , (/) )" % (GQ, b, GQ, b, QKX)

    def vv_at(cc, b, bo, gqk):
        """( cc.H -> ( VVQ ` b ) = KI(GQ ` b)(W(S, QKX, U)) )"""
        fv = cc.st("syl", [bo, p.st("fvmpt", [p.st("!cong", [], "( k = %s -> if ( ( %s ` k ) e. KEx , ( ( KI ` ( %s ` k ) ) ` <. S , <. %s , U >. >. ) , (/) ) = %s )" % (b, GQ, GQ, QKX, ITb(b))),
                                               p.st("eqid", [], "%s = %s" % (VVQ, VVQ)), p.st("ifex", [p.st("fvex", [], "( ( KI ` ( %s ` %s ) ) ` <. S , <. %s , U >. >. ) e. _V" % (GQ, b, QKX)), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITb(b))],
                                     "( %s e. _om -> ( %s ` %s ) = %s )" % (b, VVQ, b, ITb(b)))], "( %s ` %s ) = %s" % (VVQ, b, ITb(b)))
        return cc.st("eqtrd", [fv, cc.st("iftrued", [gqk], "%s = ( ( KI ` ( %s ` %s ) ) ` <. S , <. %s , U >. >. )" % (ITb(b), GQ, b, QKX))],
                     "( %s ` %s ) = ( ( KI ` ( %s ` %s ) ) ` <. S , <. %s , U >. >. )" % (VVQ, b, GQ, b, QKX))

    def ki_eq(cc, eqlab, A1, A2):
        """( cc.H -> KI(A1)(W(S, QKX, U)) = KI(A2)(W(S, QKX, U)) ) from ( cc.H -> A1 = A2 )"""
        return cc.st("fveq1d", [cc.st("fveq2d", [eqlab], "( KI ` %s ) = ( KI ` %s )" % (A1, A2))], "%s = %s" % (KI(A1, W("S", QKX, "U")), KI(A2, W("S", QKX, "U"))))
    pss = c3.st("syl2anc", [sP3, sF3, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, NF, Pp, NPF))], "%s C_ %s" % (Pp, NPF))

    def h1b(cc):
        ch = [c3.H, cc.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bP = cc.get("b e. %s" % Pp)
        sPc = L(sP3, "%s e. _om" % Pp)
        bo = cc.st("syl2anc", [bP, sPc, p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (Pp, Pp))], "b e. _om")
        bN = cc.st("sseldd", [L(pss, "%s C_ %s" % (Pp, NPF)), bP], "b e. %s" % NPF)
        gqk = rsp_at(p, cc, "a", "b", NPF, lambda a: "( %s ` %s ) e. KEx" % (GQ, a), L(gqx, KG.KGQEX), bN)
        v1 = vv_at(cc, "b", bo, gqk)
        BVb = KG.BVs(KSB(Pp, "b"))
        gq1 = cc.st("eqtrd", [KG.gq_at(p, cc, "b", bo), cc.st("iftrued", [bP], "%s = %s" % (KG.GQb("b"), BVb))], "( %s ` b ) = %s" % (GQ, BVb))
        v2 = ki_eq(cc, gq1, "( %s ` b )" % GQ, BVb)
        SQU = "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, QKX, D2, D3)
        kb = cc.st("syl", [cc.st("3jca", [L(sS3, "S e. %s" % D1), L(qkd, "%s e. %s" % (QKX, D2)), L(sU3, "U e. %s" % D3)], SQU),
                           p.st("kibt", [p.st("fvex", [], "%s e. _V" % KSB(Pp, "b"))], "( %s -> %s = ( %s ` %s ) )" % (SQU, KI(BVb, W("S", QKX, "U")), QKX, KSB(Pp, "b")))], "%s = ( %s ` %s )" % (KI(BVb, W("S", QKX, "U")), QKX, KSB(Pp, "b")))
        ks_ = cc.st("syl2anc", [sPc, bP, p.st("ksbsucg", [], "( ( %s e. _om /\\ b e. %s ) -> %s = suc %s )" % (Pp, Pp, KSB(Pp, "b"), KSB(Pp, "suc b")))], "%s = suc %s" % (KSB(Pp, "b"), KSB(Pp, "suc b")))
        mo = k57a.ksb_om(p, cc, Pp, sPc, "b", bP)
        kc = cc.st("syl3anc", [L(qD3, "Q e. %s" % D2), L(xL3, "X e. LW"), mo, p.st("kconsvs", [], "( ( Q e. %s /\\ X e. LW /\\ %s e. _om ) -> ( %s ` suc %s ) = ( Q ` %s ) )" % (D2, KSB(Pp, "suc b"), QKX, KSB(Pp, "suc b"), KSB(Pp, "suc b")))],
                   "( %s ` suc %s ) = ( Q ` %s )" % (QKX, KSB(Pp, "suc b"), KSB(Pp, "suc b")))
        e = cc.st("eqtrd", [cc.st("eqtrd", [cc.st("eqtrd", [v1, v2], "( %s ` b ) = %s" % (VVQ, KI(BVb, W("S", QKX, "U")))), kb], "( %s ` b ) = ( %s ` %s )" % (VVQ, QKX, KSB(Pp, "b"))),
                            cc.st("fveq2d", [ks_], "( %s ` %s ) = ( %s ` suc %s )" % (QKX, KSB(Pp, "b"), QKX, KSB(Pp, "suc b")))], "( %s ` b ) = ( %s ` suc %s )" % (VVQ, QKX, KSB(Pp, "suc b")))
        return cc.st("eqtrd", [e, kc], "( %s ` b ) = ( Q ` %s )" % (VVQ, KSB(Pp, "suc b")))
    H1i = ral_intro(p, c3, "a", "b", Pp, lambda a: "( %s ` %s ) = ( Q ` %s )" % (VVQ, a, KSB(Pp, "suc %s" % a)), h1b)

    def h2b(cc):
        ch = [c3.H, cc.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bN = cc.get("b e. %s" % NF)
        sPc, sFc = L(sP3, "%s e. _om" % Pp), L(sF3, "%s e. _om" % NF)
        bo = cc.st("syl2anc", [bN, sFc, p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NF, NF))], "b e. _om")
        PB = NPk("b")
        pb = cc.st("syl2anc", [sPc, bo, p.st("nnacl", [], "( ( %s e. _om /\\ b e. _om ) -> %s e. _om )" % (Pp, PB))], "%s e. _om" % PB)
        pbN = cc.st("mpbid", [bN, cc.st("syl3anc", [bo, sFc, sPc, p.st("nnaord", [], "( ( b e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( b e. %s <-> %s e. %s ) )" % (NF, Pp, NF, PB, NPF))],
                                        "( b e. %s <-> %s e. %s )" % (NF, PB, NPF))], "%s e. %s" % (PB, NPF))
        gqk = rsp_at(p, cc, "a", PB, NPF, lambda a: "( %s ` %s ) e. KEx" % (GQ, a), L(gqx, KG.KGQEX), pbN)
        v1 = vv_at(cc, PB, pb, gqk)
        onP = cc.st("syl", [sPc, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Pp, Pp))], "%s e. On" % Pp)
        onB = cc.st("syl", [pb, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (PB, PB))], "%s e. On" % PB)
        tri = cc.st("syl2anc", [onP, onB, p.st("ontri1", [], "( ( %s e. On /\\ %s e. On ) -> ( %s C_ %s <-> -. %s e. %s ) )" % (Pp, PB, Pp, PB, PB, Pp))], "( %s C_ %s <-> -. %s e. %s )" % (Pp, PB, PB, Pp))
        wd = cc.st("syl2anc", [sPc, bo, p.st("nnaword1", [], "( ( %s e. _om /\\ b e. _om ) -> %s C_ %s )" % (Pp, Pp, PB))], "%s C_ %s" % (Pp, PB))
        nin = cc.st("mpbid", [wd, tri], "-. %s e. %s" % (PB, Pp))
        sa = cc.st("syl2anc", [sPc, bo, p.st("ksbadd", [], "( ( %s e. _om /\\ b e. _om ) -> %s = b )" % (Pp, KSB(PB, Pp)))], "%s = b" % KSB(PB, Pp))
        pj1 = cc.st("syl", [sa, p.st("!cong", [], "( %s = b -> %s = %s )" % (KSB(PB, Pp), PJs(KSB(PB, Pp)), PJs("b")))], "%s = %s" % (PJs(KSB(PB, Pp)), PJs("b")))
        gq1 = cc.st("eqtrd", [cc.st("eqtrd", [KG.gq_at(p, cc, PB, pb), cc.st("iffalsed", [nin], "%s = %s" % (KG.GQb(PB), PJs(KSB(PB, Pp))))], "( %s ` %s ) = %s" % (GQ, PB, PJs(KSB(PB, Pp)))), pj1],
                          "( %s ` %s ) = %s" % (GQ, PB, PJs("b")))
        v2 = ki_eq(cc, gq1, "( %s ` %s )" % (GQ, PB), PJs("b"))
        pbss = cc.st("syl2anc", [cc.st("syl", [L(f3["pn"], "%s e. _om" % NPF), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NPF, NPF))], "Ord %s" % NPF), pbN,
                                 p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (NPF, PB, NPF, PB, NPF))], "%s C_ %s" % (PB, NPF))
        ff = {k: L(v, st) for k, v, st in [("cK", f3["cK"], "%s e. KEx" % C0), ("pn", f3["pn"], "%s e. _om" % NPF), ("kpC", f3["kpC"], KPS(C0, NPF))]}
        tyK, top, _e = kity_at(p, cc, PB, pb, pbss, pbN, QKX, L(qkd, "%s e. %s" % (QKX, D2)), ff, L(gqx, KG.KGQEX))
        pK, kpY, bdY, xe, UNI = py_facts(p, cc, "b", bo, tyK, top, L(spk, "%s e. KEx" % SPS), L(f3["kpP"], KPS(As, Pp)))
        inu = in_uni(p, cc, UNI, L(gU3, "Q e. %s" % XTl(As, Pp, R0, "S", "U")), L(g3("X e. ( %s i^i LW )" % KI(SPS, W("S", "Q", "U"))), "X e. ( %s i^i LW )" % KI(SPS, W("S", "Q", "U"))))
        zX = cc.st("eleqtrrd", [inu, xe], "%s e. %s" % (QKX, XTl(PYJ("b"), "suc %s" % Pp, R0, "S", "U")))
        uv = rsp_at(p, cc, "j", "b", NF, lambda j: "( U ` ( N ` %s ) ) = %s" % (j, KVPJ(j)), L(g3("A. j e. %s ( U ` ( N ` j ) ) = %s" % (NF, KVPJ("j"))), "A. j e. %s ( U ` ( N ` j ) ) = %s" % (NF, KVPJ("j"))), bN)
        HJ = tinst(KG.KPJV_H, {"J": "b", "Z": QKX})
        kp = apply(p, cc, "kpjv", HJ, k57a_tsub(KG.KPJV, {"J": "b", "Z": QKX}), {"b e. _om": bo, "%s e. KEx" % PYJ("b"): pK, KPS(PYJ("b"), "suc %s" % Pp): kpY,
                                                                                    "%s e. %s" % (QKX, XTl(PYJ("b"), "suc %s" % Pp, R0, "S", "U")): zX, "( U ` ( N ` b ) ) = %s" % KVPJ("b"): uv})
        fpb = rsp_at(p, cc, "j", "b", NF, K8.FPV, L(allj, "A. j e. %s %s" % (NF, K8.FPV("j"))), bN)
        e = cc.st("eqtrd", [cc.st("eqtrd", [v1, v2], "( %s ` %s ) = %s" % (VVQ, PB, KI(PJs("b"), W("S", QKX, "U")))), kp], "( %s ` %s ) = ( %s ` %s )" % (VVQ, PB, FPf("b"), QKX))
        return cc.st("eqtrd", [e, fpb], "( %s ` %s ) = ( q ` %s )" % (VVQ, PB, KSB(NF, "suc b")))
    gU3 = L3(gU, "Q e. %s" % XTl(As, Pp, R0, "S", "U"))
    H2i = ral_intro(p, c3, "j", "b", NF, lambda j: "( %s ` ( %s +o %s ) ) = ( q ` %s )" % (VVQ, Pp, j, KSB(NF, "suc %s" % j)), h2b)
    ksN = c3.st("syl2anc", [c3.st("syl", [sF3, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NF, NF))], "Ord %s" % NF), kN, p.st("ordelss", [], "( ( Ord %s /\\ K e. %s ) -> K C_ %s )" % (NF, NF, NF))], "K C_ %s" % NF)
    MS = {"V": VVQ, "P": Pp, "N": NF}
    HS = tinst(k57f.KPPSH_H, MS)
    KPJ = "( KPv ` <. %s , <. %s , %s >. >. )" % (R0, VVQ, PK)
    SHc = k57a_tsub(k57f.KPPSH, MS)
    assert SHc == "%s = %s" % (KPJ, SHK("K")), SHc
    ps = apply(p, c3, "kppsh", HS, SHc, {"%s e. %s" % (VVQ, D2): vvd, "Q e. %s" % D2: qD3, "q e. %s" % D2: qd2, "%s e. _om" % NF: sF3, "K e. _om": ko, "K C_ %s" % NF: ksN,
                                         k57a_tsub(k57f.H1, MS): H1i, k57a_tsub(k57f.H2, MS): H2i, k57a_tsub(k57f.H3a, MS): L3(h3a, H3A), k57a_tsub(k57f.H3b, MS): h3b})
    tyK, top, eqK = kity_at(p, c3, PK, pk, pkss, pkN, QKX, qkd, {"cK": f3["cK"], "pn": f3["pn"], "kpC": f3["kpC"]}, gqx)
    m4, _ = rw(p, c3, m3, "( q ` %s ) e. %s" % (O, VT(SHK("K"), "U")), c3.st("eqcomd", [ps], "%s = %s" % (SHK("K"), KPJ)), SHK("K"), KPJ)
    m5 = c3.st("eleqtrrd", [m4, eqK], "( q ` %s ) e. %s" % (O, KI(XK(PK), W("S", QKX, "U"))))
    fin = c3.st("eqeltrd", [fpk, m5], KPYT1)
    im = p.st("ex", [fin], "( %s -> ( %s -> %s ) )" % (c2.H, CONJ, KPYT1))
    c.st("mpd", [fp, p.st("rexlimdva", [im], "( %s -> ( %s -> %s ) )" % (c.H, KSTFP, KPYT1))], KPYT1)
    p.done()


if __name__ == "__main__":
    gen_kpyt1()
    open("k57h.msrc", "w").write("\n".join(kh.L) + "\n")
