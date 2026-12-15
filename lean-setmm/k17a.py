#!/usr/bin/env python3
"""Step 4a (k17, the iota rules, first part): the left side ` KRl ` and the
type ` KRy ` of rule ` j ` of the recursor of a declaration (templates in
k17tpl.py, checked against Lean's exports there), the values of
` KRh ` , ` KRl ` , ` KRy ` at a declaration ( krhval , krlval , kryval ),
replacing a body twice ( krcidem , krcrc ), the shape of the rule telescope
( ktel ) and the argument spine of a constructor's result type lifted over
the motive and the minor premises ( klfsp ).  Writes k17a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up
from k13c import XT, CU, AW, TInd, Pi, ral_intro, rsp_at
from k16a import BD, DM, LIFT, INSL, RC, UL, PARt, exl, pi_parts, SPA, RS
from k16b import USp, US1, US2, Pp, Qq, Mm, Cs, Fs, Ks, Bs, Cp, SQ, B0, MTp, A1p, RTp, PIT, CH, IDXp, KLO, GCo, GC, HD_t
from k16b import MNk, NN, As, Is, LA, KBA, MAJs, PMB, NR, kidx_out
import k12tpl as KT
import k17tpl as LT

U1o = "( i e. _om |-> <. 4o , i >. )"
U2o = "( i e. _om |-> <. 4o , suc i >. )"
SEQPRE = "( k e. _om , y e. _V |->"


# ------------------------------------------------------------------ the rule terms with primed bound variables
J = "J"
fJ = Fs(J)
NL = "( suc ( %s +o %s ) +o %s )" % (Pp, Mm, fJ)
LFJ = LIFT(BD(Cp(J), Pp), "suc %s" % Mm, "(/)")
CODt = BD(LFJ, fJ)
CJt = "<. 2o , <. %s , %s >. >." % (Ks(J), USp)
MAJt = "( ( KBa ` <. ( ( KBa ` <. %s , %s >. ) ` suc ( %s +o %s ) ) , %s >. ) ` (/) )" % (CJt, Pp, fJ, Mm, fJ)
RECt = lambda r: "<. 2o , <. %s , %s >. >." % (r, US1)
HREC = lambda r: "( ( KBa ` <. %s , suc ( %s +o %s ) >. ) ` %s )" % (RECt(r), Pp, Mm, fJ)
LBt = lambda r: "<. 3o , <. %s , %s >. >." % (RS(CODt, Qq, HREC(r)), MAJt)
MOt = "<. (/) , ( %s +o %s ) >." % (fJ, Mm)
YBt = "<. 3o , <. %s , %s >. >." % (RS(CODt, Qq, MOt), MAJt)
MINt = "<. (/) , ( %s +o ( KSb ` <. %s , suc %s >. ) ) >." % (fJ, Mm, J)
RBt = "( ( KBa ` <. %s , %s >. ) ` (/) )" % (MINt, fJ)
TEL = lambda Y: RC(A1p, Pp, "<. 5o , <. %s , %s >. >." % (MTp, RC(SQ(Mm), Mm, RC(LFJ, fJ, Y))))
RLt = lambda r: "( ( KPl ` %s ) ` %s )" % (TEL(LBt(r)), NL)
RHt = "( ( KPl ` %s ) ` %s )" % (TEL(RBt), NL)
RYt = TEL(YBt)


def toks_span(s, start_pat):
    """the parenthesized subterm of s that starts with start_pat"""
    t = s.split()
    pat = start_pat.split()
    for i in range(len(t)):
        if t[i:i + len(pat)] == pat:
            d = 0
            for k in range(i, len(t)):
                if t[k] == "(":
                    d += 1
                elif t[k] == ")":
                    d -= 1
                    if d == 0:
                        return " ".join(t[i:k + 1])
    raise ValueError(start_pat)


def subst_d(p, Td):
    """( d = D -> Td = TD ), through the seqom of the minor premises"""
    MPd = toks_span(Td, SEQPRE)
    MPD = trep(MPd, "d", "D")
    SQd, SQD = "seqom ( %s , <. (/) , (/) >. )" % MPd, "seqom ( %s , <. (/) , (/) >. )" % MPD
    assert SQd in Td
    g1 = p.st("!cong", [], "( d = D -> %s = %s )" % (MPd, MPD))
    sqe = p.st("seqomeq12", [], "( ( %s = %s /\\ <. (/) , (/) >. = <. (/) , (/) >. ) -> %s = %s )" % (MPd, MPD, SQd, SQD))
    g2 = p.st("sylancl", [g1, p.st("eqid", [], "<. (/) , (/) >. = <. (/) , (/) >."), sqe], "( d = D -> %s = %s )" % (SQd, SQD))
    T1 = Td.replace(SQd, SQD)
    g3 = p.st("syl", [g2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SQd, SQD, Td, T1))], "( d = D -> %s = %s )" % (Td, T1))
    TD = trep(Td, "d", "D")
    assert trep(T1, "d", "D") == TD
    g4 = p.st("!cong", [], "( d = D -> %s = %s )" % (T1, TD))
    return p.st("eqtrd", [g3, g4], "( d = D -> %s = %s )" % (Td, TD)), TD


def rename(p, T):
    """closed: T = T' with the bound variables i , k , y primed"""
    e1 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , i >. = <. 4o , i' >. )")], "%s = %s" % (U1o, US1))
    e2 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , suc i >. = <. 4o , suc i' >. )")], "%s = %s" % (U2o, US2))
    MPoo = toks_span(T, SEQPRE)
    MPa = MPoo.replace(U1o, US1)
    MPo = MPa.replace(U2o, US2)
    m1 = p.st("ax-mp", [e1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (U1o, US1, MPoo, MPa))], "%s = %s" % (MPoo, MPa))
    m2 = p.st("ax-mp", [e2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (U2o, US2, MPa, MPo))], "%s = %s" % (MPa, MPo))
    assert MPo.startswith(SEQPRE + " ") and MPo.endswith(" )")
    B = MPo[len(SEQPRE) + 1:-2]
    Bk = trep(B, "k", "k'")
    Bp = trep(Bk, "y", "y'")
    MPp = "( k' e. _om , y' e. _V |-> %s )" % Bp
    e3 = p.st("cbvmpov", [p.st("!cong", [], "( k = k' -> %s = %s )" % (B, Bk)), p.st("!cong", [], "( y = y' -> %s = %s )" % (Bk, Bp))], "%s = %s" % (MPo, MPp))
    mm = p.st("eqtri", [p.st("eqtri", [m1, m2], "%s = %s" % (MPoo, MPo)), e3], "%s = %s" % (MPoo, MPp))
    SEQo, SEQp = "seqom ( %s , <. (/) , (/) >. )" % MPoo, "seqom ( %s , <. (/) , (/) >. )" % MPp
    sq2 = p.st("mp2an", [mm, p.st("eqid", [], "<. (/) , (/) >. = <. (/) , (/) >."),
                         p.st("seqomeq12", [], "( ( %s = %s /\\ <. (/) , (/) >. = <. (/) , (/) >. ) -> %s = %s )" % (MPoo, MPp, SEQo, SEQp))], "%s = %s" % (SEQo, SEQp))
    Ts = T.replace(SEQo, SEQp)
    lab = p.st("ax-mp", [sq2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SEQo, SEQp, T, Ts))], "%s = %s" % (T, Ts))
    cur = Ts
    for (o, n, e) in ((U1o, US1, e1), (U2o, US2, e2)):
        if o in cur:
            nx = cur.replace(o, n)
            r = p.st("ax-mp", [e, p.st("!cong", [], "( %s = %s -> %s = %s )" % (o, n, cur, nx))], "%s = %s" % (cur, nx))
            lab = p.st("eqtri", [lab, r], "%s = %s" % (T, nx))
            cur = nx
    return lab, cur


# ------------------------------------------------------------------ definitions and values
def gen_defs():
    RLd = LT.RL.pr()
    RYd = LT.RY.pr()
    kh.L.extend(("""$c KRl KRy $.
$( Extend class notation with the left side of the iota rules of a recursor. $)
ckrl $a class KRl $.
$( Extend class notation with the type of those rules. $)
ckry $a class KRy $.
${
  $d r d j k y i $.
  $( Define the left side of rule ` j ` of the recursor named ` r ` of the
     inductive declaration ` d ` ( ` ( ( r KRl d ) `` j ) ` ):
     ` fun params motive minors fields => r params motive minors indices
     ( c_j params fields ) ` , the indices being the arguments of the result
     type of constructor ` j ` .  ` k17tpl.py ` types both sides of each rule
     on declarations from Lean exports. $)
  df-krl $a |- %s $.
  $( Define the type of rule ` j ` : ` forall params motive minors fields ,
     motive indices ( c_j params fields ) ` . $)
  df-kry $a |- %s $.
$}
""" % (LT.DF_KRL, LT.DF_KRY)).split("\n"))
    assert LT.DF_KRL == "KRl = ( r e. _V , d e. _V |-> ( j e. _om |-> %s ) )" % RLd


def gen_krhval():
    p = P("krhval", "The value of the right side of a rule of the recursor.")
    RHd = KT.RH.pr()
    ed, TD = subst_d(p, RHd)
    TDJ = trep(TD, "j", "J")
    ej = p.st("!cong", [], "( j = J -> %s = %s )" % (TD, TDJ))
    ov = p.st("ovmpo", [ed, ej, p.st("df-krh", [], KT.DF_KRH), p.st("fvex", [], "%s e. _V" % TDJ)], "( ( D e. _V /\\ J e. _om ) -> ( D KRh J ) = %s )" % TDJ)
    rn, TP = rename(p, TDJ)
    assert TP == RHt, "rh"
    p.st("eqtrdi", [ov, rn], "( ( D e. _V /\\ J e. _om ) -> ( D KRh J ) = %s )" % RHt)
    p.done()


def gen_kryval():
    p = P("kryval", "The value of the type of a rule of the recursor.")
    RYd = LT.RY.pr()
    ed, TD = subst_d(p, RYd)
    TDJ = trep(TD, "j", "J")
    ej = p.st("!cong", [], "( j = J -> %s = %s )" % (TD, TDJ))
    ov = p.st("ovmpo", [ed, ej, p.st("df-kry", [], LT.DF_KRY), p.st("fvex", [], "%s e. _V" % TDJ)], "( ( D e. _V /\\ J e. _om ) -> ( D KRy J ) = %s )" % TDJ)
    rn, TP = rename(p, TDJ)
    assert TP == RYt, "ry"
    p.st("eqtrdi", [ov, rn], "( ( D e. _V /\\ J e. _om ) -> ( D KRy J ) = %s )" % RYt)
    p.done()


def gen_krlval():
    p = P("krlval", "The value of the left side of a rule of the recursor.")
    c = Ctx(p, ("R e. _V", "D e. _V", "J e. _om"))
    RLd = LT.RL.pr()
    MT = "( j e. _om |-> %s )" % RLd
    MR = trep(MT, "r", "R")
    er = p.st("!cong", [], "( r = R -> %s = %s )" % (MT, MR))
    ed, MD = subst_d(p, MR)
    ov = p.st("ovmpo", [er, ed, p.st("df-krl", [], LT.DF_KRL), p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % MD)],
              "( ( R e. _V /\\ D e. _V ) -> ( R KRl D ) = %s )" % MD)
    o1 = c.st("syl2anc", [c.get("R e. _V"), c.get("D e. _V"), ov], "( R KRl D ) = %s" % MD)
    assert MD.startswith("( j e. _om |-> ") and MD.endswith(" )")
    BD_ = MD[len("( j e. _om |-> "):-2]
    BJ = trep(BD_, "j", "J")
    f1 = c.st("syl", [c.get("J e. _om"), p.st("fvmpt", [p.st("!cong", [], "( j = J -> %s = %s )" % (BD_, BJ)), p.st("eqid", [], "%s = %s" % (MD, MD)), p.st("fvex", [], "%s e. _V" % BJ)],
                                              "( J e. _om -> ( %s ` J ) = %s )" % (MD, BJ))], "( %s ` J ) = %s" % (MD, BJ))
    o2 = c.st("eqtrd", [c.st("fveq1d", [o1], "( ( R KRl D ) ` J ) = ( %s ` J )" % MD), f1], "( ( R KRl D ) ` J ) = %s" % BJ)
    rn, TP = rename(p, BJ)
    assert TP == RLt("R"), "rl"
    c.st("eqtrdi", [o2, rn], "( ( R KRl D ) ` J ) = %s" % RLt("R"))
    p.done()


# ------------------------------------------------------------------ replacing a body twice
def gen_krcidem():
    p = P("krcidem", "Replacing the body after ` N ` binder types of an expression whose body there was already replaced.")
    ctx_t = ("X e. KEx", "W e. LW")
    concl = lambda e, r, N: "%s = %s" % (RC(RC(e, N, "X"), N, "W"), RC(e, N, "W"))
    ti = TInd(p, ctx_t, lambda e, r, N: KPS(e, N), concl)
    c = ti.base_ctx()
    sE, sX, sW = c.get("e e. KEx"), c.get("X e. KEx"), c.get("W e. LW")
    xL = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), sX], "X e. LW")
    a = c.st("syl2anc", [xL, sE, p.st("krc0", [], "( ( X e. LW /\\ e e. KEx ) -> %s = X )" % RC("e", "(/)", "X"))], "%s = X" % RC("e", "(/)", "X"))
    a2 = c.st("fveq1d", [c.st("fveq2d", [a], "( KRc ` %s ) = ( KRc ` X )" % RC("e", "(/)", "X"))], "%s = %s" % (RC(RC("e", "(/)", "X"), "(/)", "W"), RC("X", "(/)", "W")))
    b = c.st("syl2anc", [sW, sX, p.st("krc0", [], "( ( W e. LW /\\ X e. KEx ) -> %s = W )" % RC("X", "(/)", "W"))], "%s = W" % RC("X", "(/)", "W"))
    d = c.st("syl2anc", [sW, sE, p.st("krc0", [], "( ( W e. LW /\\ e e. KEx ) -> %s = W )" % RC("e", "(/)", "W"))], "%s = W" % RC("e", "(/)", "W"))
    b2 = ti.base_close(c.st("eqtr4d", [c.st("eqtrd", [a2, b], "%s = W" % RC(RC("e", "(/)", "X"), "(/)", "W")), d], concl("e", "r", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sX, sW = c.get("X e. KEx"), c.get("W e. LW")
    xL = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), sX], "X e. LW")
    k1, X1t = pi.krceq("X", xL)
    k2, W1t = pi.krceq("W", sW)
    RBX = RC(pi.B1, "n", "X")
    e1 = c.st("fveq1d", [c.st("fveq2d", [k1], "( KRc ` %s ) = ( KRc ` %s )" % (RC("e", "suc n", "X"), X1t))], "%s = %s" % (RC(RC("e", "suc n", "X"), "suc n", "W"), RC(X1t, "suc n", "W")))
    e2 = c.st("syl2anc", [pi.sN, sW, p.st("krcsuc", [pi.vA, p.st("fvex", [], "%s e. _V" % RBX)], "( ( n e. _om /\\ W e. LW ) -> %s = <. 5o , <. %s , %s >. >. )" % (RC(X1t, "suc n", "W"), pi.A1, RC(RBX, "n", "W")))],
              "%s = <. 5o , <. %s , %s >. >." % (RC(X1t, "suc n", "W"), pi.A1, RC(RBX, "n", "W")))
    ih = pi.ih(c, [c.H], "r", c.get("r e. %s" % D2), [])
    e3 = c.st("opeq2d", [c.st("opeq2d", [ih], "<. %s , %s >. = <. %s , %s >." % (pi.A1, RC(RBX, "n", "W"), pi.A1, RC(pi.B1, "n", "W")))],
              "<. 5o , <. %s , %s >. >. = <. 5o , <. %s , %s >. >." % (pi.A1, RC(RBX, "n", "W"), pi.A1, RC(pi.B1, "n", "W")))
    g = c.st("eqtr4d", [c.st("eqtrd", [c.st("eqtrd", [e1, e2], "%s = <. 5o , <. %s , %s >. >." % (RC(RC("e", "suc n", "X"), "suc n", "W"), pi.A1, RC(RBX, "n", "W"))), e3], "%s = %s" % (RC(RC("e", "suc n", "X"), "suc n", "W"), W1t)), k2],
             concl("e", "r", "suc n"))
    fin = ti.finish(b2, ti.step_close(g))
    # instance
    cf = Ctx(p, (("E e. KEx", "N e. _om", KPS("E", "N")), ("X e. KEx", "W e. LW")))
    al = cf.st("mpd", [cf.get("( X e. KEx /\\ W e. LW )"), cf.st("syl", [cf.get("N e. _om"), fin], ti.PH("N"))], ti.ALL("N", "e", "r"))
    B = lambda e, r: ti.body(e, r, "N")
    r2 = cf.st("sylc", [cf.st("jca", [cf.get("E e. KEx"), cf.st("a1i", [p.st("kr0", [], "( _om X. { (/) } ) e. %s" % D2)], "( _om X. { (/) } ) e. %s" % D2)], "( E e. KEx /\\ ( _om X. { (/) } ) e. %s )" % D2), al,
                        p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (B("e", "r"), B("E", "r"))), p.st("!cong", [], "( r = ( _om X. { (/) } ) -> ( %s <-> %s ) )" % (B("E", "r"), B("E", "( _om X. { (/) } )")))],
                             "( ( E e. KEx /\\ ( _om X. { (/) } ) e. %s ) -> ( %s -> %s ) )" % (D2, ti.ALL("N", "e", "r"), B("E", "( _om X. { (/) } )")))], B("E", "( _om X. { (/) } )"))
    cf.st("mpd", [cf.get(KPS("E", "N")), r2], concl("E", "r", "N"))
    p.done()


def gen_krcrc():
    p = P("krcrc", "Replacing the body after ` N + K ` binder types is replacing, after ` N ` binder types, the body of the body there.")
    ctx_t = ("K e. _om", "Z e. KEx")
    concl = lambda e, r, N: "%s = %s" % (RC(e, "( %s +o K )" % N, "Z"), RC(e, N, RC(BD(e, N), "K", "Z")))
    ti = TInd(p, ctx_t, lambda e, r, N: (KPS(e, N), KPS(BD(e, N), "K")), concl)
    c = ti.base_ctx()
    sE, sK, sZ = c.get("e e. KEx"), c.get("K e. _om"), c.get("Z e. KEx")
    kb0 = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> %s = e )" % BD("e", "(/)"))], "%s = e" % BD("e", "(/)"))
    kpK = c.get(KPS(BD("e", "(/)"), "K"))
    kpK2, _ = rw(p, c, kpK, KPS(BD("e", "(/)"), "K"), kb0, BD("e", "(/)"), "e")
    yK = c.st("syl2anc", [c.st("3jca", [sE, sK, kpK2], "( e e. KEx /\\ K e. _om /\\ %s )" % KPS("e", "K")), sZ,
                          p.st("krcex", [], "( ( ( e e. KEx /\\ K e. _om /\\ %s ) /\\ Z e. KEx ) -> %s e. KEx )" % (KPS("e", "K"), RC("e", "K", "Z")))], "%s e. KEx" % RC("e", "K", "Z"))
    yL = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), yK], "%s e. LW" % RC("e", "K", "Z"))
    n0 = c.st("syl", [sK, p.st("nna0r", [], "( K e. _om -> ( (/) +o K ) = K )")], "( (/) +o K ) = K")
    l1 = c.st("fveq2d", [c.st("opeq1d", [n0], "<. ( (/) +o K ) , Z >. = <. K , Z >.")], "%s = %s" % (RC("e", "( (/) +o K )", "Z"), RC("e", "K", "Z")))
    RY = RC(BD("e", "(/)"), "K", "Z")
    q1 = c.st("fveq1d", [c.st("fveq2d", [kb0], "( KRc ` %s ) = ( KRc ` e )" % BD("e", "(/)"))], "%s = %s" % (RY, RC("e", "K", "Z")))
    q2 = c.st("syl2anc", [c.st("eqeltrd", [q1, yL], "%s e. LW" % RY), sE, p.st("krc0", [], "( ( %s e. LW /\\ e e. KEx ) -> %s = %s )" % (RY, RC("e", "(/)", RY), RY))], "%s = %s" % (RC("e", "(/)", RY), RY))
    b2 = ti.base_close(c.st("eqtr4d", [l1, c.st("eqtrd", [q2, q1], "%s = %s" % (RC("e", "(/)", RY), RC("e", "K", "Z")))], concl("e", "r", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sK, sZ = c.get("K e. _om"), c.get("Z e. KEx")
    kbe = pi.kbe()
    kpB = c.get(KPS(BD("e", "suc n"), "K"))
    kpB1, _ = rw(p, c, kpB, KPS(BD("e", "suc n"), "K"), kbe, BD("e", "suc n"), BD(pi.B1, "n"))
    ih = pi.ih(c, [c.H], "r", c.get("r e. %s" % D2), [kpB1])
    zL = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), sZ], "Z e. LW")
    nK = c.st("syl2anc", [pi.sN, sK, p.st("nnacl", [], "( ( n e. _om /\\ K e. _om ) -> ( n +o K ) e. _om )")], "( n +o K ) e. _om")
    s1 = c.st("syl2anc", [pi.sN, sK, p.st("nnsucadd2", [], "( ( n e. _om /\\ K e. _om ) -> ( suc n +o K ) = suc ( n +o K ) )")], "( suc n +o K ) = suc ( n +o K )")
    l1 = c.st("fveq2d", [c.st("opeq1d", [s1], "<. ( suc n +o K ) , Z >. = <. suc ( n +o K ) , Z >.")], "%s = %s" % (RC("e", "( suc n +o K )", "Z"), RC("e", "suc ( n +o K )", "Z")))
    l2, lX = pi.eqX(RC("e", "suc ( n +o K )", "Z"), "KRc")
    L3 = "<. 5o , <. %s , %s >. >." % (pi.A1, RC(pi.B1, "( n +o K )", "Z"))
    l3 = c.st("syl2anc", [nK, zL, p.st("krcsuc", [pi.vA, pi.vB], "( ( ( n +o K ) e. _om /\\ Z e. LW ) -> %s = %s )" % (lX, L3))], "%s = %s" % (lX, L3))
    YB = RC(BD(pi.B1, "n"), "K", "Z")
    L4 = "<. 5o , <. %s , %s >. >." % (pi.A1, RC(pi.B1, "n", YB))
    l4 = c.st("opeq2d", [c.st("opeq2d", [ih], "<. %s , %s >. = <. %s , %s >." % (pi.A1, RC(pi.B1, "( n +o K )", "Z"), pi.A1, RC(pi.B1, "n", YB)))], "%s = %s" % (L3, L4))
    lhs = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [l1, l2], "%s = %s" % (RC("e", "( suc n +o K )", "Z"), lX)), l3], "%s = %s" % (RC("e", "( suc n +o K )", "Z"), L3)), l4], "%s = %s" % (RC("e", "( suc n +o K )", "Z"), L4))
    # right side
    YE = RC(BD("e", "suc n"), "K", "Z")
    y1 = c.st("fveq1d", [c.st("fveq2d", [kbe], "( KRc ` %s ) = ( KRc ` %s )" % (BD("e", "suc n"), BD(pi.B1, "n")))], "%s = %s" % (YE, YB))
    bBK = c.st("syl3anc", [pi.bK, pi.sN, pi.kps_tail(), p.st("kbdex", [], "( ( %s e. KEx /\\ n e. _om /\\ %s ) -> %s e. KEx )" % (pi.B1, KPS(pi.B1, "n"), BD(pi.B1, "n")))], "%s e. KEx" % BD(pi.B1, "n"))
    ybK = c.st("syl2anc", [c.st("3jca", [bBK, sK, kpB1], "( %s e. KEx /\\ K e. _om /\\ %s )" % (BD(pi.B1, "n"), KPS(BD(pi.B1, "n"), "K"))), sZ,
                           p.st("krcex", [], "( ( ( %s e. KEx /\\ K e. _om /\\ %s ) /\\ Z e. KEx ) -> %s e. KEx )" % (BD(pi.B1, "n"), KPS(BD(pi.B1, "n"), "K"), YB))], "%s e. KEx" % YB)
    yeL = c.st("eqeltrd", [y1, c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), ybK], "%s e. LW" % YB)], "%s e. LW" % YE)
    k1, R1t = pi.krceq(YE, yeL)
    r2 = c.st("opeq2d", [c.st("opeq2d", [c.st("fveq2d", [c.st("opeq2d", [y1], "<. n , %s >. = <. n , %s >." % (YE, YB))], "%s = %s" % (RC(pi.B1, "n", YE), RC(pi.B1, "n", YB)))],
                                       "<. %s , %s >. = <. %s , %s >." % (pi.A1, RC(pi.B1, "n", YE), pi.A1, RC(pi.B1, "n", YB)))], "%s = %s" % (R1t, L4))
    rhs = c.st("eqtrd", [k1, r2], "%s = %s" % (RC("e", "suc n", YE), L4))
    g = c.st("eqtr4d", [lhs, rhs], concl("e", "r", "suc n"))
    fin = ti.finish(b2, ti.step_close(g))
    cf = Ctx(p, (("E e. KEx", "N e. _om", KPS("E", "N")), ("K e. _om", KPS(BD("E", "N"), "K"), "Z e. KEx")))
    al = cf.st("mpd", [cf.st("jca", [cf.get("K e. _om"), cf.get("Z e. KEx")], "( K e. _om /\\ Z e. KEx )"), cf.st("syl", [cf.get("N e. _om"), fin], ti.PH("N"))], ti.ALL("N", "e", "r"))
    B = lambda e, r: ti.body(e, r, "N")
    R0_ = "( _om X. { (/) } )"
    r2 = cf.st("sylc", [cf.st("jca", [cf.get("E e. KEx"), cf.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0_, D2))], "%s e. %s" % (R0_, D2))], "( E e. KEx /\\ %s e. %s )" % (R0_, D2)), al,
                        p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (B("e", "r"), B("E", "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0_, B("E", "r"), B("E", R0_)))],
                             "( ( E e. KEx /\\ %s e. %s ) -> ( %s -> %s ) )" % (R0_, D2, ti.ALL("N", "e", "r"), B("E", R0_)))], B("E", R0_))
    cf.st("mpd", [cf.st("jca", [cf.get(KPS("E", "N")), cf.get(KPS(BD("E", "N"), "K"))], "( %s /\\ %s )" % (KPS("E", "N"), KPS(BD("E", "N"), "K"))), r2], concl("E", "r", "N"))
    p.done()


# ------------------------------------------------------------------ the lifted result type of constructor J
NJc = "( %s +o %s )" % (Pp, fJ)
LFL = LIFT(BD(Cp(J), Pp), "suc L", "(/)")
LBL = LIFT(INSL(Bs(J), USp), "suc L", fJ)
IT2L = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (BD(LFL, fJ), o, BD(LFL, fJ), o, LIFT(INSL("( %s KAg %s )" % (Bs(J), o), USp), "suc L", fJ))
KLF_H = (("%s e. _om" % Pp, "%s e. _om" % Qq, "L e. _om"), ("%s e. KEx" % Cs(J), "%s e. _om" % fJ), (KPS(Cs(J), NJc), SPA(Bs(J), Qq)))
LO1 = "( %s e. KEx /\\ %s /\\ %s e. KEx )" % (LFL, KPS(LFL, fJ), BD(LFL, fJ))
LO2 = "( %s = %s /\\ A. o e. %s %s )" % (BD(LFL, fJ), LBL, Qq, IT2L("o"))
LO3 = "A. k e. %s %s = %s" % (fJ, DM(LFL, "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "suc L", "( (/) +o k )"))
LOUT = "( %s /\\ %s /\\ %s )" % (LO1, LO2, LO3)


def gen_klfsp():
    p = P("klfsp", "The binder types of constructor ` J ` after the parameters, lifted over ` suc L ` variables: an expression whose body is an application spine of ` Q ` arguments, each the lifted argument of the constructor's result type.")
    c = Ctx(p, KLF_H)
    g = c.get
    sP, sQ, sL, sC, sF, kpC, spB = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("L e. _om"), g("%s e. KEx" % Cs(J)), g("%s e. _om" % fJ), g(KPS(Cs(J), NJc)), g(SPA(Bs(J), Qq))
    NJ = NJc
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    nj = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, fJ, NJ))], "%s e. _om" % NJ)
    KI1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (Cp(J), KPS(Cp(J), NJ), NJ, DM(Cp(J), "k"), INSL(DM(Cs(J), "k"), USp), BD(Cp(J), NJ), INSL(Bs(J), USp))
    ki = c.st("syl2anc", [c.st("3jca", [sC, nj, kpC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Cs(J), NJ, KPS(Cs(J), NJ))), us,
                          p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (Cs(J), NJ, KPS(Cs(J), NJ), USp, KLO, KI1))], KI1)
    cpK, kpCp = c.st("simp1d", [ki], "%s e. KEx" % Cp(J)), c.st("simp2d", [ki], KPS(Cp(J), NJ))
    bdCp = c.st("simprd", [c.st("simp3d", [ki], "( A. k e. %s %s = %s /\\ %s = %s )" % (NJ, DM(Cp(J), "k"), INSL(DM(Cs(J), "k"), USp), BD(Cp(J), NJ), INSL(Bs(J), USp)))], "%s = %s" % (BD(Cp(J), NJ), INSL(Bs(J), USp)))
    ss = c.st("syl2anc", [sP, sF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, NJ))], "%s C_ %s" % (Pp, NJ))
    kpP = c.st("mpd", [kpCp, c.st("syl", [ss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NJ, KPS(Cp(J), NJ), KPS(Cp(J), Pp)))], "( %s -> %s )" % (KPS(Cp(J), NJ), KPS(Cp(J), Pp)))], KPS(Cp(J), Pp))
    bK = c.st("syl3anc", [cpK, sP, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cp(J), Pp, KPS(Cp(J), Pp), BD(Cp(J), Pp)))], "%s e. KEx" % BD(Cp(J), Pp))
    kpb = c.st("syl2anc", [c.st("jca", [cpK, kpCp], "( %s e. KEx /\\ %s )" % (Cp(J), KPS(Cp(J), NJ))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ)),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (Cp(J), KPS(Cp(J), NJ), Pp, fJ, KPS(BD(Cp(J), Pp), fJ)))], KPS(BD(Cp(J), Pp), fJ))
    sj = c.st("syl", [sL, p.st("peano2", [], "( L e. _om -> suc L e. _om )")], "suc L e. _om")
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KL = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (LFL, KPS(LFL, fJ), fJ, DM(LFL, "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "suc L", "( (/) +o k )"), BD(LFL, fJ), LIFT(BD(BD(Cp(J), Pp), fJ), "suc L", "( (/) +o %s )" % fJ))
    kl = c.st("syl2anc", [c.st("3jca", [bK, sF, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BD(Cp(J), Pp), fJ, KPS(BD(Cp(J), Pp), fJ))), c.st("jca", [sj, z0], "( suc L e. _om /\\ (/) e. _om )"),
                          p.st("kdmlift", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( suc L e. _om /\\ (/) e. _om ) ) -> %s )" % (BD(Cp(J), Pp), fJ, KPS(BD(Cp(J), Pp), fJ), KL))], KL)
    lK, kpL = c.st("simp1d", [kl], "%s e. KEx" % LFL), c.st("simp2d", [kl], KPS(LFL, fJ))
    kl3 = c.st("simp3d", [kl], "( A. k e. %s %s = %s /\\ %s = %s )" % (fJ, DM(LFL, "k"), LIFT(DM(BD(Cp(J), Pp), "k"), "suc L", "( (/) +o k )"), BD(LFL, fJ), LIFT(BD(BD(Cp(J), Pp), fJ), "suc L", "( (/) +o %s )" % fJ)))
    dmL = c.st("simpld", [kl3], LO3)
    bL0 = c.st("simprd", [kl3], "%s = %s" % (BD(LFL, fJ), LIFT(BD(BD(Cp(J), Pp), fJ), "suc L", "( (/) +o %s )" % fJ)))
    bc = c.st("syl2anc", [c.st("jca", [cpK, kpP], "( %s e. KEx /\\ %s )" % (Cp(J), KPS(Cp(J), Pp))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ)),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s = %s )" % (Cp(J), KPS(Cp(J), Pp), Pp, fJ, BD(BD(Cp(J), Pp), fJ), BD(Cp(J), NJ)))], "%s = %s" % (BD(BD(Cp(J), Pp), fJ), BD(Cp(J), NJ)))
    bc2 = c.st("eqtrd", [bc, bdCp], "%s = %s" % (BD(BD(Cp(J), Pp), fJ), INSL(Bs(J), USp)))
    f0 = c.st("syl", [sF, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (fJ, fJ, fJ))], "( (/) +o %s ) = %s" % (fJ, fJ))
    A0 = LIFT(BD(BD(Cp(J), Pp), fJ), "suc L", "( (/) +o %s )" % fJ)
    A1_ = LIFT(INSL(Bs(J), USp), "suc L", "( (/) +o %s )" % fJ)
    t1 = c.st("syl", [bc2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BD(BD(Cp(J), Pp), fJ), INSL(Bs(J), USp), A0, A1_))], "%s = %s" % (A0, A1_))
    t2 = c.st("syl", [f0, p.st("!cong", [], "( ( (/) +o %s ) = %s -> %s = %s )" % (fJ, fJ, A1_, LBL))], "%s = %s" % (A1_, LBL))
    bL = c.st("eqtrd", [c.st("eqtrd", [bL0, t1], "%s = %s" % (BD(LFL, fJ), A1_)), t2], "%s = %s" % (BD(LFL, fJ), LBL))
    # spines
    bjK = c.st("syl3anc", [sC, nj, kpC, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs(J), NJ, KPS(Cs(J), NJ), Bs(J)))], "%s e. KEx" % Bs(J))
    ITI = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (INSL(Bs(J), USp), o, INSL(Bs(J), USp), o, INSL("( %s KAg %s )" % (Bs(J), o), USp))
    SI = "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (Qq, ITI("o"), INSL(Bs(J), USp), Qq, INSL("( %s KSp %s )" % (Bs(J), Qq), USp))
    si = c.st("syl2anc", [us, c.st("3jca", [bjK, sQ, spB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Bs(J), Qq, SPA(Bs(J), Qq))), p.st("kspis", [], "( ( %s e. %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (USp, KLO, Bs(J), Qq, SPA(Bs(J), Qq), SI))], SI)
    sia = c.st("simpld", [si], "A. o e. %s %s" % (Qq, ITI("o")))
    spI = ral_intro(p, c, "o", "a", Qq, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (INSL(Bs(J), USp), o),
                    lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", "a", Qq, ITI, up(p, sia, "A. o e. %s %s" % (Qq, ITI("o")), [c.H, c2.H]), c2.get("a e. %s" % Qq))], "( 1st ` ( %s KSp a ) ) = 3o" % INSL(Bs(J), USp)))
    ibK = c.st("syl2anc", [bjK, us, p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (Bs(J), USp, KLO, INSL(Bs(J), USp)))], "%s e. KEx" % INSL(Bs(J), USp))
    ITL = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (LBL, o, LBL, o, LIFT("( %s KAg %s )" % (INSL(Bs(J), USp), o), "suc L", fJ))
    SL = "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (Qq, ITL("o"), LBL, Qq, LIFT("( %s KSp %s )" % (INSL(Bs(J), USp), Qq), "suc L", fJ))
    sl = c.st("syl2anc", [c.st("jca", [sj, sF], "( suc L e. _om /\\ %s e. _om )" % fJ), c.st("3jca", [ibK, sQ, spI], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (INSL(Bs(J), USp), Qq, SPA(INSL(Bs(J), USp), Qq))),
                          p.st("kspls", [], "( ( ( suc L e. _om /\\ %s e. _om ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (fJ, INSL(Bs(J), USp), Qq, SPA(INSL(Bs(J), USp), Qq), SL))], SL)
    sla = c.st("simpld", [sl], "A. o e. %s %s" % (Qq, ITL("o")))

    def it2(c2):
        ch2 = [c.H, c2.H]
        aQ = c2.get("a e. %s" % Qq)
        l1 = rsp_at(p, c2, "o", "a", Qq, ITL, up(p, sla, "A. o e. %s %s" % (Qq, ITL("o")), ch2), aQ)
        i1 = rsp_at(p, c2, "o", "a", Qq, ITI, up(p, sia, "A. o e. %s %s" % (Qq, ITI("o")), ch2), aQ)
        bLu = up(p, bL, "%s = %s" % (BD(LFL, fJ), LBL), ch2)
        x1 = c2.st("eqtrd", [c2.st("fveq2d", [c2.st("oveq1d", [bLu], "( %s KSp a ) = ( %s KSp a )" % (BD(LFL, fJ), LBL))], "( 1st ` ( %s KSp a ) ) = ( 1st ` ( %s KSp a ) )" % (BD(LFL, fJ), LBL)),
                              c2.st("simpld", [l1], "( 1st ` ( %s KSp a ) ) = 3o" % LBL)], "( 1st ` ( %s KSp a ) ) = 3o" % BD(LFL, fJ))
        y1 = c2.st("eqtrd", [c2.st("oveq1d", [bLu], "( %s KAg a ) = ( %s KAg a )" % (BD(LFL, fJ), LBL)), c2.st("simprd", [l1], "( %s KAg a ) = %s" % (LBL, LIFT("( %s KAg a )" % INSL(Bs(J), USp), "suc L", fJ)))],
                    "( %s KAg a ) = %s" % (BD(LFL, fJ), LIFT("( %s KAg a )" % INSL(Bs(J), USp), "suc L", fJ)))
        y2 = c2.st("syl", [c2.st("simprd", [i1], "( %s KAg a ) = %s" % (INSL(Bs(J), USp), INSL("( %s KAg a )" % Bs(J), USp))),
                           p.st("!cong", [], "( ( %s KAg a ) = %s -> %s = %s )" % (INSL(Bs(J), USp), INSL("( %s KAg a )" % Bs(J), USp), LIFT("( %s KAg a )" % INSL(Bs(J), USp), "suc L", fJ), LIFT(INSL("( %s KAg a )" % Bs(J), USp), "suc L", fJ)))],
                   "%s = %s" % (LIFT("( %s KAg a )" % INSL(Bs(J), USp), "suc L", fJ), LIFT(INSL("( %s KAg a )" % Bs(J), USp), "suc L", fJ)))
        return c2.st("jca", [x1, c2.st("eqtrd", [y1, y2], "( %s KAg a ) = %s" % (BD(LFL, fJ), LIFT(INSL("( %s KAg a )" % Bs(J), USp), "suc L", fJ)))], IT2L("a"))
    sp2 = ral_intro(p, c, "o", "a", Qq, IT2L, it2)
    blK = c.st("syl3anc", [lK, sF, kpL, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (LFL, fJ, KPS(LFL, fJ), BD(LFL, fJ)))], "%s e. KEx" % BD(LFL, fJ))
    c.st("3jca", [c.st("3jca", [lK, kpL, blK], LO1), c.st("jca", [bL, sp2], LO2), dmL], LOUT)
    p.done()


def klfsp_at(p, c, Lv, Lvl, labs):
    """( H -> LOUT[L := Lv] ); labs: P, Q, C e. KEx, f e. _om, KPS(C, NJ), SPA(B, Q)"""
    sP, sQ, sC, sF, kpC, spB = labs
    t = (("%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. _om" % Lv), ("%s e. KEx" % Cs(J), "%s e. _om" % fJ), (KPS(Cs(J), NJc), SPA(Bs(J), Qq)))
    h = c.st("3jca", [c.st("3jca", [sP, sQ, Lvl], tstr(t[0])), c.st("jca", [sC, sF], tstr(t[1])), c.st("jca", [kpC, spB], tstr(t[2]))], tstr(t))
    out = trep(LOUT, "L", Lv)
    return c.st("syl", [h, p.st("klfsp", [], "( %s -> %s )" % (tstr(t), out))], out)


# ------------------------------------------------------------------ the rule telescope
X3 = lambda Y: RC(LFJ, fJ, Y)
SPM = "suc ( %s +o %s )" % (Pp, Mm)
KTEL_H = (HD_t, ("J e. %s" % Mm, "Y e. KEx"))
TL1 = "( %s = %s /\\ %s e. KEx /\\ %s )" % (TEL("Y"), RC(RTp, SPM, X3("Y")), X3("Y"), KPS(X3("Y"), fJ))
TL2 = "( %s e. KEx /\\ %s /\\ %s = Y )" % (TEL("Y"), KPS(TEL("Y"), NL), BD(TEL("Y"), NL))
TL3 = "( A. k e. %s %s = %s /\\ %s = %s /\\ A. k e. %s %s = %s )" % (SPM, DM(TEL("Y"), "k"), DM(RTp, "k"), BD(TEL("Y"), SPM), X3("Y"), fJ, DM(X3("Y"), "k"), DM(LFJ, "k"))
TLOUT = "( %s /\\ %s /\\ %s )" % (TL1, TL2, TL3)


def rtsh_at(p, c):
    """krtsh facts in a context containing HD_t"""
    from k16b import kidx_out as _ko
    R1 = "( %s e. KEx /\\ %s )" % (RTp, KPS(RTp, NR))
    R2 = "( A. k e. %s %s = %s /\\ %s = %s )" % (Pp, DM(RTp, "k"), DM(A1p, "k"), BD(RTp, Pp), PIT)
    MQ = "( %s +o suc %s )" % (Mm, Qq)
    R3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (CH, KPS(CH, MQ), Mm, DM(CH, "k"), MNk("k"), BD(CH, Mm), IDXp)
    RO = "( %s /\\ %s /\\ %s )" % (R1, R2, R3)
    ro = c.st("syl", [c.get(tstr(HD_t)), p.st("krtsh", [], "( %s -> %s )" % (tstr(HD_t), RO))], RO)
    r1, r2, r3 = c.st("simp1d", [ro], R1), c.st("simp2d", [ro], R2), c.st("simp3d", [ro], R3)
    return dict(rtK=c.st("simpld", [r1], "%s e. KEx" % RTp), kpRT=c.st("simprd", [r1], KPS(RTp, NR)), dmA=c.st("simpld", [r2], "A. k e. %s %s = %s" % (Pp, DM(RTp, "k"), DM(A1p, "k"))),
                bdP=c.st("simprd", [r2], "%s = %s" % (BD(RTp, Pp), PIT)), chK=c.st("simp1d", [r3], "%s e. KEx" % CH), kpCH=c.st("simp2d", [r3], KPS(CH, MQ)),
                dmC=c.st("simpld", [c.st("simp3d", [r3], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(CH, "k"), MNk("k"), BD(CH, Mm), IDXp))], "A. k e. %s %s = %s" % (Mm, DM(CH, "k"), MNk("k"))),
                bdC=c.st("simprd", [c.st("simp3d", [r3], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(CH, "k"), MNk("k"), BD(CH, Mm), IDXp))], "%s = %s" % (BD(CH, Mm), IDXp)))


def gen_ktel():
    p = P("ktel", "The telescope of rule ` J ` of the recursor: the recursor type with the body after the parameters, the motive and the minor premises replaced by the fields of constructor ` J ` (lifted over the motive and the minor premises) and ` Y ` .")
    c = Ctx(p, KTEL_H)
    g = c.get
    sP, sQ, sM, gc, jM, sY = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g(GC), g("J e. %s" % Mm), g("Y e. KEx")
    f = rtsh_at(p, c)
    gcj = rsp_at(p, c, "j'", "J", Mm, GCo, gc, jM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), Qq)))
    kpC, spB = c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), Qq))
    lf = klfsp_at(p, c, Mm, sM, [sP, sQ, sC, sF, kpC, spB])
    LOM = trep(LO1, "L", Mm)
    lo1 = c.st("simp1d", [lf], LOM)
    lK, kpL = c.st("simp1d", [lo1], "%s e. KEx" % LFJ), c.st("simp2d", [lo1], KPS(LFJ, fJ))
    # X3
    KD3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = Y ) )" % (X3("Y"), KPS(X3("Y"), fJ), fJ, DM(X3("Y"), "k"), DM(LFJ, "k"), BD(X3("Y"), fJ))
    kd3 = c.st("syl2anc", [c.st("3jca", [lK, sF, kpL], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LFJ, fJ, KPS(LFJ, fJ))), sY,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ Y e. KEx ) -> %s )" % (LFJ, fJ, KPS(LFJ, fJ), KD3))], KD3)
    x3K, kpX3 = c.st("simp1d", [kd3], "%s e. KEx" % X3("Y")), c.st("simp2d", [kd3], KPS(X3("Y"), fJ))
    kd33 = c.st("simp3d", [kd3], "( A. k e. %s %s = %s /\\ %s = Y )" % (fJ, DM(X3("Y"), "k"), DM(LFJ, "k"), BD(X3("Y"), fJ)))
    dmX3, bdX3 = c.st("simpld", [kd33], "A. k e. %s %s = %s" % (fJ, DM(X3("Y"), "k"), DM(LFJ, "k"))), c.st("simprd", [kd33], "%s = Y" % BD(X3("Y"), fJ))
    x3L = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), x3K], "%s e. LW" % X3("Y"))
    # TEL ( Y ) = RC ( RTp , P + suc M , X3 )
    sm1 = c.st("syl", [sM, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)
    MQ = "( %s +o suc %s )" % (Mm, Qq)
    sQ1 = c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)
    # KPS ( RTp , P ) and KPS ( PIT , suc M ) from KPS ( RTp , NR )
    sMQ1 = c.st("syl", [c.st("syl2anc", [sM, sQ1, p.st("nnacl", [], "( ( %s e. _om /\\ suc %s e. _om ) -> %s e. _om )" % (Mm, Qq, MQ))], "%s e. _om" % MQ), p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (MQ, MQ))], "suc %s e. _om" % MQ)
    assert NR == "( %s +o suc %s )" % (Pp, MQ)
    kpP = c.st("mpd", [f["kpRT"], c.st("syl", [c.st("syl2anc", [sP, sMQ1, p.st("nnaword1", [], "( ( %s e. _om /\\ suc %s e. _om ) -> %s C_ %s )" % (Pp, MQ, Pp, NR))], "%s C_ %s" % (Pp, NR)),
                                             p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NR, KPS(RTp, NR), KPS(RTp, Pp)))], "( %s -> %s )" % (KPS(RTp, NR), KPS(RTp, Pp)))], KPS(RTp, Pp))
    kpPit = c.st("syl2anc", [c.st("jca", [f["rtK"], f["kpRT"]], "( %s e. KEx /\\ %s )" % (RTp, KPS(RTp, NR))), c.st("jca", [sP, sMQ1], "( %s e. _om /\\ suc %s e. _om )" % (Pp, MQ)),
                             p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ suc %s e. _om ) ) -> %s )" % (RTp, KPS(RTp, NR), Pp, MQ, KPS(BD(RTp, Pp), "suc %s" % MQ)))], KPS(BD(RTp, Pp), "suc %s" % MQ))
    smm = c.st("syl2anc", [sm1, sQ1, p.st("nnaword1", [], "( ( suc %s e. _om /\\ suc %s e. _om ) -> suc %s C_ ( suc %s +o suc %s ) )" % (Mm, Qq, Mm, Mm, Qq))], "suc %s C_ ( suc %s +o suc %s )" % (Mm, Mm, Qq))
    sq_ = c.st("syl2anc", [sM, sQ1, p.st("nnsucadd2", [], "( ( %s e. _om /\\ suc %s e. _om ) -> ( suc %s +o suc %s ) = suc %s )" % (Mm, Qq, Mm, Qq, MQ))], "( suc %s +o suc %s ) = suc %s" % (Mm, Qq, MQ))
    smm2 = c.st("sseqtrd", [smm, sq_], "suc %s C_ suc %s" % (Mm, MQ))
    kpPm = c.st("mpd", [kpPit, c.st("syl", [smm2, p.st("ssralv", [], "( suc %s C_ suc %s -> ( %s -> %s ) )" % (Mm, MQ, KPS(BD(RTp, Pp), "suc %s" % MQ), KPS(BD(RTp, Pp), "suc %s" % Mm)))],
                                        "( %s -> %s )" % (KPS(BD(RTp, Pp), "suc %s" % MQ), KPS(BD(RTp, Pp), "suc %s" % Mm)))], KPS(BD(RTp, Pp), "suc %s" % Mm))
    rr = c.st("syl2anc", [c.st("3jca", [f["rtK"], sP, kpP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (RTp, Pp, KPS(RTp, Pp))), c.st("3jca", [sm1, kpPm, x3K], "( suc %s e. _om /\\ %s /\\ %s e. KEx )" % (Mm, KPS(BD(RTp, Pp), "suc %s" % Mm), X3("Y"))),
                          p.st("krcrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( suc %s e. _om /\\ %s /\\ %s e. KEx ) ) -> %s = %s )" % (RTp, Pp, KPS(RTp, Pp), Mm, KPS(BD(RTp, Pp), "suc %s" % Mm), X3("Y"),
                                                                                                                                                RC(RTp, "( %s +o suc %s )" % (Pp, Mm), X3("Y")), RC(RTp, Pp, RC(BD(RTp, Pp), "suc %s" % Mm, X3("Y")))))],
               "%s = %s" % (RC(RTp, "( %s +o suc %s )" % (Pp, Mm), X3("Y")), RC(RTp, Pp, RC(BD(RTp, Pp), "suc %s" % Mm, X3("Y")))))
    # RC ( RTp , P , W ) = RC ( A1p , P , W )
    ko = c.st("syl", [c.get(tstr(HD_t[0])), p.st("kidx", [], "( %s -> ( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) ) )" % ((tstr(HD_t[0]),) + kidx_out()))], "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % kidx_out())
    O1, O2, O3, O4, O5 = kidx_out()
    o123 = c.st("simpld", [ko], "( %s /\\ %s /\\ %s )" % (O1, O2, O3))
    a1K = c.st("simp1d", [c.st("simp1d", [o123], O1)], "%s e. KEx" % A1p)
    kpA1P = c.st("simp3d", [c.st("simp2d", [o123], O2)], KPS(A1p, Pp))
    bdK = c.st("syl3anc", [f["rtK"], sP, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (RTp, Pp, KPS(RTp, Pp), BD(RTp, Pp)))], "%s e. KEx" % BD(RTp, Pp))
    pitK = c.st("eqeltrrd", [f["bdP"], bdK], "%s e. KEx" % PIT)
    kpPm2, _ = rw(p, c, kpPm, KPS(BD(RTp, Pp), "suc %s" % Mm), f["bdP"], BD(RTp, Pp), PIT)
    W1 = RC(PIT, "suc %s" % Mm, X3("Y"))
    w1K = c.st("syl2anc", [c.st("3jca", [pitK, sm1, kpPm2], "( %s e. KEx /\\ suc %s e. _om /\\ %s )" % (PIT, Mm, KPS(PIT, "suc %s" % Mm))), x3K,
                           p.st("krcex", [], "( ( ( %s e. KEx /\\ suc %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s e. KEx )" % (PIT, Mm, KPS(PIT, "suc %s" % Mm), X3("Y"), W1))], "%s e. KEx" % W1)
    w1L = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), w1K], "%s e. LW" % W1)
    pitL = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), pitK], "%s e. LW" % PIT)
    RTe = RC(A1p, Pp, PIT)
    assert RTe == RTp
    id1 = c.st("syl2anc", [c.st("3jca", [a1K, sP, kpA1P], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (A1p, Pp, KPS(A1p, Pp))), c.st("jca", [pitK, w1L], "( %s e. KEx /\\ %s e. LW )" % (PIT, W1)),
                           p.st("krcidem", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. KEx /\\ %s e. LW ) ) -> %s = %s )" % (A1p, Pp, KPS(A1p, Pp), PIT, W1, RC(RTp, Pp, W1), RC(A1p, Pp, W1)))],
               "%s = %s" % (RC(RTp, Pp, W1), RC(A1p, Pp, W1)))
    e1 = c.st("fveq2d", [c.st("opeq2d", [c.st("fveq1d", [c.st("fveq2d", [f["bdP"]], "( KRc ` %s ) = ( KRc ` %s )" % (BD(RTp, Pp), PIT))], "%s = %s" % (RC(BD(RTp, Pp), "suc %s" % Mm, X3("Y")), W1))],
                                         "<. %s , %s >. = <. %s , %s >." % (Pp, RC(BD(RTp, Pp), "suc %s" % Mm, X3("Y")), Pp, W1))], "%s = %s" % (RC(RTp, Pp, RC(BD(RTp, Pp), "suc %s" % Mm, X3("Y"))), RC(RTp, Pp, W1)))
    # W1 = <. 5o , <. MTp , RC ( SQ , M , X3 ) >. >.
    vM, vC = exl(p, MTp), exl(p, CH)
    k5 = c.st("syl2anc", [sM, x3L, p.st("krcsuc", [vM, vC], "( ( %s e. _om /\\ %s e. LW ) -> %s = <. 5o , <. %s , %s >. >. )" % (Mm, X3("Y"), W1, MTp, RC(CH, Mm, X3("Y"))))], "%s = <. 5o , <. %s , %s >. >." % (W1, MTp, RC(CH, Mm, X3("Y"))))
    assert CH == RC(SQ(Mm), Mm, IDXp)
    # SQ facts through CH: KPS ( SQ , M ) from kseq via MNk
    from k16b import kmn_at, kmn_out, Lj, CODs

    def mnk(c2):
        ch2 = [c.H, c2.H]
        aM = c2.get("a e. %s" % Mm)
        ao = c2.st("syl2anc", [aM, up(p, sM, "%s e. _om" % Mm, ch2), p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (Mm, Mm))], "a e. _om")
        gca = rsp_at(p, c2, "j'", "a", Mm, GCo, up(p, gc, GC, ch2), aM)
        km = kmn_at(p, c2, "a", ao, gca)
        return c2.st("simpld", [c2.st("simp3d", [c2.st("simp1d", [km], "( %s e. KEx /\\ %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (Lj("a"), KPS(Lj("a"), Fs("a")), MNk("a"), CODs("a")))], "( %s e. KEx /\\ %s e. KEx )" % (MNk("a"), CODs("a")))], "%s e. KEx" % MNk("a"))
    allmn = ral_intro(p, c, "k", "a", Mm, lambda k: "%s e. KEx" % MNk(k), mnk)
    SQO = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (SQ(Mm), KPS(SQ(Mm), Mm), Mm, DM(SQ(Mm), "k"), MNk("k"), BD(SQ(Mm), Mm), B0)
    sqo = c.st("syl2anc", [sM, allmn, p.st("kseq", [], "( ( %s e. _om /\\ A. k e. %s %s e. KEx ) -> %s )" % (Mm, Mm, MNk("k"), SQO))], SQO)
    sqK, kpS = c.st("simp1d", [sqo], "%s e. KEx" % SQ(Mm)), c.st("simp2d", [sqo], KPS(SQ(Mm), Mm))
    idK = c.st("simp1d", [c.st("simpld", [c.st("simprd", [ko], "( %s /\\ %s )" % (O4, O5))], O4)], "%s e. KEx" % IDXp)
    idL = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), idK], "%s e. LW" % IDXp)
    id2 = c.st("syl2anc", [c.st("3jca", [sqK, sM, kpS], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (SQ(Mm), Mm, KPS(SQ(Mm), Mm))), c.st("jca", [idK, x3L], "( %s e. KEx /\\ %s e. LW )" % (IDXp, X3("Y"))),
                           p.st("krcidem", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. KEx /\\ %s e. LW ) ) -> %s = %s )" % (SQ(Mm), Mm, KPS(SQ(Mm), Mm), IDXp, X3("Y"), RC(CH, Mm, X3("Y")), RC(SQ(Mm), Mm, X3("Y"))))],
               "%s = %s" % (RC(CH, Mm, X3("Y")), RC(SQ(Mm), Mm, X3("Y"))))
    INN = "<. 5o , <. %s , %s >. >." % (MTp, RC(SQ(Mm), Mm, X3("Y")))
    w1e = c.st("eqtrd", [k5, c.st("opeq2d", [c.st("opeq2d", [id2], "<. %s , %s >. = <. %s , %s >." % (MTp, RC(CH, Mm, X3("Y")), MTp, RC(SQ(Mm), Mm, X3("Y"))))], "<. 5o , <. %s , %s >. >. = %s" % (MTp, RC(CH, Mm, X3("Y")), INN))], "%s = %s" % (W1, INN))
    e2 = c.st("fveq2d", [c.st("opeq2d", [w1e], "<. %s , %s >. = <. %s , %s >." % (Pp, W1, Pp, INN))], "%s = %s" % (RC(A1p, Pp, W1), RC(A1p, Pp, INN)))
    assert RC(A1p, Pp, INN) == TEL("Y")
    nas = c.st("syl2anc", [sP, sM, p.st("nnasuc", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o suc %s ) = %s )" % (Pp, Mm, Pp, Mm, SPM))], "( %s +o suc %s ) = %s" % (Pp, Mm, SPM))
    e0 = c.st("fveq2d", [c.st("opeq1d", [nas], "<. ( %s +o suc %s ) , %s >. = <. %s , %s >." % (Pp, Mm, X3("Y"), SPM, X3("Y")))], "%s = %s" % (RC(RTp, "( %s +o suc %s )" % (Pp, Mm), X3("Y")), RC(RTp, SPM, X3("Y"))))
    teq = c.st("eqtr3d", [c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [rr, e1], "%s = %s" % (RC(RTp, "( %s +o suc %s )" % (Pp, Mm), X3("Y")), RC(RTp, Pp, W1))), id1],
                                                    "%s = %s" % (RC(RTp, "( %s +o suc %s )" % (Pp, Mm), X3("Y")), RC(A1p, Pp, W1))), e2], "%s = %s" % (RC(RTp, "( %s +o suc %s )" % (Pp, Mm), X3("Y")), TEL("Y"))), e0],
               "%s = %s" % (TEL("Y"), RC(RTp, SPM, X3("Y"))))
    # facts of RC ( RTp , SPM , X3 )
    spm = c.st("syl", [c.st("syl2anc", [sP, sM, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) e. _om )" % (Pp, Mm, Pp, Mm))], "( %s +o %s ) e. _om" % (Pp, Mm)), p.st("peano2", [], "( ( %s +o %s ) e. _om -> %s e. _om )" % (Pp, Mm, SPM))], "%s e. _om" % SPM)
    # KPS ( RTp , SPM ) : SPM = P + suc M C_ NR
    nrq = c.st("syl2anc", [c.st("syl2anc", [sP, sm1, p.st("nnacl", [], "( ( %s e. _om /\\ suc %s e. _om ) -> ( %s +o suc %s ) e. _om )" % (Pp, Mm, Pp, Mm))], "( %s +o suc %s ) e. _om" % (Pp, Mm)), sQ1,
                           p.st("nnaword1", [], "( ( ( %s +o suc %s ) e. _om /\\ suc %s e. _om ) -> ( %s +o suc %s ) C_ ( ( %s +o suc %s ) +o suc %s ) )" % (Pp, Mm, Qq, Pp, Mm, Pp, Mm, Qq))],
               "( %s +o suc %s ) C_ ( ( %s +o suc %s ) +o suc %s )" % (Pp, Mm, Pp, Mm, Qq))
    as1 = c.st("syl3anc", [sP, sm1, sQ1, p.st("nnaass", [], "( ( %s e. _om /\\ suc %s e. _om /\\ suc %s e. _om ) -> ( ( %s +o suc %s ) +o suc %s ) = ( %s +o ( suc %s +o suc %s ) ) )" % (Pp, Mm, Qq, Pp, Mm, Qq, Pp, Mm, Qq))],
               "( ( %s +o suc %s ) +o suc %s ) = ( %s +o ( suc %s +o suc %s ) )" % (Pp, Mm, Qq, Pp, Mm, Qq))
    as2 = c.st("oveq2d", [sq_], "( %s +o ( suc %s +o suc %s ) ) = %s" % (Pp, Mm, Qq, NR))
    ssn = c.st("sseqtrd", [nrq, c.st("eqtrd", [as1, as2], "( ( %s +o suc %s ) +o suc %s ) = %s" % (Pp, Mm, Qq, NR))], "( %s +o suc %s ) C_ %s" % (Pp, Mm, NR))
    ssn2 = c.st("eqsstrrd", [nas, ssn], "%s C_ %s" % (SPM, NR))
    kpRS = c.st("mpd", [f["kpRT"], c.st("syl", [ssn2, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (SPM, NR, KPS(RTp, NR), KPS(RTp, SPM)))], "( %s -> %s )" % (KPS(RTp, NR), KPS(RTp, SPM)))], KPS(RTp, SPM))
    EE = RC(RTp, SPM, X3("Y"))
    KDE = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (EE, KPS(EE, SPM), SPM, DM(EE, "k"), DM(RTp, "k"), BD(EE, SPM), X3("Y"))
    kde = c.st("syl2anc", [c.st("3jca", [f["rtK"], spm, kpRS], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (RTp, SPM, KPS(RTp, SPM))), x3K,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (RTp, SPM, KPS(RTp, SPM), X3("Y"), KDE))], KDE)
    eK, kpE = c.st("simp1d", [kde], "%s e. KEx" % EE), c.st("simp2d", [kde], KPS(EE, SPM))
    kde3 = c.st("simp3d", [kde], "( A. k e. %s %s = %s /\\ %s = %s )" % (SPM, DM(EE, "k"), DM(RTp, "k"), BD(EE, SPM), X3("Y")))
    dmE, bdE = c.st("simpld", [kde3], "A. k e. %s %s = %s" % (SPM, DM(EE, "k"), DM(RTp, "k"))), c.st("simprd", [kde3], "%s = %s" % (BD(EE, SPM), X3("Y")))
    kpX3b, _ = rw(p, c, kpX3, KPS(X3("Y"), fJ), c.st("eqcomd", [bdE], "%s = %s" % (X3("Y"), BD(EE, SPM))), X3("Y"), BD(EE, SPM))
    kpEN = c.st("syl2anc", [c.st("3jca", [eK, spm, kpE], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (EE, SPM, KPS(EE, SPM))), c.st("jca", [sF, kpX3b], "( %s e. _om /\\ %s )" % (fJ, KPS(BD(EE, SPM), fJ))),
                            p.st("kpscmp", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ %s ) ) -> %s )" % (EE, SPM, KPS(EE, SPM), fJ, KPS(BD(EE, SPM), fJ), KPS(EE, NL)))], KPS(EE, NL))
    bc = c.st("syl2anc", [c.st("jca", [eK, kpE], "( %s e. KEx /\\ %s )" % (EE, KPS(EE, SPM))), c.st("jca", [spm, sF], "( %s e. _om /\\ %s e. _om )" % (SPM, fJ)),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s = %s )" % (EE, KPS(EE, SPM), SPM, fJ, BD(BD(EE, SPM), fJ), BD(EE, NL)))], "%s = %s" % (BD(BD(EE, SPM), fJ), BD(EE, NL)))
    bdN = c.st("eqtr3d", [bc, c.st("eqtrd", [c.st("fveq1d", [c.st("fveq2d", [bdE], "( KBd ` %s ) = ( KBd ` %s )" % (BD(EE, SPM), X3("Y")))], "%s = %s" % (BD(BD(EE, SPM), fJ), BD(X3("Y"), fJ))), bdX3], "%s = Y" % BD(BD(EE, SPM), fJ))],
               "%s = Y" % BD(EE, NL))
    # transfer to TEL ( Y )
    tq = c.st("eqcomd", [teq], "%s = %s" % (EE, TEL("Y")))
    tK, _ = rw(p, c, eK, "%s e. KEx" % EE, tq, EE, TEL("Y"))
    tkp, _ = rw(p, c, kpEN, KPS(EE, NL), tq, EE, TEL("Y"))
    tbd, _ = rw(p, c, bdN, "%s = Y" % BD(EE, NL), tq, EE, TEL("Y"))
    tdm, _ = rw(p, c, dmE, "A. k e. %s %s = %s" % (SPM, DM(EE, "k"), DM(RTp, "k")), tq, EE, TEL("Y"))
    tbs, _ = rw(p, c, bdE, "%s = %s" % (BD(EE, SPM), X3("Y")), tq, EE, TEL("Y"))
    c.st("3jca", [c.st("3jca", [teq, x3K, kpX3], TL1), c.st("3jca", [tK, tkp, tbd], TL2), c.st("3jca", [tdm, tbs, dmX3], TL3)], TLOUT)
    p.done()


if __name__ == "__main__":
    gen_defs()
    gen_krhval()
    gen_kryval()
    gen_krlval()
    gen_krcidem()
    gen_krcrc()
    gen_klfsp()
    gen_ktel()
    open("k17a.msrc", "w").write("\n".join(kh.L) + "\n")
