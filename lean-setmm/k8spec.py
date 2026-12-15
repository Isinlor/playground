#!/usr/bin/env python3
"""Stage E3-E5, second part: the computation rules of the prelude hold in
the model ( KPre ` G ): Eq.rec, Iff.rec and Nonempty.rec on their
constructors, and Lean4Lean's quotDefEq.  Writes k8.msrc."""
import kh
from kh import P, IV, VS, D1, D2, D3, Z0, LV, OMM, Cj, ctx
from kpre import *
import k7spec as K7
from k7spec import (SPEC, CONSTS, TM, lists_cb, FD, PROP, relty, eqt, B0, B1, B2, B3, B4, B5, z, p0, p1,
                    EQ, REFL, EREC, IFF, INTRO, IREC, NE, NEI, NREC, QUOT, QMK, QLIFT, QIND,
                    split_bind, pil_app, beta_, inLW, bfact, lwel_, prop_of_sort0, pil_rename,
                    pil2o, sort_level, lqt_in_sort)

L = kh.L
assert not L

# ------------------------------------------------------------------ the equations
MOT_EQ = PI(B1, PI(eqt(p1, B2, B1, B0), SRT(p0)))
INTRO_DOM = PI(PI(B2, B2), PI(PI(B2, B4), apps(B2, apps(CN(INTRO, []), B4, B3, B1, B0))))
HTY = PI(B3, PI(B4, PI(apps(B4, B1, B0), eqt(p1, B4, apps(B3, B2), apps(B3, B1)))))


def tele(doms, body, kind):
    e = body
    for d in reversed(doms):
        e = (kind, d, e)
    return e


DQS = {}
doms = [SRT(p1), B0, MOT_EQ, apps(B0, B1, apps(CN(REFL, [p1]), B2, B1))]
DQS[0] = dict(name="the computation rule of Eq.rec", doms=doms, nlev=2,
              y=apps(B1, B2, apps(CN(REFL, [p1]), B3, B2)),
              l=apps(CN(EREC, [p0, p1]), B3, B2, B1, B0, B2, apps(CN(REFL, [p1]), B3, B2)),
              r=B0)
doms = [PROP, PROP, PI(apps(CN(IFF, []), B1, B0), SRT(p0)), INTRO_DOM, PI(B3, B3), PI(B3, B5)]
DQS[1] = dict(name="the computation rule of Iff.rec", doms=doms, nlev=1,
              y=apps(B3, apps(CN(INTRO, []), B5, B4, B1, B0)),
              l=apps(CN(IREC, [p0]), B5, B4, B3, B2, apps(CN(INTRO, []), B5, B4, B1, B0)),
              r=apps(B2, B1, B0))
doms = [SRT(p0), PI(apps(CN(NE, [p0]), B0), PROP), PI(B1, apps(B1, apps(CN(NEI, [p0]), B2, B0))), B2]
DQS[2] = dict(name="the computation rule of Nonempty.rec", doms=doms, nlev=1,
              y=apps(B2, apps(CN(NEI, [p0]), B3, B0)),
              l=apps(CN(NREC, [p0]), B3, B2, B1, apps(CN(NEI, [p0]), B3, B0)),
              r=apps(B1, B0))
doms = [SRT(p0), relty(0), SRT(p1), PI(B2, B1), HTY, B4]
DQS[3] = dict(name="quotDefEq (the computation rule of Quot.lift)", doms=doms, nlev=2,
              y=B3,
              l=apps(CN(QLIFT, [p0, p1]), B5, B4, B3, B2, B1, apps(CN(QMK, [p0]), B5, B4, B0)),
              r=apps(B2, B0))
for k in DQS:
    d = DQS[k]
    d["Y"] = tele(d["doms"], d["y"], "P")
    d["L"] = tele(d["doms"], d["l"], "l")
    d["R"] = tele(d["doms"], d["r"], "l")


# ------------------------------------------------------------------ generic lemma
def gen_generic():
    p = P("kp2el0", "Every element of a proposition is the empty set.")
    H = "( P e. 2o /\\ W e. P )"
    a1 = p.st("simpl", [], "( %s -> P e. 2o )" % H)
    a2 = p.st("el2oss1o", [], "( P e. 2o <-> P C_ 1o )")
    a3 = p.st("sylib", [a1, a2], "( %s -> P C_ 1o )" % H)
    a4 = p.st("simpr", [], "( %s -> W e. P )" % H)
    a5 = p.st("sseldd", [a3, a4], "( %s -> W e. 1o )" % H)
    a6 = p.st("el1o", [], "( W e. 1o <-> W = (/) )")
    p.st("sylib", [a5, a6], "( %s -> W = (/) )" % H)
    p.done()


def kp2el0(p, H, P_, W, lP, lW):
    a = p.st("kp2el0", [], "( ( %s e. 2o /\\ %s e. %s ) -> %s = (/) )" % (P_, W, P_, W))
    return p.st("syl2anc", [lP, lW, a], "( %s -> %s = (/) )" % (H, W))


def split_app(t):
    """'( F \" { X } )' -> (F, X)"""
    tt = t.split()
    assert tt[0] == "(", t[:60]
    j = term_end(tt, 1)
    assert tt[j] == '"' and tt[j + 1] == "{", t[:80]
    return " ".join(tt[1:j]), " ".join(tt[j + 2:-2])


def zero_in_if1(p, H, cond, lcond):
    """( H -> cond ) -> ( H -> (/) e. ( if ( cond , 1o , (/) ) i^i LW ) )"""
    I = "if ( %s , 1o , (/) )" % cond
    a = p.st("iftrue", [], "( %s -> %s = 1o )" % (cond, I))
    b = p.st("syl", [lcond, a], "( %s -> %s = 1o )" % (H, I))
    c = p.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "( %s -> (/) e. 1o )" % H)
    d = p.st("eleqtrrd", [c, b], "( %s -> (/) e. %s )" % (H, I))
    e = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( %s -> (/) e. LW )" % H)
    return inLW(p, H, "(/)", I, d, e)


# ------------------------------------------------------------------ custom equalities
def dq_erec(p, ch, names, BL, BR, COD, facts):
    H = ch.H
    q0, q1, qp, qpp = names
    F, X = split_app(BL)
    assert X == "(/)"
    v, D, B = split_bind(F, "LamL")
    cond = "%s = %s" % (q1, q1)
    lc = p.st("a1i", [p.st("eqid", [], "%s = %s" % (q1, q1))], "( %s -> %s )" % (H, cond))
    m = zero_in_if1(p, H, cond, lc)
    assert D == "( if ( %s , 1o , (/) ) i^i LW )" % cond, D
    b, B2 = beta_(p, H, F, "(/)", m)
    assert B2 == BR
    eq = b
    l3 = facts[3]
    mem = p.st("elin1d", [l3], "( %s -> %s e. %s )" % (H, qpp, COD))
    return eq, mem


def dq_irec(p, ch, names, BL, BR, COD, facts):
    H = ch.H
    q0, q1, qp, qpp, r0, r1 = names
    F, ARG = split_app(BL)
    v, D, B = split_bind(F, "LamL")
    # ARG = ( ( LamL z' e. D' LamL z" e. D'' (/) " { r0 } ) " { r1 } )
    A1, xr1 = split_app(ARG)
    LAM, xr0 = split_app(A1)
    assert (xr0, xr1) == (r0, r1)
    v1, Dv1, Bv1 = split_bind(LAM, "LamL")
    v2, Dv2, Bv2 = split_bind(Bv1, "LamL")
    g1 = p.st("laml0", [], "%s = (/)" % Bv1)
    g2 = p.st("!cong", [], "( %s = (/) -> %s = LamL %s e. %s (/) )" % (Bv1, LAM, v1, Dv1))
    g3 = p.st("ax-mp", [g1, g2], "%s = LamL %s e. %s (/)" % (LAM, v1, Dv1))
    g4 = p.st("laml0", [], "LamL %s e. %s (/) = (/)" % (v1, Dv1))
    g5 = p.st("eqtri", [g3, g4], "%s = (/)" % LAM)
    g6 = p.st("imaeq1i", [g5], "( %s \" { %s } ) = ( (/) \" { %s } )" % (LAM, r0, r0))
    g7 = p.st("0ima", [], "( (/) \" { %s } ) = (/)" % r0)
    g8 = p.st("eqtri", [g6, g7], "( %s \" { %s } ) = (/)" % (LAM, r0))
    g9 = p.st("imaeq1i", [g8], "%s = ( (/) \" { %s } )" % (ARG, r1))
    g10 = p.st("0ima", [], "( (/) \" { %s } ) = (/)" % r1)
    g11 = p.st("eqtri", [g9, g10], "%s = (/)" % ARG)
    # (/) in the domain of the last lambda
    cond = D[len("( if ( "):D.index(" , 1o , (/) ) i^i LW )")]
    cA, cB = cond[2:-2].split(" /\\ ")
    nes = []
    for (c, idx, var) in ((cA, 4, r0), (cB, 5, r1)):
        Pc = c[:-len(" =/= (/)")]
        lab = facts[idx]
        Dvar = ch.get_dom(var)
        Q = Dvar[2:-len(" i^i LW )")]
        a = p.st("elin1d", [lab], "( %s -> %s e. %s )" % (H, var, Q))
        if Q != Pc:
            w = split_bind(Pc, "PiL")[0]
            r, Q2 = pil_rename(p, Q, w)
            assert Q2 == Pc, (Q2, Pc)
            a = p.st("eleqtrdi", [a, r], "( %s -> %s e. %s )" % (H, var, Pc))
        nes.append(p.st("syl", [a, p.st("ne0i", [], "( %s e. %s -> %s =/= (/) )" % (var, Pc, Pc))], "( %s -> %s =/= (/) )" % (H, Pc)))
    lc = p.st("jca", nes, "( %s -> %s )" % (H, cond))
    m = zero_in_if1(p, H, cond, lc)
    s1 = p.st("sneqi", [g11], "{ %s } = { (/) }" % ARG)
    s2 = p.st("imaeq2i", [s1], "%s = ( %s \" { (/) } )" % (BL, F))
    b, B2 = beta_(p, H, F, "(/)", m)
    e1 = p.st("eqtrid", [s2, b], "( %s -> %s = %s )" % (H, BL, B2))
    # BR = ( ( q" " { r0 } ) " { r1 } ), r0 = r1 = (/)
    pr = {}
    for (var, idx, lP) in ((r0, 4, None), (r1, 5, None)):
        Dvar = ch.get_dom(var)
        Q = Dvar[2:-len(" i^i LW )")]
        a = p.st("elin1d", [facts[idx]], "( %s -> %s e. %s )" % (H, var, Q))
        w, Dq, Cq = split_bind(Q, "PiL")
        cv = q1 if var == r0 else q0
        lcv = facts[1] if var == r0 else facts[0]
        cvp = prop_of_sort0(p, H, cv, p.st("elin1d", [lcv], "( %s -> %s e. ( LSort ` (/) ) )" % (H, cv)))
        Q2o = pil2o(p, H, Q, cvp)
        pr[var] = kp2el0(p, H, Q, var, Q2o, a)
    t1 = p.st("sneqd", [pr[r0]], "( %s -> { %s } = { (/) } )" % (H, r0))
    t2 = p.st("imaeq2d", [t1], "( %s -> ( %s \" { %s } ) = ( %s \" { (/) } ) )" % (H, qpp, r0, qpp))
    t3 = p.st("sneqd", [pr[r1]], "( %s -> { %s } = { (/) } )" % (H, r1))
    t4 = p.st("imaeq12d", [t2, t3], "( %s -> %s = %s )" % (H, BR, B2))
    eq = p.st("eqtr4d", [e1, t4], "( %s -> %s = %s )" % (H, BL, BR))
    # membership: BR e. COD via the intro hypothesis
    Dint = ch.get_dom(qpp)[2:-len(" i^i LW )")]
    m0 = p.st("elin1d", [facts[3]], "( %s -> %s e. %s )" % (H, qpp, Dint))
    w1, D1i, C1i = split_bind(Dint, "PiL")
    Q1 = D1i[2:-len(" i^i LW )")]
    Dr0 = ch.get_dom(r0)[2:-len(" i^i LW )")]
    x0 = p.st("elin1d", [facts[4]], "( %s -> %s e. %s )" % (H, r0, Dr0))
    if Dr0 != Q1:
        r, Q1b = pil_rename(p, Dr0, split_bind(Q1, "PiL")[0])
        assert Q1b == Q1
        x0 = p.st("eleqtrdi", [x0, r], "( %s -> %s e. %s )" % (H, r0, Q1))
    x0i = inLW(p, H, r0, Q1, x0, p.st("elin2d", [facts[4]], "( %s -> %s e. LW )" % (H, r0)))
    k1, C1 = pil_app(p, H, qpp, Dint, r0, m0, x0i)
    w2, D2i, C2i = split_bind(C1, "PiL")
    Q2 = D2i[2:-len(" i^i LW )")]
    Dr1 = ch.get_dom(r1)[2:-len(" i^i LW )")]
    x1 = p.st("elin1d", [facts[5]], "( %s -> %s e. %s )" % (H, r1, Dr1))
    if Dr1 != Q2:
        r, Q2b = pil_rename(p, Dr1, split_bind(Q2, "PiL")[0])
        assert Q2b == Q2
        x1 = p.st("eleqtrdi", [x1, r], "( %s -> %s e. %s )" % (H, r1, Q2))
    x1i = inLW(p, H, r1, Q2, x1, p.st("elin2d", [facts[5]], "( %s -> %s e. LW )" % (H, r1)))
    k2, C2 = pil_app(p, H, "( %s \" { %s } )" % (qpp, r0), C1, r1, k1, x1i)
    assert C2 == COD, (C2, COD)
    return eq, k2


def dq_nrec(p, ch, names, BL, BR, COD, facts):
    H = ch.H
    q0, q1, qp, qpp = names
    F, X = split_app(BL)
    assert X == "(/)"
    v, D, B = split_bind(F, "LamL")
    assert B == "(/)"
    a = p.st("elin1d", [facts[3]], "( %s -> %s e. %s )" % (H, qpp, q0))
    b = p.st("syl", [a, p.st("ne0i", [], "( %s e. %s -> %s =/= (/) )" % (qpp, q0, q0))], "( %s -> %s =/= (/) )" % (H, q0))
    I = "if ( %s = (/) , (/) , 1o )" % q0
    c = p.st("ifnefalse", [], "( %s =/= (/) -> %s = 1o )" % (q0, I))
    d = p.st("syl", [b, c], "( %s -> %s = 1o )" % (H, I))
    e = p.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "( %s -> (/) e. 1o )" % H)
    f = p.st("eleqtrrd", [e, d], "( %s -> (/) e. %s )" % (H, I))
    g = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( %s -> (/) e. LW )" % H)
    m = inLW(p, H, "(/)", I, f, g)
    b1, B2 = beta_(p, H, F, "(/)", m)
    # BR = ( q' " { q" } ) lies in ( q1 " { (/) } ), a proposition
    Dmk = ch.get_dom(qp)[2:-len(" i^i LW )")]
    k0 = p.st("elin1d", [facts[2]], "( %s -> %s e. %s )" % (H, qp, Dmk))
    k1, C1 = pil_app(p, H, qp, Dmk, qpp, k0, facts[3])
    Dmo = ch.get_dom(q1)[2:-len(" i^i LW )")]
    j0 = p.st("elin1d", [facts[1]], "( %s -> %s e. %s )" % (H, q1, Dmo))
    j1, Cj = pil_app(p, H, q1, Dmo, "(/)", j0, m)
    j2 = prop_of_sort0(p, H, "( %s \" { (/) } )" % q1, j1)
    assert C1 == "( %s \" { (/) } )" % q1 == COD, (C1, COD)
    z1 = kp2el0(p, H, C1, BR, j2, k1)
    eq = p.st("eqtr4d", [b1, z1], "( %s -> %s = %s )" % (H, BL, BR))
    return eq, k1


def resp(p, H, t0, t1, tp, tpp, u0, Dh, Df, l0, lb, lf, lh):
    """( H -> A. d1 e. t0 A. d' e. t0 ( (/) e. ( ( t1 " { d1 } ) " { d' } ) -> ( f " { d1 } ) = ( f " { d' } ) ) )"""
    t0lw = p.st("elin2d", [l0], "( %s -> %s e. LW )" % (H, t0))
    tplw = p.st("elin2d", [lb], "( %s -> %s e. LW )" % (H, tp))
    fpi = p.st("elin1d", [lf], "( %s -> %s e. %s )" % (H, tpp, Df))
    hpi = p.st("elin1d", [lh], "( %s -> %s e. %s )" % (H, u0, Dh))
    lw0h = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( %s -> (/) e. LW )" % H)
    R12 = "( ( %s \" { d1 } ) \" { d' } )" % t1
    EQ12 = "( %s \" { d1 } ) = ( %s \" { d' } )" % (tpp, tpp)
    HD = "( %s /\\ ( d1 e. %s /\\ d' e. %s ) )" % (H, t0, t0)
    HR = "( %s /\\ (/) e. %s )" % (HD, R12)
    up = lambda lab, st: p.st("adantr", [p.st("adantr", [lab], "( %s -> %s )" % (HD, st))], "( %s -> %s )" % (HR, st))
    d1 = p.st("simplrl", [], "( %s -> d1 e. %s )" % (HR, t0))
    dd2 = p.st("simplrr", [], "( %s -> d' e. %s )" % (HR, t0))
    t0lwR = up(t0lw, "%s e. LW" % t0)
    d1i = inLW(p, HR, "d1", t0, d1, lwel_(p, HR, t0, "d1", t0lwR, d1))
    dd2i = inLW(p, HR, "d'", t0, dd2, lwel_(p, HR, t0, "d'", t0lwR, dd2))
    hR = up(hpi, "%s e. %s" % (u0, Dh))
    k1, C1 = pil_app(p, HR, u0, Dh, "d1", hR, d1i)
    F1 = "( %s \" { d1 } )" % u0
    k2, C2 = pil_app(p, HR, F1, C1, "d'", k1, dd2i)
    F2 = "( %s \" { d' } )" % F1
    z0 = p.st("simpr", [], "( %s -> (/) e. %s )" % (HR, R12))
    z1 = inLW(p, HR, "(/)", R12, z0, up(lw0h, "(/) e. LW"))
    k3, C3 = pil_app(p, HR, F2, C2, "(/)", k2, z1)
    fR = up(fpi, "%s e. %s" % (tpp, Df))
    tplwR = up(tplw, "%s e. LW" % tp)
    vals = []
    for d, di in (("d1", d1i), ("d'", dd2i)):
        e1, Ce = pil_app(p, HR, tpp, Df, d, fR, di)
        e2 = lwel_(p, HR, tp, "( %s \" { %s } )" % (tpp, d), tplwR, e1)
        vals.append(inLW(p, HR, "( %s \" { %s } )" % (tpp, d), tp, e1, e2))
    LAM = C3[4:C3.index(" \" { ( %s \" { d1 } ) } ) \" { ( %s \" { d' } ) } )" % (tpp, tpp))]
    b1, L2 = beta_(p, HR, LAM, "( %s \" { d1 } )" % tpp, vals[0])
    b2 = p.st("imaeq1d", [b1], "( %s -> %s = ( %s \" { ( %s \" { d' } ) } ) )" % (HR, C3, L2, tpp))
    b3, L3 = beta_(p, HR, L2, "( %s \" { d' } )" % tpp, vals[1])
    b4 = p.st("eqtrd", [b2, b3], "( %s -> %s = %s )" % (HR, C3, L3))
    b5 = p.st("eleqtrd", [k3, b4], "( %s -> ( %s \" { (/) } ) e. %s )" % (HR, F2, L3))
    b6 = p.st("kpelif", [], "( ( %s \" { (/) } ) e. %s -> ( %s /\\ ( %s \" { (/) } ) = (/) ) )" % (F2, L3, EQ12, F2))
    b7 = p.st("syl", [b5, b6], "( %s -> ( %s /\\ ( %s \" { (/) } ) = (/) ) )" % (HR, EQ12, F2))
    b8 = p.st("simpld", [b7], "( %s -> %s )" % (HR, EQ12))
    b9 = p.st("ex", [b8], "( %s -> ( (/) e. %s -> %s ) )" % (HD, R12, EQ12))
    RESP = "A. d1 e. %s A. d' e. %s ( (/) e. %s -> %s )" % (t0, t0, R12, EQ12)
    return p.st("ralrimivva", [b9], "( %s -> %s )" % (H, RESP)), RESP


def dq_quot(p, ch, names, BL, BR, COD, facts):
    H = ch.H
    q0, q1, qp, qpp, r0, r1 = names
    F, LQM = split_app(BL)
    v, D, B = split_bind(F, "LamL")
    QT = "( %s LQt %s )" % (q0, q1)
    assert D == "( %s i^i LW )" % QT, D
    lS = ch.need("S e. %s" % D1)
    q0s = p.st("elin1d", [facts[0]], "( %s -> %s e. ( LSort ` ( S ` (/) ) ) )" % (H, q0))
    lq, nS = lqt_in_sort(p, H, q0, q1, lS, q0s)
    lq2 = p.st("lsortlw", [], "( ( ( S ` (/) ) e. _om /\\ %s e. ( LSort ` ( S ` (/) ) ) ) -> %s e. LW )" % (QT, QT))
    qlw = p.st("syl2anc", [nS, lq, lq2], "( %s -> %s e. LW )" % (H, QT))
    vs = {x: p.st("vex", [], "%s e. _V" % x) for x in (q0, q1, qpp, r1)}
    a1 = p.st("elin1d", [facts[5]], "( %s -> %s e. %s )" % (H, r1, q0))
    m1 = p.st("lqmel", [vs[q0], vs[q1], vs[r1]], "( %s e. %s -> %s e. %s )" % (r1, q0, LQM, QT))
    m2 = p.st("syl", [a1, m1], "( %s -> %s e. %s )" % (H, LQM, QT))
    m3 = inLW(p, H, LQM, QT, m2, lwel_(p, H, QT, LQM, qlw, m2))
    b1, LIFT = beta_(p, H, F, LQM, m3)
    Dh = ch.get_dom(r0)[2:-len(" i^i LW )")]
    Df = ch.get_dom(qpp)[2:-len(" i^i LW )")]
    lr, RESP = resp(p, H, q0, q1, qp, qpp, r0, Dh, Df, facts[0], facts[2], facts[3], facts[4])
    c4 = p.st("lqlift", [vs[q0], vs[q1], vs[qpp], vs[r1]], "( ( %s /\\ %s e. %s ) -> %s = %s )" % (RESP, r1, q0, LIFT, BR))
    c5 = p.st("syl2anc", [lr, a1, c4], "( %s -> %s = %s )" % (H, LIFT, BR))
    eq = p.st("eqtrd", [b1, c5], "( %s -> %s = %s )" % (H, BL, BR))
    f0 = p.st("elin1d", [facts[3]], "( %s -> %s e. %s )" % (H, qpp, Df))
    k, C = pil_app(p, H, qpp, Df, r1, f0, facts[5])
    assert C == COD
    return eq, k


CUSTOM = {0: dq_erec, 1: dq_irec, 2: dq_nrec, 3: dq_quot}


def gen_dq(k):
    d = DQS[k]
    p = P("kpd%d" % k, "In the prelude model, %s holds." % d["name"], ["kpd%d.1 |- G e. _V" % k])
    H0 = "( S e. %s /\\ R e. %s )" % (D1, D2)
    base = Cx(p, None, H0, "R")
    base.add("S e. %s" % D1, p.st("simpl", [], "( %s -> S e. %s )" % (H0, D1)))
    base.add("R e. %s" % D2, p.st("simpr", [], "( %s -> R e. %s )" % (H0, D2)))
    kc = p.st("kprecl", ["kpd%d.1" % k], "%s e. %s" % (TM, D3))
    base.add("%s e. %s" % (TM, D3), p.st("a1i", [kc], "( %s -> %s e. %s )" % (H0, TM, D3)))
    res = {}
    for key in ("L", "R", "Y"):
        ev = Ev(p, "S", TM, CONSTS, lists_cb, FD, "kpd%d.1" % k)
        lab, sem = ev.ev(base, d[key], ("top",))
        res[key] = (ev, lab, sem)
    evL = res["L"][0]
    names = [v for (v, D, c) in evL.tele]
    doms = [D for (v, D, c) in evL.tele]
    for key in ("R", "Y"):
        assert [D for (v, D, c) in res[key][0].tele] == doms
    chn, BL = evL.cod
    BR = res["R"][0].cod[1]
    COD = res["Y"][0].cod[1]
    facts = [chn.need("%s e. %s" % (v, D)) for (v, D) in zip(names, doms)]
    chn.get_dom = lambda var: doms[names.index(var)]
    eq, mem = CUSTOM[k](p, chn, names, BL, BR, COD, facts)
    cb_l, cb_r, cb_c = BL, BR, COD
    labe, labm = eq, mem
    for i in reversed(range(len(names))):
        v, D, ch = evL.tele[i]
        parent = evL.tele[i - 1][2] if i > 0 else base
        labe = p.st("lameq2dva", [labe], "( %s -> LamL %s e. %s %s = LamL %s e. %s %s )" % (parent.H, v, D, cb_l, v, D, cb_r))
        r = p.st("ralrimiva", [labm], "( %s -> A. %s e. %s %s e. %s )" % (parent.H, v, D, cb_r, cb_c))
        dv1 = p.st("inex2", [p.st("lwex", [], "LW e. _V")], "%s e. _V" % D)
        dv = p.st("a1i", [dv1], "( %s -> %s e. _V )" % (parent.H, D))
        lp = p.st("lamlpi", [], "( ( %s e. _V /\\ A. %s e. %s %s e. %s ) -> LamL %s e. %s %s e. PiL %s e. %s %s )" % (D, v, D, cb_r, cb_c, v, D, cb_r, v, D, cb_c))
        cb_l = "LamL %s e. %s %s" % (v, D, cb_l)
        cb_r = "LamL %s e. %s %s" % (v, D, cb_r)
        cb_c = "PiL %s e. %s %s" % (v, D, cb_c)
        labm = p.st("syl2anc", [dv, r, lp], "( %s -> %s e. %s )" % (parent.H, cb_r, cb_c))
    assert (cb_l, cb_r, cb_c) == (res["L"][2], res["R"][2], res["Y"][2])
    V = VS("S", "R", TM)
    IL, IR, IY = IV(enc(d["L"]), V), IV(enc(d["R"]), V), IV(enc(d["Y"]), V)
    e1 = p.st("eqtrd", [res["L"][1], labe], "( %s -> %s = %s )" % (H0, IL, cb_r))
    e2 = p.st("eqtr4d", [e1, res["R"][1]], "( %s -> %s = %s )" % (H0, IL, IR))
    m1 = p.st("eqeltrd", [e1, labm], "( %s -> %s e. %s )" % (H0, IL, cb_c))
    m2 = p.st("eleqtrrd", [m1, res["Y"][1]], "( %s -> %s e. %s )" % (H0, IL, IY))
    p.st("jca", [e2, m2], "( %s -> ( %s = %s /\\ %s e. %s ) )" % (H0, IL, IR, IL, IY))
    p.done()


if __name__ == "__main__":
    old = []
    for k in range(16):
        K7.collect_lists(SPEC[k]["ty"], old)
    for ls in old:
        K7.list_id(ls)
    new = []
    for k in DQS:
        for key in ("L", "R", "Y"):
            K7.collect_lists(DQS[k][key], new)
    for ls in new:
        if ls not in K7.LISTS:
            K7.gen_list(ls)
    gen_generic()
    for k in sorted(DQS):
        gen_dq(k)
    open("k8.msrc", "w").write("\n".join(L) + "\n")
    print("ok", len(L))
