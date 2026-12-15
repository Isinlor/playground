#!/usr/bin/env python3
"""Step 4a (k21, discharging the semantic hypotheses, first part): a typing
judgment derivable in an environment, in the context of the first ` N `
binder domains of an expression, holds at every valuation reached through
those binders, in every model ( kderxt ).  Writes k21a.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import KPS, rw, up
from k13c import ral_intro, rsp_at
from k16c import XTl, KIl
from k16d import xtshr_g
from kasm import tsub, tinst, apply
del kh.L[:]

W3 = lambda s, f, t: "<. %s , <. %s , %s >. >." % (s, f, t)
KIv = lambda X, s, f, t: "( ( KI ` %s ) ` %s )" % (X, W3(s, f, t))
SAT = lambda G, s, f, t: "( ( KSat ` %s ) ` %s ) = 1o" % (G, W3(s, f, t))


X1f = lambda j: "( 1st ` ( 2nd ` ( 2nd ` %s ) ) )" % j
X2f = lambda j: "( 1st ` ( 2nd ` ( 2nd ` ( 2nd ` %s ) ) ) )" % j
Af = lambda j: "( 2nd ` ( 2nd ` ( 2nd ` ( 2nd ` %s ) ) ) )" % j
Gf = lambda j: "( 1st ` ( 2nd ` %s ) )" % j
PJa = lambda j: "( ( 1st ` %s ) = (/) -> A. s e. %s A. f e. %s ( %s -> ( f ` ( 1st ` ( 2nd ` ( 2nd ` %s ) ) ) ) e. %s ) )" % (
    j, D1, D2, SAT(Gf(j), "s", "f", "T"), j, KIv("( 2nd ` ( 2nd ` ( 2nd ` %s ) ) )" % j, "s", "f", "T"))
BJ = lambda j, s_, f_: "( %s -> ( %s = %s /\\ %s e. %s ) )" % (SAT(Gf(j), s_, f_, "T"), KIv(X1f(j), s_, f_, "T"), KIv(X2f(j), s_, f_, "T"), KIv(X1f(j), s_, f_, "T"), KIv(Af(j), s_, f_, "T"))
PJb = lambda j: "( ( 1st ` %s ) = 1o -> A. s e. %s A. f e. %s %s )" % (j, D1, D2, BJ(j, "s", "f"))
PJ = lambda j: "( %s /\\ %s )" % (PJa(j), PJb(j))


GAM = "( E KTl N )"
Z_ = "<. %s , <. X , <. X , A >. >. >." % GAM
JD = "<. 1o , %s >." % Z_
KDERXT_H = (("T KMod F", ("E e. KEx", "N e. _om", KPS("E", "N")), ("X e. _V", "A e. _V")), ("%s e. ( KDer ` F )" % JD, ("S e. %s" % D1, "R e. %s" % D2)))
KDERXT = "A. q e. %s %s e. %s" % (XTl("E", "N", "R", "S", "T"), KIv("X", "S", "q", "T"), KIv("A", "S", "q", "T"))


def gen_kderxt():
    p = P("kderxt", "A typing judgment derivable in ` F ` in the context of the first ` N ` binder domains of ` E ` holds, in every model of ` F ` , at every valuation reached through those binders.")
    c = Ctx(p, KDERXT_H)
    g = c.get
    ks = c.st("syl", [g("T KMod F"), p.st("ksound", [], "( T KMod F -> ( KDer ` F ) C_ { j e. LW | %s } )" % PJ("j"))], "( KDer ` F ) C_ { j e. LW | %s }" % PJ("j"))
    m = c.st("sseldd", [ks, g("%s e. ( KDer ` F )" % JD)], "%s e. { j e. LW | %s }" % (JD, PJ("j")))
    er = p.st("elrab", [p.st("!cong", [], "( j = %s -> ( %s <-> %s ) )" % (JD, PJ("j"), PJ(JD)))], "( %s e. { j e. LW | %s } <-> ( %s e. LW /\\ %s ) )" % (JD, PJ("j"), JD, PJ(JD)))
    pj = c.st("simprd", [c.st("sylib", [m, er], "( %s e. LW /\\ %s )" % (JD, PJ(JD)))], PJ(JD))
    pb = c.st("simprd", [pj], PJb(JD))
    zV = p.st("opex", [], "%s e. _V" % Z_)
    e1 = p.st("op1st", [p.st("1oex", [], "1o e. _V"), zV], "( 1st ` %s ) = 1o" % JD)
    al = c.st("mpd", [c.st("a1i", [e1], "( 1st ` %s ) = 1o" % JD), pb], "A. s e. %s A. f e. %s %s" % (D1, D2, BJ(JD, "s", "f")))
    # the parts of the judgment
    tD = c.st("syl", [g("T KMod F"), p.st("kmodd3", [], "( T KMod F -> T e. %s )" % D3)], "T e. %s" % D3)
    xV, aV = g("X e. _V"), g("A e. _V")
    XA = "<. X , A >."
    XXA = "<. X , %s >." % XA
    e2 = c.st("a1i", [p.st("op2nd", [p.st("1oex", [], "1o e. _V"), zV], "( 2nd ` %s ) = %s" % (JD, Z_))], "( 2nd ` %s ) = %s" % (JD, Z_))
    gv, xxaV = p.st("ovex", [], "%s e. _V" % GAM), p.st("opex", [], "%s e. _V" % XXA)
    e3 = c.st("a1i", [p.st("op1st", [gv, xxaV], "( 1st ` %s ) = %s" % (Z_, GAM))], "( 1st ` %s ) = %s" % (Z_, GAM))
    e4 = c.st("a1i", [p.st("op2nd", [gv, xxaV], "( 2nd ` %s ) = %s" % (Z_, XXA))], "( 2nd ` %s ) = %s" % (Z_, XXA))
    xaV = c.st("a1i", [p.st("opex", [], "%s e. _V" % XA)], "%s e. _V" % XA)
    e5 = c.st("syl2anc", [xV, xaV, p.st("op1stg", [], "( ( X e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = X )" % (XA, XXA))], "( 1st ` %s ) = X" % XXA)
    e6 = c.st("syl2anc", [xV, xaV, p.st("op2ndg", [], "( ( X e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (XA, XXA, XA))], "( 2nd ` %s ) = %s" % (XXA, XA))
    e7 = c.st("syl2anc", [xV, aV, p.st("op1stg", [], "( ( X e. _V /\\ A e. _V ) -> ( 1st ` %s ) = X )" % XA)], "( 1st ` %s ) = X" % XA)
    e8 = c.st("syl2anc", [xV, aV, p.st("op2ndg", [], "( ( X e. _V /\\ A e. _V ) -> ( 2nd ` %s ) = A )" % XA)], "( 2nd ` %s ) = A" % XA)
    s2 = "( 2nd ` %s )" % JD
    eG = c.st("eqtrd", [c.st("fveq2d", [e2], "( 1st ` %s ) = ( 1st ` %s )" % (s2, Z_)), e3], "%s = %s" % (Gf(JD), GAM))
    e22 = c.st("eqtrd", [c.st("fveq2d", [e2], "( 2nd ` %s ) = ( 2nd ` %s )" % (s2, Z_)), e4], "( 2nd ` %s ) = %s" % (s2, XXA))
    eX1 = c.st("eqtrd", [c.st("fveq2d", [e22], "%s = ( 1st ` %s )" % (X1f(JD), XXA)), e5], "%s = X" % X1f(JD))
    e222 = c.st("eqtrd", [c.st("fveq2d", [e22], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` %s )" % (s2, XXA)), e6], "( 2nd ` ( 2nd ` %s ) ) = %s" % (s2, XA))
    eX2 = c.st("eqtrd", [c.st("fveq2d", [e222], "%s = ( 1st ` %s )" % (X2f(JD), XA)), e7], "%s = X" % X2f(JD))
    eA = c.st("eqtrd", [c.st("fveq2d", [e222], "%s = ( 2nd ` %s )" % (Af(JD), XA)), e8], "%s = A" % Af(JD))
    # at a reached valuation
    sat = c.st("syl2anc", [c.st("3jca", [g("S e. %s" % D1), g("R e. %s" % D2), tD], "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)), g(tstr(KDERXT_H[0][1])),
                           p.st("kxtsat", [], "( ( ( S e. %s /\\ R e. %s /\\ T e. %s ) /\\ %s ) -> A. q e. %s %s )" % (D1, D2, D3, tstr(KDERXT_H[0][1]), XTl("E", "N", "R", "S", "T"), SAT(GAM, "S", "q", "T")))],
              "A. q e. %s %s" % (XTl("E", "N", "R", "S", "T"), SAT(GAM, "S", "q", "T")))

    def pq(c2):
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        qX = c2.get("q e. %s" % XTl("E", "N", "R", "S", "T"))
        qD = c2.st("simpld", [xtshr_g(p, c2, "E", c2.get("E e. KEx"), "N", c2.get("N e. _om"), c2.get(KPS("E", "N")), "R", c2.get("R e. %s" % D2), "q", qX, "S", c2.get("S e. %s" % D1), "T", L(tD, "T e. %s" % D3))], "q e. %s" % D2)
        XT = XTl("E", "N", "R", "S", "T")
        r = c2.st("syl", [L(sat, "A. q e. %s %s" % (XT, SAT(GAM, "S", "q", "T"))), p.st("rsp", [], "( A. q e. %s %s -> ( q e. %s -> %s ) )" % (XT, SAT(GAM, "S", "q", "T"), XT, SAT(GAM, "S", "q", "T")))],
                  "( q e. %s -> %s )" % (XT, SAT(GAM, "S", "q", "T")))
        sq = c2.st("mpd", [qX, r], SAT(GAM, "S", "q", "T"))
        r2 = p.st("rspc2v", [p.st("!cong", [], "( s = S -> ( %s <-> %s ) )" % (BJ(JD, "s", "f"), BJ(JD, "S", "f"))), p.st("!cong", [], "( f = q -> ( %s <-> %s ) )" % (BJ(JD, "S", "f"), BJ(JD, "S", "q")))],
                  "( ( S e. %s /\\ q e. %s ) -> ( A. s e. %s A. f e. %s %s -> %s ) )" % (D1, D2, D1, D2, BJ(JD, "s", "f"), BJ(JD, "S", "q")))
        b = c2.st("sylc", [c2.st("jca", [c2.get("S e. %s" % D1), qD], "( S e. %s /\\ q e. %s )" % (D1, D2)), L(al, "A. s e. %s A. f e. %s %s" % (D1, D2, BJ(JD, "s", "f"))), r2], BJ(JD, "S", "q"))
        st = BJ(JD, "S", "q")
        for (eq, old, new_) in ((eA, Af(JD), "A"), (eX2, X2f(JD), "X"), (eX1, X1f(JD), "X"), (eG, Gf(JD), GAM)):
            b, st = rw(p, c2, b, st, L(eq, "%s = %s" % (old, new_)), old, new_)
        assert st == "( %s -> ( %s = %s /\\ %s e. %s ) )" % (SAT(GAM, "S", "q", "T"), KIv("X", "S", "q", "T"), KIv("X", "S", "q", "T"), KIv("X", "S", "q", "T"), KIv("A", "S", "q", "T")), st
        return c2.st("simprd", [c2.st("mpd", [sq, b], "( %s = %s /\\ %s e. %s )" % (KIv("X", "S", "q", "T"), KIv("X", "S", "q", "T"), KIv("X", "S", "q", "T"), KIv("A", "S", "q", "T")))],
                     "%s e. %s" % (KIv("X", "S", "q", "T"), KIv("A", "S", "q", "T")))
    ral_intro(p, c, "q", "q", XTl("E", "N", "R", "S", "T"), lambda q: "%s e. %s" % (KIv("X", "S", q, "T"), KIv("A", "S", q, "T")), pq)
    p.done()


from k16b import Cs, Fs, Pp, Qq, Mm, As, NN
from k15b import R0
import k15d as VC_
NJt = "( %s +o %s )" % (Pp, Fs("J"))
TYk = lambda k: "( 1st ` ( 2nd ` ( <. %s , G >. KTy %s ) ) )" % (As, k)
JDk = lambda k: "<. 1o , <. ( %s KTl %s ) , <. ( G ` %s ) , <. ( G ` %s ) , %s >. >. >. >." % (Cs("J"), NJt, k, k, TYk(k))
KTYPX_H = (("T KMod F", ("%s e. KEx" % Cs("J"), "%s e. _om" % NJt, KPS(Cs("J"), NJt))), "A. k e. %s %s e. ( KDer ` F )" % (NN, JDk("k")))
TYPXs = lambda s_: tsub(VC_.TYPX, {"S": s_})
KTYPX = "A. s e. %s %s" % (D1, TYPXs("s"))


def gen_ktypx():
    p = P("ktypx", "The typing of the arguments of a constructor's result type, derivable in ` F ` in the constructor's binder context, holds in every model of ` F ` at every level valuation.")
    c = Ctx(p, KTYPX_H)
    assert R0 == "( _om X. { (/) } )"
    XTs = lambda s_: XTl(Cs("J"), NJt, R0, s_, "T")
    BOD = lambda s_, q, k: "%s e. %s" % (KIv("( G ` %s )" % k, s_, q, "T"), KIv(TYk(k), s_, q, "T"))
    assert TYPXs("s") == "A. q e. %s A. k e. %s %s" % (XTs("s"), NN, BOD("s", "q", "k"))

    def ps(c2):
        def pk(c3):
            jd = rsp_at(p, c3, "k", "w'", NN, lambda k: "%s e. ( KDer ` F )" % JDk(k), c3.get(KTYPX_H[1]), c3.get("w' e. %s" % NN))
            H = tinst(KDERXT_H, {"E": Cs("J"), "N": NJt, "X": "( G ` w' )", "A": TYk("w'"), "S": "s", "R": R0})
            a1 = lambda lab, st: c3.st("a1i", [lab], st)
            f = {H[1][0]: jd,
                 "%s e. %s" % (R0, D2): a1(p.st("kr0", [], "%s e. %s" % (R0, D2)), "%s e. %s" % (R0, D2)),
                 "( G ` w' ) e. _V": a1(p.st("fvex", [], "( G ` w' ) e. _V"), "( G ` w' ) e. _V"),
                 "%s e. _V" % TYk("w'"): a1(p.st("fvex", [], "%s e. _V" % TYk("w'")), "%s e. _V" % TYk("w'"))}
            return apply(p, c3, "kderxt", H, "A. q e. %s %s" % (XTs("s"), BOD("s", "q", "w'")), f)
        a = ral_intro(p, c2, "k", "w'", NN, lambda k: "A. q e. %s %s" % (XTs("s"), BOD("s", "q", k)), pk)
        return c2.st("sylib", [a, p.st("ralcom", [], "( A. k e. %s A. q e. %s %s <-> A. q e. %s A. k e. %s %s )" % (NN, XTs("s"), BOD("s", "q", "k"), XTs("s"), NN, BOD("s", "q", "k")))], TYPXs("s"))
    ral_intro(p, c, "s", "s", D1, TYPXs, ps)
    p.done()


# ------------------------------------------------------------------ the universe bounds of the fields
from k16b import HD_t, GC, GCo, Ks, Bs
from k16a import BD, DM
from k16d import kxtdm_inst, kps_le_n
from k20c import CV
import k20c as K20
USx = K20.SHI[0].split(" = <. 1o , ", 1)[1][:-3]
assert K20.SHI[0] == "%s = <. 1o , %s >." % (BD(As, NN), USx)
EVu = lambda s_: "( ( KEv ` %s ) ` %s )" % (USx, s_)
NPk = lambda k: "( %s +o %s )" % (Pp, k)
JF = lambda o, k, v: "<. 1o , <. ( %s KTl %s ) , <. %s , <. %s , <. 1o , %s >. >. >. >. >." % (Cs(o), NPk(k), DM(Cs(o), NPk(k)), DM(Cs(o), NPk(k)), v)
LEv = lambda v: "A. s e. %s ( ( KEv ` %s ) ` s ) C_ %s" % (D1, v, EVu("s"))
UBH = "A. o e. %s A. k e. %s E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (Mm, Fs("o"), JF("o", "k", "v"), LEv("v"))
KUBS_H = (("T KMod F", (HD_t[0], GC), (K20.UNIFd, K20.SHI[1])), UBH)
UBSs = lambda s_: tsub(K20.UBs, {"S": s_})
KUBS = "A. s e. %s %s" % (D1, UBSs("s"))


def gen_kubs():
    p = P("kubs", "The fields' types, derivably of universe levels below the type's in their constructors' binder contexts, have their values in the type's universe, in every model.")
    c = Ctx(p, KUBS_H)
    g = c.get
    tD = c.st("syl", [g("T KMod F"), p.st("kmodd3", [], "( T KMod F -> T e. %s )" % D3)], "T e. %s" % D3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    sA, sP, sQ = g("%s e. KEx" % As), g("%s e. _om" % Pp), g("%s e. _om" % Qq)
    kpAN = g(KPS(As, NN))
    ppN = c.st("syl2anc", [sP, sQ, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN))
    kpAP = kps_le_n(p, c, As, Pp, NN, None, None, ppN, kpAN)
    LUu = lambda s_: "( LU ` U. %s )" % EVu(s_)
    ZS = "e'"
    XA = XTl(As, Pp, R0, ZS, "T")
    XB = lambda o, k, gg: XTl(BD(Cs(o), Pp), k, gg, ZS, "T")
    BQ = lambda o, k, q: "%s e. %s" % (KIv(DM(BD(Cs(o), Pp), k), ZS, q, "T"), LUu(ZS))
    G2 = lambda j: "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (Ks(j), KPS(Cs(j), NPk(Fs(j))), Qq, Bs(j))

    def p_e(c2):
        ch2 = [c.H, c2.H]
        eD = c2.get("%s e. %s" % (ZS, D1))

        def p_g(c3):
            ch3 = ch2 + [c3.H]
            gX = c3.get("g e. %s" % XA)

            def p_m(c4):
                ch4 = ch3 + [c4.H]
                L4 = lambda lab, st: up(p, lab, st, ch4)
                mM = c4.get("%s e. %s" % (CV, Mm))
                gc = rsp_at(p, c4, "j'", CV, Mm, GCo, c4.get(GC), mM)
                g1 = c4.st("simpld", [gc], "( %s e. KEx /\\ %s e. _om )" % (Cs(CV), Fs(CV)))
                cK, fF = c4.st("simpld", [g1], "%s e. KEx" % Cs(CV)), c4.st("simprd", [g1], "%s e. _om" % Fs(CV))
                kpC = c4.st("simp2d", [c4.st("simprd", [gc], G2(CV))], KPS(Cs(CV), NPk(Fs(CV))))
                un = rsp_at(p, c4, "j", CV, Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), c4.get(K20.UNIFd), mM)
                sP4 = c4.get("%s e. _om" % Pp)
                pF = c4.st("syl2anc", [sP4, fF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs(CV), Pp, NPk(Fs(CV))))], "%s C_ %s" % (Pp, NPk(Fs(CV))))
                kpCP = kps_le_n(p, c4, Cs(CV), Pp, NPk(Fs(CV)), None, None, pF, kpC)
                xq = kxtdm_inst(p, c4, Cs(CV), cK, As, c4.get("%s e. KEx" % As), Pp, sP4, kpCP, L4(kpAP, KPS(As, Pp)), un, R0, L4(r0, "%s e. %s" % (R0, D2)), s=ZS, sl=up(p, eD, "%s e. %s" % (ZS, D1), [c2.H, c3.H, c4.H]), t="T", tl=L4(tD, "T e. %s" % D3))
                gC = c4.st("eleqtrrd", [up(p, gX, "g e. %s" % XA, [c3.H, c4.H]), xq], "g e. %s" % XTl(Cs(CV), Pp, R0, ZS, "T"))

                def p_w(c5):
                    ch5 = ch4 + [c5.H]
                    L5 = lambda lab, st: up(p, lab, st, [c4.H, c5.H])
                    wF = c5.get("w' e. %s" % Fs(CV))
                    fF5 = L5(fF, "%s e. _om" % Fs(CV))
                    sP5 = c5.get("%s e. _om" % Pp)
                    wo = c5.st("syl2anc", [wF, fF5, p.st("elnn", [], "( ( w' e. %s /\\ %s e. _om ) -> w' e. _om )" % (Fs(CV), Fs(CV)))], "w' e. _om")
                    npw = c5.st("syl2anc", [sP5, wo, p.st("nnacl", [], "( ( %s e. _om /\\ w' e. _om ) -> %s e. _om )" % (Pp, NPk("w'")))], "%s e. _om" % NPk("w'"))
                    wss = c5.st("syl2anc", [c5.st("syl", [fF5, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (Fs(CV), Fs(CV)))], "Ord %s" % Fs(CV)), wF, p.st("ordelss", [], "( ( Ord %s /\\ w' e. %s ) -> w' C_ %s )" % (Fs(CV), Fs(CV), Fs(CV)))], "w' C_ %s" % Fs(CV))
                    wsub = c5.st("mpbid", [wss, c5.st("syl3anc", [wo, fF5, sP5, p.st("nnaword", [], "( ( w' e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( w' C_ %s <-> %s C_ %s ) )" % (Fs(CV), Pp, Fs(CV), NPk("w'"), NPk(Fs(CV))))],
                                                       "( w' C_ %s <-> %s C_ %s )" % (Fs(CV), NPk("w'"), NPk(Fs(CV))))], "%s C_ %s" % (NPk("w'"), NPk(Fs(CV))))
                    kpCw = kps_le_n(p, c5, Cs(CV), NPk("w'"), NPk(Fs(CV)), None, None, wsub, L5(kpC, KPS(Cs(CV), NPk(Fs(CV)))))
                    # the composed telescope
                    Y = lambda e, gg: XTl(BD(e, Pp), "w'", gg, ZS, "T")
                    conc = lambda e, r: "%s = U_ g e. %s %s" % (XTl(e, NPk("w'"), r, ZS, "T"), XTl(e, Pp, r, ZS, "T"), Y(e, "g"))
                    body = lambda e, r: "( %s -> %s )" % (KPS(e, Pp), conc(e, r))
                    CT = "( ( %s e. %s /\\ T e. %s ) /\\ w' e. _om )" % (ZS, D1, D3)
                    kc = p.st("kxtcmp", [], "( %s e. _om -> ( %s -> A. a e. KEx A. b e. %s %s ) )" % (Pp, CT, D2, body("a", "b")))
                    ct = c5.st("jca", [c5.st("jca", [up(p, eD, "%s e. %s" % (ZS, D1), [c2.H, c3.H, c4.H, c5.H]), up(p, tD, "T e. %s" % D3, [c.H, c2.H, c3.H, c4.H, c5.H])], "( %s e. %s /\\ T e. %s )" % (ZS, D1, D3)), wo], CT)
                    allr = c5.st("sylc", [sP5, ct, kc], "A. a e. KEx A. b e. %s %s" % (D2, body("a", "b")))
                    r2 = p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (Cs(CV), body("a", "b"), body(Cs(CV), "b"))), p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (R0, body(Cs(CV), "b"), body(Cs(CV), R0)))],
                              "( ( %s e. KEx /\\ %s e. %s ) -> ( A. a e. KEx A. b e. %s %s -> %s ) )" % (Cs(CV), R0, D2, D2, body("a", "b"), body(Cs(CV), R0)))
                    bb = c5.st("sylc", [c5.st("jca", [L5(cK, "%s e. KEx" % Cs(CV)), up(p, r0, "%s e. %s" % (R0, D2), ch5)], "( %s e. KEx /\\ %s e. %s )" % (Cs(CV), R0, D2)), allr, r2], body(Cs(CV), R0))
                    cmp = c5.st("mpd", [L5(kpCP, KPS(Cs(CV), Pp)), bb], conc(Cs(CV), R0))
                    ss2 = c5.st("syl", [L5(gC, "g e. %s" % XTl(Cs(CV), Pp, R0, ZS, "T")), p.st("ssiun2", [], "( g e. %s -> %s C_ U_ g e. %s %s )" % (XTl(Cs(CV), Pp, R0, ZS, "T"), Y(Cs(CV), "g"), XTl(Cs(CV), Pp, R0, ZS, "T"), Y(Cs(CV), "g")))],
                                "%s C_ U_ g e. %s %s" % (Y(Cs(CV), "g"), XTl(Cs(CV), Pp, R0, ZS, "T"), Y(Cs(CV), "g")))
                    XC = XTl(Cs(CV), NPk("w'"), R0, ZS, "T")
                    sub = c5.st("sseqtrrd", [ss2, cmp], "%s C_ %s" % (Y(Cs(CV), "g"), XC))
                    ub = rsp_at(p, c5, "k", "w'", Fs(CV), lambda k: "E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (JF(CV, k, "v"), LEv("v")),
                                rsp_at(p, c5, "o", CV, Mm, lambda o: "A. k e. %s E. v e. ( KLv ` _om ) ( %s e. ( KDer ` F ) /\\ %s )" % (Fs(o), JF(o, "k", "v"), LEv("v")), c5.get(UBH), up(p, mM, "%s e. %s" % (CV, Mm), [c4.H, c5.H])), wF)
                    CJ = lambda v: "( %s e. ( KDer ` F ) /\\ %s )" % (JF(CV, "w'", v), LEv(v))
                    ub2 = c5.st("sylib", [ub, p.st("cbvrexvw", [p.st("!cong", [], "( v = y' -> ( %s <-> %s ) )" % (CJ("v"), CJ("y'")))], "( E. v e. ( KLv ` _om ) %s <-> E. y' e. ( KLv ` _om ) %s )" % (CJ("v"), CJ("y'")))],
                                "E. y' e. ( KLv ` _om ) %s" % CJ("y'"))

                    def p_q(c6):
                        ch6 = ch5 + [c6.H]
                        L6 = lambda lab, st: up(p, lab, st, [c5.H, c6.H])
                        qY = c6.get("q e. %s" % Y(Cs(CV), "g"))
                        qC = c6.st("sseldd", [L6(sub, "%s C_ %s" % (Y(Cs(CV), "g"), XC)), qY], "q e. %s" % XC)
                        e6 = up(p, eD, "%s e. %s" % (ZS, D1), [c2.H, c3.H, c4.H, c5.H, c6.H])
                        t6 = up(p, tD, "T e. %s" % D3, ch6)
                        qD = c6.st("simpld", [xtshr_g(p, c6, Cs(CV), up(p, cK, "%s e. KEx" % Cs(CV), [c4.H, c5.H, c6.H]), NPk("w'"), L6(npw, "%s e. _om" % NPk("w'")), L6(kpCw, KPS(Cs(CV), NPk("w'"))),
                                                       R0, up(p, r0, "%s e. %s" % (R0, D2), ch6), "q", qC, ZS, e6, "T", t6)], "q e. %s" % D2)
                        c7 = Ctx(p, (c6.t, "y' e. ( KLv ` _om )"))
                        c8 = Ctx(p, (c7.t, CJ("y'")))
                        ch8 = [c6.H, c7.H, c8.H]
                        L8 = lambda lab, st: up(p, lab, st, ch8)
                        jd = c8.st("simpld", [c8.get(CJ("y'"))], "%s e. ( KDer ` F )" % JF(CV, "w'", "y'"))
                        le = c8.st("simprd", [c8.get(CJ("y'"))], LEv("y'"))
                        DMx = DM(Cs(CV), NPk("w'"))
                        SRT = "<. 1o , y' >."
                        H = tinst(KDERXT_H, {"E": Cs(CV), "N": NPk("w'"), "X": DMx, "A": SRT, "S": ZS, "R": R0})
                        f = {H[1][0]: jd, "%s e. _V" % DMx: c8.st("a1i", [p.st("fvex", [], "%s e. _V" % DMx)], "%s e. _V" % DMx), "%s e. _V" % SRT: c8.st("a1i", [p.st("opex", [], "%s e. _V" % SRT)], "%s e. _V" % SRT),
                             "%s e. %s" % (R0, D2): up(p, r0, "%s e. %s" % (R0, D2), ch6 + [c7.H, c8.H]), "%s e. KEx" % Cs(CV): up(p, cK, "%s e. KEx" % Cs(CV), [c4.H, c5.H] + ch8),
                             "%s e. _om" % NPk("w'"): up(p, npw, "%s e. _om" % NPk("w'"), [c5.H] + ch8), KPS(Cs(CV), NPk("w'")): up(p, kpCw, KPS(Cs(CV), NPk("w'")), [c5.H] + ch8)}
                        PHq = lambda q: "%s e. %s" % (KIv(DMx, ZS, q, "T"), KIv(SRT, ZS, q, "T"))
                        kd = apply(p, c8, "kderxt", H, "A. q e. %s %s" % (XC, PHq("q")), f)
                        kq = c8.st("mpd", [L8(qC, "q e. %s" % XC), c8.st("syl", [kd, p.st("rsp", [], "( A. q e. %s %s -> ( q e. %s -> %s ) )" % (XC, PHq("q"), XC, PHq("q")))], "( q e. %s -> %s )" % (XC, PHq("q")))], PHq("q"))
                        EVy = "( ( KEv ` y' ) ` %s )" % ZS
                        e8, t8 = L8(e6, "%s e. %s" % (ZS, D1)), L8(t6, "T e. %s" % D3)
                        ks = c8.st("syl3anc", [e8, L8(qD, "q e. %s" % D2), t8, p.st("kist", [p.st("vex", [], "y' e. _V")], "( ( %s e. %s /\\ q e. %s /\\ T e. %s ) -> %s = ( LSort ` %s ) )" % (ZS, D1, D2, D3, KIv(SRT, ZS, "q", "T"), EVy))], "%s = ( LSort ` %s )" % (KIv(SRT, ZS, "q", "T"), EVy))
                        m1 = c8.st("eleqtrd", [kq, ks], "%s e. ( LSort ` %s )" % (KIv(DMx, ZS, "q", "T"), EVy))
                        ev1 = c8.st("syl2anc", [e8, c8.get("y' e. ( KLv ` _om )"), p.st("kevom", [], "( ( %s e. %s /\\ y' e. ( KLv ` _om ) ) -> %s e. _om )" % (ZS, D1, EVy))], "%s e. _om" % EVy)
                        ev2 = c8.st("syl2anc", [e8, c8.get(K20.SHI[1]), p.st("kevom", [], "( ( %s e. %s /\\ %s ) -> %s e. _om )" % (ZS, D1, K20.SHI[1], EVu(ZS)))], "%s e. _om" % EVu(ZS))
                        l1 = rsp_at(p, c8, "s", ZS, D1, lambda s_: "( ( KEv ` y' ) ` %s ) C_ %s" % (s_, EVu(s_)), le, e8)
                        ls = c8.st("syl3anc", [ev1, ev2, l1, p.st("lsortsubu", [], "( ( %s e. _om /\\ %s e. _om /\\ %s C_ %s ) -> ( LSort ` %s ) C_ %s )" % (EVy, EVu(ZS), EVy, EVu(ZS), EVy, LUu(ZS)))], "( LSort ` %s ) C_ %s" % (EVy, LUu(ZS)))
                        m2 = c8.st("sseldd", [ls, m1], "%s e. %s" % (KIv(DMx, ZS, "q", "T"), LUu(ZS)))
                        BB, BC = BD(BD(Cs(CV), Pp), "w'"), BD(Cs(CV), NPk("w'"))
                        hb = "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ w' e. _om ) )" % (Cs(CV), KPS(Cs(CV), Pp), Pp)
                        bc = c8.st("syl", [c8.st("jca", [c8.st("jca", [up(p, cK, "%s e. KEx" % Cs(CV), [c4.H, c5.H] + ch8), up(p, kpCP, KPS(Cs(CV), Pp), [c4.H, c5.H] + ch8)], "( %s e. KEx /\\ %s )" % (Cs(CV), KPS(Cs(CV), Pp))),
                                                         c8.st("jca", [c8.get("%s e. _om" % Pp), up(p, wo, "w' e. _om", [c5.H] + ch8)], "( %s e. _om /\\ w' e. _om )" % Pp)], hb),
                                           p.st("kbdcmp", [], "( %s -> %s = %s )" % (hb, BB, BC))], "%s = %s" % (BB, BC))
                        dq = c8.st("fveq2d", [c8.st("fveq2d", [bc], "( 2nd ` %s ) = ( 2nd ` %s )" % (BB, BC))], "%s = %s" % (DM(BD(Cs(CV), Pp), "w'"), DMx))
                        res, rst = rw(p, c8, m2, "%s e. %s" % (KIv(DMx, ZS, "q", "T"), LUu(ZS)), c8.st("eqcomd", [dq], "%s = %s" % (DMx, DM(BD(Cs(CV), Pp), "w'"))), DMx, DM(BD(Cs(CV), Pp), "w'"))
                        assert rst == BQ(CV, "w'", "q"), rst
                        rx = p.st("rexlimdva", [p.st("ex", [res], "( %s -> ( %s -> %s ) )" % (c7.H, CJ("y'"), rst))], "( %s -> ( E. y' e. ( KLv ` _om ) %s -> %s ) )" % (c6.H, CJ("y'"), rst))
                        return c6.st("mpd", [L6(ub2, "E. y' e. ( KLv ` _om ) %s" % CJ("y'")), rx], rst)
                    return ral_intro(p, c5, "q", "q", Y(Cs(CV), "g"), lambda q: BQ(CV, "w'", q), p_q)
                return ral_intro(p, c4, "k", "w'", Fs(CV), lambda k: "A. q e. %s %s" % (XB(CV, k, "g"), BQ(CV, k, "q")), p_w)
            return ral_intro(p, c3, "o", CV, Mm, lambda o: "A. k e. %s A. q e. %s %s" % (Fs(o), XB(o, "k", "g"), BQ(o, "k", "q")), p_m)
        GB = lambda gg: "A. o e. %s A. k e. %s A. q e. %s %s" % (Mm, Fs("o"), XB("o", "k", gg), BQ("o", "k", "q"))
        ag = ral_intro(p, c2, "g", "g", XA, GB, p_g)
        assert UBSs(ZS) == "( %s =/= (/) -> A. g e. %s %s )" % (EVu(ZS), XA, GB("g")), UBSs(ZS)
        return c2.st("a1d", [ag], UBSs(ZS))
    ral_intro(p, c, "s", ZS, D1, UBSs, p_e)
    p.done()

if __name__ == "__main__":
    gen_kderxt()
    gen_ktypx()
    gen_kubs()
    open("k21a.msrc", "w").write("\n".join(kh.L) + "\n")
