#!/usr/bin/env python3
"""Step 4e (k57, twenty-second part): the extension by a structure's
projections and entries is again an environment with closed entries and in
scope.  kextevs: it is an environment (the new constants and entries are
triples and quadruples of names and expressions: kpyex, kclee, kclpr).
kextcls: its entries are closed (kclpy, kclee, kclpr).  kscps: it is scoped
(the old entries by kmonotonicity, the new ones by knmpy, knmee and knmpr
at the declared names, which contain the parameters' and the constructor's
constants because 4a's extension is scoped).  Writes k57v.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import KPS, up, rw
from k13c import ral_intro, rsp_at
from k16a import BD, DM
from k16b import Cs, Fs, Ks, Pp, Qq, Mm, Is, As
from k19a import NM, NMD, PM, knmtel_at, NTELR
import k20c as K20
from k20c import EXT, CV
from k20e import SCN, INV1, INV2, G3
import k22a as A
from k22a import opel, CLE1, CLE2, CLEp, C1b, C2b, CLx
from k57c import C0, NF
from k57h import NPF, PYJ
import k57q
import k57r
import k57s
from k57s import NS
from k57t import EXTS, PCS, ETA, PRE, ENTS, PRLk, PRRk, PRYk, EL, ER, EY, K0
from k57u import ext_o1, in_dm1, PR, RN1, EJ, A1, DM1, XI1
from kasm import apply, build, tinst, tsub
del kh.L[:]

EV, EV1, EV2, CLEf = A.EV, A.EV1, A.EV2, A.CLEf
A1S = "( ( 1st ` %s ) u. %s )" % (EXT, PCS)
B1S = "( ( 2nd ` %s ) u. %s )" % (EXT, ENTS)
assert EXTS == "<. %s , %s >." % (A1S, B1S)
PB = lambda k: "<. ( N ` %s ) , <. L , %s >. >." % (k, PYJ(k))
MPT1 = "( k e. %s |-> %s )" % (NF, PB("k"))
assert PCS == "ran %s" % MPT1
MPT2 = "( k e. %s |-> %s )" % (NF, PRE("k"))
RAN2 = "ran %s" % MPT2
assert ENTS == "( { %s } u. %s )" % (ETA, RAN2)
YS = "dom ( 1st ` %s )" % EXTS
SF_H = ((("D e. _V", "N e. _V", "L e. _om"), ("%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Is)),
        (("%s e. KEx" % As, KPS(As, Pp), CL(As, "(/)")), ("%s e. KEx" % C0, KPS(C0, NPF), CL(C0, "(/)"))),
        ("%s e. _om" % K0, "A. j e. %s ( N ` j ) e. _om" % NF))
OK = "( _om X. KEx )"
KK = "( KEx X. KEx )"
KK3 = "( KEx X. ( KEx X. KEx ) )"
assert EV1 == "( _om X. %s )" % OK and EV2 == "( _om X. %s )" % KK3


def exts_sets(p):
    """EXTS's components are sets; its first and second components"""
    nfV = p.st("fvex", [], "%s e. _V" % NF)
    pcsV = p.st("rnex", [p.st("mptex", [nfV], "%s e. _V" % MPT1)], "%s e. _V" % PCS)
    entsV = p.st("unex", [p.st("snex", [], "{ %s } e. _V" % ETA), p.st("rnex", [p.st("mptex", [nfV], "%s e. _V" % MPT2)], "%s e. _V" % RAN2)], "%s e. _V" % ENTS)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` %s ) e. _V" % EXT), pcsV], "%s e. _V" % A1S)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` %s ) e. _V" % EXT), entsV], "%s e. _V" % B1S)
    o1 = p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EXTS, A1S))
    o2 = p.st("op2nd", [a1V, b1V], "( 2nd ` %s ) = %s" % (EXTS, B1S))
    return a1V, b1V, o1, o2


def comp_ss(p, c, X, el, n):
    """( H -> ( n-th component of X ) C_ EVn ) from ( H -> X e. EV )"""
    f, EVn = ("1st", EV1) if n == 1 else ("2nd", EV2)
    xp = "xp1st" if n == 1 else "xp2nd"
    a = c.st("syl", [el, p.st(xp, [], "( %s e. %s -> ( %s ` %s ) e. ~P %s )" % (X, EV, f, X, EVn))], "( %s ` %s ) e. ~P %s" % (f, X, EVn))
    return c.st("syl", [a, p.st("elpwi", [], "( ( %s ` %s ) e. ~P %s -> ( %s ` %s ) C_ %s )" % (f, X, EVn, f, X, EVn))], "( %s ` %s ) C_ %s" % (f, X, EVn))


def dom_pm_x(p, c, X, el):
    """( H -> dom ( 1st ` X ) e. ~P _om ) from ( H -> X e. EV )"""
    YX = "dom ( 1st ` %s )" % X
    e1 = comp_ss(p, c, X, el, 1)
    d1 = c.st("syl", [e1, p.st("dmss", [], "( ( 1st ` %s ) C_ %s -> %s C_ dom %s )" % (X, EV1, YX, EV1))], "%s C_ dom %s" % (YX, EV1))
    d2 = c.st("sstrd", [d1, c.st("a1i", [p.st("dmxpss", [], "dom %s C_ _om" % EV1)], "dom %s C_ _om" % EV1)], "%s C_ _om" % YX)
    ep = p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("elpw2g", [], "( _om e. _V -> ( %s e. ~P _om <-> %s C_ _om ) )" % (YX, YX))], "( %s e. ~P _om <-> %s C_ _om )" % (YX, YX))
    return c.st("mpbird", [d2, c.st("a1i", [ep], "( %s e. ~P _om <-> %s C_ _om )" % (YX, YX))], "%s e. ~P _om" % YX)


def un_ss(p, c, A_, B_, C_, la, lb):
    return c.st("sylib", [c.st("jca", [la, lb], "( %s C_ %s /\\ %s C_ %s )" % (A_, C_, B_, C_)), p.st("unss", [], "( ( %s C_ %s /\\ %s C_ %s ) <-> ( %s u. %s ) C_ %s )" % (A_, C_, B_, C_, A_, B_, C_))],
                "( %s u. %s ) C_ %s" % (A_, B_, C_))


def pr_parts(p, c, K):
    """( H -> EXCL ) facts of projection K's reduction entry, with K e. NF in the context"""
    pr = apply(p, c, "kclpr", tinst(k57q.KCLPR_H, {"K": K}), tsub(k57q.KCLPR, {"K": K}), {})
    X = (PRLk(K), PRRk(K), PRYk(K))
    ex = [c.st(r, [pr], k57q.EXCL(x)) for r, x in zip(("simp1d", "simp2d", "simp3d"), X)]
    return X, [c.st("simpld", [e], "%s e. KEx" % x) for e, x in zip(ex, X)], [c.st("simprd", [e], CLx(x)) for e, x in zip(ex, X)]


def ee_parts(p, c):
    ee = apply(p, c, "kclee", k57q.KCLEE_H, k57q.KCLEE, {})
    X = (EL, ER, EY)
    ex = [c.st(r, [ee], k57q.EXCL(x)) for r, x in zip(("simp1d", "simp2d", "simp3d"), X)]
    return X, [c.st("simpld", [e], "%s e. KEx" % x) for e, x in zip(ex, X)], [c.st("simprd", [e], CLx(x)) for e, x in zip(ex, X)]


def quad_ev2(p, c, X, xK):
    """( H -> <. L , <. X1 , <. X2 , X3 >. >. >. e. EV2 )"""
    a = opel(p, c, X[1], xK[1], X[2], xK[2], "KEx", "KEx")
    b = opel(p, c, X[0], xK[0], "<. %s , %s >." % (X[1], X[2]), a, "KEx", KK)
    return opel(p, c, "L", c.get("L e. _om"), "<. %s , <. %s , %s >. >." % X, b, "_om", KK3)


KEXTEVS_H = ("%s e. %s" % (EXT, EV), SF_H)


def gen_kextevs():
    p = P("kextevs", "4a's extension by a structure, extended by the projection constants and the eta and reduction entries, is an environment.")
    c = Ctx(p, KEXTEVS_H)
    g = c.get
    eE = g("%s e. %s" % (EXT, EV))
    e1, e2 = comp_ss(p, c, EXT, eE, 1), comp_ss(p, c, EXT, eE, 2)
    kpy = apply(p, c, "kpyex", k57s.KPYEX_H, k57s.KPYEX, {})
    PYB = lambda k: "( %s e. KEx /\\ %s )" % (PYJ(k), KPS(PYJ(k), NS))

    def ppc(c2):
        hN = c2.get("h' e. %s" % NF)
        nw = rsp_at(p, c2, "j", "h'", NF, lambda j: "( N ` %s ) e. _om" % j, c2.get("A. j e. %s ( N ` j ) e. _om" % NF), hN)
        py = rsp_at(p, c2, "c'", "h'", NF, PYB, up(p, kpy, k57s.KPYEX, [c.H, c2.H]), hN)
        pyK = c2.st("simpld", [py], "%s e. KEx" % PYJ("h'"))
        return opel(p, c2, "( N ` h' )", nw, "<. L , %s >." % PYJ("h'"), opel(p, c2, "L", c2.get("L e. _om"), PYJ("h'"), pyK, "_om", "KEx"), "_om", OK)
    ap = ral_intro(p, c, "k", "h'", NF, lambda k: "%s e. %s" % (PB(k), EV1), ppc)
    pcs = c.st("syl", [ap, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MPT1, MPT1))], "( A. k e. %s %s e. %s -> %s C_ %s )" % (NF, PB("k"), EV1, PCS, EV1))], "%s C_ %s" % (PCS, EV1))
    X, xK, _ = ee_parts(p, c)
    eta = quad_ev2(p, c, X, xK)
    sns = c.st("syl", [eta, p.st("snssi", [], "( %s e. %s -> { %s } C_ %s )" % (ETA, EV2, ETA, EV2))], "{ %s } C_ %s" % (ETA, EV2))

    def ppr(c2):
        Xk, xKk, _ = pr_parts(p, c2, "h'")
        return quad_ev2(p, c2, Xk, xKk)
    ar = ral_intro(p, c, "k", "h'", NF, lambda k: "%s e. %s" % (PRE(k), EV2), ppr)
    rns = c.st("syl", [ar, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MPT2, MPT2))], "( A. k e. %s %s e. %s -> %s C_ %s )" % (NF, PRE("k"), EV2, RAN2, EV2))], "%s C_ %s" % (RAN2, EV2))
    a1s = un_ss(p, c, "( 1st ` %s )" % EXT, PCS, EV1, e1, pcs)
    ents = un_ss(p, c, "{ %s }" % ETA, RAN2, EV2, sns, rns)
    b1s = un_ss(p, c, "( 2nd ` %s )" % EXT, ENTS, EV2, e2, ents)
    a1V, b1V, _, _ = exts_sets(p)
    pa = c.st("mpbird", [a1s, c.st("a1i", [p.st("elpw", [a1V], "( %s e. ~P %s <-> %s C_ %s )" % (A1S, EV1, A1S, EV1))], "( %s e. ~P %s <-> %s C_ %s )" % (A1S, EV1, A1S, EV1))], "%s e. ~P %s" % (A1S, EV1))
    pb = c.st("mpbird", [b1s, c.st("a1i", [p.st("elpw", [b1V], "( %s e. ~P %s <-> %s C_ %s )" % (B1S, EV2, B1S, EV2))], "( %s e. ~P %s <-> %s C_ %s )" % (B1S, EV2, B1S, EV2))], "%s e. ~P %s" % (B1S, EV2))
    c.st("syl2anc", [pa, pb, p.st("opelxpi", [], "( ( %s e. ~P %s /\\ %s e. ~P %s ) -> %s e. %s )" % (A1S, EV1, B1S, EV2, EXTS, EV))], "%s e. %s" % (EXTS, EV))
    p.done()


def ex_ran(p, c, ENT, RAN, MPT, BODY, var="k"):
    """( H -> E. h' e. NF ENT = BODY(h') ) from ( H -> ENT e. RAN ) , RAN = ran MPT , MPT = ( k e. NF |-> BODY(k) )"""
    el = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ENT), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPT, MPT))], "( %s e. _V -> ( %s e. %s <-> E. %s e. %s %s = %s ) )" % (ENT, ENT, RAN, var, NF, ENT, BODY(var)))],
              "( %s e. %s <-> E. %s e. %s %s = %s )" % (ENT, RAN, var, NF, ENT, BODY(var)))
    cv = p.st("cbvrexvw", [p.st("!cong", [], "( %s = h' -> ( %s = %s <-> %s = %s ) )" % (var, ENT, BODY(var), ENT, BODY("h'")))],
              "( E. %s e. %s %s = %s <-> E. h' e. %s %s = %s )" % (var, NF, ENT, BODY(var), NF, ENT, BODY("h'")))
    return c.st("sylib", [c.st("sylib", [c.get("%s e. %s" % (ENT, RAN)), el], "E. %s e. %s %s = %s" % (var, NF, ENT, BODY(var))), cv], "E. h' e. %s %s = %s" % (NF, ENT, BODY("h'")))


def by_cases_ran(p, cn, ENT, RAN, MPT, BODY, GL, prove):
    """( cn.H -> GL ) from ENT e. RAN in cn and prove(ce, chain) giving ( ce.H -> GL ) in ce = cn + h' e. NF + ENT = BODY(h')"""
    exr = ex_ran(p, cn, ENT, RAN, MPT, BODY)
    cm = Ctx(p, (cn.t, "h' e. %s" % NF))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENT, BODY("h'"))))
    gg = prove(ce, [cn.H, cm.H, ce.H])
    r = p.st("rexlimdva", [p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENT, BODY("h'"), GL))], "( %s -> ( E. h' e. %s %s = %s -> %s ) )" % (cn.H, NF, ENT, BODY("h'"), GL))
    return cn.st("mpd", [exr, r], GL)


KEXTCLS_H = (CLEp(EXT), SF_H)


def gen_kextcls():
    p = P("kextcls", "4a's extension by a structure with closed types, extended by the projection constants and the eta and reduction entries, has closed entries.")
    c = Ctx(p, KEXTCLS_H)
    g = c.get
    _, _, o1S, o2S = exts_sets(p)
    kpc = apply(p, c, "kclpy", k57q.KCLPY_H, k57q.KCLPY, {})
    X, _, xC = ee_parts(p, c)

    def rsp_chain(cc, lab, vs, vals, bodies, ins):
        cur = lab
        for (v, val, bd, il) in zip(vs, vals, bodies, ins):
            cur = rsp_at(p, cc, v, val, bd[0], bd[1], cur, il)
        return cur
    # the constants
    ENT = "<. d , <. e , f >. >."
    cq = Ctx(p, (c.t, ("d e. _om", "e e. _om", "f e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. ( 1st ` %s )" % (ENT, EXTS)))
    chi = [c.H, cq.H, ci.H]
    GL = CLx("f")
    ea = ci.st("eleqtrd", [ci.get("%s e. ( 1st ` %s )" % (ENT, EXTS)), ci.st("a1i", [o1S], "( 1st ` %s ) = %s" % (EXTS, A1S))], "%s e. %s" % (ENT, A1S))
    un = ci.st("sylib", [ea, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` %s ) \\/ %s e. %s ) )" % (ENT, A1S, ENT, EXT, ENT, PCS))], "( %s e. ( 1st ` %s ) \\/ %s e. %s )" % (ENT, EXT, ENT, PCS))
    co = Ctx(p, (ci.t, "%s e. ( 1st ` %s )" % (ENT, EXT)))
    cho = chi + [co.H]
    p1 = co.st("simpld", [up(p, g(CLEp(EXT)), CLEp(EXT), cho)], CLE1(EXT, "a'", "b'", "u'"))
    r = rsp_chain(co, p1, ["a'", "b'", "u'"], ["d", "e", "f"],
                  [("_om", lambda x: "A. b' e. _om A. u' e. KEx %s" % C1b(EXT, x, "b'", "u'")), ("_om", lambda x: "A. u' e. KEx %s" % C1b(EXT, "d", x, "u'")), ("KEx", lambda x: C1b(EXT, "d", "e", x))],
                  [co.get("d e. _om"), co.get("e e. _om"), co.get("f e. KEx")])
    gO = co.st("mpd", [co.get("%s e. ( 1st ` %s )" % (ENT, EXT)), r], GL)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT, PCS)))

    def pyc(ce, ch):
        eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT, PB("h'"))), ["d", "e", "f"], ["( N ` h' )", "L", PYJ("h'")])
        cl = rsp_at(p, ce, "k", "h'", NF, lambda k: CLx(PYJ(k)), up(p, kpc, k57q.KCLPY, [c.H] + chi[1:] + ch), ce.get("h' e. %s" % NF))
        return K20.subst_goal(p, ce, cl, CLx, ["f"], [PYJ("h'")], [eqs[2]])
    gN = by_cases_ran(p, cn, ENT, PCS, MPT1, PB, GL, pyc)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (ci.H, ENT, EXT, GL)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT, PCS, GL)), un], GL)
    c1 = p.st("ralrimivvva", [p.st("ex", [gI], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (cq.H, ENT, EXTS, GL))], "( %s -> %s )" % (c.H, CLE1(EXTS)))
    # the definitional equalities
    ENT2 = "<. e , <. f , <. s , v >. >. >."
    cq3 = Ctx(p, (c.t, ("e e. _om", "f e. KEx", "s e. KEx")))
    cq = Ctx(p, (cq3.t, "v e. KEx"))
    ci = Ctx(p, (cq.t, "%s e. ( 2nd ` %s )" % (ENT2, EXTS)))
    chi = [c.H, cq3.H, cq.H, ci.H]
    G3c = lambda f, s_, v: "( %s /\\ %s /\\ %s )" % (CLx(f), CLx(s_), CLx(v))
    GL2 = G3c("f", "s", "v")
    eb = ci.st("eleqtrd", [ci.get("%s e. ( 2nd ` %s )" % (ENT2, EXTS)), ci.st("a1i", [o2S], "( 2nd ` %s ) = %s" % (EXTS, B1S))], "%s e. %s" % (ENT2, B1S))
    un = ci.st("sylib", [eb, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` %s ) \\/ %s e. %s ) )" % (ENT2, B1S, ENT2, EXT, ENT2, ENTS))], "( %s e. ( 2nd ` %s ) \\/ %s e. %s )" % (ENT2, EXT, ENT2, ENTS))
    co = Ctx(p, (ci.t, "%s e. ( 2nd ` %s )" % (ENT2, EXT)))
    cho = chi + [co.H]
    p2 = co.st("simprd", [up(p, g(CLEp(EXT)), CLEp(EXT), cho)], CLE2(EXT, "b'", "u'", "w'", "y'"))
    r = rsp_chain(co, p2, ["b'", "u'", "w'", "y'"], ["e", "f", "s", "v"],
                  [("_om", lambda x: "A. u' e. KEx A. w' e. KEx A. y' e. KEx %s" % C2b(EXT, x, "u'", "w'", "y'")), ("KEx", lambda x: "A. w' e. KEx A. y' e. KEx %s" % C2b(EXT, "e", x, "w'", "y'")),
                   ("KEx", lambda x: "A. y' e. KEx %s" % C2b(EXT, "e", "f", x, "y'")), ("KEx", lambda x: C2b(EXT, "e", "f", "s", x))],
                  [co.get("e e. _om"), co.get("f e. KEx"), co.get("s e. KEx"), co.get("v e. KEx")])
    gO = co.st("mpd", [co.get("%s e. ( 2nd ` %s )" % (ENT2, EXT)), r], GL2)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT2, ENTS)))
    chn = chi + [cn.H]
    un2 = cn.st("sylib", [cn.get("%s e. %s" % (ENT2, ENTS)), p.st("elun", [], "( %s e. %s <-> ( %s e. { %s } \\/ %s e. %s ) )" % (ENT2, ENTS, ENT2, ETA, ENT2, RAN2))],
                "( %s e. { %s } \\/ %s e. %s )" % (ENT2, ETA, ENT2, RAN2))
    cs = Ctx(p, (cn.t, "%s e. { %s }" % (ENT2, ETA)))
    sn = cs.st("sylib", [cs.get("%s e. { %s }" % (ENT2, ETA)), p.st("elsn", [p.st("opex", [], "%s e. _V" % ENT2)], "( %s e. { %s } <-> %s = %s )" % (ENT2, ETA, ENT2, ETA))], "%s = %s" % (ENT2, ETA))
    eqs = K20.ent_eq(p, cs, sn, ["e", "f", "s", "v"], ["L"] + list(X))
    chs = chn + [cs.H]
    h3 = cs.st("3jca", [up(p, l, CLx(x), chs) for l, x in zip(xC, X)], G3c(*X))
    gS = K20.subst_goal(p, cs, h3, G3c, ["f", "s", "v"], list(X), eqs[1:])
    cr = Ctx(p, (cn.t, "%s e. %s" % (ENT2, RAN2)))

    def prc(ce, ch):
        Xk, _, xCk = pr_parts(p, ce, "h'")
        eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT2, PRE("h'"))), ["e", "f", "s", "v"], ["L"] + list(Xk))
        h3 = ce.st("3jca", xCk, G3c(*Xk))
        return K20.subst_goal(p, ce, h3, G3c, ["f", "s", "v"], list(Xk), eqs[1:])
    gR = by_cases_ran(p, cr, ENT2, RAN2, MPT2, PRE, GL2, prc)
    gN = cn.st("mpjaod", [p.st("ex", [gS], "( %s -> ( %s e. { %s } -> %s ) )" % (cn.H, ENT2, ETA, GL2)), p.st("ex", [gR], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT2, RAN2, GL2)), un2], GL2)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 2nd ` %s ) -> %s ) )" % (ci.H, ENT2, EXT, GL2)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT2, ENTS, GL2)), un], GL2)
    BODY2 = "( %s e. ( 2nd ` %s ) -> %s )" % (ENT2, EXTS, GL2)
    r1 = p.st("ralrimiva", [p.st("ex", [gI], "( %s -> %s )" % (cq.H, BODY2))], "( %s -> A. v e. KEx %s )" % (cq3.H, BODY2))
    c2 = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, CLE2(EXTS)))
    c.st("jca", [c1, c2], CLEf(EXTS))
    p.done()


def in1st(p, c, o1, ent, xl):
    """( H -> ent e. ( 1st ` EXT ) ) from ( H -> ent e. XI1 )"""
    a = c.st("syl", [xl, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, XI1, ent, A1))], "%s e. %s" % (ent, A1))
    return c.st("eleqtrrd", [a, c.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXT, A1))], "%s e. ( 1st ` %s )" % (ent, EXT))


def rn1_at(p, c, v, vl):
    """( H -> EJ(v) e. XI1 ) from ( H -> v e. Mm )"""
    ent = EJ(v)
    er = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ent), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (RN1[4:], RN1[4:]))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ent, ent, RN1, Mm, ent, EJ("j")))],
               "( %s e. %s <-> E. j e. %s %s = %s )" % (ent, RN1, Mm, ent, EJ("j")))
    ex = c.st("sylancl", [vl, p.st("eqid", [], "%s = %s" % (ent, ent)), p.st("rspcev", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (v, ent, EJ("j"), ent, ent))],
                                                                       "( ( %s e. %s /\\ %s = %s ) -> E. j e. %s %s = %s )" % (v, Mm, ent, ent, Mm, ent, EJ("j")))],
              "E. j e. %s %s = %s" % (Mm, ent, EJ("j")))
    rn = c.st("mpbird", [ex, c.st("a1i", [er], "( %s e. %s <-> E. j e. %s %s = %s )" % (ent, RN1, Mm, ent, EJ("j")))], "%s e. %s" % (ent, RN1))
    return c.st("syl", [rn, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, RN1, ent, XI1))], "%s e. %s" % (ent, XI1))


def rsp_same(p, c, lab, x, dom, body, inl):
    """( H -> body ) from ( H -> A. x e. dom body ) and ( H -> x e. dom )"""
    return c.st("mpd", [inl, c.st("syl", [lab, p.st("rsp", [], "( A. %s e. %s %s -> ( %s e. %s -> %s ) )" % (x, dom, body, x, dom, body))], "( %s e. %s -> %s )" % (x, dom, body))], body)


KSCPS_H = (("%s e. KScp" % EXT, "%s e. %s" % (EXTS, EV), "%s = 1o" % Mm), SF_H)
EV_ = "e'"


def gen_kscps():
    p = P("kscps", "4a's extension by a structure, extended by the projection constants and the eta and reduction entries, is scoped when 4a's extension is.")
    c = Ctx(p, KSCPS_H)
    g = c.get
    a1V, b1V, o1S, o2S = exts_sets(p)
    o1 = ext_o1(p)
    ysP = dom_pm_x(p, c, EXTS, g("%s e. %s" % (EXTS, EV)))
    e1S = p.st("sseqtrri", [p.st("ssun1", [], "( 1st ` %s ) C_ %s" % (EXT, A1S)), o1S], "( 1st ` %s ) C_ ( 1st ` %s )" % (EXT, EXTS))
    dmS = p.st("ax-mp", [e1S, p.st("dmss", [], "( ( 1st ` %s ) C_ ( 1st ` %s ) -> %s C_ %s )" % (EXT, EXTS, DM1, YS))], "%s C_ %s" % (DM1, YS))
    dmSc = c.st("a1i", [dmS], "%s C_ %s" % (DM1, YS))
    inv = c.st("syl", [g("%s e. KScp" % EXT), p.st("kscpi", [], "( %s e. KScp -> ( %s /\\ %s ) )" % (EXT, INV1(EXT), INV2(EXT)))], "( %s /\\ %s )" % (INV1(EXT), INV2(EXT)))
    inv1, inv2 = c.st("simpld", [inv], INV1(EXT)), c.st("simprd", [inv], INV2(EXT))
    sP, sF, sI, sA, cK = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("%s e. _om" % Is), g("%s e. KEx" % As), g("%s e. KEx" % C0)
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)
    mono = lambda cc, X, lab, ch: cc.st("syl2anc", [up(p, dmSc, "%s C_ %s" % (DM1, YS), ch), lab, p.st("knmmono", [], "( ( %s C_ %s /\\ %s ) -> %s )" % (DM1, YS, SCN(EXT, X), SCN(EXTS, X)))], SCN(EXTS, X))
    # the parameters' and the constructor's types are scoped in the new environment
    z1 = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), g("%s = 1o" % Mm)], "(/) e. %s" % Mm)
    E1 = "<. %s , <. L , %s >. >." % (Is, As)
    p1 = c.st("a1i", [p.st("ax-mp", [p.st("prid1", [p.st("opex", [], "%s e. _V" % E1)], "%s e. %s" % (E1, PR)), p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (E1, PR, E1, XI1))], "%s e. %s" % (E1, XI1))],
              "%s e. %s" % (E1, XI1))
    k0x = rn1_at(p, c, "(/)", z1)
    assert EJ("(/)") == "<. %s , <. L , %s >. >." % (K0, C0)

    def scn_old(n, nl, X, Xl, inl):
        b1 = lambda x: "A. q e. _om A. r e. KEx ( <. %s , <. q , r >. >. e. ( 1st ` %s ) -> %s )" % (x, EXT, SCN(EXT, "r"))
        b2 = lambda x: "A. r e. KEx ( <. %s , <. %s , r >. >. e. ( 1st ` %s ) -> %s )" % (n, x, EXT, SCN(EXT, "r"))
        b3 = lambda x: "( <. %s , <. L , %s >. >. e. ( 1st ` %s ) -> %s )" % (n, x, EXT, SCN(EXT, x))
        assert INV1(EXT) == "A. p e. _om %s" % b1("p")
        r1 = rsp_at(p, c, "p", n, "_om", b1, inv1, nl)
        r2 = rsp_at(p, c, "q", "L", "_om", b2, r1, g("L e. _om"))
        r3 = rsp_at(p, c, "r", X, "KEx", b3, r2, Xl)
        s = c.st("mpd", [inl, r3], SCN(EXT, X))
        m = mono(c, X, s, [c.H])
        H = "( ( %s e. ~P _om /\\ %s e. KEx ) /\\ %s )" % (YS, X, SCN(EXTS, X))
        return c.st("syl", [c.st("jca", [c.st("jca", [ysP, Xl], "( %s e. ~P _om /\\ %s e. KEx )" % (YS, X)), m], H), p.st("knmdom", [], "( %s -> %s )" % (H, NM(X, YS)))], NM(X, YS))
    nmA = scn_old(Is, sI, As, sA, in1st(p, c, o1, E1, p1))
    k0K = g("%s e. _om" % K0)
    nmC = scn_old(K0, k0K, C0, cK, in1st(p, c, o1, EJ("(/)"), k0x))
    iD = c.st("sseldd", [dmSc, in_dm1(p, c, o1, Is, c.st("a1i", [p.st("fvex", [], "%s e. _V" % Is)], "%s e. _V" % Is), "<. L , %s >." % As, p1)], "%s e. %s" % (Is, YS))
    kD = c.st("sseldd", [dmSc, in_dm1(p, c, o1, K0, c.st("a1i", [p.st("fvex", [], "%s e. _V" % K0)], "%s e. _V" % K0), "<. L , %s >." % C0, k0x)], "%s e. %s" % (K0, YS))
    # a name for the declared names
    c4 = Ctx(p, (c.t, "%s = %s" % (EV_, YS)))
    ch4 = [c.H, c4.H]
    L4 = lambda lab, st: up(p, lab, st, ch4)
    eqe = c4.get("%s = %s" % (EV_, YS))
    eqr = c4.st("eqcomd", [eqe], "%s = %s" % (YS, EV_))
    toE = lambda lab, st: rw(p, c4, L4(lab, st), st, eqr, YS, EV_)
    fromE = lambda cc, lab, st, ch: rw(p, cc, lab, st, up(p, eqe, "%s = %s" % (EV_, YS), ch), EV_, YS)
    yE, yEt = toE(ysP, "%s e. ~P _om" % YS)
    nmAE, nmAEt = toE(nmA, NM(As, YS))
    nmCE, nmCEt = toE(nmC, NM(C0, YS))
    iE = c4.st("eleqtrrd", [L4(iD, "%s e. %s" % (Is, YS)), eqe], "%s e. %s" % (Is, EV_))
    kE = c4.st("eleqtrrd", [L4(kD, "%s e. %s" % (K0, YS)), eqe], "%s e. %s" % (K0, EV_))
    tA = knmtel_at(p, c4, As, L4(sA, "%s e. KEx" % As), Pp, L4(sP, "%s e. _om" % Pp), c4.get(KPS(As, Pp)), EV_, yE)
    NDA = "A. o e. %s %s" % (Pp, NMD(As, EV_, "o"))
    nda = c4.st("simpld", [c4.st("mpbid", [nmAE, tA], NTELR(As, EV_, Pp))], NDA)
    tC = knmtel_at(p, c4, C0, L4(cK, "%s e. KEx" % C0), NPF, L4(pn, "%s e. _om" % NPF), c4.get(KPS(C0, NPF)), EV_, yE)
    NDC = "A. o e. %s %s" % (NPF, NMD(C0, EV_, "o"))
    ndc = c4.st("simpld", [c4.st("mpbid", [nmCE, tC], NTELR(C0, EV_, NPF))], NDC)
    MY = {"Y": EV_}
    assert tsub(k57r.NMDA, MY) == NDA and tsub(k57r.NMDC, MY) == NDC

    def pnj(c5):
        hN = c5.get("h' e. %s" % NF)
        ent = PB("h'")
        er = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ent), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPT1, MPT1))], "( %s e. _V -> ( %s e. %s <-> E. k e. %s %s = %s ) )" % (ent, ent, PCS, NF, ent, PB("k")))],
                   "( %s e. %s <-> E. k e. %s %s = %s )" % (ent, PCS, NF, ent, PB("k")))
        ex = c5.st("sylancl", [hN, p.st("eqid", [], "%s = %s" % (ent, ent)), p.st("rspcev", [p.st("!cong", [], "( k = h' -> ( %s = %s <-> %s = %s ) )" % (ent, PB("k"), ent, ent))],
                                                                            "( ( h' e. %s /\\ %s = %s ) -> E. k e. %s %s = %s )" % (NF, ent, ent, NF, ent, PB("k")))], "E. k e. %s %s = %s" % (NF, ent, PB("k")))
        rn = c5.st("mpbird", [ex, c5.st("a1i", [er], "( %s e. %s <-> E. k e. %s %s = %s )" % (ent, PCS, NF, ent, PB("k")))], "%s e. %s" % (ent, PCS))
        a = c5.st("syl", [rn, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, PCS, ent, A1S))], "%s e. %s" % (ent, A1S))
        b = c5.st("eleqtrrd", [a, c5.st("a1i", [o1S], "( 1st ` %s ) = %s" % (EXTS, A1S))], "%s e. ( 1st ` %s )" % (ent, EXTS))
        rest = "<. L , %s >." % PYJ("h'")
        im = c5.st("opeldmd", [c5.st("a1i", [p.st("fvex", [], "( N ` h' ) e. _V")], "( N ` h' ) e. _V"), c5.st("a1i", [p.st("opex", [], "%s e. _V" % rest)], "%s e. _V" % rest)],
                   "( %s e. ( 1st ` %s ) -> ( N ` h' ) e. %s )" % (ent, EXTS, YS))
        d = c5.st("mpd", [b, im], "( N ` h' ) e. %s" % YS)
        return c5.st("eleqtrrd", [d, up(p, eqe, "%s = %s" % (EV_, YS), [c4.H, c5.H])], "( N ` h' ) e. %s" % EV_)
    NJE = "A. j e. %s ( N ` j ) e. %s" % (NF, EV_)
    nje = ral_intro(p, c4, "j", "h'", NF, lambda j: "( N ` %s ) e. %s" % (j, EV_), pnj)
    FE = {"%s e. ~P _om" % EV_: yE, NDA: nda, NDC: ndc, NM(C0, EV_): nmCE, "%s e. %s" % (Is, EV_): iE, "%s e. %s" % (K0, EV_): kE, NJE: nje}
    KPE = tsub(k57r.KNMPY, MY)
    kpe = apply(p, c4, "knmpy", tinst(k57r.KNMPY_H, MY), KPE, FE)
    KEE = tsub(k57r.KNMEE, MY)
    kee = apply(p, c4, "knmee", tinst(k57r.KNMEE_H, MY), KEE, FE)
    X = (EL, ER, EY)
    neeE = [c4.st(r, [kee], NM(x, EV_)) for r, x in zip(("simp1d", "simp2d", "simp3d"), X)]

    def scn_new(cc, lab, x, ch):
        """( cc.H -> SCN(EXTS, x) ) from ( cc.H -> NM(x, e') )"""
        n, nt = fromE(cc, lab, NM(x, EV_), ch)
        assert nt == NM(x, YS)
        return cc.st("syl2anc", [up(p, ysP, "%s e. ~P _om" % YS, [c.H] + ch), n, p.st("knmdomr", [], "( ( %s e. ~P _om /\\ %s ) -> %s )" % (YS, NM(x, YS), SCN(EXTS, x)))], SCN(EXTS, x))
    # the constant entries
    ENT = "<. p , <. q , r >. >."
    cq = Ctx(p, (c4.t, ("p e. _om", "q e. _om", "r e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. ( 1st ` %s )" % (ENT, EXTS)))
    chi = [c4.H, cq.H, ci.H]
    GL = SCN(EXTS, "r")
    ea = ci.st("eleqtrd", [ci.get("%s e. ( 1st ` %s )" % (ENT, EXTS)), ci.st("a1i", [o1S], "( 1st ` %s ) = %s" % (EXTS, A1S))], "%s e. %s" % (ENT, A1S))
    un = ci.st("sylib", [ea, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` %s ) \\/ %s e. %s ) )" % (ENT, A1S, ENT, EXT, ENT, PCS))], "( %s e. ( 1st ` %s ) \\/ %s e. %s )" % (ENT, EXT, ENT, PCS))
    co = Ctx(p, (ci.t, "%s e. ( 1st ` %s )" % (ENT, EXT)))
    cho = [c.H] + chi + [co.H]
    B1 = "A. q e. _om A. r e. KEx ( %s e. ( 1st ` %s ) -> %s )" % (ENT, EXT, SCN(EXT, "r"))
    B2 = "A. r e. KEx ( %s e. ( 1st ` %s ) -> %s )" % (ENT, EXT, SCN(EXT, "r"))
    B3 = "( %s e. ( 1st ` %s ) -> %s )" % (ENT, EXT, SCN(EXT, "r"))
    r1 = rsp_same(p, co, up(p, inv1, INV1(EXT), cho), "p", "_om", B1, co.get("p e. _om"))
    r2 = rsp_same(p, co, r1, "q", "_om", B2, co.get("q e. _om"))
    r3 = rsp_same(p, co, r2, "r", "KEx", B3, co.get("r e. KEx"))
    so = co.st("mpd", [co.get("%s e. ( 1st ` %s )" % (ENT, EXT)), r3], SCN(EXT, "r"))
    gO = mono(co, "r", so, cho)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT, PCS)))

    def pyn(ce, ch):
        chA = chi + ch
        eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT, PB("h'"))), ["p", "q", "r"], ["( N ` h' )", "L", PYJ("h'")])
        nm = rsp_at(p, ce, "k", "h'", NF, lambda k: NM(PYJ(k), EV_), up(p, kpe, KPE, chA), ce.get("h' e. %s" % NF))
        sc = scn_new(ce, nm, PYJ("h'"), chA)
        return K20.subst_goal(p, ce, sc, lambda x: SCN(EXTS, x), ["r"], [PYJ("h'")], [eqs[2]])
    gN = by_cases_ran(p, cn, ENT, PCS, MPT1, PB, GL, pyn)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (ci.H, ENT, EXT, GL)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT, PCS, GL)), un], GL)
    in1 = p.st("ralrimivvva", [p.st("ex", [gI], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (cq.H, ENT, EXTS, GL))], "( %s -> %s )" % (c4.H, INV1(EXTS)))
    # the definitional equalities
    ENT2 = "<. q , <. a , <. b , r >. >. >."
    cq3 = Ctx(p, (c4.t, ("q e. _om", "a e. KEx", "b e. KEx")))
    cq = Ctx(p, (cq3.t, "r e. KEx"))
    ci = Ctx(p, (cq.t, "%s e. ( 2nd ` %s )" % (ENT2, EXTS)))
    chi = [c4.H, cq3.H, cq.H, ci.H]
    GL2 = G3(EXTS, "a", "b", "r")
    eb = ci.st("eleqtrd", [ci.get("%s e. ( 2nd ` %s )" % (ENT2, EXTS)), ci.st("a1i", [o2S], "( 2nd ` %s ) = %s" % (EXTS, B1S))], "%s e. %s" % (ENT2, B1S))
    un = ci.st("sylib", [eb, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` %s ) \\/ %s e. %s ) )" % (ENT2, B1S, ENT2, EXT, ENT2, ENTS))], "( %s e. ( 2nd ` %s ) \\/ %s e. %s )" % (ENT2, EXT, ENT2, ENTS))
    co = Ctx(p, (ci.t, "%s e. ( 2nd ` %s )" % (ENT2, EXT)))
    cho = [c.H] + chi + [co.H]
    G3E = G3(EXT, "a", "b", "r")
    D1_ = "A. a e. KEx A. b e. KEx A. r e. KEx ( %s e. ( 2nd ` %s ) -> %s )" % (ENT2, EXT, G3E)
    D2_ = "A. b e. KEx A. r e. KEx ( %s e. ( 2nd ` %s ) -> %s )" % (ENT2, EXT, G3E)
    D3_ = "A. r e. KEx ( %s e. ( 2nd ` %s ) -> %s )" % (ENT2, EXT, G3E)
    D4_ = "( %s e. ( 2nd ` %s ) -> %s )" % (ENT2, EXT, G3E)
    assert INV2(EXT) == "A. q e. _om %s" % D1_
    s1 = rsp_same(p, co, up(p, inv2, INV2(EXT), cho), "q", "_om", D1_, co.get("q e. _om"))
    s2 = rsp_same(p, co, s1, "a", "KEx", D2_, co.get("a e. KEx"))
    s3 = rsp_same(p, co, s2, "b", "KEx", D3_, co.get("b e. KEx"))
    s4 = rsp_same(p, co, s3, "r", "KEx", D4_, co.get("r e. KEx"))
    g3o = co.st("mpd", [co.get("%s e. ( 2nd ` %s )" % (ENT2, EXT)), s4], G3E)
    parts = [mono(co, x, co.st(r, [g3o], SCN(EXT, x)), cho) for r, x in zip(("simp1d", "simp2d", "simp3d"), ("a", "b", "r"))]
    gO = co.st("3jca", parts, GL2)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT2, ENTS)))
    chn = chi + [cn.H]
    un2 = cn.st("sylib", [cn.get("%s e. %s" % (ENT2, ENTS)), p.st("elun", [], "( %s e. %s <-> ( %s e. { %s } \\/ %s e. %s ) )" % (ENT2, ENTS, ENT2, ETA, ENT2, RAN2))],
                "( %s e. { %s } \\/ %s e. %s )" % (ENT2, ETA, ENT2, RAN2))
    cs = Ctx(p, (cn.t, "%s e. { %s }" % (ENT2, ETA)))
    chs = chn + [cs.H]
    sn = cs.st("sylib", [cs.get("%s e. { %s }" % (ENT2, ETA)), p.st("elsn", [p.st("opex", [], "%s e. _V" % ENT2)], "( %s e. { %s } <-> %s = %s )" % (ENT2, ETA, ENT2, ETA))], "%s = %s" % (ENT2, ETA))
    eqs = K20.ent_eq(p, cs, sn, ["q", "a", "b", "r"], ["L"] + list(X))
    G3S = lambda a_, b_, r_: G3(EXTS, a_, b_, r_)
    h3 = cs.st("3jca", [scn_new(cs, up(p, l, NM(x, EV_), chs), x, chs) for l, x in zip(neeE, X)], G3S(*X))
    gS = K20.subst_goal(p, cs, h3, G3S, ["a", "b", "r"], list(X), eqs[1:])
    cr = Ctx(p, (cn.t, "%s e. %s" % (ENT2, RAN2)))

    def prn(ce, ch):
        chA = chi + ch
        MK = {"Y": EV_, "K": "h'"}
        fe = {k_: up(p, v_, k_, chA) for k_, v_ in FE.items()}
        kpr = apply(p, ce, "knmpr", tinst(k57r.KNMPR_H, MK), tsub(k57r.KNMPR, MK), fe)
        Xk = (PRLk("h'"), PRRk("h'"), PRYk("h'"))
        eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT2, PRE("h'"))), ["q", "a", "b", "r"], ["L"] + list(Xk))
        h3 = ce.st("3jca", [scn_new(ce, ce.st(r, [kpr], NM(x, EV_)), x, chA) for r, x in zip(("simp1d", "simp2d", "simp3d"), Xk)], G3S(*Xk))
        return K20.subst_goal(p, ce, h3, G3S, ["a", "b", "r"], list(Xk), eqs[1:])
    gR = by_cases_ran(p, cr, ENT2, RAN2, MPT2, PRE, GL2, prn)
    gN = cn.st("mpjaod", [p.st("ex", [gS], "( %s -> ( %s e. { %s } -> %s ) )" % (cn.H, ENT2, ETA, GL2)), p.st("ex", [gR], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT2, RAN2, GL2)), un2], GL2)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 2nd ` %s ) -> %s ) )" % (ci.H, ENT2, EXT, GL2)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT2, ENTS, GL2)), un], GL2)
    BODY2 = "( %s e. ( 2nd ` %s ) -> %s )" % (ENT2, EXTS, GL2)
    r1 = p.st("ralrimiva", [p.st("ex", [gI], "( %s -> %s )" % (cq.H, BODY2))], "( %s -> A. r e. KEx %s )" % (cq3.H, BODY2))
    in2 = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c4.H, INV2(EXTS)))
    sc = c4.st("syl2anc", [c4.st("a1i", [p.st("opex", [], "%s e. _V" % EXTS)], "%s e. _V" % EXTS), c4.st("jca", [in1, in2], "( %s /\\ %s )" % (INV1(EXTS), INV2(EXTS))),
                           p.st("kscpii", [], "( ( %s e. _V /\\ ( %s /\\ %s ) ) -> %s e. KScp )" % (EXTS, INV1(EXTS), INV2(EXTS), EXTS))], "%s e. KScp" % EXTS)
    i4 = p.st("ex", [sc], "( %s -> ( %s = %s -> %s e. KScp ) )" % (c.H, EV_, YS, EXTS))
    x4 = p.st("exlimdv", [i4], "( %s -> ( E. %s %s = %s -> %s e. KScp ) )" % (c.H, EV_, EV_, YS, EXTS))
    isx = p.st("isseti", [p.st("dmex", [p.st("fvex", [], "( 1st ` %s ) e. _V" % EXTS)], "%s e. _V" % YS)], "E. %s %s = %s" % (EV_, EV_, YS))
    c.st("mpi", [isx, x4], "%s e. KScp" % EXTS)
    p.done()


if __name__ == "__main__":
    gen_kextevs()
    gen_kextcls()
    gen_kscps()
    open("k57v.msrc", "w").write("\n".join(kh.L) + "\n")
