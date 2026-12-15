#!/usr/bin/env python3
"""Step 4b (k37, the environments with declarations with recursive fields,
first part): the admissibility conditions of such a declaration ( ADMR :
k36's leaves without the model and the scoping of the environment and
without the four that k35a derives from the others), and
the environment extended by such a declaration is an environment
( kextevr ) whose entries are closed ( kextclr ).  Writes k37a.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tsub, tinst, leaves
from k16b import GC, GCo, Cs, Fs, Ks, Bs, Pp, Qq, Mm, As, Is
from k30o import grp
from k30y import pick
import k13b as K13B
import k20c as K20
import k20d as K20D
import k20e as K20E
import k22a as A
import k27f
import k30y
import k30z
import k31a
import k33a
import k35a
import k36a
import k36b
del kh.L[:]

EV, EV1, EV2 = A.EV, A.EV1, A.EV2
YE = k36a.YE
EXTR, XI1R, XI2R, KRTR = k33a.EXTR, k33a.XI1R, k33a.XI2R, k33a.KRTR
RLj, RHj, RYj = k33a.RLj, k33a.RHj, k33a.RYj
Z0, Z3 = K20D.Z0, K20E.Z3
# the leaves that kmkall and krtgx derive from the others (the induction hypotheses and minor premises
# are expressions, the recursor type is an expression with NR binders) are left out
DERIVED = [k35a.MKALL, k35a.GGM, "%s e. KEx" % k35a.RTG2, KPS(k35a.RTG2, k35a.NR)]
assert all(tsub(x, {"Y": YE}) == x for x in DERIVED)
ADMR_L = [l for l in k36b.KADM_L[2:] if l != "%s e. ~P _om" % YE and l not in DERIVED]
assert len(ADMR_L) == len(k36b.KADM_L) - 7
ADMR_t = grp(ADMR_L)
ADMR = tstr(ADMR_t)
A1R = "( ( 1st ` E ) u. %s )" % XI1R
B1R = "( ( 2nd ` E ) u. %s )" % XI2R
PRR = "{ <. %s , <. L , %s >. >. , <. R , <. M , %s >. >. }" % (Is, As, KRTR)
MPJ1 = "( j e. %s |-> <. %s , <. L , %s >. >. )" % (Mm, Ks("j"), Cs("j"))
RN1 = "ran %s" % MPJ1
assert XI1R == "( %s u. %s )" % (PRR, RN1)
MPJ2 = "( j e. %s |-> <. M , <. %s , <. %s , %s >. >. >. )" % (Mm, RLj("j"), RHj("j"), RYj("j"))
assert XI2R == "ran %s" % MPJ2
assert EXTR == "<. %s , %s >." % (A1R, B1R)
ZS = {"S": Z0, "T": Z3, "Y": YE}
ZF = ["%s e. %s" % (Z0, D1), "%s e. %s" % (Z3, D3)]
JX = "q'"
_SB = dict(ZS)
_SB["J"] = JX
HRT = [tinst(k30y.KCLRTR_H, ZS), tinst(k27f.HDG_t, {"G": k30y.MNRF, "S": Z0, "T": Z3}), tinst(k30z.KCLRL_H, _SB), tinst(k31a.KCLRHR_H, _SB), tinst(k30z.KCLRH_H, _SB)]
NEEDED = set(l for H in HRT for l in leaves(H)) | {CL(As, "(/)"), K20.CLH[1], "D e. _V", GC, "R e. _om", "%s e. _om" % Is, "%s e. KEx" % As}
NEEDED -= set(ZF) | {"%s e. %s" % (JX, Mm), tsub(k30y.TBg(k27f.GG), ZS)}
assert NEEDED <= set(ADMR_L), [l[:80] for l in NEEDED - set(ADMR_L)]
CLR_L = [l for l in ADMR_L if l in NEEDED]
CLR_t = grp(CLR_L)
for _l in CLR_L:
    assert not set(_l.split()) & {"d", "e", "f", "s", "v"}, _l[:80]
KEXTEVR_H = (("E e. %s" % EV, "L e. _om", "M e. _om"), CLR_t)
KEXTCLR_H = (A.CLEp("E"), CLR_t)


def zfs(p, c):
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    z3 = c.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3))
    return {ZF[0]: z0, ZF[1]: z3}


def rtr_kc(p, c, zf):
    """( c.H -> KRtr D e. KEx ) and ( c.H -> KRtr D is closed ) through kclrtr , krtgsh , krtrg"""
    cr = kasm.apply(p, c, "kclrtr", tinst(k30y.KCLRTR_H, ZS), tsub(k30y.KCLRTR_C, ZS), zf)
    GGs = tsub(k30y.TBg(k27f.GG), ZS)
    assert tsub(k30y.KCLRTR_C, ZS) == "( %s /\\ %s )" % (GGs, CL(k30y.RTG2, "(/)"))
    gg = c.st("simpld", [cr], GGs)
    cg = c.st("simprd", [cr], CL(k30y.RTG2, "(/)"))
    f = dict(zf)
    f[GGs] = gg
    kr2 = kasm.apply(p, c, "krtgsh", tinst(k27f.HDG_t, {"G": k30y.MNRF, "S": Z0, "T": Z3}), tsub(k30y.TBg(k27f.KRTGSH_C), {"S": Z0, "T": Z3}), f)
    r1 = c.st("simp1d", [kr2], "( %s e. KEx /\\ %s )" % (k30y.RTG2, KPS(k30y.RTG2, k27f.NR)))
    rK = c.st("simpld", [r1], "%s e. KEx" % k30y.RTG2)
    kr = c.st("syl", [c.get("D e. _V"), p.st("krtrg", [], "( D e. _V -> %s = %s )" % (KRTR, k30y.RTG2))], "%s = %s" % (KRTR, k30y.RTG2))
    rtK = c.st("eqeltrd", [kr, rK], "%s e. KEx" % KRTR)
    clR, st = K13B.rw(p, c, cg, CL(k30y.RTG2, "(/)"), c.st("eqcomd", [kr], "%s = %s" % (k30y.RTG2, KRTR)), k30y.RTG2, KRTR)
    assert st == CL(KRTR, "(/)")
    return rtK, clR


def rule_kc(p, c, chain, zf, CV):
    """the three rule terms of constructor CV are closed expressions: [( RL e. KEx /\\ CL ), ( RH ... ), ( RY ... )]"""
    sb = dict(ZS)
    sb["J"] = CV
    f = {k_: K13B.up(p, v_, k_, chain) for k_, v_ in zf.items()}
    out = []
    for lem, H, X in (("kclrlr", k30z.KCLRL_H, RLj(CV)), ("kclrhr", k31a.KCLRHR_H, RHj(CV)), ("kclryr", k30z.KCLRH_H, RYj(CV))):
        out.append(kasm.apply(p, c, lem, tinst(H, sb), "( %s e. KEx /\\ %s )" % (X, CL(X, "(/)")), f))
    return out


def ext_setsr(p):
    mV = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) e. _V")], "%s e. _V" % Mm)
    x1V = p.st("unex", [p.st("prex", [], "%s e. _V" % PRR), p.st("rnex", [p.st("mptex", [mV], "%s e. _V" % MPJ1)], "%s e. _V" % RN1)], "%s e. _V" % XI1R)
    mV2 = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) e. _V")], "%s e. _V" % Mm)
    x2V = p.st("rnex", [p.st("mptex", [mV2], "%s e. _V" % MPJ2)], "%s e. _V" % XI2R)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1R)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` E ) e. _V"), x2V], "%s e. _V" % B1R)
    return a1V, b1V


def gen_kextevr():
    p = P("kextevr", "An environment extended by a declaration with recursive fields with closed types is an environment.")
    c = Ctx(p, KEXTEVR_H)
    g = c.get
    eE, lO, mO, sR = g("E e. %s" % EV), g("L e. _om"), g("M e. _om"), g("R e. _om")
    e1 = c.st("syl", [c.st("syl", [eE, p.st("xp1st", [], "( E e. %s -> ( 1st ` E ) e. ~P %s )" % (EV, EV1))], "( 1st ` E ) e. ~P %s" % EV1), p.st("elpwi", [], "( ( 1st ` E ) e. ~P %s -> ( 1st ` E ) C_ %s )" % (EV1, EV1))], "( 1st ` E ) C_ %s" % EV1)
    e2 = c.st("syl", [c.st("syl", [eE, p.st("xp2nd", [], "( E e. %s -> ( 2nd ` E ) e. ~P %s )" % (EV, EV2))], "( 2nd ` E ) e. ~P %s" % EV2), p.st("elpwi", [], "( ( 2nd ` E ) e. ~P %s -> ( 2nd ` E ) C_ %s )" % (EV2, EV2))], "( 2nd ` E ) C_ %s" % EV2)
    zf = zfs(p, c)
    rtK, _ = rtr_kc(p, c, zf)
    sI, sA = g("%s e. _om" % Is), g("%s e. KEx" % As)
    OK = "( _om X. KEx )"
    E1, E2 = "<. %s , <. L , %s >. >." % (Is, As), "<. R , <. M , %s >. >." % KRTR
    i1 = A.opel(p, c, Is, sI, "<. L , %s >." % As, A.opel(p, c, "L", lO, As, sA, "_om", "KEx"), "_om", OK)
    i2 = A.opel(p, c, "R", sR, "<. M , %s >." % KRTR, A.opel(p, c, "M", mO, KRTR, rtK, "_om", "KEx"), "_om", OK)
    prs = c.st("syl2anc", [i1, i2, p.st("prssi", [], "( ( %s e. %s /\\ %s e. %s ) -> %s C_ %s )" % (E1, EV1, E2, EV1, PRR, EV1))], "%s C_ %s" % (PRR, EV1))
    G2 = lambda j: "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (Ks(j), KPS(Cs(j), "( %s +o %s )" % (Pp, Fs(j))), Qq, Bs(j))
    toks = set(c.H.split()) | set(EXTR.split()) | set("abcdefghijklmnopqrstuvwxyz")
    CV, = pick(toks, 1)

    def pc(c2):
        mM = c2.get("%s e. %s" % (CV, Mm))
        gc = rsp_at(p, c2, "j'", CV, Mm, GCo, c2.get(GC), mM)
        cK = c2.st("simpld", [c2.st("simpld", [gc], "( %s e. KEx /\\ %s e. _om )" % (Cs(CV), Fs(CV)))], "%s e. KEx" % Cs(CV))
        kw = c2.st("simp1d", [c2.st("simprd", [gc], G2(CV))], "%s e. _om" % Ks(CV))
        return A.opel(p, c2, Ks(CV), kw, "<. L , %s >." % Cs(CV), A.opel(p, c2, "L", c2.get("L e. _om"), Cs(CV), cK, "_om", "KEx"), "_om", OK)
    EJ = lambda j: "<. %s , <. L , %s >. >." % (Ks(j), Cs(j))
    ac = ral_intro(p, c, "j", CV, Mm, lambda j: "%s e. %s" % (EJ(j), EV1), pc)
    rns = c.st("syl", [ac, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MPJ1, MPJ1))], "( A. j e. %s %s e. %s -> %s C_ %s )" % (Mm, EJ("j"), EV1, RN1, EV1))], "%s C_ %s" % (RN1, EV1))
    us = lambda A_, B_, C_, la, lb: c.st("sylib", [c.st("jca", [la, lb], "( %s C_ %s /\\ %s C_ %s )" % (A_, C_, B_, C_)), p.st("unss", [], "( ( %s C_ %s /\\ %s C_ %s ) <-> ( %s u. %s ) C_ %s )" % (A_, C_, B_, C_, A_, B_, C_))],
                                         "( %s u. %s ) C_ %s" % (A_, B_, C_))
    x1s = us(PRR, RN1, EV1, prs, rns)
    a1s = us("( 1st ` E )", XI1R, EV1, e1, x1s)
    KK3 = "( KEx X. ( KEx X. KEx ) )"
    EJ2 = lambda j: "<. M , <. %s , <. %s , %s >. >. >." % (RLj(j), RHj(j), RYj(j))

    def pr(c2):
        rl, rh, ry = rule_kc(p, c2, [c.H, c2.H], zf, CV)
        lK = c2.st("simpld", [rl], "%s e. KEx" % RLj(CV))
        hK = c2.st("simpld", [rh], "%s e. KEx" % RHj(CV))
        yK = c2.st("simpld", [ry], "%s e. KEx" % RYj(CV))
        hy = A.opel(p, c2, RHj(CV), hK, RYj(CV), yK, "KEx", "KEx")
        lhy = A.opel(p, c2, RLj(CV), lK, "<. %s , %s >." % (RHj(CV), RYj(CV)), hy, "KEx", "( KEx X. KEx )")
        return A.opel(p, c2, "M", c2.get("M e. _om"), "<. %s , <. %s , %s >. >." % (RLj(CV), RHj(CV), RYj(CV)), lhy, "_om", KK3)
    ar = ral_intro(p, c, "j", CV, Mm, lambda j: "%s e. %s" % (EJ2(j), EV2), pr)
    x2s = c.st("syl", [ar, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MPJ2, MPJ2))], "( A. j e. %s %s e. %s -> %s C_ %s )" % (Mm, EJ2("j"), EV2, XI2R, EV2))], "%s C_ %s" % (XI2R, EV2))
    b1s = us("( 2nd ` E )", XI2R, EV2, e2, x2s)
    a1V, b1V = ext_setsr(p)
    pa = c.st("mpbird", [a1s, c.st("a1i", [p.st("elpw", [a1V], "( %s e. ~P %s <-> %s C_ %s )" % (A1R, EV1, A1R, EV1))], "( %s e. ~P %s <-> %s C_ %s )" % (A1R, EV1, A1R, EV1))], "%s e. ~P %s" % (A1R, EV1))
    pb = c.st("mpbird", [b1s, c.st("a1i", [p.st("elpw", [b1V], "( %s e. ~P %s <-> %s C_ %s )" % (B1R, EV2, B1R, EV2))], "( %s e. ~P %s <-> %s C_ %s )" % (B1R, EV2, B1R, EV2))], "%s e. ~P %s" % (B1R, EV2))
    c.st("syl2anc", [pa, pb, p.st("opelxpi", [], "( ( %s e. ~P %s /\\ %s e. ~P %s ) -> %s e. %s )" % (A1R, EV1, B1R, EV2, EXTR, EV))], "%s e. %s" % (EXTR, EV))
    p.done()


CLx = lambda x: CL(x, "(/)")
C1b, C2b, CLE1, CLE2, CLEp, CLEf = A.C1b, A.C2b, A.CLE1, A.CLE2, A.CLEp, A.CLEf


def gen_kextclr():
    p = P("kextclr", "An environment with closed entries, extended by a declaration with recursive fields with closed types, has closed entries.")
    c = Ctx(p, KEXTCLR_H)
    g = c.get
    a1V, b1V = ext_setsr(p)
    o1 = p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EXTR, A1R))
    o2 = p.st("op2nd", [a1V, b1V], "( 2nd ` %s ) = %s" % (EXTR, B1R))
    zf = zfs(p, c)
    _, clR = rtr_kc(p, c, zf)
    clA = g(CLx(As))
    CLA = K20.CLH[1]
    toks = set(c.H.split()) | set(CLEf(EXTR).split()) | set("abcdefghijklmnopqrstuvwxyz")
    CV, = pick(toks, 1)
    E1, E2 = "<. %s , <. L , %s >. >." % (Is, As), "<. R , <. M , %s >. >." % KRTR
    EJ = lambda j: "<. %s , <. L , %s >. >." % (Ks(j), Cs(j))
    EJ2 = lambda j: "<. M , <. %s , <. %s , %s >. >. >." % (RLj(j), RHj(j), RYj(j))
    up = K13B.up

    def rsp_chain(cc, lab, vs, vals, bodies, ins):
        cur = lab
        for (v, val, bd, il) in zip(vs, vals, bodies, ins):
            cur = rsp_at(p, cc, v, val, bd[0], bd[1], cur, il)
        return cur
    # the constant entries
    ENT = "<. d , <. e , f >. >."
    cq = Ctx(p, (c.t, ("d e. _om", "e e. _om", "f e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. ( 1st ` %s )" % (ENT, EXTR)))
    chi = [c.H, cq.H, ci.H]
    GL = CLx("f")
    ea = ci.st("eleqtrd", [ci.get("%s e. ( 1st ` %s )" % (ENT, EXTR)), ci.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXTR, A1R))], "%s e. %s" % (ENT, A1R))
    un = ci.st("sylib", [ea, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` E ) \\/ %s e. %s ) )" % (ENT, A1R, ENT, ENT, XI1R))], "( %s e. ( 1st ` E ) \\/ %s e. %s )" % (ENT, ENT, XI1R))
    co = Ctx(p, (ci.t, "%s e. ( 1st ` E )" % ENT))
    cho = chi + [co.H]
    p1 = co.st("simpld", [up(p, g(CLEp("E")), CLEp("E"), cho)], CLE1("E", "a'", "b'", "u'"))
    r = rsp_chain(co, p1, ["a'", "b'", "u'"], ["d", "e", "f"],
                  [("_om", lambda x: "A. b' e. _om A. u' e. KEx %s" % C1b("E", x, "b'", "u'")), ("_om", lambda x: "A. u' e. KEx %s" % C1b("E", "d", x, "u'")), ("KEx", lambda x: C1b("E", "d", "e", x))],
                  [co.get("d e. _om"), co.get("e e. _om"), co.get("f e. KEx")])
    gO = co.st("mpd", [co.get("%s e. ( 1st ` E )" % ENT), r], GL)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT, XI1R)))
    chn = chi + [cn.H]
    u2 = cn.st("sylib", [cn.get("%s e. %s" % (ENT, XI1R)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENT, XI1R, ENT, PRR, ENT, RN1))], "( %s e. %s \\/ %s e. %s )" % (ENT, PRR, ENT, RN1))
    cp_ = Ctx(p, (cn.t, "%s e. %s" % (ENT, PRR)))
    pr = cp_.st("sylib", [cp_.get("%s e. %s" % (ENT, PRR)), p.st("elpr", [p.st("opex", [], "%s e. _V" % ENT)], "( %s e. %s <-> ( %s = %s \\/ %s = %s ) )" % (ENT, PRR, ENT, E1, ENT, E2))], "( %s = %s \\/ %s = %s )" % (ENT, E1, ENT, E2))
    cases = []
    for (Ei, n, LL, y, cl) in ((E1, Is, "L", As, clA), (E2, "R", "M", KRTR, clR)):
        ce = Ctx(p, (cp_.t, "%s = %s" % (ENT, Ei)))
        eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT, Ei)), ["d", "e", "f"], [n, LL, y])
        gg = K20.subst_goal(p, ce, up(p, cl, CLx(y), chn + [cp_.H, ce.H]), CLx, ["f"], [y], [eqs[2]])
        cases.append(p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cp_.H, ENT, Ei, GL)))
    gP = p.st("mpjaod", [cases[0], cases[1], pr], "( %s -> %s )" % (cp_.H, GL))
    cr = Ctx(p, (cn.t, "%s e. %s" % (ENT, RN1)))
    el2 = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ENT), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPJ1, MPJ1))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENT, ENT, RN1, Mm, ENT, EJ("j")))],
                "( %s e. %s <-> E. j e. %s %s = %s )" % (ENT, RN1, Mm, ENT, EJ("j")))
    cvx = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENT, EJ("j"), ENT, EJ(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENT, EJ("j"), CV, Mm, ENT, EJ(CV)))
    exr = cr.st("sylib", [cr.st("sylib", [cr.get("%s e. %s" % (ENT, RN1)), el2], "E. j e. %s %s = %s" % (Mm, ENT, EJ("j"))), cvx], "E. %s e. %s %s = %s" % (CV, Mm, ENT, EJ(CV)))
    cm = Ctx(p, (cr.t, "%s e. %s" % (CV, Mm)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENT, EJ(CV))))
    eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT, EJ(CV))), ["d", "e", "f"], [Ks(CV), "L", Cs(CV)])
    cc_ = rsp_at(p, ce, "j'", CV, Mm, lambda j: CLx(Cs(j)), ce.get(CLA), ce.get("%s e. %s" % (CV, Mm)))
    gg = K20.subst_goal(p, ce, cc_, CLx, ["f"], [Cs(CV)], [eqs[2]])
    gR = cr.st("mpd", [exr, p.st("rexlimdva", [p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENT, EJ(CV), GL))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cr.H, CV, Mm, ENT, EJ(CV), GL))], GL)
    gN = cn.st("mpjaod", [p.st("ex", [gP], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT, PRR, GL)), p.st("ex", [gR], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT, RN1, GL)), u2], GL)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 1st ` E ) -> %s ) )" % (ci.H, ENT, GL)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT, XI1R, GL)), un], GL)
    c1 = p.st("ralrimivvva", [p.st("ex", [gI], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (cq.H, ENT, EXTR, GL))], "( %s -> %s )" % (c.H, CLE1(EXTR)))
    # the definitional equalities
    ENT2 = "<. e , <. f , <. s , v >. >. >."
    cq3 = Ctx(p, (c.t, ("e e. _om", "f e. KEx", "s e. KEx")))
    cq = Ctx(p, (cq3.t, "v e. KEx"))
    ci = Ctx(p, (cq.t, "%s e. ( 2nd ` %s )" % (ENT2, EXTR)))
    chi = [c.H, cq3.H, cq.H, ci.H]
    G3 = lambda f, s_, v: "( %s /\\ %s /\\ %s )" % (CLx(f), CLx(s_), CLx(v))
    GL2 = G3("f", "s", "v")
    eb = ci.st("eleqtrd", [ci.get("%s e. ( 2nd ` %s )" % (ENT2, EXTR)), ci.st("a1i", [o2], "( 2nd ` %s ) = %s" % (EXTR, B1R))], "%s e. %s" % (ENT2, B1R))
    un = ci.st("sylib", [eb, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` E ) \\/ %s e. %s ) )" % (ENT2, B1R, ENT2, ENT2, XI2R))], "( %s e. ( 2nd ` E ) \\/ %s e. %s )" % (ENT2, ENT2, XI2R))
    co = Ctx(p, (ci.t, "%s e. ( 2nd ` E )" % ENT2))
    cho = chi + [co.H]
    p2 = co.st("simprd", [up(p, g(CLEp("E")), CLEp("E"), cho)], CLE2("E", "b'", "u'", "w'", "y'"))
    r = rsp_chain(co, p2, ["b'", "u'", "w'", "y'"], ["e", "f", "s", "v"],
                  [("_om", lambda x: "A. u' e. KEx A. w' e. KEx A. y' e. KEx %s" % C2b("E", x, "u'", "w'", "y'")), ("KEx", lambda x: "A. w' e. KEx A. y' e. KEx %s" % C2b("E", "e", x, "w'", "y'")),
                   ("KEx", lambda x: "A. y' e. KEx %s" % C2b("E", "e", "f", x, "y'")), ("KEx", lambda x: C2b("E", "e", "f", "s", x))],
                  [co.get("e e. _om"), co.get("f e. KEx"), co.get("s e. KEx"), co.get("v e. KEx")])
    gO = co.st("mpd", [co.get("%s e. ( 2nd ` E )" % ENT2), r], GL2)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT2, XI2R)))
    el2 = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ENT2), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPJ2, MPJ2))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENT2, ENT2, XI2R, Mm, ENT2, EJ2("j")))],
                "( %s e. %s <-> E. j e. %s %s = %s )" % (ENT2, XI2R, Mm, ENT2, EJ2("j")))
    cvx = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENT2, EJ2("j"), ENT2, EJ2(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENT2, EJ2("j"), CV, Mm, ENT2, EJ2(CV)))
    exr = cn.st("sylib", [cn.st("sylib", [cn.get("%s e. %s" % (ENT2, XI2R)), el2], "E. j e. %s %s = %s" % (Mm, ENT2, EJ2("j"))), cvx], "E. %s e. %s %s = %s" % (CV, Mm, ENT2, EJ2(CV)))
    cm = Ctx(p, (cn.t, "%s e. %s" % (CV, Mm)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENT2, EJ2(CV))))
    ch = chi + [cn.H, cm.H, ce.H]
    VALS = [RLj(CV), RHj(CV), RYj(CV)]
    eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT2, EJ2(CV))), ["e", "f", "s", "v"], ["M"] + VALS)
    rl, rh, ry = rule_kc(p, ce, ch, zf, CV)
    l_ = ce.st("simprd", [rl], CLx(VALS[0]))
    h_ = ce.st("simprd", [rh], CLx(VALS[1]))
    y_ = ce.st("simprd", [ry], CLx(VALS[2]))
    g3 = ce.st("3jca", [l_, h_, y_], G3(*VALS))
    gg = K20.subst_goal(p, ce, g3, G3, ["f", "s", "v"], VALS, eqs[1:])
    gN = cn.st("mpd", [exr, p.st("rexlimdva", [p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENT2, EJ2(CV), GL2))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cn.H, CV, Mm, ENT2, EJ2(CV), GL2))], GL2)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 2nd ` E ) -> %s ) )" % (ci.H, ENT2, GL2)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT2, XI2R, GL2)), un], GL2)
    BODY2 = C2b(EXTR, "e", "f", "s", "v")
    r1 = p.st("ralrimiva", [p.st("ex", [gI], "( %s -> %s )" % (cq.H, BODY2))], "( %s -> A. v e. KEx %s )" % (cq3.H, BODY2))
    c2 = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, CLE2(EXTR)))
    c.st("jca", [c1, c2], CLEf(EXTR))
    p.done()


if __name__ == "__main__":
    gen_kextevr()
    gen_kextclr()
    open("k37a.msrc", "w").write("\n".join(kh.L) + "\n")
