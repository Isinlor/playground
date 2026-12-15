#!/usr/bin/env python3
"""Step 4a (k22, first part): the environments KEnvC, reachable from the
prelude by Lean4Lean's definitions and opaque declarations and by
non-recursive inductive declarations that pass Lean's checks.  The
extended environment is an environment ( kextev ) whose entries are closed
( kextcl ).  Writes k22a.msrc."""
import re
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import KPS, rw, up
from k13c import ral_intro, rsp_at
from kasm import tsub, tinst, apply
from k16b import HD_t, GC, GCo, Cs, Fs, Ks, Bs, Pp, Qq, Mm, As, Is, NN
from k18b import KCLRT_H
from k18c import KCLRH_H, KCLRL_H
import k20c as K20
from k20c import CV
import k20d as K20D
import k20e as K20E
import k21c as K21C
import k11e as KB
del kh.L[:]

EV = KB.EV
EV1 = "( _om X. ( _om X. KEx ) )"
EV2 = "( _om X. ( KEx X. ( KEx X. KEx ) ) )"
assert EV == "( ~P %s X. ~P %s )" % (EV1, EV2)
EXT, XI1, XI2, RLj = K20.EXT, K20.XI1, K20.XI2, K20.RLj
KRT = "( KRt ` D )"
A1 = "( ( 1st ` E ) u. %s )" % XI1
B1 = "( ( 2nd ` E ) u. %s )" % XI2
PR = "{ <. %s , <. L , %s >. >. , <. R , <. M , %s >. >. }" % (Is, As, KRT)
RN1 = "ran ( j e. %s |-> <. %s , <. L , %s >. >. )" % (Mm, Ks("j"), Cs("j"))
assert XI1 == "( %s u. %s )" % (PR, RN1)
Z0, Z3 = K20D.Z0, K20E.Z3
KX = K21C.KINDXA_H
ADM_t = (KX[0][2][1], KX[1], KX[2])
ADM = tstr(ADM_t)
CLEf = KB.CLEf
PGS = "{ e e. %s | ( e e. KScp /\\ E. t t KMod e ) }" % EV
YC = "{ z e. %s | %s }" % (PGS, CLEf("z"))
ADMv = lambda e, d, r: tsub(ADM, {"E": e, "D": d, "R": r})
EXTv = lambda e, d, r, l, n: tsub(EXT, {"E": e, "D": d, "R": r, "L": l, "M": n})
IND = lambda x: "A. e0 e. %s A. d0 A. r0 e. _om A. l0 e. _om A. n1 e. _om ( %s -> %s e. %s )" % (x, ADMv("e0", "d0", "r0"), EXTv("e0", "d0", "r0", "l0", "n1"), x)
CLC = lambda x: "( %s /\\ %s )" % (KB.CLB(x), IND(x))
FAMC = "{ x e. ~P %s | %s }" % (EV, CLC("x"))


def gen_defs():
    toks = sorted(set(t for t in FAMC.split() if re.fullmatch(r"[a-z]'?|[a-z][01]", t)))
    kh.L.extend([
        "$( The environments with the axioms and inductive declarations: those",
        "   reachable from a scoped sub-environment of the prelude by Lean4Lean's",
        "   definitions and opaque declarations and by non-recursive inductive",
        "   declarations that pass Lean's checks.  A declaration ` d0 ` with",
        "   recursor name ` r0 ` adds the type former, the constructors and the",
        "   recursor (with level counts ` l0 ` and ` n1 ` ) and the iota rules. $)",
        "$c KEnvC $.",
        "$( Extend class notation with the environments with inductive",
        "   declarations. $)",
        "ckenvc $a class KEnvC $.",
        "${",
        "  $d %s $." % " ".join(toks),
        "  $( Define the environments with inductive declarations. $)",
        "  df-kenvc $a |- KEnvC = |^| %s $." % FAMC,
        "$}",
        ""])


def opel(p, c, A, Al, B, Bl, C, Dd):
    return c.st("syl2anc", [Al, Bl, p.st("opelxpi", [], "( ( %s e. %s /\\ %s e. %s ) -> <. %s , %s >. e. ( %s X. %s ) )" % (A, C, B, Dd, A, B, C, Dd))], "<. %s , %s >. e. ( %s X. %s )" % (A, B, C, Dd))


KEXTEV_H = (("E e. %s" % EV, "L e. _om", "M e. _om"), (HD_t[0], GC, "R e. _om"), K20.CLH)


def gen_kextev():
    p = P("kextev", "An environment extended by an inductive declaration with closed types is an environment.")
    c = Ctx(p, KEXTEV_H)
    g = c.get
    eE, lO, mO, sR = g("E e. %s" % EV), g("L e. _om"), g("M e. _om"), g("R e. _om")
    e1 = c.st("syl", [c.st("syl", [eE, p.st("xp1st", [], "( E e. %s -> ( 1st ` E ) e. ~P %s )" % (EV, EV1))], "( 1st ` E ) e. ~P %s" % EV1), p.st("elpwi", [], "( ( 1st ` E ) e. ~P %s -> ( 1st ` E ) C_ %s )" % (EV1, EV1))], "( 1st ` E ) C_ %s" % EV1)
    e2 = c.st("syl", [c.st("syl", [eE, p.st("xp2nd", [], "( E e. %s -> ( 2nd ` E ) e. ~P %s )" % (EV, EV2))], "( 2nd ` E ) e. ~P %s" % EV2), p.st("elpwi", [], "( ( 2nd ` E ) e. ~P %s -> ( 2nd ` E ) C_ %s )" % (EV2, EV2))], "( 2nd ` E ) C_ %s" % EV2)
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    z3 = c.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3))
    zf = {"%s e. %s" % (Z0, D1): z0, "%s e. %s" % (Z3, D3): z3}
    rk3 = apply(p, c, "krtkps", tinst(HD_t, {"S": Z0, "T": Z3}), K20D.RTK3, zf)
    rtK = c.st("simp1d", [rk3], "%s e. KEx" % KRT)
    sI, sA = g("%s e. _om" % Is), g("%s e. KEx" % As)
    OK = "( _om X. KEx )"
    E1, E2 = "<. %s , <. L , %s >. >." % (Is, As), "<. R , <. M , %s >. >." % KRT
    i1 = opel(p, c, Is, sI, "<. L , %s >." % As, opel(p, c, "L", lO, As, sA, "_om", "KEx"), "_om", OK)
    i2 = opel(p, c, "R", sR, "<. M , %s >." % KRT, opel(p, c, "M", mO, KRT, rtK, "_om", "KEx"), "_om", OK)
    prs = c.st("syl2anc", [i1, i2, p.st("prssi", [], "( ( %s e. %s /\\ %s e. %s ) -> %s C_ %s )" % (E1, EV1, E2, EV1, PR, EV1))], "%s C_ %s" % (PR, EV1))
    G2 = lambda j: "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (Ks(j), KPS(Cs(j), "( %s +o %s )" % (Pp, Fs(j))), Qq, Bs(j))

    def pc(c2):
        mM = c2.get("%s e. %s" % (CV, Mm))
        gc = rsp_at(p, c2, "j'", CV, Mm, GCo, c2.get(GC), mM)
        cK = c2.st("simpld", [c2.st("simpld", [gc], "( %s e. KEx /\\ %s e. _om )" % (Cs(CV), Fs(CV)))], "%s e. KEx" % Cs(CV))
        kw = c2.st("simp1d", [c2.st("simprd", [gc], G2(CV))], "%s e. _om" % Ks(CV))
        return opel(p, c2, Ks(CV), kw, "<. L , %s >." % Cs(CV), opel(p, c2, "L", c2.get("L e. _om"), Cs(CV), cK, "_om", "KEx"), "_om", OK)
    EJ = lambda j: "<. %s , <. L , %s >. >." % (Ks(j), Cs(j))
    ac = ral_intro(p, c, "j", CV, Mm, lambda j: "%s e. %s" % (EJ(j), EV1), pc)
    MP1 = RN1[4:]
    rns = c.st("syl", [ac, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MP1, MP1))], "( A. j e. %s %s e. %s -> %s C_ %s )" % (Mm, EJ("j"), EV1, RN1, EV1))], "%s C_ %s" % (RN1, EV1))
    us = lambda A_, B_, C_, la, lb: c.st("sylib", [c.st("jca", [la, lb], "( %s C_ %s /\\ %s C_ %s )" % (A_, C_, B_, C_)), p.st("unss", [], "( ( %s C_ %s /\\ %s C_ %s ) <-> ( %s u. %s ) C_ %s )" % (A_, C_, B_, C_, A_, B_, C_))],
                                         "( %s u. %s ) C_ %s" % (A_, B_, C_))
    x1s = us(PR, RN1, EV1, prs, rns)
    a1s = us("( 1st ` E )", XI1, EV1, e1, x1s)
    KK3 = "( KEx X. ( KEx X. KEx ) )"
    EJ2 = lambda j: "<. M , <. %s , <. ( D KRh %s ) , ( D KRy %s ) >. >. >." % (RLj(j), j, j)

    def pr(c2):
        mM = c2.get("%s e. %s" % (CV, Mm))
        sb = {"J": CV, "S": Z0, "T": Z3}
        f = dict(zf)
        f = {k_: up(p, v_, k_, [c.H, c2.H]) for k_, v_ in f.items()}
        lK = c2.st("simpld", [apply(p, c2, "kclrl", tinst(KCLRL_H, sb), "( %s e. KEx /\\ %s )" % (RLj(CV), CL(RLj(CV), "(/)")), f)], "%s e. KEx" % RLj(CV))
        hK = c2.st("simpld", [apply(p, c2, "kclrh", tinst(KCLRH_H, sb), "( ( D KRh %s ) e. KEx /\\ %s )" % (CV, CL("( D KRh %s )" % CV, "(/)")), f)], "( D KRh %s ) e. KEx" % CV)
        yK = c2.st("simpld", [apply(p, c2, "kclry", tinst(KCLRH_H, sb), "( ( D KRy %s ) e. KEx /\\ %s )" % (CV, CL("( D KRy %s )" % CV, "(/)")), f)], "( D KRy %s ) e. KEx" % CV)
        hy = opel(p, c2, "( D KRh %s )" % CV, hK, "( D KRy %s )" % CV, yK, "KEx", "KEx")
        lhy = opel(p, c2, RLj(CV), lK, "<. ( D KRh %s ) , ( D KRy %s ) >." % (CV, CV), hy, "KEx", "( KEx X. KEx )")
        return opel(p, c2, "M", c2.get("M e. _om"), "<. %s , <. ( D KRh %s ) , ( D KRy %s ) >. >." % (RLj(CV), CV, CV), lhy, "_om", KK3)
    ar = ral_intro(p, c, "j", CV, Mm, lambda j: "%s e. %s" % (EJ2(j), EV2), pr)
    x2s = c.st("syl", [ar, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (XI2[4:], XI2[4:]))], "( A. j e. %s %s e. %s -> %s C_ %s )" % (Mm, EJ2("j"), EV2, XI2, EV2))], "%s C_ %s" % (XI2, EV2))
    b1s = us("( 2nd ` E )", XI2, EV2, e2, x2s)
    x1V = p.st("unex", [p.st("prex", [], "%s e. _V" % PR), p.st("rnex", [p.st("mptex", [p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) e. _V")], "%s e. _V" % Mm)], "%s e. _V" % MP1)], "%s e. _V" % RN1)], "%s e. _V" % XI1)
    x2V = p.st("rnex", [p.st("mptex", [p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) e. _V")], "%s e. _V" % Mm)], "%s e. _V" % XI2[4:])], "%s e. _V" % XI2)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` E ) e. _V"), x2V], "%s e. _V" % B1)
    pa = c.st("mpbird", [a1s, c.st("a1i", [p.st("elpw", [a1V], "( %s e. ~P %s <-> %s C_ %s )" % (A1, EV1, A1, EV1))], "( %s e. ~P %s <-> %s C_ %s )" % (A1, EV1, A1, EV1))], "%s e. ~P %s" % (A1, EV1))
    pb = c.st("mpbird", [b1s, c.st("a1i", [p.st("elpw", [b1V], "( %s e. ~P %s <-> %s C_ %s )" % (B1, EV2, B1, EV2))], "( %s e. ~P %s <-> %s C_ %s )" % (B1, EV2, B1, EV2))], "%s e. ~P %s" % (B1, EV2))
    assert EXT == "<. %s , %s >." % (A1, B1)
    c.st("syl2anc", [pa, pb, p.st("opelxpi", [], "( ( %s e. ~P %s /\\ %s e. ~P %s ) -> %s e. %s )" % (A1, EV1, B1, EV2, EXT, EV))], "%s e. %s" % (EXT, EV))
    p.done()



CLx = lambda x: CL(x, "(/)")
C1b = lambda z, d, e, f: "( <. %s , <. %s , %s >. >. e. ( 1st ` %s ) -> %s )" % (d, e, f, z, CLx(f))
C2b = lambda z, e, f, s_, v: "( <. %s , <. %s , <. %s , %s >. >. >. e. ( 2nd ` %s ) -> ( %s /\\ %s /\\ %s ) )" % (e, f, s_, v, z, CLx(f), CLx(s_), CLx(v))
CLE1 = lambda z, d="d", e="e", f="f": "A. %s e. _om A. %s e. _om A. %s e. KEx %s" % (d, e, f, C1b(z, d, e, f))
CLE2 = lambda z, e="e", f="f", s_="s", v="v": "A. %s e. _om A. %s e. KEx A. %s e. KEx A. %s e. KEx %s" % (e, f, s_, v, C2b(z, e, f, s_, v))
CLEp = lambda z: "( %s /\\ %s )" % (CLE1(z, "a'", "b'", "u'"), CLE2(z, "b'", "u'", "w'", "y'"))
assert CLEf("E") == "( %s /\\ %s )" % (CLE1("E"), CLE2("E"))


def gen_kclecbv():
    p = P("kclecbv", "The closedness of an environment's entries, with other bound variable names.")
    cg = lambda x, y, a, b: p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, y, a, b))
    a = p.st("cbvral3vw", [cg("d", "a'", C1b("E", "d", "e", "f"), C1b("E", "a'", "e", "f")), cg("e", "b'", C1b("E", "a'", "e", "f"), C1b("E", "a'", "b'", "f")), cg("f", "u'", C1b("E", "a'", "b'", "f"), C1b("E", "a'", "b'", "u'"))],
             "( %s <-> %s )" % (CLE1("E"), CLE1("E", "a'", "b'", "u'")))
    b = p.st("cbvral4vw", [cg("e", "b'", C2b("E", "e", "f", "s", "v"), C2b("E", "b'", "f", "s", "v")), cg("f", "u'", C2b("E", "b'", "f", "s", "v"), C2b("E", "b'", "u'", "s", "v")),
                           cg("s", "w'", C2b("E", "b'", "u'", "s", "v"), C2b("E", "b'", "u'", "w'", "v")), cg("v", "y'", C2b("E", "b'", "u'", "w'", "v"), C2b("E", "b'", "u'", "w'", "y'"))],
             "( %s <-> %s )" % (CLE2("E"), CLE2("E", "b'", "u'", "w'", "y'")))
    p.st("anbi12i", [a, b], "( %s <-> %s )" % (CLEf("E"), CLEp("E")))
    p.done()


def ext_sets(p):
    MP1 = RN1[4:]
    dm = lambda: p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) e. _V")], "%s e. _V" % Mm)
    x1V = p.st("unex", [p.st("prex", [], "%s e. _V" % PR), p.st("rnex", [p.st("mptex", [dm()], "%s e. _V" % MP1)], "%s e. _V" % RN1)], "%s e. _V" % XI1)
    x2V = p.st("rnex", [p.st("mptex", [dm()], "%s e. _V" % XI2[4:])], "%s e. _V" % XI2)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` E ) e. _V"), x2V], "%s e. _V" % B1)
    o1 = p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EXT, A1))
    o2 = p.st("op2nd", [a1V, b1V], "( 2nd ` %s ) = %s" % (EXT, B1))
    return o1, o2


KEXTCL_H = (CLEp("E"), (HD_t[0], GC, "R e. _om"), K20.CLH)


def gen_kextcl():
    p = P("kextcl", "An environment with closed entries, extended by an inductive declaration with closed types, has closed entries.")
    c = Ctx(p, KEXTCL_H)
    g = c.get
    o1, o2 = ext_sets(p)
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    z3 = c.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3))
    zf = {"%s e. %s" % (Z0, D1): z0, "%s e. %s" % (Z3, D3): z3}
    clR = apply(p, c, "kclrt", tinst(KCLRT_H, {"S": Z0, "T": Z3}), CLx(KRT), zf)
    clA = g(CLx(As))
    CLA = K20.CLH[1]
    E1, E2 = "<. %s , <. L , %s >. >." % (Is, As), "<. R , <. M , %s >. >." % KRT
    EJ = lambda j: "<. %s , <. L , %s >. >." % (Ks(j), Cs(j))
    EJ2 = lambda j: "<. M , <. %s , <. ( D KRh %s ) , ( D KRy %s ) >. >. >." % (RLj(j), j, j)

    def rsp_chain(cc, lab, vs, vals, bodies, ins):
        cur = lab
        for (v, val, bd, il) in zip(vs, vals, bodies, ins):
            cur = rsp_at(p, cc, v, val, bd[0], bd[1], cur, il)
        return cur
    # the constant entries
    ENT = "<. d , <. e , f >. >."
    cq = Ctx(p, (c.t, ("d e. _om", "e e. _om", "f e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. ( 1st ` %s )" % (ENT, EXT)))
    chi = [c.H, cq.H, ci.H]
    GL = CLx("f")
    ea = ci.st("eleqtrd", [ci.get("%s e. ( 1st ` %s )" % (ENT, EXT)), ci.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXT, A1))], "%s e. %s" % (ENT, A1))
    un = ci.st("sylib", [ea, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` E ) \\/ %s e. %s ) )" % (ENT, A1, ENT, ENT, XI1))], "( %s e. ( 1st ` E ) \\/ %s e. %s )" % (ENT, ENT, XI1))
    co = Ctx(p, (ci.t, "%s e. ( 1st ` E )" % ENT))
    cho = chi + [co.H]
    p1 = co.st("simpld", [up(p, g(CLEp("E")), CLEp("E"), cho)], CLE1("E", "a'", "b'", "u'"))
    r = rsp_chain(co, p1, ["a'", "b'", "u'"], ["d", "e", "f"],
                  [("_om", lambda x: "A. b' e. _om A. u' e. KEx %s" % C1b("E", x, "b'", "u'")), ("_om", lambda x: "A. u' e. KEx %s" % C1b("E", "d", x, "u'")), ("KEx", lambda x: C1b("E", "d", "e", x))],
                  [co.get("d e. _om"), co.get("e e. _om"), co.get("f e. KEx")])
    gO = co.st("mpd", [co.get("%s e. ( 1st ` E )" % ENT), r], GL)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT, XI1)))
    chn = chi + [cn.H]
    u2 = cn.st("sylib", [cn.get("%s e. %s" % (ENT, XI1)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENT, XI1, ENT, PR, ENT, RN1))], "( %s e. %s \\/ %s e. %s )" % (ENT, PR, ENT, RN1))
    cp_ = Ctx(p, (cn.t, "%s e. %s" % (ENT, PR)))
    pr = cp_.st("sylib", [cp_.get("%s e. %s" % (ENT, PR)), p.st("elpr", [p.st("opex", [], "%s e. _V" % ENT)], "( %s e. %s <-> ( %s = %s \\/ %s = %s ) )" % (ENT, PR, ENT, E1, ENT, E2))], "( %s = %s \\/ %s = %s )" % (ENT, E1, ENT, E2))
    cases = []
    for (Ei, n, LL, y, cl) in ((E1, Is, "L", As, clA), (E2, "R", "M", KRT, clR)):
        ce = Ctx(p, (cp_.t, "%s = %s" % (ENT, Ei)))
        eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT, Ei)), ["d", "e", "f"], [n, LL, y])
        gg = K20.subst_goal(p, ce, up(p, cl, CLx(y), chn + [cp_.H, ce.H]), CLx, ["f"], [y], [eqs[2]])
        cases.append(p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cp_.H, ENT, Ei, GL)))
    gP = p.st("mpjaod", [cases[0], cases[1], pr], "( %s -> %s )" % (cp_.H, GL))
    cr = Ctx(p, (cn.t, "%s e. %s" % (ENT, RN1)))
    el2 = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ENT), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (RN1[4:], RN1[4:]))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENT, ENT, RN1, Mm, ENT, EJ("j")))],
                "( %s e. %s <-> E. j e. %s %s = %s )" % (ENT, RN1, Mm, ENT, EJ("j")))
    cvx = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENT, EJ("j"), ENT, EJ(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENT, EJ("j"), CV, Mm, ENT, EJ(CV)))
    exr = cr.st("sylib", [cr.st("sylib", [cr.get("%s e. %s" % (ENT, RN1)), el2], "E. j e. %s %s = %s" % (Mm, ENT, EJ("j"))), cvx], "E. %s e. %s %s = %s" % (CV, Mm, ENT, EJ(CV)))
    cm = Ctx(p, (cr.t, "%s e. %s" % (CV, Mm)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENT, EJ(CV))))
    eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT, EJ(CV))), ["d", "e", "f"], [Ks(CV), "L", Cs(CV)])
    cc_ = rsp_at(p, ce, "j'", CV, Mm, lambda j: CLx(Cs(j)), ce.get(CLA), ce.get("%s e. %s" % (CV, Mm)))
    gg = K20.subst_goal(p, ce, cc_, CLx, ["f"], [Cs(CV)], [eqs[2]])
    gR = cr.st("mpd", [exr, p.st("rexlimdva", [p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENT, EJ(CV), GL))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cr.H, CV, Mm, ENT, EJ(CV), GL))], GL)
    gN = cn.st("mpjaod", [p.st("ex", [gP], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT, PR, GL)), p.st("ex", [gR], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT, RN1, GL)), u2], GL)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 1st ` E ) -> %s ) )" % (ci.H, ENT, GL)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT, XI1, GL)), un], GL)
    c1 = p.st("ralrimivvva", [p.st("ex", [gI], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (cq.H, ENT, EXT, GL))], "( %s -> %s )" % (c.H, CLE1(EXT)))
    # the definitional equalities
    ENT2 = "<. e , <. f , <. s , v >. >. >."
    cq3 = Ctx(p, (c.t, ("e e. _om", "f e. KEx", "s e. KEx")))
    cq = Ctx(p, (cq3.t, "v e. KEx"))
    ci = Ctx(p, (cq.t, "%s e. ( 2nd ` %s )" % (ENT2, EXT)))
    chi = [c.H, cq3.H, cq.H, ci.H]
    G3 = lambda f, s_, v: "( %s /\\ %s /\\ %s )" % (CLx(f), CLx(s_), CLx(v))
    GL2 = G3("f", "s", "v")
    eb = ci.st("eleqtrd", [ci.get("%s e. ( 2nd ` %s )" % (ENT2, EXT)), ci.st("a1i", [o2], "( 2nd ` %s ) = %s" % (EXT, B1))], "%s e. %s" % (ENT2, B1))
    un = ci.st("sylib", [eb, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` E ) \\/ %s e. %s ) )" % (ENT2, B1, ENT2, ENT2, XI2))], "( %s e. ( 2nd ` E ) \\/ %s e. %s )" % (ENT2, ENT2, XI2))
    co = Ctx(p, (ci.t, "%s e. ( 2nd ` E )" % ENT2))
    cho = chi + [co.H]
    p2 = co.st("simprd", [up(p, g(CLEp("E")), CLEp("E"), cho)], CLE2("E", "b'", "u'", "w'", "y'"))
    r = rsp_chain(co, p2, ["b'", "u'", "w'", "y'"], ["e", "f", "s", "v"],
                  [("_om", lambda x: "A. u' e. KEx A. w' e. KEx A. y' e. KEx %s" % C2b("E", x, "u'", "w'", "y'")), ("KEx", lambda x: "A. w' e. KEx A. y' e. KEx %s" % C2b("E", "e", x, "w'", "y'")),
                   ("KEx", lambda x: "A. y' e. KEx %s" % C2b("E", "e", "f", x, "y'")), ("KEx", lambda x: C2b("E", "e", "f", "s", x))],
                  [co.get("e e. _om"), co.get("f e. KEx"), co.get("s e. KEx"), co.get("v e. KEx")])
    gO = co.st("mpd", [co.get("%s e. ( 2nd ` E )" % ENT2), r], GL2)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT2, XI2)))
    el2 = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ENT2), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (XI2[4:], XI2[4:]))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENT2, ENT2, XI2, Mm, ENT2, EJ2("j")))],
                "( %s e. %s <-> E. j e. %s %s = %s )" % (ENT2, XI2, Mm, ENT2, EJ2("j")))
    cvx = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENT2, EJ2("j"), ENT2, EJ2(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENT2, EJ2("j"), CV, Mm, ENT2, EJ2(CV)))
    exr = cn.st("sylib", [cn.st("sylib", [cn.get("%s e. %s" % (ENT2, XI2)), el2], "E. j e. %s %s = %s" % (Mm, ENT2, EJ2("j"))), cvx], "E. %s e. %s %s = %s" % (CV, Mm, ENT2, EJ2(CV)))
    cm = Ctx(p, (cn.t, "%s e. %s" % (CV, Mm)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENT2, EJ2(CV))))
    ch = chi + [cn.H, cm.H, ce.H]
    eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT2, EJ2(CV))), ["e", "f", "s", "v"], ["M", RLj(CV), "( D KRh %s )" % CV, "( D KRy %s )" % CV])
    zfe = {k_: up(p, v_, k_, ch) for k_, v_ in zf.items()}
    sb = {"J": CV, "S": Z0, "T": Z3}
    VALS = [RLj(CV), "( D KRh %s )" % CV, "( D KRy %s )" % CV]
    l_ = ce.st("simprd", [apply(p, ce, "kclrl", tinst(KCLRL_H, sb), "( %s e. KEx /\\ %s )" % (VALS[0], CLx(VALS[0])), zfe)], CLx(VALS[0]))
    h_ = ce.st("simprd", [apply(p, ce, "kclrh", tinst(KCLRH_H, sb), "( %s e. KEx /\\ %s )" % (VALS[1], CLx(VALS[1])), zfe)], CLx(VALS[1]))
    y_ = ce.st("simprd", [apply(p, ce, "kclry", tinst(KCLRH_H, sb), "( %s e. KEx /\\ %s )" % (VALS[2], CLx(VALS[2])), zfe)], CLx(VALS[2]))
    g3 = ce.st("3jca", [l_, h_, y_], G3(*VALS))
    gg = K20.subst_goal(p, ce, g3, G3, ["f", "s", "v"], VALS, eqs[1:])
    gN = cn.st("mpd", [exr, p.st("rexlimdva", [p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENT2, EJ2(CV), GL2))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cn.H, CV, Mm, ENT2, EJ2(CV), GL2))], GL2)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 2nd ` E ) -> %s ) )" % (ci.H, ENT2, GL2)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT2, XI2, GL2)), un], GL2)
    BODY2 = C2b(EXT, "e", "f", "s", "v")
    r1 = p.st("ralrimiva", [p.st("ex", [gI], "( %s -> %s )" % (cq.H, BODY2))], "( %s -> A. v e. KEx %s )" % (cq3.H, BODY2))
    c2 = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, CLE2(EXT)))
    c.st("jca", [c1, c2], CLEf(EXT))
    p.done()


if __name__ == "__main__":
    gen_defs()
    gen_kextev()
    gen_kclecbv()
    gen_kextcl()
    open("k22a.msrc", "w").write("\n".join(kh.L) + "\n")
