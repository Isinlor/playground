#!/usr/bin/env python3
"""Step 4c, M5 (k52, first part), ported from k37a: an environment extended
by a mutual block with closed types is an environment ( kmextevr : every new
constant is a natural number with a closed type expression, every iota rule
has expression sides and type) and has closed entries when the environment
has ( kmextclr ), from the closedness of the recursor types ( ` kmclrtr ` ,
` kmrtgsh ` , ` kmrtrg ` ) and of the rule terms ( ` kmclrl ` , ` kmclrh ` ,
` kmclry ` ).  Writes k52a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr, CL
from k13b import D1, D2, D3, up, rw, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
import k20c as K20
import k20d as K20D
import k20e as K20E
import k22a as A
from k16d import elnn_l
from k41h import Pp, NF, Mm, Cs, Fs, Ks, Ie, Ae
from k41f import KMRTGSH_H, KMRTGSH_C, R1, RTGm
from k43b import GC, GCo
from k44m import conj_split
import k45d
import k45e
import k45f
from k45d import FORM, IXA, OWN, G3R, TGFA, SPKA, CLCA, CLAA
from k45b import pick
from k30o import grp
from k48a import XIF, XIC, XIR, XI1M, XI2M, EXTM, RLj, RHj, RYj, KRTe, Y_
from k48c import from_ran, EF, EC, ER, EL, A1, B1, U2
del kh.L[:]

YE = Y_
Z0, Z3 = K20D.Z0, K20E.Z3
ZS = {"S": Z0, "T": Z3, "Y": YE}
ZF = ["%s e. %s" % (Z0, D1), "%s e. %s" % (Z3, D3)]
EV, EV1, EV2 = A.EV, A.EV1, A.EV2
RA = k45f.RA
CLRM_L = ["D e. _V", "%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Mm, GC, OWN, FORM, G3R, TGFA, tsub(SPKA, {"Y": YE}), CLCA, CLAA, IXA, "R e. _V", RA]
assert set(tinst(l, ZS) for l in k45e.KMCLR_L) - set(ZF) - {"J e. %s" % Mm} <= set(CLRM_L)
CLRM_t = grp(CLRM_L)
KMEXTEVR_H = (("E e. %s" % EV, "L e. _om", "M e. _om"), CLRM_t)
CLx = lambda x: CL(x, "(/)")
CLE = k45e.CLE


def zfs(p, c):
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    z3 = c.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3))
    return {ZF[0]: z0, ZF[1]: z3}


def rtr_kcm(p, c, e, el, zf):
    """( c.H -> ( ( D KMrt e ) e. KEx /\\ CL ( D KMrt e ) ) ) through kmclrtr , kmrtgsh , kmrtrg at the constant valuations"""
    mE = dict(ZS, E=e)
    f = dict(zf)
    f["%s e. %s" % (e, NF)] = el
    cr = kasm.apply(p, c, "kmclrtr", tinst(k45d.KMCLRTR_H, mE), tinst(k45d.KMCLRTR_C, mE), f)
    SH = tinst(k45d.SHm, mE)
    RT = tinst(k45d.TB2(RTGm), mE)
    sh = c.st("simpld", [cr], SH)
    cl = c.st("simprd", [cr], CLx(RT))
    kr2 = kasm.apply(p, c, "kmrtgsh", tinst(k45d.TB2(KMRTGSH_H), mE), tinst(k45d.TB2(KMRTGSH_C), mE), {SH: sh})
    r1 = c.st("simp1d", [kr2], tinst(k45d.TB2(R1), mE))
    rK = c.st("simpld", [r1], "%s e. KEx" % RT)
    eo = elnn_l(p, c, e, el, NF, c.get("%s e. _om" % NF))
    kr = c.st("syl2anc", [c.get("D e. _V"), eo, p.st("kmrtrg", [], "( ( D e. _V /\\ %s e. _om ) -> %s = %s )" % (e, KRTe(e), RT))], "%s = %s" % (KRTe(e), RT))
    krc = c.st("eqcomd", [kr], "%s = %s" % (RT, KRTe(e)))
    a, _ = rw(p, c, rK, "%s e. KEx" % RT, krc, RT, KRTe(e))
    b, _ = rw(p, c, cl, CLx(RT), krc, RT, KRTe(e))
    return c.st("jca", [a, b], CLE(KRTe(e)))


def rule_kc(p, c, chain, zf, CV, jl):
    """the three rule terms of constructor CV are closed expressions: [( RL e. KEx /\\ CL ), ( RH ... ), ( RY ... )]"""
    sb = dict(ZS, J=CV)
    f = {k_: up(p, v_, k_, chain) for k_, v_ in zf.items()}
    f["%s e. %s" % (CV, Mm)] = jl
    RO = tinst(k45e.RO, sb)
    oN = rsp_at(p, c, "o", CV, Mm, lambda o: "%s e. %s" % (k45e.Os(o), NF), c.get(OWN), jl)
    f["%s e. _om" % RO] = rsp_at(p, c, "e", k45e.Os(CV), NF, lambda e: "( R ` %s ) e. _om" % e, c.get(RA), oN)
    out = []
    for lem, H, X in (("kmclrl", k45e.KMCLRL_H, RLj(CV)), ("kmclrh", k45f.KMCLRH_H, RHj(CV)), ("kmclry", k45e.KMCLR_H, RYj(CV))):
        out.append(kasm.apply(p, c, lem, tinst(H, sb), CLE(X), f))
    return out


def ext_sets(p):
    nV = p.st("dmex", [p.st("fvex", [], "( 1st ` D ) e. _V")], "%s e. _V" % NF)
    mV = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` D ) ) e. _V")], "%s e. _V" % Mm)
    rn = lambda X, dV: p.st("rnex", [p.st("mptex", [dV], "%s e. _V" % X[4:])], "%s e. _V" % X)
    u2V = p.st("unex", [rn(XIF, nV), rn(XIC, mV)], "%s e. _V" % U2)
    x1V = p.st("unex", [u2V, rn(XIR, nV)], "%s e. _V" % XI1M)
    x2V = rn(XI2M, mV)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` E ) e. _V"), x2V], "%s e. _V" % B1)
    return a1V, b1V


def ran_ss(p, c, v, dom, EB, X, prove, CV):
    """( H -> ran ( v e. dom |-> EB(v) ) C_ X ) from prove(c2) : ( c2.H -> EB(CV) e. X ) , c2 = c + CV e. dom"""
    MP = "( %s e. %s |-> %s )" % (v, dom, EB(v))
    al = ral_intro(p, c, v, CV, dom, lambda w: "%s e. %s" % (EB(w), X), prove)
    return c.st("syl", [al, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( A. %s e. %s %s e. %s -> ran %s C_ %s )" % (v, dom, EB(v), X, MP, X))], "ran %s C_ %s" % (MP, X))


def gen_kmextevr():
    p = P("kmextevr", "An environment extended by a mutual block with closed types is an environment.")
    c = Ctx(p, KMEXTEVR_H)
    g = c.get
    eE, lO, mO = g("E e. %s" % EV), g("L e. _om"), g("M e. _om")
    e1 = c.st("syl", [c.st("syl", [eE, p.st("xp1st", [], "( E e. %s -> ( 1st ` E ) e. ~P %s )" % (EV, EV1))], "( 1st ` E ) e. ~P %s" % EV1), p.st("elpwi", [], "( ( 1st ` E ) e. ~P %s -> ( 1st ` E ) C_ %s )" % (EV1, EV1))],
              "( 1st ` E ) C_ %s" % EV1)
    e2 = c.st("syl", [c.st("syl", [eE, p.st("xp2nd", [], "( E e. %s -> ( 2nd ` E ) e. ~P %s )" % (EV, EV2))], "( 2nd ` E ) e. ~P %s" % EV2), p.st("elpwi", [], "( ( 2nd ` E ) e. ~P %s -> ( 2nd ` E ) C_ %s )" % (EV2, EV2))],
              "( 2nd ` E ) C_ %s" % EV2)
    zf = zfs(p, c)
    OK = "( _om X. KEx )"
    toks = set(c.H.split()) | set(EXTM.split()) | set("abcdefghijklmnopqrstuvwxyz")
    CV, = pick(toks, 1)

    def pf(c2):
        el = c2.get("%s e. %s" % (CV, NF))
        bd = rsp_at(p, c2, "e", CV, NF, k45d.BDF, c2.get(FORM), el)
        aK = c2.st("simp1d", [bd], "%s e. KEx" % Ae(CV))
        io = rsp_at(p, c2, "e", CV, NF, lambda e: "%s e. _om" % Ie(e), c2.get(IXA), el)
        return A.opel(p, c2, Ie(CV), io, "<. L , %s >." % Ae(CV), A.opel(p, c2, "L", c2.get("L e. _om"), Ae(CV), aK, "_om", "KEx"), "_om", OK)
    sF = ran_ss(p, c, "e", NF, EF, EV1, pf, CV)

    def pc(c2):
        mM = c2.get("%s e. %s" % (CV, Mm))
        gc = rsp_at(p, c2, "j'", CV, Mm, GCo, c2.get(GC), mM)
        cK = c2.st("simpld", [c2.st("simpld", [gc], "( %s e. KEx /\\ %s e. _om )" % (Cs(CV), Fs(CV)))], "%s e. KEx" % Cs(CV))
        kw = c2.st("simp1d", [c2.st("simprd", [gc], conj_split(GCo(CV))[1])], "%s e. _om" % Ks(CV))
        return A.opel(p, c2, Ks(CV), kw, "<. L , %s >." % Cs(CV), A.opel(p, c2, "L", c2.get("L e. _om"), Cs(CV), cK, "_om", "KEx"), "_om", OK)
    sC = ran_ss(p, c, "j", Mm, EC, EV1, pc, CV)

    def pr(c2):
        el = c2.get("%s e. %s" % (CV, NF))
        rt = rtr_kcm(p, c2, CV, el, {k_: up(p, v_, k_, [c.H, c2.H]) for k_, v_ in zf.items()})
        rK = c2.st("simpld", [rt], "%s e. KEx" % KRTe(CV))
        ro = rsp_at(p, c2, "e", CV, NF, lambda e: "( R ` %s ) e. _om" % e, c2.get(RA), el)
        return A.opel(p, c2, "( R ` %s )" % CV, ro, "<. M , %s >." % KRTe(CV), A.opel(p, c2, "M", c2.get("M e. _om"), KRTe(CV), rK, "_om", "KEx"), "_om", OK)
    sR = ran_ss(p, c, "e", NF, ER, EV1, pr, CV)
    us = lambda A_, B_, C_, la, lb: c.st("sylib", [c.st("jca", [la, lb], "( %s C_ %s /\\ %s C_ %s )" % (A_, C_, B_, C_)), p.st("unss", [], "( ( %s C_ %s /\\ %s C_ %s ) <-> ( %s u. %s ) C_ %s )" % (A_, C_, B_, C_, A_, B_, C_))],
                                         "( %s u. %s ) C_ %s" % (A_, B_, C_))
    u2s = us(XIF, XIC, EV1, sF, sC)
    x1s = us(U2, XIR, EV1, u2s, sR)
    a1s = us("( 1st ` E )", XI1M, EV1, e1, x1s)
    KK3 = "( KEx X. ( KEx X. KEx ) )"

    def pl(c2):
        mM = c2.get("%s e. %s" % (CV, Mm))
        rl, rh, ry = rule_kc(p, c2, [c.H, c2.H], zf, CV, mM)
        lK = c2.st("simpld", [rl], "%s e. KEx" % RLj(CV))
        hK = c2.st("simpld", [rh], "%s e. KEx" % RHj(CV))
        yK = c2.st("simpld", [ry], "%s e. KEx" % RYj(CV))
        hy = A.opel(p, c2, RHj(CV), hK, RYj(CV), yK, "KEx", "KEx")
        lhy = A.opel(p, c2, RLj(CV), lK, "<. %s , %s >." % (RHj(CV), RYj(CV)), hy, "KEx", "( KEx X. KEx )")
        return A.opel(p, c2, "M", c2.get("M e. _om"), "<. %s , <. %s , %s >. >." % (RLj(CV), RHj(CV), RYj(CV)), lhy, "_om", KK3)
    x2s = ran_ss(p, c, "j", Mm, EL, EV2, pl, CV)
    b1s = us("( 2nd ` E )", XI2M, EV2, e2, x2s)
    a1V, b1V = ext_sets(p)
    pa = c.st("mpbird", [a1s, c.st("a1i", [p.st("elpw", [a1V], "( %s e. ~P %s <-> %s C_ %s )" % (A1, EV1, A1, EV1))], "( %s e. ~P %s <-> %s C_ %s )" % (A1, EV1, A1, EV1))], "%s e. ~P %s" % (A1, EV1))
    pb = c.st("mpbird", [b1s, c.st("a1i", [p.st("elpw", [b1V], "( %s e. ~P %s <-> %s C_ %s )" % (B1, EV2, B1, EV2))], "( %s e. ~P %s <-> %s C_ %s )" % (B1, EV2, B1, EV2))], "%s e. ~P %s" % (B1, EV2))
    c.st("syl2anc", [pa, pb, p.st("opelxpi", [], "( ( %s e. ~P %s /\\ %s e. ~P %s ) -> %s e. %s )" % (A1, EV1, B1, EV2, EXTM, EV))], "%s e. %s" % (EXTM, EV))
    p.done()


KMEXTCLR_H = (A.CLEp("E"), CLRM_t)
_tk = set(tok for l in CLRM_L + [A.CLEp("E"), A.CLEf("E"), EXTM] for tok in l.split()) | set("abcdefghijklmnopqrstuvwxyz")
QB = pick(_tk, 5)
CLEq = lambda z: "( %s /\\ %s )" % (A.CLE1(z, QB[0], QB[1], QB[2]), A.CLE2(z, QB[1], QB[2], QB[3], QB[4]))


def gen_kclecbq():
    p = P("kclecbq", "The closedness of an environment's entries, with the bound variable names of ` kmextclr ` .")
    cg = lambda x, y, a, b: p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, y, a, b))
    q1, q2, q3, q4, q5 = QB
    C1b, C2b = A.C1b, A.C2b
    a = p.st("cbvral3vw", [cg("d", q1, C1b("E", "d", "e", "f"), C1b("E", q1, "e", "f")), cg("e", q2, C1b("E", q1, "e", "f"), C1b("E", q1, q2, "f")), cg("f", q3, C1b("E", q1, q2, "f"), C1b("E", q1, q2, q3))],
             "( %s <-> %s )" % (A.CLE1("E"), A.CLE1("E", q1, q2, q3)))
    b = p.st("cbvral4vw", [cg("e", q2, C2b("E", "e", "f", "s", "v"), C2b("E", q2, "f", "s", "v")), cg("f", q3, C2b("E", q2, "f", "s", "v"), C2b("E", q2, q3, "s", "v")),
                           cg("s", q4, C2b("E", q2, q3, "s", "v"), C2b("E", q2, q3, q4, "v")), cg("v", q5, C2b("E", q2, q3, q4, "v"), C2b("E", q2, q3, q4, q5))],
             "( %s <-> %s )" % (A.CLE2("E"), A.CLE2("E", q2, q3, q4, q5)))
    p.st("anbi12i", [a, b], "( %s <-> %s )" % (A.CLEf("E"), CLEq("E")))
    p.done()


def gen_kmextclr():
    p = P("kmextclr", "An environment with closed entries, extended by a mutual block with closed types, has closed entries ( with bound variables outside the block's terms ).")
    c = Ctx(p, KMEXTCLR_H)
    g = c.get
    q1, q2, q3, q4, q5 = QB
    toks = set(c.H.split()) | set(CLEq(EXTM).split()) | set("abcdefghijklmnopqrstuvwxyz")
    CV, XV = pick(toks, 2)
    zf = zfs(p, c)
    lift = lambda c2: {k_: up(p, v_, k_, [c.H, c2.H]) for k_, v_ in zf.items()}
    G3 = lambda f, s_, v: "( %s /\\ %s /\\ %s )" % (CLx(f), CLx(s_), CLx(v))
    TRB = lambda w: CLE(KRTe(w))
    RLB = lambda w: G3(RLj(w), RHj(w), RYj(w))

    def ptr(c2):
        return rtr_kcm(p, c2, XV, c2.get("%s e. %s" % (XV, NF)), lift(c2))

    def prl(c2):
        rl, rh, ry = rule_kc(p, c2, [c.H, c2.H], zf, XV, c2.get("%s e. %s" % (XV, Mm)))
        return c2.st("3jca", [c2.st("simprd", [x_], CLx(X_)) for x_, X_ in zip((rl, rh, ry), (RLj(XV), RHj(XV), RYj(XV)))], RLB(XV))
    uTR = ral_intro(p, c, XV, XV, NF, TRB, ptr)
    uRL = ral_intro(p, c, XV, XV, Mm, RLB, prl)
    a1V, b1V = ext_sets(p)
    o1 = p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EXTM, A1))
    o2 = p.st("op2nd", [a1V, b1V], "( 2nd ` %s ) = %s" % (EXTM, B1))

    def rsp_chain(cc, lab, vs, vals, bodies, ins):
        cur = lab
        for (v, val, bd, il) in zip(vs, vals, bodies, ins):
            cur = rsp_at(p, cc, v, val, bd[0], bd[1], cur, il)
        return cur

    def cases(cc, ENT, X, Y_a, Y_b, prove_a, prove_b, GL):
        """( cc.H -> GL ) from ENT e. X = ( Y_a u. Y_b ) in cc, prove_x(cx) : ( cx.H -> GL ) with cx = cc + ENT e. Y_x"""
        u = cc.st("sylib", [cc.get("%s e. %s" % (ENT, X)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENT, X, ENT, Y_a, ENT, Y_b))], "( %s e. %s \\/ %s e. %s )" % (ENT, Y_a, ENT, Y_b))
        out = []
        for Y, pr in ((Y_a, prove_a), (Y_b, prove_b)):
            cx = Ctx(p, (cc.t, "%s e. %s" % (ENT, Y)))
            out.append(p.st("ex", [pr(cx)], "( %s -> ( %s e. %s -> %s ) )" % (cc.H, ENT, Y, GL)))
        return cc.st("mpjaod", [out[0], out[1], u], GL)

    # the constant entries
    ENT = "<. %s , <. %s , %s >. >." % (q1, q2, q3)
    GL = CLx(q3)
    cq = Ctx(p, (c.t, ("%s e. _om" % q1, "%s e. _om" % q2, "%s e. KEx" % q3)))
    ci = Ctx(p, (cq.t, "%s e. ( 1st ` %s )" % (ENT, EXTM)))
    chi = [c.H, cq.H, ci.H]
    ea = ci.st("eleqtrd", [ci.get("%s e. ( 1st ` %s )" % (ENT, EXTM)), ci.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXTM, A1))], "%s e. %s" % (ENT, A1))
    cA = Ctx(p, (ci.t, "%s e. %s" % (ENT, A1)))
    chA = chi + [cA.H]

    def pold(co):
        p1 = co.st("simpld", [up(p, g(A.CLEp("E")), A.CLEp("E"), chA + [co.H])], A.CLE1("E", "a'", "b'", "u'"))
        r = rsp_chain(co, p1, ["a'", "b'", "u'"], [q1, q2, q3],
                      [("_om", lambda x: "A. b' e. _om A. u' e. KEx %s" % A.C1b("E", x, "b'", "u'")), ("_om", lambda x: "A. u' e. KEx %s" % A.C1b("E", q1, x, "u'")), ("KEx", lambda x: A.C1b("E", q1, q2, x))],
                      [co.get("%s e. _om" % q1), co.get("%s e. _om" % q2), co.get("%s e. KEx" % q3)])
        return co.st("mpd", [co.get("%s e. ( 1st ` E )" % ENT), r], GL)

    def ran_case(v, dom, EB, vals, clf):
        """prove for ENT e. ran ( v e. dom |-> EB(v) ) : clf(ce, chain) : ( ce.H -> CL vals[2] ) at CV"""
        def pr(cn):
            chn = chA + [cn.H]

            def pg(ce, ch2):
                eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT, EB(CV))), [q1, q2, q3], vals)
                return K20.subst_goal(p, ce, clf(ce, chn + ch2), CLx, [q3], [vals[2]], [eqs[2]])
            return from_ran(p, cn, ENT, v, dom, EB, CV, pg, GL)
        return pr

    def cl_ca(ce, ch):
        return rsp_at(p, ce, "e", CV, NF, lambda w: CLx(Ae(w)), up(p, g(CLAA), CLAA, ch), ce.get("%s e. %s" % (CV, NF)))

    def cl_cc(ce, ch):
        return rsp_at(p, ce, "j'", CV, Mm, lambda w: CLx(Cs(w)), up(p, g(CLCA), CLCA, ch), ce.get("%s e. %s" % (CV, Mm)))

    def cl_tr(ce, ch):
        t = rsp_at(p, ce, XV, CV, NF, TRB, up(p, uTR, "A. %s e. %s %s" % (XV, NF, TRB(XV)), ch), ce.get("%s e. %s" % (CV, NF)))
        return ce.st("simprd", [t], CLx(KRTe(CV)))
    pF = ran_case("e", NF, EF, [Ie(CV), "L", Ae(CV)], cl_ca)
    pC = ran_case("j", Mm, EC, [Ks(CV), "L", Cs(CV)], cl_cc)
    pR = ran_case("e", NF, ER, ["( R ` %s )" % CV, "M", KRTe(CV)], cl_tr)

    def pnew(cn):
        return cases(cn, ENT, XI1M, U2, XIR, lambda cu: cases(cu, ENT, U2, XIF, XIC, pF, pC, GL), pR, GL)
    gA = cases(cA, ENT, A1, "( 1st ` E )", XI1M, pold, pnew, GL)
    gI = ci.st("mpd", [ea, p.st("ex", [gA], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT, A1, GL))], GL)
    CQ1 = A.CLE1(EXTM, q1, q2, q3)
    c1 = p.st("ralrimivvva", [p.st("ex", [gI], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (cq.H, ENT, EXTM, GL))], "( %s -> %s )" % (c.H, CQ1))
    # the definitional equalities
    ENT2 = "<. %s , <. %s , <. %s , %s >. >. >." % (q2, q3, q4, q5)
    GL2 = G3(q3, q4, q5)
    cq3 = Ctx(p, (c.t, ("%s e. _om" % q2, "%s e. KEx" % q3, "%s e. KEx" % q4)))
    cq = Ctx(p, (cq3.t, "%s e. KEx" % q5))
    ci = Ctx(p, (cq.t, "%s e. ( 2nd ` %s )" % (ENT2, EXTM)))
    chi = [c.H, cq3.H, cq.H, ci.H]
    eb = ci.st("eleqtrd", [ci.get("%s e. ( 2nd ` %s )" % (ENT2, EXTM)), ci.st("a1i", [o2], "( 2nd ` %s ) = %s" % (EXTM, B1))], "%s e. %s" % (ENT2, B1))
    cB = Ctx(p, (ci.t, "%s e. %s" % (ENT2, B1)))
    chB = chi + [cB.H]

    def pold2(co):
        p2 = co.st("simprd", [up(p, g(A.CLEp("E")), A.CLEp("E"), chB + [co.H])], A.CLE2("E", "b'", "u'", "w'", "y'"))
        r = rsp_chain(co, p2, ["b'", "u'", "w'", "y'"], [q2, q3, q4, q5],
                      [("_om", lambda x: "A. u' e. KEx A. w' e. KEx A. y' e. KEx %s" % A.C2b("E", x, "u'", "w'", "y'")), ("KEx", lambda x: "A. w' e. KEx A. y' e. KEx %s" % A.C2b("E", q2, x, "w'", "y'")),
                       ("KEx", lambda x: "A. y' e. KEx %s" % A.C2b("E", q2, q3, x, "y'")), ("KEx", lambda x: A.C2b("E", q2, q3, q4, x))],
                      [co.get("%s e. _om" % q2), co.get("%s e. KEx" % q3), co.get("%s e. KEx" % q4), co.get("%s e. KEx" % q5)])
        return co.st("mpd", [co.get("%s e. ( 2nd ` E )" % ENT2), r], GL2)

    def pnew2(cn):
        chn = chB + [cn.H]
        VALS = [RLj(CV), RHj(CV), RYj(CV)]

        def pg(ce, ch2):
            eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT2, EL(CV))), [q2, q3, q4, q5], ["M"] + VALS)
            g3 = rsp_at(p, ce, XV, CV, Mm, RLB, up(p, uRL, "A. %s e. %s %s" % (XV, Mm, RLB(XV)), chn + ch2), ce.get("%s e. %s" % (CV, Mm)))
            return K20.subst_goal(p, ce, g3, G3, [q3, q4, q5], VALS, eqs[1:])
        return from_ran(p, cn, ENT2, "j", Mm, EL, CV, pg, GL2)
    gB = cases(cB, ENT2, B1, "( 2nd ` E )", XI2M, pold2, pnew2, GL2)
    gI = ci.st("mpd", [eb, p.st("ex", [gB], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT2, B1, GL2))], GL2)
    BODY2 = A.C2b(EXTM, q2, q3, q4, q5)
    r1 = p.st("ralrimiva", [p.st("ex", [gI], "( %s -> %s )" % (cq.H, BODY2))], "( %s -> A. %s e. KEx %s )" % (cq3.H, q5, BODY2))
    c2 = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, A.CLE2(EXTM, q2, q3, q4, q5)))
    c.st("jca", [c1, c2], CLEq(EXTM))
    p.done()


if __name__ == "__main__":
    gen_kmextevr()
    gen_kclecbq()
    gen_kmextclr()
    open("k52a.msrc", "w").write("\n".join(kh.L) + "\n")
