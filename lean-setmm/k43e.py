#!/usr/bin/env python3
"""Step 4c, M4 (k43, fifth part): the typing of the recursor's value of
former ` E ` of a mutual block ( kmvrbtyp , from k28o's kvrbtyp): the value
of ` KMvrb ` at the level valuation ` s ` lies in the value of the recursor
type ` ( D KMrt E ) ` , under the semantic hypotheses of ` kmvrbpt ` , the
names of the formers in ` _om ` ( ` INM ` ) and the recursive fields'
conditions of every constructor ( ` MKALL ` , from k41d's ` kmmnr ` ).
Writes k43e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import D1, D2, D3, FD, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k15d import fd_of
from k16a import BD, DM, INSL, SPA
from k16c import XTl, KIl
from k16d import fvmpt_at, elnn_l, kps_le_n, CUl, nnacl_l
from k40b import FORM
from k41h import Pp, NF, Mm, USp, Ae, Qe, Ie, Os, MOFF, Cs, Fs, Ks
from k41a import Bs
from k41e import KMIDX_H, kmidx_out, As, Qq, Is, NN, MTp, A1p
from k41f import RTGm, NRm, KMRTGSH_H, KMRTGSH_C, R1, A1z, GG, GH
from k41g import MTF, MTk, MNRF, MNR, RTG2 as RTGk
import k41d
from k42m import OWN
import k42a
import k43a
from k43b import KMVRBPT_H, SEMm, GCo, GC, TB, SUBm
from k43d import KMVRBPT_C, FRBx, BBx, RTG2
from karith import Arith

assert RTGk == RTG2
INM = "A. e e. %s %s e. _om" % (NF, Ie("e"))
MKALL = "A. j' e. %s %s" % (Mm, tinst(k41d.MKJ, {"J": "j'"}))
FB = lambda e: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Ae(e), Qe(e), KPS(Ae(e), "( %s +o %s )" % (Pp, Qe(e))))
assert FORM == "A. e e. %s %s" % (NF, FB("e"))
KVT_H = ((("D e. _V", "s e. %s" % D1), ("T e. %s" % D3, "U e. %s" % D3), ("%s e. _om" % Pp, "%s e. _om" % Mm, "%s e. _om" % NF)), (k43a.PARU, MKALL, INM), SEMm)
KRT = "( D KMrt E )"
VRBs = "( %s ` s )" % k42a.MVRB("D", "E", "T", "U")
KMVRBTYP_C = "%s e. %s" % (VRBs, KIl(KRT, R0, "s", "U"))
XR = XTl(RTG2, NRm, R0, "s", "U")
KO = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % kmidx_out()
GG2, GH2 = TB(GG), TB(GH)
SPAc = lambda j: SPA(Bs(j), Qe(Os(j)))
assert GG2 == "A. k e. %s ( %s ` k ) e. KEx" % (Mm, MNRF) and GH2 == "A. k e. %s ( %s ` k ) e. KEx" % (NF, MTF)


def former_facts(p, c, e, eN):
    """( c.H -> ... ) for former e with label eN : e e. NF ; needs D , P , M , NF , FORM , INM in context"""
    g = c.get
    sN = g("%s e. _om" % NF)
    fb = rsp_at(p, c, "e", e, NF, FB, g(FORM), eN)
    inm = rsp_at(p, c, "e", e, NF, lambda x: "%s e. _om" % Ie(x), g(INM), eN)
    kb = c.st("syl2anc", [sN, eN, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (NF, e, NF, MOFF(e), NF, NF, MOFF(e), e))],
               "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (MOFF(e), NF, NF, MOFF(e), e))
    return {"%s e. KEx" % Ae(e): c.st("simp1d", [fb], "%s e. KEx" % Ae(e)), "%s e. _om" % Qe(e): c.st("simp2d", [fb], "%s e. _om" % Qe(e)),
            KPS(Ae(e), "( %s +o %s )" % (Pp, Qe(e))): c.st("simp3d", [fb], KPS(Ae(e), "( %s +o %s )" % (Pp, Qe(e)))),
            "%s e. _om" % Ie(e): inm, "%s e. _om" % e: elnn_l(p, c, e, eN, NF, sN),
            "%s e. _om" % MOFF(e): elnn_l(p, c, MOFF(e), c.st("simpld", [kb], "%s e. %s" % (MOFF(e), NF)), NF, sN)}


def gen_kmvrbtyp():
    p = P("kmvrbtyp", "The value of the recursor of former ` E ` of a mutual block lies in the value of the recursor type, at constant "
          "values ` U ` that give the type formers and the constructors their values, under semantic hypotheses on the block.")
    c = Ctx(p, KVT_H)
    g = c.get
    assert "z'" not in c.H.split() and "q0" not in c.H.split()
    sS, sT, sU, sD = g("s e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V")
    sP, sM, sN = g("%s e. _om" % Pp), g("%s e. _om" % Mm), g("%s e. _om" % NF)
    eN = g("E e. %s" % NF)
    facts = former_facts(p, c, "E", eN)
    sE = facts["E e. _om"]
    assert "%s e. KEx" % As in facts and KPS(As, NN) in facts and "%s e. _om" % Is in facts
    # the parameters' binder types, from former (/)
    on = c.st("syl", [sN, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (NF, NF))], "%s e. On" % NF)
    n0 = c.st("syl", [eN, p.st("ne0i", [], "( E e. %s -> %s =/= (/) )" % (NF, NF))], "%s =/= (/)" % NF)
    z0N = c.st("mpbird", [n0, c.st("syl", [on, p.st("on0eln0", [], "( %s e. On -> ( (/) e. %s <-> %s =/= (/) ) )" % (NF, NF, NF))], "( (/) e. %s <-> %s =/= (/) )" % (NF, NF))], "(/) e. %s" % NF)
    f0 = former_facts(p, c, "(/)", z0N)
    NN0 = "( %s +o %s )" % (Pp, Qe("(/)"))
    nn0 = nnacl_l(p, c, Pp, sP, Qe("(/)"), f0["%s e. _om" % Qe("(/)")])
    A10 = INSL(Ae("(/)"), USp)
    assert A10 == A1z
    us = c.st("a1i", [p.st("kmexus", [], "%s e. ( ( KLv ` _om ) ^m _om )" % USp)], "%s e. ( ( KLv ` _om ) ^m _om )" % USp)
    O1z = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (A10, KPS(A10, NN0), NN0, DM(A10, "k"), INSL(DM(Ae("(/)"), "k"), USp), BD(A10, NN0), INSL(BD(Ae("(/)"), NN0), USp))
    o1 = c.st("syl2anc", [c.st("3jca", [f0["%s e. KEx" % Ae("(/)")], nn0, f0[KPS(Ae("(/)"), NN0)]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Ae("(/)"), NN0, KPS(Ae("(/)"), NN0))), us,
                          p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. ( ( KLv ` _om ) ^m _om ) ) -> %s )" % (Ae("(/)"), NN0, KPS(Ae("(/)"), NN0), USp, O1z))], O1z)
    A = Arith(p, c, {Pp: sP, Qe("(/)"): f0["%s e. _om" % Qe("(/)")]})
    facts["%s e. KEx" % A1z] = c.st("simp1d", [o1], "%s e. KEx" % A10)
    facts[KPS(A1z, Pp)] = kps_le_n(p, c, A10, Pp, NN0, None, None, A.le(Pp, NN0), c.st("simp2d", [o1], KPS(A10, NN0)))
    # the motive types
    gc, mka, own = g(GC), g(MKALL), g(OWN)

    def pgh(c2):
        ch = [c.H, c2.H]
        cN = c2.get("c e. %s" % NF)
        fc = former_facts(p, c2, "c", cN)
        fc["D e. _V"] = up(p, sD, "D e. _V", ch)
        HC = tinst(KMIDX_H, {"E": "c"})
        ki = kasm.apply(p, c2, "kmidx", HC, tinst(KO, {"E": "c"}), fc)
        O5 = tinst(kmidx_out()[4], {"E": "c"})
        mk = c2.st("simp1d", [c2.st("simprd", [c2.st("simprd", [ki], "( %s /\\ %s )" % (tinst(kmidx_out()[3], {"E": "c"}), O5))], O5)], "%s e. KEx" % MTk("c"))
        assert tinst(MTp, {"E": "c"}) == MTk("c")
        fv = fvmpt_at(p, c2, "c'", MTF, MTk, "c", fc["c e. _om"], p.st("fvex", [], "%s e. _V" % MTk("c")))
        return c2.st("eqeltrd", [fv, mk], "( %s ` c ) e. KEx" % MTF)
    facts[GH2] = ral_intro(p, c, "k", "c", NF, lambda k: "( %s ` %s ) e. KEx" % (MTF, k), pgh)

    # the minor premises
    def pgg(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        cM = c2.get("c e. %s" % Mm)
        cO = elnn_l(p, c2, "c", cM, Mm, L(sM, "%s e. _om" % Mm))
        gca = rsp_at(p, c2, "j'", "c", Mm, GCo, L(gc, GC), cM)
        oN = rsp_at(p, c2, "o", "c", Mm, lambda o: "%s e. %s" % (Os(o), NF), L(own, OWN), cM)
        fo = former_facts(p, c2, Os("c"), oN)
        g1 = c2.st("simpld", [gca], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))
        GC2 = "( %s e. _om /\\ %s /\\ %s )" % (Ks("c"), KPS(Cs("c"), "( %s +o %s )" % (Pp, Fs("c"))), SPAc("c"))
        g2 = c2.st("simprd", [gca], GC2)
        fx = {"c e. _om": cO, "%s e. KEx" % Cs("c"): c2.st("simpld", [g1], "%s e. KEx" % Cs("c")), "%s e. _om" % Fs("c"): c2.st("simprd", [g1], "%s e. _om" % Fs("c")),
              "%s e. _om" % Ks("c"): c2.st("simp1d", [g2], "%s e. _om" % Ks("c")), KPS(Cs("c"), "( %s +o %s )" % (Pp, Fs("c"))): c2.st("simp2d", [g2], KPS(Cs("c"), "( %s +o %s )" % (Pp, Fs("c")))),
              SPAc("c"): c2.st("simp3d", [g2], SPAc("c")), "%s e. _om" % Qe(Os("c")): fo["%s e. _om" % Qe(Os("c"))], "%s e. _om" % MOFF(Os("c")): fo["%s e. _om" % MOFF(Os("c"))],
              tinst(k41d.MKJ, {"J": "c"}): rsp_at(p, c2, "j'", "c", Mm, lambda j: tinst(k41d.MKJ, {"J": j}), L(mka, MKALL), cM)}
        MH = tinst(k41d.KMNR_H, {"J": "c", "S": "s"})
        MC = tinst(k41d.KMNR_C, {"J": "c", "S": "s"})
        km = kasm.apply(p, c2, "kmmnr", MH, MC, fx)
        MC2 = tinst("( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx )" % (k41d.RESJ("J"), k41d.RC1, k41d.MNRk("J")), {"J": "c", "S": "s"})
        mk = c2.st("simp3d", [c2.st("simp2d", [km], MC2)], "%s e. KEx" % MNR("c"))
        fv = fvmpt_at(p, c2, "a'", MNRF, MNR, "c", cO, p.st("fvex", [], "%s e. _V" % MNR("c")))
        return c2.st("eqeltrd", [fv, mk], "( %s ` c ) e. KEx" % MNRF)
    facts[GG2] = ral_intro(p, c, "k", "c", Mm, lambda k: "( %s ` %s ) e. KEx" % (MNRF, k), pgg)
    # the recursor's value
    BODY0 = k42a.MVRBbody("D", "E", "T", "U")
    BODYs = CUl(KRT, NRm, FRBx, R0, "s", "U")
    assert BODY0 == "( s e. %s |-> %s )" % (D1, BODYs)
    MV = k42a.MVRB("D", "E", "T", "U")
    eV, tV, uV = c.st("elexd", [sE], "E e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sU], "U e. _V")
    vrv = c.st("syl2anc", [c.st("jca", [sD, eV], "( D e. _V /\\ E e. _V )"), c.st("jca", [tV, uV], "( T e. _V /\\ U e. _V )"),
                           p.st("kmvrbval", [], "( ( ( D e. _V /\\ E e. _V ) /\\ ( T e. _V /\\ U e. _V ) ) -> %s = %s )" % (MV, BODY0))], "%s = %s" % (MV, BODY0))
    v1 = c.st("fveq1d", [vrv], "%s = ( %s ` s )" % (VRBs, BODY0))
    v2 = c.st("sylancl", [sS, p.st("fvex", [], "%s e. _V" % BODYs), p.st("fvmpt2", [p.st("eqid", [], "%s = %s" % (BODY0, BODY0))], "( ( s e. %s /\\ %s e. _V ) -> ( %s ` s ) = %s )" % (D1, BODYs, BODY0, BODYs))],
              "( %s ` s ) = %s" % (BODY0, BODYs))
    vS = c.st("eqtrd", [v1, v2], "%s = %s" % (VRBs, BODYs))
    kr = c.st("syl2anc", [sD, sE, p.st("kmrtrg", [], "( ( D e. _V /\\ E e. _om ) -> %s = %s )" % (KRT, RTG2))], "%s = %s" % (KRT, RTG2))
    vS2, _ = rw(p, c, vS, "%s = %s" % (VRBs, BODYs), kr, KRT, RTG2)
    CUV = CUl(RTG2, NRm, FRBx, R0, "s", "U")
    # FRB e. FD
    IFGd = "if ( %s e. LW , %s , (/) )" % (BBx, BBx)
    cx = Ctx(p, (c.t, "x' e. %s" % D2))
    cy = Ctx(p, (cx.t, "%s e. LW" % BBx))
    cn = Ctx(p, (cx.t, "-. %s e. LW" % BBx))
    ifl = p.st("ifclda", [cy.get("%s e. LW" % BBx), cn.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( %s -> %s e. LW )" % (cx.H, IFGd))
    frD = fd_of(p, c, FRBx, "x'", IFGd, ifl)
    # every reached valuation (kmvrbpt)

    def pz(c2):
        ch = [c.H, c2.H]
        fx = dict((k_, up(p, v_, k_, ch)) for k_, v_ in facts.items())
        miss = kasm.missing(c2, KMVRBPT_H, fx)
        assert not miss, [m_[:150] for m_ in miss]
        return kasm.apply(p, c2, "kmvrbpt", KMVRBPT_H, KMVRBPT_C, fx)
    BQ = lambda q: "( %s ` %s ) e. %s" % (FRBx, q, KIl(BD(RTG2, NRm), q, "s", "U"))
    allq = ral_intro(p, c, "q0", "z'", XR, BQ, pz)
    kr2 = kasm.apply(p, c, "kmrtgsh", TB(KMRTGSH_H), TB(KMRTGSH_C), facts)
    r1 = c.st("simp1d", [kr2], TB(R1))
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RTG2), c.st("simprd", [r1], KPS(RTG2, NRm))
    # kcutyp with its bound variables renamed: FRB binds e and q
    KPk = lambda e: tinst(KPS(e, NRm), {"k": "k0"})
    KCb = lambda e, r: "( ( %s /\\ A. q0 e. %s ( %s ` q0 ) e. %s ) -> %s e. %s )" % (KPk(e), XTl(e, NRm, r, "s", "U"), FRBx, KIl(BD(e, NRm), "q0", "s", "U"), CUl(e, NRm, FRBx, r, "s", "U"), KIl(e, r, "s", "U"))
    KCc = "( ( s e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FRBx, FD)
    A2 = Arith(p, c, {Pp: sP, Qq: facts["%s e. _om" % Qq], Mm: sM, NF: sN})
    nrom = A2.mem(NRm)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    ALLK = "A. e0 e. KEx A. l0 e. %s %s" % (D2, KCb("e0", "l0"))
    k0 = c.st("sylc", [nrom, c.st("jca", [c.st("jca", [sS, sU], "( s e. %s /\\ U e. %s )" % (D1, D3)), frD], KCc), p.st("kcutyp", [], "( %s e. _om -> ( %s -> %s ) )" % (NRm, KCc, ALLK))], ALLK)
    k1 = rsp_at(p, c, "e0", RTG2, "KEx", lambda e: "A. l0 e. %s %s" % (D2, KCb(e, "l0")), k0, rtK)
    kc = rsp_at(p, c, "l0", R0, D2, lambda r: KCb(RTG2, r), k1, r0)
    KB = lambda k: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (RTG2, k)
    assert KPS(RTG2, NRm) == "A. k e. %s %s" % (NRm, KB("k")) and KPk(RTG2) == "A. k0 e. %s %s" % (NRm, KB("k0"))
    kpk = c.st("sylib", [kpRT, p.st("cbvralvw", [p.st("!cong", [], "( k = k0 -> ( %s <-> %s ) )" % (KB("k"), KB("k0")))], "( %s <-> %s )" % (KPS(RTG2, NRm), KPk(RTG2)))], KPk(RTG2))
    ct = c.st("mpd", [c.st("jca", [kpk, allq], "( %s /\\ A. q0 e. %s ( %s ` q0 ) e. %s )" % (KPk(RTG2), XR, FRBx, KIl(BD(RTG2, NRm), "q0", "s", "U"))), kc], "%s e. %s" % (CUV, KIl(RTG2, R0, "s", "U")))
    t1 = c.st("eqeltrd", [vS2, ct], "%s e. %s" % (VRBs, KIl(RTG2, R0, "s", "U")))
    rw(p, c, t1, "%s e. %s" % (VRBs, KIl(RTG2, R0, "s", "U")), c.st("eqcomd", [kr], "%s = %s" % (RTG2, KRT)), RTG2, KRT)
    p.done()


if __name__ == "__main__":
    gen_kmvrbtyp()
    open("k43e.msrc", "w").write("\n".join(kh.L) + "\n")
