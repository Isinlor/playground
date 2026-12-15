#!/usr/bin/env python3
"""Step 4a (k21, third part): the semantic hypotheses of the environment
step from derivable judgments and Lean's conditions ( ksems , with
kgkx for the index arguments being expressions), and the environment step
with those conditions in place of the semantic hypotheses ( kindexa ).
Writes k21c.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import KPS, rw, up
from k13c import ral_intro, rsp_at
from kasm import tsub, tinst, apply
from k16a import BD
from k16b import HD_t, GC, GCo, Cs, Fs, Ks, Bs, Pp, Qq, Mm, NN
import k16d as VR_
import k20c as K20
from k20c import CV, GCF
import k20d as K20D
import k20e as K20E
import k21a as K21A
import k21b as K21B
import k15d as VC_
del kh.L[:]
VC_TYPX = lambda: VC_.TYPX

SPA_ = lambda E, m: "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (m, E)
KGKX = "A. k e. N ( %s ` k ) e. KEx" % GCF("B", "N")


def gen_kgkx():
    p = P("kgkx", "The arguments of an application spine, listed from the first, are expressions.")
    c = Ctx(p, ("B e. KEx", "N e. _om", SPA_("B", "N")))
    kx = c.st("syl3anc", [c.get("B e. KEx"), c.get("N e. _om"), c.get(SPA_("B", "N")), p.st("kspex", [], "( ( B e. KEx /\\ N e. _om /\\ %s ) -> ( ( B KSp N ) e. KEx /\\ A. o e. N ( B KAg o ) e. KEx ) )" % SPA_("B", "N"))],
              "( ( B KSp N ) e. KEx /\\ A. o e. N ( B KAg o ) e. KEx )")
    ag = c.st("simprd", [kx], "A. o e. N ( B KAg o ) e. KEx")
    G = GCF("B", "N")
    BODY = lambda x: "( B KAg ( KSb ` <. N , suc %s >. ) )" % x

    def pk(c2):
        nN, kN = c2.get("N e. _om"), c2.get("k e. N")
        K1 = "( KSb ` <. N , suc k >. )"
        sb = c2.st("syl2anc", [nN, kN, p.st("ksbre", [], "( ( N e. _om /\\ k e. N ) -> ( %s e. N /\\ ( KSb ` <. N , suc %s >. ) = k ) )" % (K1, K1))], "( %s e. N /\\ ( KSb ` <. N , suc %s >. ) = k )" % (K1, K1))
        a = rsp_at(p, c2, "o", K1, "N", lambda o: "( B KAg %s ) e. KEx" % o, up(p, ag, "A. o e. N ( B KAg o ) e. KEx", [c.H, c2.H]), c2.st("simpld", [sb], "%s e. N" % K1))
        ko = c2.st("syl2anc", [kN, nN, p.st("elnn", [], "( ( k e. N /\\ N e. _om ) -> k e. _om )")], "k e. _om")
        fv = c2.st("syl", [ko, p.st("fvmpt", [p.st("!cong", [], "( c' = k -> %s = %s )" % (BODY("c'"), BODY("k"))), p.st("eqid", [], "%s = %s" % (G, G)), p.st("ovex", [], "%s e. _V" % BODY("k"))],
                                     "( k e. _om -> ( %s ` k ) = %s )" % (G, BODY("k")))], "( %s ` k ) = %s" % (G, BODY("k")))
        return c2.st("eqeltrd", [fv, a], "( %s ` k ) e. KEx" % G)
    ral_intro(p, c, "k", "k", "N", lambda k: "( %s ` %s ) e. KEx" % (G, k), pk)
    p.done()


Z0L = "<. (/) , (/) >."
UBA = "( %s = %s \\/ %s )" % (K21A.USx, Z0L, K21A.UBH)
TJ = "A. j e. %s %s" % (Mm, tsub(K21A.KTYPX_H[1], {"J": "j", "G": K20.GJ("j")}))
KSEMS_H = (("T KMod F", (HD_t[0], GC), (K20.UNIFd, K20.SHI[1], K20.SHJ)), (UBA, K21B.LEC, TJ))


def gen_ksems():
    p = P("ksems", "The semantic hypotheses of the environment step at every level valuation: the universe bounds of the fields, the subsingleton condition of large elimination from a Prop, and the typing of the result types' arguments.")
    c = Ctx(p, KSEMS_H)
    g = c.get
    ZS = "e'"
    G2 = lambda j: "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (Ks(j), KPS(Cs(j), "( %s +o %s )" % (Pp, Fs(j))), Qq, Bs(j))

    def pe(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        eD = c2.get("%s e. %s" % (ZS, D1))
        UBe = K21A.UBSs(ZS)
        # the universe bounds
        cz = Ctx(p, (c2.t, "%s = %s" % (K21A.USx, Z0L)))
        e0 = cz.st("eqtrd", [cz.st("fveq1d", [cz.st("fveq2d", [cz.get("%s = %s" % (K21A.USx, Z0L))], "( KEv ` %s ) = ( KEv ` %s )" % (K21A.USx, Z0L))], "%s = ( ( KEv ` %s ) ` %s )" % (K21A.EVu(ZS), Z0L, ZS)),
                             cz.st("syl", [up(p, eD, "%s e. %s" % (ZS, D1), [c2.H, cz.H]), p.st("kev0v", [], "( %s e. %s -> ( ( KEv ` %s ) ` %s ) = (/) )" % (ZS, D1, Z0L, ZS))], "( ( KEv ` %s ) ` %s ) = (/)" % (Z0L, ZS))], "%s = (/)" % K21A.EVu(ZS))
        ne = cz.st("mpbird", [e0, cz.st("a1i", [p.st("nne", [], "( -. %s =/= (/) <-> %s = (/) )" % (K21A.EVu(ZS), K21A.EVu(ZS)))], "( -. %s =/= (/) <-> %s = (/) )" % (K21A.EVu(ZS), K21A.EVu(ZS)))], "-. %s =/= (/)" % K21A.EVu(ZS))
        assert UBe.startswith("( %s =/= (/) -> " % K21A.EVu(ZS))
        uz = cz.st("pm2.21d", [ne], UBe)
        cu = Ctx(p, (c2.t, K21A.UBH))
        ku = apply(p, cu, "kubs", K21A.KUBS_H, K21A.KUBS, {})
        uu = rsp_at(p, cu, "s", ZS, D1, K21A.UBSs, ku, up(p, eD, "%s e. %s" % (ZS, D1), [c2.H, cu.H]))
        ub = c2.st("mpjaod", [p.st("ex", [uz], "( %s -> ( %s = %s -> %s ) )" % (c2.H, K21A.USx, Z0L, UBe)), p.st("ex", [uu], "( %s -> ( %s -> %s ) )" % (c2.H, K21A.UBH, UBe)), c2.get(UBA)], UBe)
        # large elimination from a Prop, at the instantiated levels
        SGe = tsub(VR_.SGp, {"S": ZS})
        USp = K20.USp
        SGje = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` %s ) )" % (USp, ZS)
        a = c2.st("syl2anc", [eD, c2.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, VR_.UL))], "%s e. %s" % (USp, VR_.UL)),
                              p.st("kusucl", [], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (ZS, D1, USp, VR_.UL, SGje, D1))], "%s e. %s" % (SGje, D1))
        bod = lambda v: "( ( KEv ` ( %s ` %s ) ) ` %s )" % (USp, v, ZS)
        ej = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> %s = %s )" % (bod("j"), bod("j'")))], "%s = %s" % (SGje, SGe))
        sgD = c2.st("eqeltrrd", [c2.st("a1i", [ej], "%s = %s" % (SGje, SGe)), a], "%s e. %s" % (SGe, D1))
        hl = apply(p, c2, "khle", tinst(K21B.KHLE_H, {"S": SGe}), tsub(K21B.KHLE, {"S": SGe}), {"%s e. %s" % (SGe, D1): sgD})
        assert tsub(K21B.KHLE, {"S": SGe}) == tsub(K20.HLEs, {"S": ZS})
        # the arguments of the result types

        def pj(c3):
            ch3 = ch2 + [c3.H]
            mM = c3.get("%s e. %s" % (CV, Mm))
            gc = rsp_at(p, c3, "j'", CV, Mm, GCo, c3.get(GC), mM)
            g1 = c3.st("simpld", [gc], "( %s e. KEx /\\ %s e. _om )" % (Cs(CV), Fs(CV)))
            cK, fF = c3.st("simpld", [g1], "%s e. KEx" % Cs(CV)), c3.st("simprd", [g1], "%s e. _om" % Fs(CV))
            NJ = "( %s +o %s )" % (Pp, Fs(CV))
            kpC = c3.st("simp2d", [c3.st("simprd", [gc], G2(CV))], KPS(Cs(CV), NJ))
            nj = c3.st("syl2anc", [c3.get("%s e. _om" % Pp), fF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Fs(CV), NJ))], "%s e. _om" % NJ)
            nn = c3.st("syl2anc", [c3.get("%s e. _om" % Pp), c3.get("%s e. _om" % Qq), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
            bK = c3.st("syl3anc", [cK, nj, kpC, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs(CV), NJ, KPS(Cs(CV), NJ), Bs(CV)))], "%s e. KEx" % Bs(CV))
            shj = rsp_at(p, c3, "j", CV, Mm, lambda j: "( %s /\\ %s /\\ %s )" % (K20.SPNj(j), K20.SPHj(j), K20.SHPj(j)), c3.get(K20.SHJ), mM)
            spn = c3.st("simp1d", [shj], K20.SPNj(CV))
            assert K20.SPNj(CV) == SPA_(Bs(CV), NN)
            gk = c3.st("syl3anc", [bK, nn, spn, p.st("kgkx", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (Bs(CV), NN, K20.SPNj(CV), tsub(KGKX, {"B": Bs(CV), "N": NN})))], tsub(KGKX, {"B": Bs(CV), "N": NN}))
            assert tsub(KGKX, {"B": Bs(CV), "N": NN}) == K20.GKXj(CV)
            tj = rsp_at(p, c3, "j", CV, Mm, lambda j: tsub(K21A.KTYPX_H[1], {"J": j, "G": K20.GJ(j)}), c3.get(TJ), mM)
            H = tinst(K21A.KTYPX_H, {"J": CV, "G": K20.GJ(CV)})
            ty = apply(p, c3, "ktypx", H, tinst(K21A.KTYPX, {"J": CV, "G": K20.GJ(CV)}), {"%s e. KEx" % Cs(CV): cK, "%s e. _om" % NJ: nj, KPS(Cs(CV), NJ): kpC, H[1]: tj})
            TYs = lambda s_: tsub(VC_TYPX(), {"S": s_, "J": CV, "G": K20.GJ(CV)})
            assert tinst(K21A.KTYPX, {"J": CV, "G": K20.GJ(CV)}) == "A. s e. %s %s" % (D1, TYs("s"))
            te = rsp_at(p, c3, "s", ZS, D1, TYs, ty, up(p, eD, "%s e. %s" % (ZS, D1), [c2.H, c3.H]))
            assert TYs(ZS) == K20.TYPXj(CV, ZS)
            return c3.st("jca", [gk, te], "( %s /\\ %s )" % (K20.GKXj(CV), K20.TYPXj(CV, ZS)))
        aj = ral_intro(p, c2, "j", CV, Mm, lambda j: "( %s /\\ %s )" % (K20.GKXj(j), K20.TYPXj(j, ZS)), pj)
        return c2.st("3jca", [ub, hl, aj], K20.SEMB(ZS))
    ral_intro(p, c, "l'", ZS, D1, K20.SEMB, pe)
    p.done()



ADMS = tinst((UBA, K21B.LEC, TJ), {"F": "E"})
KH = K20E.KINDX_H
assert KH[2][1][1] == K20.SEMS
KINDXA_H = (KH[0], KH[1], (KH[2][0], (KH[2][1][0], ADMS)))


def gen_kindexa():
    p = P("kindexa", "An environment with a model, extended by an inductive declaration that passes Lean's checks (fresh names, shapes, field universes, large elimination, derivable typing of the result types' arguments), has a model.")
    c = Ctx(p, KINDXA_H)
    sem = apply(p, c, "ksems", tinst(KSEMS_H, {"F": "E"}), K20.SEMS, {})
    apply(p, c, "kindex", KH, K20E.KINDX, {K20.SEMS: sem})
    p.done()


if __name__ == "__main__":
    gen_kgkx()
    gen_ksems()
    gen_kindexa()
    open("k21c.msrc", "w").write("\n".join(kh.L) + "\n")
