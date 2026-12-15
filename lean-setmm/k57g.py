#!/usr/bin/env python3
"""Step 4e (k57, seventh part): the arguments of the projections' types
and the projections' values applied to bound variables.  kgqex: the
arguments ` GQ ` that instantiate the constructor's type in ` KPy ` (the
parameters as bound variables, then the projection constants applied to
the parameters and ` s ` ) are expressions.  kfpfd: the body of a
projection's value is a function from valuations to ` LW ` .  kpjv: a
projection constant whose value is ` KVp ` , applied to the parameters and
` s ` (bound variables), has the value of that body at the valuation.
Writes k57g.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import FD, W, KI, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16b import Pp, US1, KLO
from k16c import XTl
from k17c import us1_klo
import k56tpl as E
from k56a import FPf, CMP, tsub as ttok
import k57a
from k57c import NF
from kasm import apply
del kh.L[:]

GQ = ttok(E.GQ.pr(), {"d": "D", "n": "N"})
KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
PJs = lambda m: "( ( KBa ` <. <. 2o , <. ( N ` %s ) , %s >. >. , suc %s >. ) ` (/) )" % (m, US1, Pp)
BVs = lambda m: "<. (/) , %s >." % m
GQb = lambda b: "if ( %s e. %s , %s , %s )" % (b, Pp, BVs(KSB(Pp, b)), PJs(KSB(b, Pp)))
assert GQ == "( a' e. _om |-> %s )" % GQb("a'"), GQ
NPF = "( %s +o %s )" % (Pp, NF)
KGQEX_H = (("%s e. _om" % Pp, "%s e. _om" % NF), "A. j e. %s ( N ` j ) e. _om" % NF)
KGQEX = "A. a e. %s ( %s ` a ) e. KEx" % (NPF, GQ)


def gq_at(p, c, b, bo):
    """( H -> ( GQ ` b ) = GQb(b) ) from ( H -> b e. _om )"""
    return c.st("syl", [bo, p.st("fvmpt", [p.st("!cong", [], "( a' = %s -> %s = %s )" % (b, GQb("a'"), GQb(b))), p.st("eqid", [], "%s = %s" % (GQ, GQ)),
                                           p.st("ifex", [p.st("opex", [], "%s e. _V" % BVs(KSB(Pp, b))), p.st("fvex", [], "%s e. _V" % PJs(KSB(b, Pp)))], "%s e. _V" % GQb(b))],
                                    "( %s e. _om -> ( %s ` %s ) = %s )" % (b, GQ, b, GQb(b)))], "( %s ` %s ) = %s" % (GQ, b, GQb(b)))


def pj_ex(p, c, m, nm):
    """( H -> PJs(m) e. KEx ) from ( H -> ( N ` m ) e. _om )"""
    h1 = "<. 2o , <. ( N ` %s ) , %s >. >." % (m, US1)
    hk = c.st("syl2anc", [nm, c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( ( N ` %s ) e. _om /\\ %s e. %s ) -> %s e. KEx )" % (m, US1, KLO, h1))], "%s e. KEx" % h1)
    sp = c.st("syl", [c.get("%s e. _om" % Pp), p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Pp, Pp))], "suc %s e. _om" % Pp)
    return c.st("syl3anc", [hk, sp, c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("kbaex", [], "( ( %s e. KEx /\\ suc %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (h1, Pp, PJs(m)))],
                "%s e. KEx" % PJs(m))


def gen_kgqex():
    p = P("kgqex", "The arguments that instantiate the constructor's type in the type of a projection constant are expressions.")
    c = Ctx(p, KGQEX_H)
    sP, sF, nm = c.get("%s e. _om" % Pp), c.get("%s e. _om" % NF), c.get(KGQEX_H[1])
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)

    def pb(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bN = c2.get("b e. %s" % NPF)
        bo = c2.st("syl2anc", [bN, L(pn, "%s e. _om" % NPF), p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NPF, NPF))], "b e. _om")
        fv = gq_at(p, c2, "b", bo)
        c3 = Ctx(p, (c2.t, "b e. %s" % Pp))
        kk = c3.st("simpld", [c3.st("syl2anc", [up(p, sP, "%s e. _om" % Pp, ch + [c3.H]), c3.get("b e. %s" % Pp), p.st("ksbkg", [], "( ( %s e. _om /\\ b e. %s ) -> ( %s e. _om /\\ ( b +o %s ) = %s ) )" % (Pp, Pp, KSB(Pp, "b"), KSB(Pp, "b"), Pp))],
                                         "( %s e. _om /\\ ( b +o %s ) = %s )" % (KSB(Pp, "b"), KSB(Pp, "b"), Pp))], "%s e. _om" % KSB(Pp, "b"))
        bvk = c3.st("syl", [kk, p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (KSB(Pp, "b"), BVs(KSB(Pp, "b"))))], "%s e. KEx" % BVs(KSB(Pp, "b")))
        c4 = Ctx(p, (c2.t, "-. b e. %s" % Pp))
        ch4 = ch + [c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        M = KSB("b", Pp)
        ge = c4.st("syl3anc", [L4(sP, "%s e. _om" % Pp), up(p, bo, "b e. _om", [c2.H, c4.H]), c4.get("-. b e. %s" % Pp),
                               p.st("ksbge", [], "( ( %s e. _om /\\ b e. _om /\\ -. b e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = b ) )" % (Pp, Pp, M, Pp, M))], "( %s e. _om /\\ ( %s +o %s ) = b )" % (M, Pp, M))
        mo = c4.st("simpld", [ge], "%s e. _om" % M)
        pm = c4.st("simprd", [ge], "( %s +o %s ) = b" % (Pp, M))
        bN4 = up(p, bN, "b e. %s" % NPF, [c2.H, c4.H])
        pmN = c4.st("eqeltrd", [pm, bN4], "( %s +o %s ) e. %s" % (Pp, M, NPF))
        mN = c4.st("mpbird", [pmN, c4.st("syl3anc", [mo, L4(sF, "%s e. _om" % NF), L4(sP, "%s e. _om" % Pp), p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. %s ) )" % (M, NF, Pp, M, NF, Pp, M, NPF))],
                                             "( %s e. %s <-> ( %s +o %s ) e. %s )" % (M, NF, Pp, M, NPF))], "%s e. %s" % (M, NF))
        nmM = rsp_at(p, c4, "j", M, NF, lambda j: "( N ` %s ) e. _om" % j, L4(nm, KGQEX_H[1]), mN)
        pjk = pj_ex(p, c4, M, nmM)
        ic = p.st("ifclda", [bvk, pjk], "( %s -> %s e. KEx )" % (c2.H, GQb("b")))
        return c2.st("eqeltrd", [fv, ic], "( %s ` b ) e. KEx" % GQ)
    ral_intro(p, c, "a", "b", NPF, lambda a: "( %s ` %s ) e. KEx" % (GQ, a), pb)
    p.done()


FPD = lambda K: "%s e. %s" % (FPf(K), FD)


def gen_kfpfd():
    p = P("kfpfd", "The body of a projection's value is a function from valuations to ` LW ` .")
    c = Ctx(p, "z e. %s" % D2)
    CM = CMP("z", "K")
    i1 = p.st("simpr", [], "( ( z e. %s /\\ %s e. LW ) -> %s e. LW )" % (D2, CM, CM))
    i2 = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( z e. %s /\\ -. %s e. LW ) -> (/) e. LW )" % (D2, CM))
    ic = p.st("ifclda", [i1, i2], "( z e. %s -> if ( %s e. LW , %s , (/) ) e. LW )" % (D2, CM, CM))
    f = p.st("fmpti", [p.st("eqid", [], "%s = %s" % (FPf("K"), FPf("K"))), ic], "%s : %s --> LW" % (FPf("K"), D2))
    m = p.st("elmap", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2)], "( %s e. %s <-> %s : %s --> LW )" % (FPf("K"), FD, FPf("K"), D2))
    p.st("mpbir", [f, m], FPD("K"))
    p.done()


PYJ = "( ( D KPy N ) ` J )"
KVPJ = "( KVp ` <. D , <. N , <. J , U >. >. >. )"
KPJV_H = (("S e. %s" % D1, "U e. %s" % D3, ("D e. _V", "N e. _V", "J e. _om")),
          ("( U ` ( N ` J ) ) = %s" % KVPJ, ("%s e. _om" % Pp, "%s e. KEx" % PYJ, KPS(PYJ, "suc %s" % Pp)), "Z e. %s" % XTl(PYJ, "suc %s" % Pp, R0, "S", "U")))
KPJV = "%s = ( %s ` Z )" % (KI(PJs("J"), W("S", "Z", "U")), FPf("J"))


def gen_kpjv():
    p = P("kpjv", "A projection constant with the value ` KVp ` , applied to the parameters and ` s ` as bound variables, has the value of the projection's body at the valuation.")
    c = Ctx(p, KPJV_H)
    g = c.get
    sS, sU, sD, sN, sJ, uv, sP, pK, kpP, zX = [g(x) for x in k57a.leaves_of(KPJV_H)]
    from k56a import VPbody
    VB = VPbody("D", "N", "J", "U")
    v1 = c.st("syl2anc", [c.st("jca", [sD, sN], "( D e. _V /\\ N e. _V )"), c.st("jca", [c.st("elexd", [sJ], "J e. _V"), c.st("elexd", [sU], "U e. _V")], "( J e. _V /\\ U e. _V )"),
                          p.st("kvpval", [], "( ( ( D e. _V /\\ N e. _V ) /\\ ( J e. _V /\\ U e. _V ) ) -> %s = %s )" % (KVPJ, VB))], "%s = %s" % (KVPJ, VB))
    CUS = lambda s: "( ( KCu ` %s ) ` <. suc %s , <. %s , <. %s , <. %s , U >. >. >. >. )" % (PYJ, Pp, FPf("J"), s, R0)
    assert VB == "( s e. %s |-> %s )" % (D1, CUS("s"))
    v2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (CUS("s"), CUS("S"))), p.st("eqid", [], "%s = %s" % (VB, VB)), p.st("fvex", [], "%s e. _V" % CUS("S"))],
                                    "( S e. %s -> ( %s ` S ) = %s )" % (D1, VB, CUS("S")))], "( %s ` S ) = %s" % (VB, CUS("S")))
    hv = c.st("eqtrd", [c.st("eqtrd", [c.st("fveq1d", [uv], "( ( U ` ( N ` J ) ) ` S ) = ( %s ` S )" % KVPJ), c.st("fveq1d", [v1], "( %s ` S ) = ( %s ` S )" % (KVPJ, VB))],
                                       "( ( U ` ( N ` J ) ) ` S ) = ( %s ` S )" % VB), v2], "( ( U ` ( N ` J ) ) ` S ) = %s" % CUS("S"))
    sp = c.st("syl", [sP, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Pp, Pp))], "suc %s e. _om" % Pp)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    SRT = "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ suc %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, PYJ, Pp, KPS(PYJ, "suc %s" % Pp))
    srt = c.st("jca", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [pK, sp, kpP], "( %s e. KEx /\\ suc %s e. _om /\\ %s )" % (PYJ, Pp, KPS(PYJ, "suc %s" % Pp)))], SRT)
    zD = c.st("simpld", [c.st("syl2anc", [srt, zX, p.st("kxtshr", [], "( ( %s /\\ Z e. %s ) -> ( Z e. %s /\\ A. v e. _om ( Z ` ( suc %s +o v ) ) = ( %s ` v ) ) )" % (SRT, XTl(PYJ, "suc %s" % Pp, R0, "S", "U"), D2, Pp, R0))],
                                   "( Z e. %s /\\ A. v e. _om ( Z ` ( suc %s +o v ) ) = ( %s ` v ) )" % (D2, Pp, R0))], "Z e. %s" % D2)

    def q1(c2):
        ch = [c.H, c2.H]
        bP = c2.get("b e. suc %s" % Pp)
        bo = c2.st("syl2anc", [bP, up(p, sp, "suc %s e. _om" % Pp, ch), p.st("elnn", [], "( ( b e. suc %s /\\ suc %s e. _om ) -> b e. _om )" % (Pp, Pp))], "b e. _om")
        return c2.st("fveq2d", [c2.st("syl", [bo, p.st("nna0r", [], "( b e. _om -> ( (/) +o b ) = b )")], "( (/) +o b ) = b")], "( Z ` ( (/) +o b ) ) = ( Z ` b )")
    ag = ral_intro(p, c, "o", "b", "suc %s" % Pp, lambda o: "( Z ` ( (/) +o %s ) ) = ( Z ` %s )" % (o, o), q1)
    from kasm import tinst
    H1 = tinst(k57a.KVAPP1_H, {"U": "U", "V": "U", "H": "( N ` J )", "E": PYJ, "N": "suc %s" % Pp, "F": FPf("J"), "Z": "Z", "R": "Z", "K": "(/)"})
    facts = {"( ( U ` ( N ` J ) ) ` S ) = %s" % CUS("S"): hv, FPD("J"): c.st("a1i", [p.st("kfpfd", [], FPD("J"))], FPD("J")), "Z e. %s" % D2: zD,
             "(/) e. _om": c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), "A. o e. suc %s ( Z ` ( (/) +o o ) ) = ( Z ` o )" % Pp: ag, "suc %s e. _om" % Pp: sp}
    from kasm import build
    hb = build(p, c, H1, facts)
    kv = p.st("kvapp1", [p.st("fvex", [], "( N ` J ) e. _V")], "( %s -> %s )" % (tstr(H1), KPJV))
    c.st("syl", [hb, kv], KPJV)
    p.done()


if __name__ == "__main__":
    gen_kgqex()
    gen_kfpfd()
    gen_kpjv()
    open("k57g.msrc", "w").write("\n".join(kh.L) + "\n")
