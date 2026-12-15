#!/usr/bin/env python3
"""Step 4c, M5 (k51, first part), ported from k36a: the admissibility
leaves of a mutual block that the level leaves need, and the level leaves
of ` kmindexr ` 's context ( ` SEMT ` ) from them, at every level valuation
and every former ` W ` ( kmls0s , kmls0 ): the formers' sorts have one
value (the sort expressions are equal, ` SORTEQ ` ), the universe bound of
the fields ( ` kmg4b ` at ` KMut ` , a model of the environment with the
formers added, ` kmutmod ` ), at most one coherent tree per root when the
block is a ` Prop ` with large elimination (vacuous: ` LGE ` makes the sort
nonzero when large elimination is allowed), the former's body as a function
( ` kmfibfd ` ).  ` kmvty ` : every former's value lies in its type.
Writes k51a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr, CL
from k13b import D1, D2, D3, up, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k15b import R0
from k16a import BD, DM
from k16c import KIl
from k19a import NM, NMv, PM, knmtel_at, NTELR
import k40b
import k40d
import k40f
import k44f
from k40a import MUT as UT, MVI
from k41h import Pp, NF, Mm, Ie, Ae, Qe
from k42h import NMS
from k43b import SG as SGs
from k45d import FORM, IXA
from k45b import pick
from k30o import grp
from k33a import split_tree
import k48a
import k48b
from k48a import Y_, CVE, CE, LV
from k48b import pere_facts, cbv_all
import k50a
import k50b
from k50a import EIM, DIST, SHE, NIY, NMAE, CLAA, SHA, KMUTMOD_H, KMUTMOD
del kh.L[:]

YE = Y_
YEF = lambda s: tsub(s, {"Y": YE})
UTt = UT("D", "T")
UTD3 = k40b.UTD3
assert UTD3 == "%s e. %s" % (UTt, D3) and UTD3 in k48b.L0X
SEMTx, HSEMx = YEF(k48b.SEMT), YEF(k48b.HSEM)
BASE_L = [l for l in k48b.KMINDXR_L if l not in ("T KMod E", "E e. KScp", UTD3, SEMTx, HSEMx)]
assert len(BASE_L) == len(k48b.KMINDXR_L) - 5
UU = lambda e: tsub(k40d.uu, {"E": e})
LFLAG = "( 2nd ` ( 1st ` ( 2nd ` D ) ) )"
SORTEQ = "A. e e. %s %s = %s" % (NF, UU("e"), UU("(/)"))
UBF0 = tsub(k50b.UBFM, {"E": "(/)", "F": EIM})
UBR0 = tsub(k50b.UBRM, {"E": "(/)", "F": EIM})
LGE = "( -. %s = (/) -> A. s e. %s ( ( KEv ` %s ) ` s ) =/= (/) )" % (LFLAG, D1, UU("(/)"))
NEW0 = [SORTEQ, UBF0, UBR0, LGE]
KMADM0_L = ["T KMod E", "E e. KScp"] + BASE_L + NEW0
KMADM0_H = grp(KMADM0_L)
FV = "W"
LSE0W = [tsub(l, {"E": FV}) for l in k48b.LSE0]
assert all("Y" not in l.split() for l in k48b.LSE0) and FV not in tstr(KMADM0_H).split()
KMLS0S_H = (KMADM0_H, ("S e. %s" % D1, "%s e. %s" % (FV, NF)))
KMLS0S = tstr(grp(LSE0W))
SGS = tsub(SGs, {"s": "S"})
SGjS = tsub(k44f.SGj, {"s": "S"})


def sg_d1S(p, c, sl):
    """( H -> SG ( S ) e. D1 )"""
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (k44f.USp, k44f.KLO))], "%s e. %s" % (k44f.USp, k44f.KLO))
    a = c.st("syl2anc", [sl, us, p.st("kusucl", [], "( ( S e. %s /\\ %s e. %s ) -> %s e. %s )" % (D1, k44f.USp, k44f.KLO, SGjS, D1))], "%s e. %s" % (SGjS, D1))
    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> ( ( KEv ` ( %s ` j ) ) ` S ) = ( ( KEv ` ( %s ` j' ) ) ` S ) )" % (k44f.USp, k44f.USp))], "%s = %s" % (SGjS, SGS))
    return c.st("eqeltrrd", [c.st("a1i", [ej], "%s = %s" % (SGjS, SGS)), a], "%s e. %s" % (SGS, D1))


def nm_as_y(p, c, f, e, YY):
    """( H -> NM ( A_e , YY ) ) from the names of A_e's binder domains and the sort at its end (per-former leaves at YY)"""
    A_, Q_ = Ae(e), Qe(e)
    NN = "( %s +o %s )" % (Pp, Q_)
    sA, sP, sQ, yP = f["%s e. KEx" % A_], c.get("%s e. _om" % Pp), f["%s e. _om" % Q_], c.get("%s e. ~P _om" % YY)
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Q_, NN))], "%s e. _om" % NN)
    tel = knmtel_at(p, c, A_, sA, NN, nn, f[KPS(A_, NN)], YY, yP)
    NMA = "A. k e. %s %s" % (NN, NM(DM(A_, "k"), YY))
    na = c.st("sylib", [f[NMA], p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( %s <-> %s ) )" % (NM(DM(A_, "k"), YY), NM(DM(A_, "o"), YY)))],
                                               "( %s <-> A. o e. %s %s )" % (NMA, NN, NM(DM(A_, "o"), YY)))], "A. o e. %s %s" % (NN, NM(DM(A_, "o"), YY)))
    uu = UU(e)
    SH = "%s = <. 1o , %s >." % (BD(A_, NN), uu)
    SRT = "<. 1o , %s >." % uu
    ns = c.st("syl", [yP, p.st("knmsv", [p.st("fvex", [], "%s e. _V" % uu)], "( %s e. %s -> %s = 1o )" % (YY, PM, NMv(SRT, YY)))], NM(SRT, YY))
    nb = c.st("mpbird", [ns, c.st("eqeq1d", [c.st("fveq1d", [c.st("fveq2d", [f[SH]], "( KNm ` %s ) = ( KNm ` %s )" % (BD(A_, NN), SRT))], "%s = %s" % (NMv(BD(A_, NN), YY), NMv(SRT, YY)))],
                                             "( %s <-> %s )" % (NM(BD(A_, NN), YY), NM(SRT, YY)))], NM(BD(A_, NN), YY))
    return c.st("mpbird", [c.st("jca", [na, nb], NTELR(A_, YY, NN)), tel], NM(A_, YY))


def mcommon(p, c):
    """the facts of the admissibility context used throughout: T e. D3, KMut e. D3, T ~ KMut on YE, DIST, NMAE ( YE ), SHA, KMut KMod EIM"""
    g = c.get
    F = {}
    tD = F["T e. %s" % D3] = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    F[UTD3] = kasm.apply(p, c, "kmutd3", k40b.MUTH, UTD3, {"T e. %s" % D3: tD})
    tV = c.st("elexd", [tD], "T e. _V")
    AGW = "A. w e. %s ( T ` w ) = ( %s ` w )" % (YE, UTt)
    HA = "( ( D e. _V /\\ T e. _V ) /\\ ( %s e. %s /\\ %s ) )" % (YE, PM, NIY(YE))
    assert NIY(YE) in KMADM0_L
    agw = c.st("syl2anc", [c.st("jca", [g("D e. _V"), tV], "( D e. _V /\\ T e. _V )"), c.st("jca", [g("%s e. %s" % (YE, PM)), g(NIY(YE))], "( %s e. %s /\\ %s )" % (YE, PM, NIY(YE))),
                           p.st("kmutagr", [], "( %s -> %s )" % (HA, AGW))], AGW)
    AGU = "A. o e. %s ( T ` o ) = ( %s ` o )" % (YE, UTt)
    F[AGU] = cbv_all(p, c, agw, YE, lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UTt, o), "w", "o")
    INJ = k48b.INJf(NF, Ie)
    assert INJ in KMADM0_L
    B1 = lambda a, b: "( %s = %s -> %s = %s )" % (Ie(a), Ie(b), a, b)
    cb = p.st("cbvral2vw", [p.st("!cong", [], "( j = a -> ( %s <-> %s ) )" % (B1("j", "k"), B1("a", "k"))), p.st("!cong", [], "( k = b -> ( %s <-> %s ) )" % (B1("a", "k"), B1("a", "b")))],
              "( %s <-> %s )" % (INJ, DIST))
    F[DIST] = c.st("sylib", [g(INJ), cb], DIST)
    toks = set(tstr(c.t).split()) | set(EIM.split()) | {"e", "o", "k", "a", "b", "w", "s", "f"}
    MV, = pick(toks, 1)

    def pna(c2):
        ch = [c.H, c2.H]
        f = pere_facts(p, c, c2, ch, MV, c2.get("%s e. %s" % (MV, NF)), YE)
        return nm_as_y(p, c2, f, MV, YE)
    F[NMAE(YE)] = ral_intro(p, c, "e", MV, NF, lambda e: NM(Ae(e), YE), pna)

    def psh(c2):
        ch = [c.H, c2.H]
        f = pere_facts(p, c, c2, ch, MV, c2.get("%s e. %s" % (MV, NF)), YE)
        A_, Q_ = Ae(MV), Qe(MV)
        NN = "( %s +o %s )" % (Pp, Q_)
        a, b = "%s = <. 1o , %s >." % (BD(A_, NN), UU(MV)), "%s e. ( KLv ` _om )" % UU(MV)
        return c2.st("jca", [f[a], f[b]], SHE(MV))
    F[SHA] = ral_intro(p, c, "e", MV, NF, SHE, psh)
    F[KMUTMOD] = kasm.apply(p, c, "kmutmod", KMUTMOD_H, KMUTMOD, dict(F))
    return F


def gen_kmls0s():
    p = P("kmls0s", "The level leaves of the environment step for a mutual block hold at every level valuation and every former, under the admissibility conditions.")
    c = Ctx(p, KMLS0S_H)
    g = c.get
    F = mcommon(p, c)
    sl, wN = g("S e. %s" % D1), g("%s e. %s" % (FV, NF))
    f = pere_facts(p, c, c, [c.H], FV, wN, YE)
    out = {}
    # 0: one sort
    se = rsp_at(p, c, "e", FV, NF, lambda e: "%s = %s" % (UU(e), UU("(/)")), g(SORTEQ), wN)
    e1 = c.st("fveq1d", [c.st("fveq2d", [se], "( KEv ` %s ) = ( KEv ` %s )" % (UU(FV), UU("(/)")))], "( ( KEv ` %s ) ` S ) = ( ( KEv ` %s ) ` S )" % (UU(FV), UU("(/)")))
    out[LSE0W[0]] = c.st("eqcomd", [e1], LSE0W[0])
    # 1: the universe bound
    mg = {"E": FV, "U": UTt, "F": EIM, "Y": YE}
    fg = dict(F)
    fg.update(f)
    fg["S e. %s" % D1] = sl
    UBFW, UBRW = tsub(k50b.UBFM, {"E": FV, "F": EIM}), tsub(k50b.UBRM, {"E": FV, "F": EIM})
    cg = lambda X, Y: p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (UU(FV), UU("(/)"), X, Y))
    fg[UBFW] = c.st("mpbird", [g(UBF0), c.st("syl", [se, cg(UBFW, UBF0)], "( %s <-> %s )" % (UBFW, UBF0))], UBFW)
    fg[UBRW] = c.st("mpbird", [g(UBR0), c.st("syl", [se, cg(UBRW, UBR0)], "( %s <-> %s )" % (UBRW, UBR0))], UBRW)
    fg["A. o e. %s ( T ` o ) = ( %s ` o )" % (YE, UTt)] = F["A. o e. %s ( T ` o ) = ( %s ` o )" % (YE, UTt)]
    fg["%s KMod %s" % (UTt, EIM)] = F[KMUTMOD]
    HG = tinst(k50b.KMG4B_H, mg)
    miss = kasm.missing(c, HG, fg)
    assert not miss, [m[:150] for m in miss]
    out[LSE0W[1]] = kasm.apply(p, c, "kmg4b", HG, tsub(k50b.KMG4B, mg), fg)
    assert tsub(k50b.KMG4B, mg) == LSE0W[1]
    # 2: large elimination from a Prop with the sort zero does not occur
    PRE = "( ( ( KEv ` %s ) ` %s ) = (/) /\\ -. %s = (/) )" % (UU("(/)"), SGS, LFLAG)
    assert LSE0W[2].startswith("( %s -> " % PRE)
    CONC = LSE0W[2][len("( %s -> " % PRE):-2]
    c2 = Ctx(p, (c.t, PRE))
    ch = [c.H, c2.H]
    a = c2.st("simpld", [c2.get(PRE)], "( ( KEv ` %s ) ` %s ) = (/)" % (UU("(/)"), SGS))
    b = c2.st("simprd", [c2.get(PRE)], "-. %s = (/)" % LFLAG)
    n = c2.st("mpd", [b, up(p, g(LGE), LGE, ch)], "A. s e. %s ( ( KEv ` %s ) ` s ) =/= (/)" % (D1, UU("(/)")))
    n2 = rsp_at(p, c2, "s", SGS, D1, lambda s: "( ( KEv ` %s ) ` %s ) =/= (/)" % (UU("(/)"), s), n, up(p, sg_d1S(p, c, sl), "%s e. %s" % (SGS, D1), ch))
    na = c2.st("neneqd", [n2], "-. ( ( KEv ` %s ) ` %s ) = (/)" % (UU("(/)"), SGS))
    out[LSE0W[2]] = p.st("ex", [c2.st("pm2.21dd", [a, na], CONC)], "( %s -> %s )" % (c.H, LSE0W[2]))
    # 3: the former's body as a function
    sgd = sg_d1S(p, c, sl)
    KFH = tinst(k40f.KFIBFD_H, {"S": SGS, "E": FV})
    ff = dict(F)
    ff.update(f)
    ff["%s e. %s" % (SGS, D1)] = sgd
    miss = kasm.missing(c, KFH, ff)
    assert not miss, [m[:150] for m in miss]
    out[LSE0W[3]] = kasm.apply(p, c, "kmfibfd", KFH, LSE0W[3], ff)
    kasm.build(p, c, grp(LSE0W), out)
    p.done()


def gen_kmls0():
    p = P("kmls0", "The level leaves of the environment step for a mutual block, at every level valuation and every former.")
    c = Ctx(p, KMADM0_H)
    toks = set(c.H.split()) | set(SEMTx.split()) | set(KMLS0S.split())
    SV, EV = pick(toks, 2)
    SB = lambda z, e: tsub(CE(k48b.LSE0, e), {"S": z})
    assert tsub(KMLS0S, {"S": SV, FV: EV}) == SB(SV, EV)

    def ps(c2):
        def pe(c3):
            return kasm.apply(p, c3, "kmls0s", tinst(KMLS0S_H, {"S": SV, FV: EV}), SB(SV, EV), {})
        return ral_intro(p, c2, CVE, EV, NF, lambda e: SB(SV, e), pe)
    ral_intro(p, c, LV, SV, D1, lambda z: "A. %s e. %s %s" % (CVE, NF, SB(z, CVE)), ps)
    assert "A. %s e. %s A. %s e. %s %s" % (LV, D1, CVE, NF, SB(LV, CVE)) == SEMTx
    p.done()


from k50a import VTYA, VTYE


def gen_kmvty():
    p = P("kmvty", "Under the admissibility conditions of a mutual block, the value of every former lies in the value of its type at every level valuation.")
    c = Ctx(p, KMADM0_H)
    toks = set(c.H.split()) | set(VTYA.split()) | set(KMLS0S.split()) | set(tstr(k40d.KVIB_H).split()) | set("abcdefghijklmnopqrstuvwxyz")
    EV, SV = pick(toks, 2)
    VTYb = lambda e, s_: "( %s ` %s ) e. %s" % (MVI("D", "T", e), s_, KIl(Ae(e), R0, s_, "T"))
    assert VTYA == "A. e e. %s A. s e. %s %s" % (NF, D1, VTYb("e", "s"))

    tD = c.st("syl", [c.get("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    utD = kasm.apply(p, c, "kmutd3", k40b.MUTH, UTD3, {"T e. %s" % D3: tD})

    def pe(c2):
        ch2 = [c.H, c2.H]
        el = c2.get("%s e. %s" % (EV, NF))
        f = pere_facts(p, c, c2, ch2, EV, el, YE)
        f["T e. %s" % D3] = up(p, tD, "T e. %s" % D3, ch2)
        f[UTD3] = up(p, utD, UTD3, ch2)

        def ps(c3):
            ch3 = [c2.H, c3.H]
            sl = c3.get("%s e. %s" % (SV, D1))
            mp = {"S": SV, FV: EV}
            ls = kasm.apply(p, c3, "kmls0s", tinst(KMLS0S_H, mp), tsub(KMLS0S, mp), {})
            fx = {k: up(p, v, k, ch3) for k, v in f.items()}
            split_tree(p, c3, ls, grp([tsub(l, mp) for l in LSE0W]), fx)
            fx["%s e. %s" % (SV, D1)] = sl
            KH = tinst(k40d.KVIB_H, {"S": SV, "E": EV})
            miss = kasm.missing(c3, KH, fx)
            assert not miss, [m[:150] for m in miss]
            CON = tsub("( %s ` S ) e. %s" % (k40d.VIB("D", "T"), k40d.KI(k40d.Aa, k40d.WS(R0))), {"S": SV, "E": EV})
            assert CON == VTYb(EV, SV), (CON[:200], VTYb(EV, SV)[:200])
            return kasm.apply(p, c3, "kmvibtyp", KH, CON, fx)
        return ral_intro(p, c2, "s", SV, D1, lambda s_: VTYb(EV, s_), ps)
    ral_intro(p, c, "e", EV, NF, lambda e: "A. s e. %s %s" % (D1, VTYb(e, "s")), pe)
    p.done()


if __name__ == "__main__":
    gen_kmls0s()
    gen_kmls0()
    gen_kmvty()
    open("k51a.msrc", "w").write("\n".join(kh.L) + "\n")
