#!/usr/bin/env python3
"""Step 4b (k36, the environment step for declarations with recursive
fields, assembly): the admissibility leaves ( ADMR ) and the level leaves
of k33b's context ( SEMT : the universe bounds, uniqueness of coherent
trees of a large-eliminating Prop, the type former's body as a function)
from them ( kls0s , kls0 ).  Writes k36a.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import up, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k19a import NM, PM, KNMTEL_H, KNMTEL
from k30o import grp
from k30y import pick
from k21a import As, Pp, Qq, NN, Mm, Cs, Fs, BD, DM, USx
import k33b
import k35b
import k35d
import k35f
import k24b
import k24m
import k24d
from k16d import sgp_d1, SGp
from k28d import FD
import k13b as K13B
del kh.L[:]

YE = "dom ( 1st ` E )"
EI = k35b.EI
UTt = k35b.UTt
Is = k35b.Is
EIF = lambda s: tsub(s, {"F": EI})
SEMTx = tsub(k33b.SEMT, {"Y": YE})
HSEMx = tsub(k33b.HSEM, {"Y": YE})
UTD3 = "%s e. %s" % (UTt, D3)
BASE_L = [l for l in k33b.KINDXR_L if l not in ("T KMod E", "E e. KScp", UTD3, SEMTx, HSEMx)]
assert len(BASE_L) == len(k33b.KINDXR_L) - 5
NEW0 = [EIF(k35d.UBF), EIF(k35d.UBR), EIF(k35f.LEC)]
KADM0_L = ["T KMod E", "E e. KScp"] + BASE_L + NEW0
KADM0_H = grp(KADM0_L)
LS0S = [tsub(l, {"Y": YE}) for l in k33b.LS0]
SEMTBs = tstr(grp(LS0S))
KLS0S_H = (KADM0_H, "S e. %s" % D1)


def common(p, c):
    """facts derived from the admissibility leaves: T e. D3, KUt e. D3, NN e. _om, NM ( A , Y ), KUt KMod EI, T ~ KUt on Y"""
    g = c.get
    F = {}
    F["T e. %s" % D3] = c.st("syl", [g("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    F[UTD3] = kasm.apply(p, c, "kutd3", k24b.KUT_H, UTD3, {"T e. %s" % D3: F["T e. %s" % D3]})
    F["%s e. _om" % NN] = c.st("syl2anc", [g("%s e. _om" % Pp), g("%s e. _om" % Qq), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    NMA = "A. k e. %s %s" % (NN, NM(DM(As, "k"), YE))
    NMAo = "A. o e. %s %s" % (NN, NM(DM(As, "o"), YE))
    nmo = c.st("sylib", [g(NMA), p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( %s <-> %s ) )" % (NM(DM(As, "k"), YE), NM(DM(As, "o"), YE)))], "( %s <-> %s )" % (NMA, NMAo))], NMAo)
    BDA = BD(As, NN)
    SRT = "<. 1o , %s >." % USx
    ns = c.st("syl", [g("%s e. %s" % (YE, PM)), p.st("knmsv", [p.st("fvex", [], "%s e. _V" % USx)], "( %s e. %s -> ( ( KNm ` %s ) ` %s ) = 1o )" % (YE, PM, SRT, YE))], NM(SRT, YE))
    nb, _ = K13B.rw(p, c, ns, NM(SRT, YE), c.st("eqcomd", [g(k35b.SHI0)], "%s = %s" % (SRT, BDA)), SRT, BDA)
    NT = "( %s /\\ %s )" % (NMAo, NM(BDA, YE))
    ntl = c.st("jca", [nmo, nb], NT)
    kh_ = kasm.build(p, c, KNMTEL_H(As, NN, YE), {"%s e. _om" % NN: F["%s e. _om" % NN]})
    kt = c.st("syl", [kh_, p.st("knmtel", [], KNMTEL(As, NN, YE))], "( %s <-> %s )" % (NM(As, YE), NT))
    F[NM(As, YE)] = c.st("mpbird", [ntl, kt], NM(As, YE))
    F[k35b.KUTMOD] = kasm.apply(p, c, "kutmod", k35b.KUTMOD_H, k35b.KUTMOD, {NM(As, YE): F[NM(As, YE)]})
    AGU = "A. o e. %s ( T ` o ) = ( %s ` o )" % (YE, UTt)
    tv = c.st("elexd", [F["T e. %s" % D3]], "T e. _V")
    HA = "( ( D e. _V /\\ T e. _V ) /\\ ( %s e. ~P _om /\\ -. %s e. %s ) )" % (YE, Is, YE)
    ha = c.st("jca", [c.st("jca", [g("D e. _V"), tv], "( D e. _V /\\ T e. _V )"), c.st("jca", [g("%s e. %s" % (YE, PM)), g("-. %s e. %s" % (Is, YE))], "( %s e. ~P _om /\\ -. %s e. %s )" % (YE, Is, YE))], HA)
    F[AGU] = c.st("syl", [ha, p.st("kutagr", [], "( %s -> %s )" % (HA, AGU))], AGU)
    return F


KG4BI = {"U": UTt, "F": EI, "Y": YE}
KHLEBI = lambda s: {"S": s, "F": EI, "Y": YE}


def gen_kls0s():
    p = P("kls0s", "The level leaves of the environment step for a declaration with recursive fields hold at every level valuation, under the admissibility conditions.")
    c = Ctx(p, KLS0S_H)
    F = common(p, c)
    g4 = kasm.apply(p, c, "kg4b", tinst(k35d.KG4B_H, KG4BI), tsub(k35d.KG4B, KG4BI), dict(F))
    assert tsub(k35d.KG4B, KG4BI) == LS0S[0]
    sg = sgp_d1(p, c, c.get("S e. %s" % D1))
    f2 = dict(F)
    f2["%s e. %s" % (SGp, D1)] = sg
    hl = kasm.apply(p, c, "khleb", tinst(k35f.KHLEB_H, KHLEBI(SGp)), tsub(k35f.KHLEB, KHLEBI(SGp)), f2)
    assert tsub(k35f.KHLEB, KHLEBI(SGp)) == LS0S[1]
    FIC = tsub("%s e. %s" % (k24m.FI, FD), {"S": SGp})
    assert FIC == LS0S[2], (FIC[:200], LS0S[2][:200])
    fb = kasm.apply(p, c, "kfibfd", tinst(k24m.KFIBFD_H, {"S": SGp}), FIC, f2)
    c.st("3jca", [g4, hl, fb], SEMTBs)
    p.done()


def gen_kls0():
    p = P("kls0", "The level leaves of the environment step for a declaration with recursive fields, at every level valuation.")
    LVs = k33b.LV
    s0 = p.st("kls0s", [], "( ( %s /\\ %s e. %s ) -> %s )" % (tstr(KADM0_H), LVs, D1, tsub(SEMTBs, {"S": LVs})))
    st = p.st("ralrimiva", [s0], "( %s -> A. %s e. %s %s )" % (tstr(KADM0_H), LVs, D1, tsub(SEMTBs, {"S": LVs})))
    assert "A. %s e. %s %s" % (LVs, D1, tsub(SEMTBs, {"S": LVs})) == SEMTx
    p.done()


def gen_kvty():
    p = P("kvty", "Under the admissibility conditions, the value of the type former lies in the value of its type at every level valuation.")
    c = Ctx(p, KADM0_H)
    toks = set(c.H.split()) | set(k35b.VTY.split()) | set("abcdefghijklmnopqrstuvwxyz")
    SV, = pick(toks, 1)

    def ps(c2):
        F = common(p, c2)
        mp = dict(KG4BI)
        mp["S"] = SV
        g4 = kasm.apply(p, c2, "kg4b", tinst(k35d.KG4B_H, mp), tsub(k35d.KG4B, mp), dict(F))
        assert tsub(k35d.KG4B, mp) == tsub(k24d.G4b, {"S": SV})
        f = dict(F)
        f[tsub(k24d.G4b, {"S": SV})] = g4
        CON = "( %s ` %s ) e. %s" % (k24d.VIB("D", "T"), SV, k24d.KI(As, tsub(k24d.WS(k24d.R0), {"S": SV})))
        return kasm.apply(p, c2, "kvibtyp", tinst(k24d.KVIB_H, {"S": SV}), CON, f)
    body = lambda s_: "( %s ` %s ) e. %s" % (k24d.VIB("D", "T"), s_, k24d.KI(As, tsub(k24d.WS(k24d.R0), {"S": s_})))
    ral_intro(p, c, "s", SV, D1, body, ps)
    assert "A. s e. %s %s" % (D1, body("s")) == k35b.VTY, ("A. s e. %s %s" % (D1, body("s")))[:300]
    p.done()


if __name__ == "__main__":
    gen_kls0s()
    gen_kls0()
    gen_kvty()
    open("k36a.msrc", "w").write("\n".join(kh.L) + "\n")
