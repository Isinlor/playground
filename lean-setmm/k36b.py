#!/usr/bin/env python3
"""Step 4b (k36, assembly, second part): the per-constructor leaves of
k33b's context ( LSJ : the blanking and the recursive fields' domains,
the result type's index arguments, typing at the assignment ` U ` ) at
every level valuation and assignment that agrees with the constants and
gives the former its value, from the admissibility conditions
( klsja ... klsje , klsj ).  Writes k36b.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import up, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k19a import NM, PM
from k30o import grp, xtshr_b
from k30y import pick
from k21a import As, Pp, Qq, NN, Mm, Cs, Fs, BD, DM, USx
import k13b as K13B
import k33a
import k33b
import k34d
import k34e
import k35b
import k35c as K35C
import k35e
import k24f
import k24n
import k28d
import k36a
import k35d
from k16d import sgp_d1, SGp
del kh.L[:]

YE, EI, UTt, Is = k36a.YE, k36a.EI, k36a.UTt, k36a.Is
EIF = k36a.EIF
TJ = Cs("J")
FJ = Fs("J")
PF = "( %s +o %s )" % (Pp, FJ)
BJ = BD(TJ, Pp)
BJF = BD(TJ, PF)
RPJ = "( KRp ` <. D , J >. )"
JA = lambda s: "A. j' e. %s %s" % (Mm, tsub(s, {"J": "j'"}))
YEF = lambda s: tsub(s, {"Y": YE})
NMNRA, R1AA = JA(YEF(k34d.NMNRJ)), JA(k34d.R1AJ)
NMRBA, R1BA, R1CA, R1DA = JA(YEF(k34e.NMRBJ)), JA(k34e.R1BJ), JA(k34e.R1CJ), JA(k34e.R1DJ)
GCJ = k35e.GSB(BJF, NN)
TYGMAP = {"U": "U", "F": EI, "E": TJ, "N": PF, "A": As, "M": NN, "G": GCJ, "Y": YE}
DERJ = tsub(K35C.GDER, TYGMAP)
DERJA = JA(DERJ)
DERAx = EIF(k35e.DERA)
NEW1 = [NMNRA, R1AA, NMRBA, R1BA, R1CA, R1DA, DERJA, DERAx]
KADM_L = k36a.KADM0_L + NEW1
KADM_H = grp(KADM_L)
AGRU = "A. o e. %s ( T ` o ) = ( U ` o )" % YE
UIVU = "( U ` %s ) = %s" % (Is, k33b.VIBt)
KLSJ_H = (KADM_H, ("S e. %s" % D1, "U e. %s" % D3, AGRU), (UIVU, "J e. %s" % Mm))
LSJx = [YEF(l) for l in k33b.LSJ]


def jfacts(p, c):
    """facts at the constructor J and the assignment U"""
    g = c.get
    F = k36a.common(p, c)
    F[k35b.VTY] = kasm.apply(p, c, "kvty", k36a.KADM0_H, k35b.VTY, {})
    F[k35b.KUMOD] = kasm.apply(p, c, "kumod", k35b.KUMOD_H, k35b.KUMOD, {NM(As, YE): F[NM(As, YE)], k35b.VTY: F[k35b.VTY]})
    jl = g("J e. %s" % Mm)
    PJ = k33a.CJ([YEF(l) for l in k33b.LJX], "J")
    pj = rsp_at(p, c, k33a.CVJ, "J", Mm, lambda j: k33a.CJ([YEF(l) for l in k33b.LJX], j), g(YEF(k33b.PERJX)), jl)
    k33a.split_tree(p, c, pj, grp([YEF(l) for l in k33b.LJX]), F)
    L8b = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs(o), BD(Cs(o), Pp), KPS(BD(Cs(o), Pp), Fs(o)))
    l8 = rsp_at(p, c, "o", "J", Mm, L8b, g(k35d.L8), jl)
    F["%s e. _om" % FJ] = c.st("simp1d", [l8], "%s e. _om" % FJ)
    F["%s e. KEx" % BJ] = c.st("simp2d", [l8], "%s e. KEx" % BJ)
    F[KPS(BJ, FJ)] = c.st("simp3d", [l8], KPS(BJ, FJ))
    for A_ in NEW1:
        body = A_[len("A. j' e. %s " % Mm):]
        F[tsub(body, {"j'": "J"})] = rsp_at(p, c, "j'", "J", Mm, lambda j, b=body: tsub(b, {"j'": j}), g(A_), jl)
    F["%s e. _om" % PF] = c.st("syl2anc", [g("%s e. _om" % Pp), F["%s e. _om" % FJ], p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, FJ, PF))], "%s e. _om" % PF)
    pF = c.st("syl2anc", [g("%s e. _om" % Pp), F["%s e. _om" % FJ], p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, FJ, Pp, PF))], "%s C_ %s" % (Pp, PF))
    F[KPS(TJ, Pp)] = c.st("mpd", [F[KPS(TJ, PF)], c.st("syl", [pF, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, PF, KPS(TJ, PF), KPS(TJ, Pp)))], "( %s -> %s )" % (KPS(TJ, PF), KPS(TJ, Pp)))], KPS(TJ, Pp))
    AGUU = "A. o e. %s ( U ` o ) = ( %s ` o )" % (YE, UTt)
    AGU = "A. o e. %s ( T ` o ) = ( %s ` o )" % (YE, UTt)
    toks = set(c.H.split()) | set("abcdefghijklmnopqrstuvwxyz")
    OV, = pick(toks, 1)

    def po(c2):
        ol = c2.get("%s e. %s" % (OV, YE))
        a1 = rsp_at(p, c2, "o", OV, YE, lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), c2.get(AGRU), ol)
        a2 = rsp_at(p, c2, "o", OV, YE, lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UTt, o), up(p, F[AGU], AGU, [c.H, c2.H]), ol)
        return c2.st("eqtr3d", [a1, a2], "( U ` %s ) = ( %s ` %s )" % (OV, UTt, OV))
    F[AGUU] = ral_intro(p, c, "o", OV, YE, lambda o: "( U ` %s ) = ( %s ` %s )" % (o, UTt, o), po)
    F["J e. _V"] = c.st("elexd", [jl], "J e. _V")
    DW = lambda w: tsub(EIF(k35e.DERK), {"K": w})
    DAJ = "A. w e. %s %s" % (RPJ, DW("w"))
    DAV = "A. %s e. %s %s" % (k35e.WV, RPJ, DW(k35e.WV))
    assert DAV == EIF(k35e.DERAll) and DAJ in F, DAJ[:100]
    F[DAV] = c.st("sylib", [F[DAJ], p.st("cbvralvw", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (k35e.WV, DW("w"), DW(k35e.WV)))], "( %s <-> %s )" % (DAJ, DAV))], DAV)
    assert k35e.RFbAll == "A. k e. %s %s" % (RPJ, k35e.L9b("J", "k"))
    F[k35e.RFbAll] = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. ( KRp ` <. D , %s >. ) %s" % (o, k35e.L9b(o, "k")), g(k35e.L9), jl)
    return F


class LL:
    """facts of a base context, lifted along a chain of contexts on demand, with extra facts of the current context"""

    def __init__(self, p, base, chain, extra=None):
        self.p, self.base, self.chain, self.extra, self.memo = p, base, chain, dict(extra or {}), {}

    def __contains__(self, k):
        return k in self.extra or k in self.base

    def __getitem__(self, k):
        if k in self.extra:
            return self.extra[k]
        if k not in self.memo:
            self.memo[k] = up(self.p, self.base[k], k, self.chain)
        return self.memo[k]

    def __setitem__(self, k, v):
        self.extra[k] = v

    def copy(self):
        n = LL(self.p, self.base, self.chain, self.extra)
        n.memo = self.memo
        return n


Z0 = k35d.Z0


def snr_src(p, cm, F, s, sl, MV, want_snr):
    """in cm (containing MV e. XT(TJ, P, s, Z0, U) and the lifted facts F): SNR and SRC at level s and parameters MV"""
    XM = K35C.XTs(TJ, Pp, s, Z0, "U")
    ml = cm.get("%s e. %s" % (MV, XM))
    mD = cm.st("simpld", [xtshr_b(p, cm, TJ, F["%s e. KEx" % TJ], Pp, cm.get("%s e. _om" % Pp), F[KPS(TJ, Pp)], Z0, cm.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2)), MV, ml,
                                   s, sl, "U", cm.get("U e. %s" % D3))], "%s e. %s" % (MV, D2))
    mp = {"Z": MV, "Y": YE, "S": s}
    f = F.copy()
    f["%s e. %s" % (MV, D2)] = mD
    f["%s e. %s" % (s, D1)] = sl
    snr = kasm.apply(p, cm, "ksnr", tinst(k34d.KSNR_H, mp), tsub(k34d.SNR, mp), f)
    f[tsub(k34d.SNR, mp)] = snr
    XMU = K35C.XTs(TJ, Pp, s, Z0, UTt)
    NMPJ = YEF(k33b.LJX[2])
    HN = (((("%s e. %s" % (s, D1)), "%s e. %s" % (Z0, D2)), ("U e. %s" % D3, "%s e. %s" % (UTt, D3))), (("%s e. KEx" % TJ, "%s e. _om" % Pp, KPS(TJ, Pp)), ("%s e. %s" % (YE, PM), "A. o e. %s ( U ` o ) = ( %s ` o )" % (YE, UTt), NMPJ)))
    f["%s e. %s" % (Z0, D2)] = cm.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2))
    xn = kasm.apply(p, cm, "kxtnm", HN, "%s = %s" % (XM, XMU), f)
    f["%s e. %s" % (MV, XMU)] = cm.st("eleqtrd", [ml, xn], "%s e. %s" % (MV, XMU))
    mp2 = {"Z": MV, "Y": YE, "S": s, "F": EI}
    src = kasm.apply(p, cm, "ksrc", tinst(k35e.KSRC_H, mp2), tsub(k24f.SRC, mp2), f)
    return snr, src


def gen_klsja():
    p = P("klsja", "At a constructor, the blanking leaves of the non-recursive fields and the recursive fields' domains, at the level valuation and at the type's levels.")
    c = Ctx(p, KLSJ_H)
    F = jfacts(p, c)
    sl = c.get("S e. %s" % D1)
    sg = sgp_d1(p, c, sl)
    toks = set(c.H.split()) | set(LSJx[0].split()) | set(LSJx[8].split()) | set("abcdefghijklmnopqrstuvwxyz")
    MV, = pick(toks, 1)
    SNRb = lambda s, m: tsub(k34d.SNR, {"Z": m, "Y": YE, "S": s})
    SRCb = lambda s, m: tsub(k24f.SRC, {"Z": m, "S": s})

    def p0(cm):
        Fm = LL(p, F, [c.H, cm.H])
        a, b = snr_src(p, cm, Fm, "S", cm.get("S e. %s" % D1), MV, True)
        return cm.st("jca", [a, b], "( %s /\\ %s )" % (SNRb("S", MV), SRCb("S", MV)))
    l0 = ral_intro(p, c, "m", MV, K35C.XTs(TJ, Pp, "S", Z0, "U"), lambda m: "( %s /\\ %s )" % (SNRb("S", m), SRCb("S", m)), p0)
    assert "A. m e. %s ( %s /\\ %s )" % (K35C.XTs(TJ, Pp, "S", Z0, "U"), SNRb("S", "m"), SRCb("S", "m")) == LSJx[0]

    def p8(cm):
        Fm = LL(p, F, [c.H, cm.H])
        a, b = snr_src(p, cm, Fm, SGp, up(p, sg, "%s e. %s" % (SGp, D1), [c.H, cm.H]), MV, False)
        return b
    l8 = ral_intro(p, c, "m", MV, K35C.XTs(TJ, Pp, SGp, Z0, "U"), lambda m: SRCb(SGp, m), p8)
    assert "A. m e. %s %s" % (K35C.XTs(TJ, Pp, SGp, Z0, "U"), SRCb(SGp, "m")) == LSJx[8]
    c.st("jca", [l0, l8], "( %s /\\ %s )" % (LSJx[0], LSJx[8]))
    p.done()


def spj_parts():
    A_ = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, BJF)
    B_ = "( %s KSp %s ) = %s" % (BJF, NN, k24n.IC)
    SPJx = YEF(k33b.LJX[3])
    head = "( ( %s /\\ %s ) /\\ ( " % (A_, B_)
    assert SPJx.startswith(head), SPJx[:300]
    rest = SPJx[len(head):-4]
    D_ = "A. o e. %s %s" % (NN, NM("( %s KAg o )" % BJF, YE))
    assert rest.endswith(" /\\ %s" % D_), rest[-200:]
    C_ = rest[:-len(" /\\ %s" % D_)]
    assert SPJx == "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (A_, B_, C_, D_)
    return SPJx, A_, B_, C_, D_


def gfacts(p, c, F, B, Bl, A_, Al, D_, Dl, G):
    """G = the arguments of the spine B listed from the last: G e. _V, A. k ( G ` k ) e. KEx, A. k NM ( G ` k )"""
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (NN, G)
    gK = c.st("syl3anc", [Bl, F["%s e. _om" % NN], Al, p.st("kgkx", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (B, NN, A_, GKX))], GKX)
    GNM = "A. k e. %s %s" % (NN, NM("( %s ` k )" % G, YE))
    gN = kasm.apply(p, c, "kgnm", tinst(k35e.KGNM_H, {"N": NN, "M": YE, "B": B}), GNM, {D_: Dl, "%s e. _om" % NN: F["%s e. _om" % NN]})
    gV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % G)], "%s e. _V" % G)
    return {"%s e. _V" % G: gV, GKX: gK, GNM: gN}


def gen_klsjb():
    p = P("klsjb", "At a constructor, the result type's index arguments do not depend on the recursive fields and have the former's binder types, at the level valuation and at the type's levels.")
    c = Ctx(p, KLSJ_H)
    F = jfacts(p, c)
    sl = c.get("S e. %s" % D1)
    sg = sgp_d1(p, c, sl)
    SPJx, A_, B_, C_, D_ = spj_parts()
    sA = c.st("simpld", [c.st("simpld", [F[SPJx]], "( %s /\\ %s )" % (A_, B_))], A_)
    sD = c.st("simprd", [c.st("simprd", [F[SPJx]], "( %s /\\ %s )" % (C_, D_))], D_)
    bK = c.st("syl3anc", [F["%s e. KEx" % TJ], F["%s e. _om" % PF], F[KPS(TJ, PF)], p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (TJ, PF, KPS(TJ, PF), BJF))], "%s e. KEx" % BJF)
    f = LL(p, F, [c.H])
    for k, v in gfacts(p, c, F, BJF, bK, A_, sA, D_, sD, GCJ).items():
        f[k] = v
    f[k34e.SPNJ] = sA
    f[k34e.R1DJ] = F[k34e.R1DJ]
    l1 = kasm.apply(p, c, "ksrx", k34e.KSRX_H, LSJx[1], f)
    l2 = kasm.apply(p, c, "ktyg", tinst(K35C.KTYG_H, TYGMAP), LSJx[2], f)
    f2 = f.copy()
    f2["%s e. %s" % (SGp, D1)] = sg
    mp7 = dict(TYGMAP)
    mp7["S"] = SGp
    assert tsub(K35C.KTYG, mp7) == LSJx[7]
    l7 = kasm.apply(p, c, "ktyg", tinst(K35C.KTYG_H, mp7), LSJx[7], f2)
    c.st("3jca", [l1, l2, l7], "( %s /\\ %s /\\ %s )" % (LSJx[1], LSJx[2], LSJx[7]))
    p.done()


def gen_klsjc():
    p = P("klsjc", "At a constructor, the recursive fields' rebased branch valuations, branch tuple sets and codomain index values, and the typing of the codomain index arguments at the assignment.")
    c = Ctx(p, KLSJ_H)
    F = jfacts(p, c)
    XTm = K35C.XTs(TJ, Pp, "S", Z0, "U")
    toks = set(c.H.split()) | set(" ".join(LSJx).split()) | set(tstr(K35C.KTYK_H).split()) | set("abcdefghijklmnopqrstuvwxyz")
    MV, KV = pick(toks, 2)
    RZ = lambda m: tsub(k34e.KRECZ, {"Z": m, "Y": YE})
    HB1z = lambda m: tsub(k34e.HB1p, {"Z": m, "Y": YE})
    HBRz = lambda m: tsub(k34e.HBRp, {"Z": m, "Y": YE})
    HCODz = lambda m: tsub(k34e.HCODp, {"Z": m, "Y": YE})
    assert RZ("m") == "( %s /\\ %s /\\ %s )" % (HB1z("m"), HBRz("m"), HCODz("m"))

    def pm(cm):
        f = LL(p, F, [c.H, cm.H])
        ml = cm.get("%s e. %s" % (MV, XTm))
        f["%s e. %s" % (MV, D2)] = cm.st("simpld", [xtshr_b(p, cm, TJ, f["%s e. KEx" % TJ], Pp, cm.get("%s e. _om" % Pp), f[KPS(TJ, Pp)], Z0, cm.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2)), MV, ml,
                                                       "S", cm.get("S e. %s" % D1), "U", cm.get("U e. %s" % D3))], "%s e. %s" % (MV, D2))
        return kasm.apply(p, cm, "krecz", tinst(k34e.KRECZ_H, {"Z": MV, "Y": YE}), RZ(MV), f)
    rz = ral_intro(p, c, "m", MV, XTm, RZ, pm)
    AR = "A. m e. %s %s" % (XTm, RZ("m"))
    outs = []
    for k_, (sel, part) in enumerate([("simp2", HBRz), ("simp1", HB1z), ("simp3", HCODz)]):
        im = p.st(sel, [], "( %s -> %s )" % (RZ("m"), part("m")))
        outs.append(c.st("syl", [rz, p.st("ralimi", [im], "( %s -> A. m e. %s %s )" % (AR, XTm, part("m")))], "A. m e. %s %s" % (XTm, part("m"))))
        assert "A. m e. %s %s" % (XTm, part("m")) == LSJx[3 + k_]
    MAPKU = lambda kv: {"U": "U", "E": TJ, "N": Pp, "K": kv, "B": k24n.dmK(kv), "L": k24n.NYK(kv), "A": As, "M": NN, "G": k35e.GSB(k24n.BK(kv), NN), "F": EI, "Y": YE}
    TYKC = lambda kv: tsub(K35C.KTYK, MAPKU(kv))

    def pk(ck):
        f = LL(p, F, [c.H, ck.H])
        kR = ck.get("%s e. %s" % (KV, RPJ))
        rps = ck.st("syl2anc", [ck.get("D e. _V"), f["J e. _V"], p.st("krpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, FJ))], "%s C_ %s" % (RPJ, FJ))
        kF = ck.st("sseldd", [rps, kR], "%s e. %s" % (KV, FJ))
        ko = ck.st("syl2anc", [kF, f["%s e. _om" % FJ], p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KV, FJ, FJ, KV))], "%s e. _om" % KV)
        kss = ck.st("syl2anc", [ck.st("syl", [f["%s e. _om" % FJ], p.st("nnord", [], "( %s e. _om -> Ord %s )" % (FJ, FJ))], "Ord %s" % FJ), kF,
                                p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (FJ, KV, FJ, KV, FJ))], "%s C_ %s" % (KV, FJ))
        f["%s e. _om" % KV] = ko
        f[KPS(BJ, KV)] = ck.st("mpd", [f[KPS(BJ, FJ)], ck.st("syl", [kss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (KV, FJ, KPS(BJ, FJ), KPS(BJ, KV)))], "( %s -> %s )" % (KPS(BJ, FJ), KPS(BJ, KV)))], KPS(BJ, KV))
        dk, ny, bk = k24n.dmK(KV), k24n.NYK(KV), k24n.BK(KV)
        rf = rsp_at(p, ck, "k", KV, RPJ, lambda k: k35e.L9b("J", k), f[k35e.RFbAll], kR)
        f["%s e. KEx" % dk] = ck.st("simp1d", [rf], "%s e. KEx" % dk)
        f["%s e. _om" % ny] = ck.st("simp2d", [rf], "%s e. _om" % ny)
        kpj = ck.st("simp3d", [rf], KPS(dk, ny, "j"))
        f[KPS(dk, ny)] = ck.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (dk, dk))],
                                                         "( %s <-> %s )" % (KPS(dk, ny, "j"), KPS(dk, ny)))], KPS(dk, ny))
        BKs, (A_, B_, C_, D_) = k33b.spk_parts("J", KV, YE)
        spk = rsp_at(p, ck, "k", KV, RPJ, lambda k: tsub(k24n.SPKb(k), {"Y": YE}), f[YEF(k24n.SPK)], kR)
        sA = ck.st("simpld", [ck.st("simpld", [spk], "( %s /\\ %s )" % (A_, B_))], A_)
        sD = ck.st("simprd", [ck.st("simprd", [spk], "( %s /\\ %s )" % (C_, D_))], D_)
        bK = ck.st("syl3anc", [f["%s e. KEx" % dk], f["%s e. _om" % ny], f[KPS(dk, ny)], p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (dk, ny, KPS(dk, ny), bk))], "%s e. KEx" % bk)
        for k2, v2 in gfacts(p, ck, f, bk, bK, A_, sA, D_, sD, k35e.GSB(bk, NN)).items():
            f[k2] = v2
        DW = lambda w: tsub(EIF(k35e.DERK), {"K": w})
        f[DW(KV)] = rsp_at(p, ck, "w", KV, RPJ, DW, f["A. w e. %s %s" % (RPJ, DW("w"))], kR)
        return kasm.apply(p, ck, "ktyk", tinst(K35C.KTYK_H, MAPKU(KV)), TYKC(KV), f)
    tk = ral_intro(p, c, "k", KV, RPJ, TYKC, pk)
    pre = "A. m e. %s " % XTm
    assert TYKC("k").startswith(pre)
    BODY = TYKC("k")[len(pre):]
    assert "A. m e. %s A. k e. %s %s" % (XTm, RPJ, BODY) == LSJx[6]
    rc = p.st("ralcom", [], "( A. k e. %s A. m e. %s %s <-> %s )" % (RPJ, XTm, BODY, LSJx[6]))
    l6 = c.st("sylib", [tk, rc], LSJx[6])
    c.st("jca", [c.st("3jca", outs, "( %s /\\ %s /\\ %s )" % (LSJx[3], LSJx[4], LSJx[5])), l6], "( ( %s /\\ %s /\\ %s ) /\\ %s )" % (LSJx[3], LSJx[4], LSJx[5], LSJx[6]))
    p.done()


def gen_klsj():
    p = P("klsj", "At a constructor, the per-constructor semantic leaves of the environment step, at every level valuation and assignment that agrees with the constants and gives the former its value.")
    c = Ctx(p, KLSJ_H)
    a = kasm.apply(p, c, "klsja", KLSJ_H, "( %s /\\ %s )" % (LSJx[0], LSJx[8]), {})
    b = kasm.apply(p, c, "klsjb", KLSJ_H, "( %s /\\ %s /\\ %s )" % (LSJx[1], LSJx[2], LSJx[7]), {})
    d = kasm.apply(p, c, "klsjc", KLSJ_H, "( ( %s /\\ %s /\\ %s ) /\\ %s )" % (LSJx[3], LSJx[4], LSJx[5], LSJx[6]), {})
    f = {}
    k33a.split_tree(p, c, a, (LSJx[0], LSJx[8]), f)
    k33a.split_tree(p, c, b, (LSJx[1], LSJx[2], LSJx[7]), f)
    k33a.split_tree(p, c, d, ((LSJx[3], LSJx[4], LSJx[5]), LSJx[6]), f)
    kasm.build(p, c, grp(LSJx), f)
    assert tstr(grp(LSJx)) == k33a.CJ(LSJx, "J")
    p.done()


KLSJA_H = (KADM_H, ("S e. %s" % D1, "U e. %s" % D3, AGRU), UIVU)
KLSJA = "A. %s e. %s %s" % (k33a.CVJ, Mm, k33a.CJ(LSJx, k33a.CVJ))


def gen_klsjall():
    p = P("klsjall", "At every constructor, the per-constructor semantic leaves of the environment step.")
    c = Ctx(p, KLSJA_H)
    toks = set(c.H.split()) | set(KLSJA.split()) | set("abcdefghijklmnopqrstuvwxyz")
    JV, = pick(toks, 1)
    ral_intro(p, c, k33a.CVJ, JV, Mm, lambda j: k33a.CJ(LSJx, j), lambda c2: kasm.apply(p, c2, "klsj", tinst(KLSJ_H, {"J": JV}), k33a.CJ(LSJx, JV), {}))
    p.done()


if __name__ == "__main__":
    gen_klsja()
    gen_klsjb()
    gen_klsjc()
    gen_klsj()
    gen_klsjall()
    open("k36b.msrc", "w").write("\n".join(kh.L) + "\n")
