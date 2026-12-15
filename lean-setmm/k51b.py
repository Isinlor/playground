#!/usr/bin/env python3
"""Step 4c, M5 (k51, second part), ported from k36b: the per-constructor
leaves of ` kmindexr ` 's context ( ` LSJU ` : the blanking and the recursive
fields' domains, the result type's index arguments, typing at the
assignment ` U ` ) at every level valuation and assignment that agrees with
` T ` on the old names and gives the formers their values, from the
admissibility conditions of a mutual block ( kmlsja , kmlsjb , kmlsjc ,
kmlsj , kmlsjall ).  Writes k51b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr, CL
from k13b import D1, D2, D3, up, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k15b import R0
from k16a import BD, DM
from k19a import NM, PM
from k30o import grp, xtshr_b
from k33a import split_tree
import k35c as K35C
from k35e import GSB, KGNM_H
from k41h import Pp, NF, Mm, Cs, Fs, Os, Ie, Ae, Qe
from k42h import CJ, dmK, NYK, BK, SPKb, Qk, NNk, Ak, TGk, TGF
from k45d import FORM, IXA, TGFA, SPKA
from k45b import pick
import k48a
import k48b
from k48a import Y_, CVJ, CJ as CJl
import k49a
import k49b
import k50a
import k50b
import k50c
from k50a import EIM, NMAE, CLAA, KMUMOD_H, KMUMOD, AGRY, UIVA, VTYA, DIST
import k51a
from k51a import KMADM0_L, KMADM0_H, YE, YEF, UTt, UTD3, mcommon, sg_d1S, SGS
del kh.L[:]

TJ, FJ = CJ, Fs("J")
PF = "( %s +o %s )" % (Pp, FJ)
BJ, BJF = BD(TJ, Pp), BD(TJ, PF)
RPJ = "( KMrp ` <. D , J >. )"
OJ = Os("J")
AO, QO = Ae(OJ), Qe(OJ)
NNO = "( %s +o %s )" % (Pp, QO)
JA = lambda s: "A. j' e. %s %s" % (Mm, tsub(s, {"J": "j'"}))
NMNRA, R1AA = JA(YEF(k49a.NMNRJ)), JA(k49a.R1AJ)
NMRBA, R1BA, R1CA, R1DA = JA(YEF(k49b.NMRBJ)), JA(k49b.R1BJ), JA(k49b.R1CJ), JA(k49b.R1DJ)
GCJ = GSB(BJF, NNO)
TYGMAP = {"U": "U", "F": EIM, "E": TJ, "N": PF, "A": AO, "M": NNO, "G": GCJ, "Y": YE}
DERJ = tsub(K35C.GDER, TYGMAP)
DERJA = JA(DERJ)
DERAx = tsub(k50c.DERA, {"F": EIM})
NEW1 = [NMNRA, R1AA, NMRBA, R1BA, R1CA, R1DA, DERJA, DERAx]
KMADM_L = KMADM0_L + NEW1
KMADM_H = grp(KMADM_L)
AGRU = "A. o e. %s ( T ` o ) = ( U ` o )" % YE
UIVU = k48b.UIVx("U")
KMLSJ_H = (KMADM_H, ("S e. %s" % D1, "U e. %s" % D3, AGRU), (UIVU, "J e. %s" % Mm))
LSJx = [YEF(l) for l in k48b.LSJU]
LJXY = [YEF(l) for l in k48b.LJX]
AGUU = "A. o e. %s ( U ` o ) = ( %s ` o )" % (YE, UTt)
AGU = "A. o e. %s ( T ` o ) = ( %s ` o )" % (YE, UTt)
AKA = k50a.AKA
L8, L9 = k50b.L8, k50b.L9
assert L8 in KMADM_L and L9 in KMADM_L and YEF(k48b.PERJX) in KMADM_L
WV = k50c.WV
KDAx = [tsub(x, {"F": EIM, "Y": YE}) for x in k50c.KDA]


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

    def keys(self):
        return set(self.base) | set(self.extra)


def cbv(p, c, lab, dom, f, v_old, v_new):
    if v_old == v_new:
        return lab
    return c.st("sylib", [lab, p.st("cbvralvw", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (v_old, v_new, f(v_old), f(v_new)))],
                                    "( A. %s e. %s %s <-> A. %s e. %s %s )" % (v_old, dom, f(v_old), v_new, dom, f(v_new)))], "A. %s e. %s %s" % (v_new, dom, f(v_new)))


from k45d import BDF


def jfacts(p, c):
    """facts at the constructor J and the assignment U"""
    g = c.get
    F = mcommon(p, c)
    F[VTYA] = kasm.apply(p, c, "kmvty", KMADM0_H, VTYA, {})
    toks = set(c.H.split()) | set("abcdefghijklmnopqrstuvwxyz")
    EV, OV = pick(toks, 2)
    F[AKA] = ral_intro(p, c, "e", EV, NF, lambda e: "%s e. KEx" % Ae(e),
                       lambda c2: c2.st("simp1d", [rsp_at(p, c2, "e", EV, NF, BDF, c2.get(FORM), c2.get("%s e. %s" % (EV, NF)))], "%s e. KEx" % Ae(EV)))
    fu = dict(F)
    fu[AGRY(YE)] = g(AGRU)
    fu[UIVA] = g(UIVU)
    assert UIVA == UIVU
    F[KMUMOD] = kasm.apply(p, c, "kmumod", KMUMOD_H, KMUMOD, fu)
    jl = g("J e. %s" % Mm)
    pj = rsp_at(p, c, CVJ, "J", Mm, lambda j: CJl([YEF(l) for l in k48b.LJX], j), g(YEF(k48b.PERJX)), jl)
    split_tree(p, c, pj, grp(LJXY), F)
    L8b = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs(o), BD(Cs(o), Pp), KPS(BD(Cs(o), Pp), Fs(o)))
    assert L8 == "A. o e. %s %s" % (Mm, L8b("o"))
    l8 = rsp_at(p, c, "o", "J", Mm, L8b, g(L8), jl)
    F["%s e. _om" % FJ] = c.st("simp1d", [l8], "%s e. _om" % FJ)
    F["%s e. KEx" % BJ] = c.st("simp2d", [l8], "%s e. KEx" % BJ)
    F[KPS(BJ, FJ)] = c.st("simp3d", [l8], KPS(BJ, FJ))
    for A_ in NEW1:
        body = A_[len("A. j' e. %s " % Mm):]
        F[tsub(body, {"j'": "J"})] = rsp_at(p, c, "j'", "J", Mm, lambda j, b=body: tsub(b, {"j'": j}), g(A_), jl)
    F["%s e. _om" % PF] = c.st("syl2anc", [g("%s e. _om" % Pp), F["%s e. _om" % FJ], p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, FJ, PF))], "%s e. _om" % PF)
    pF = c.st("syl2anc", [g("%s e. _om" % Pp), F["%s e. _om" % FJ], p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, FJ, Pp, PF))], "%s C_ %s" % (Pp, PF))
    F[KPS(TJ, Pp)] = c.st("mpd", [F[KPS(TJ, PF)], c.st("syl", [pF, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, PF, KPS(TJ, PF), KPS(TJ, Pp)))], "( %s -> %s )" % (KPS(TJ, PF), KPS(TJ, Pp)))], KPS(TJ, Pp))

    def po(c2):
        ol = c2.get("%s e. %s" % (OV, YE))
        a1 = rsp_at(p, c2, "o", OV, YE, lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), c2.get(AGRU), ol)
        a2 = rsp_at(p, c2, "o", OV, YE, lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UTt, o), up(p, F[AGU], AGU, [c.H, c2.H]), ol)
        return c2.st("eqtr3d", [a1, a2], "( U ` %s ) = ( %s ` %s )" % (OV, UTt, OV))
    F[AGUU] = ral_intro(p, c, "o", OV, YE, lambda o: "( U ` %s ) = ( %s ` %s )" % (o, UTt, o), po)
    F["J e. _V"] = c.st("elexd", [jl], "J e. _V")
    # the per-field families of KMSRC: RFbK , SPKK , DERK at every recursive field ( bound variable WV )
    L9b = lambda o, k: k50c.L9b(o, k)
    rfa = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. ( KMrp ` <. D , %s >. ) %s" % (o, L9b(o, "k")), g(L9), jl)
    F[KDAx[0]] = cbv(p, c, rfa, RPJ, lambda k: L9b("J", k), "k", WV)
    spj = rsp_at(p, c, "j'", "J", Mm, lambda j: YEF(tinst(k50c.SPKp, {"J": j})), g(YEF(SPKA)), jl)
    F[KDAx[1]] = cbv(p, c, spj, RPJ, lambda k: YEF(SPKb(k)), "k", WV)
    DWb = lambda w: tsub(k50c.DERK, {"F": EIM, "K": w})
    dra = F["A. w e. %s %s" % (RPJ, DWb("w"))]
    F[KDAx[2]] = cbv(p, c, dra, RPJ, DWb, "w", WV)
    F[TGF] = rsp_at(p, c, "j'", "J", Mm, lambda j: tsub(TGF, {"J": j}), g(TGFA), jl)
    return F


Z0 = K35C.Z0


def snr_src(p, cm, F, s, sl, MV):
    """in cm (containing MV e. XT ( TJ , P , s , Z0 , U ) and the lifted facts F): SNR and SRC at level s and parameters MV"""
    XM = K35C.XTs(TJ, Pp, s, Z0, "U")
    ml = cm.get("%s e. %s" % (MV, XM))
    mD = cm.st("simpld", [xtshr_b(p, cm, TJ, F["%s e. KEx" % TJ], Pp, cm.get("%s e. _om" % Pp), F[KPS(TJ, Pp)], Z0, cm.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2)), MV, ml,
                                   s, sl, "U", cm.get("U e. %s" % D3))], "%s e. %s" % (MV, D2))
    mp = {"Z": MV, "Y": YE, "S": s}
    f = F.copy()
    f["%s e. %s" % (MV, D2)] = mD
    f["%s e. %s" % (s, D1)] = sl
    snr = kasm.apply(p, cm, "kmsnr", tinst(k49a.KMSNR_H, mp), tsub(k49a.SNR, mp), f)
    f[tsub(k49a.SNR, mp)] = snr
    XMU = K35C.XTs(TJ, Pp, s, Z0, UTt)
    NMPJ = LJXY[2]
    HN = ((("%s e. %s" % (s, D1), "%s e. %s" % (Z0, D2)), ("U e. %s" % D3, "%s e. %s" % (UTt, D3))), (("%s e. KEx" % TJ, "%s e. _om" % Pp, KPS(TJ, Pp)), ("%s e. %s" % (YE, PM), AGUU, NMPJ)))
    f["%s e. %s" % (Z0, D2)] = cm.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2))
    xn = kasm.apply(p, cm, "kxtnm", HN, "%s = %s" % (XM, XMU), f)
    f["%s e. %s" % (MV, XMU)] = cm.st("eleqtrd", [ml, xn], "%s e. %s" % (MV, XMU))
    mp2 = {"Z": MV, "Y": YE, "S": s, "F": EIM}
    KH = tinst(k50c.KMSRC_H, mp2)
    miss = kasm.missing(cm, KH, f)
    assert not miss, [m_[:150] for m_ in miss]
    src = kasm.apply(p, cm, "kmsrc", KH, tsub(k50c.k40e.SRC, mp2), f)
    return snr, src


def gen_kmlsja():
    p = P("kmlsja", "At a constructor of a mutual block, the blanking leaves of the non-recursive fields and the recursive fields' domains, at the level valuation and at the type's levels.")
    c = Ctx(p, KMLSJ_H)
    F = jfacts(p, c)
    sl = c.get("S e. %s" % D1)
    sg = sg_d1S(p, c, sl)
    toks = set(c.H.split()) | set(LSJx[0].split()) | set(LSJx[8].split()) | set("abcdefghijklmnopqrstuvwxyz")
    MV, = pick(toks, 1)
    SNRb = lambda s, m: tsub(k49a.SNR, {"Z": m, "S": s})
    SRCb = lambda s, m: tsub(k50c.k40e.SRC, {"Z": m, "S": s})

    def p0(cm):
        Fm = LL(p, F, [c.H, cm.H])
        a, b = snr_src(p, cm, Fm, "S", cm.get("S e. %s" % D1), MV)
        return cm.st("jca", [a, b], "( %s /\\ %s )" % (SNRb("S", MV), SRCb("S", MV)))
    l0 = ral_intro(p, c, "m", MV, K35C.XTs(TJ, Pp, "S", Z0, "U"), lambda m: "( %s /\\ %s )" % (SNRb("S", m), SRCb("S", m)), p0)
    assert "A. m e. %s ( %s /\\ %s )" % (K35C.XTs(TJ, Pp, "S", Z0, "U"), SNRb("S", "m"), SRCb("S", "m")) == LSJx[0], LSJx[0][:200]

    def p8(cm):
        Fm = LL(p, F, [c.H, cm.H])
        a, b = snr_src(p, cm, Fm, SGS, up(p, sg, "%s e. %s" % (SGS, D1), [c.H, cm.H]), MV)
        return b
    l8 = ral_intro(p, c, "m", MV, K35C.XTs(TJ, Pp, SGS, Z0, "U"), lambda m: SRCb(SGS, m), p8)
    assert "A. m e. %s %s" % (K35C.XTs(TJ, Pp, SGS, Z0, "U"), SRCb(SGS, "m")) == LSJx[8]
    c.st("jca", [l0, l8], "( %s /\\ %s )" % (LSJx[0], LSJx[8]))
    p.done()


def owner_facts(p, c, F):
    """the owner's facts of constructor J: A_O e. KEx , Q_O e. _om , KPS , P + Q_O e. _om , CL , NM at YE"""
    g = c.get
    oN = rsp_at(p, c, "o", "J", Mm, lambda o: "%s e. %s" % (Os(o), NF), g(k48b.OWN), g("J e. %s" % Mm))
    bd = rsp_at(p, c, "e", OJ, NF, BDF, g(FORM), oN)
    out = {"%s e. %s" % (OJ, NF): oN, "%s e. KEx" % AO: c.st("simp1d", [bd], "%s e. KEx" % AO), "%s e. _om" % QO: c.st("simp2d", [bd], "%s e. _om" % QO), KPS(AO, NNO): c.st("simp3d", [bd], KPS(AO, NNO))}
    out["%s e. _om" % NNO] = c.st("syl2anc", [g("%s e. _om" % Pp), out["%s e. _om" % QO], p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, QO, NNO))], "%s e. _om" % NNO)
    out[CL(AO, "(/)")] = rsp_at(p, c, "e", OJ, NF, lambda e: CL(Ae(e), "(/)"), g(CLAA), oN)
    out[NM(AO, YE)] = rsp_at(p, c, "e", OJ, NF, lambda e: NM(Ae(e), YE), F[NMAE(YE)], oN)
    return out


def spj_parts():
    SPJx = LJXY[4]
    A_ = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NNO, BJF)
    B_ = "( %s KSp %s ) = %s" % (BJF, NNO, k49b.k42m.IC)
    head = "( ( %s /\\ %s ) /\\ ( " % (A_, B_)
    assert SPJx.startswith(head), SPJx[:300]
    rest = SPJx[len(head):-4]
    D_ = "A. o e. %s %s" % (NNO, NM("( %s KAg o )" % BJF, YE))
    assert rest.endswith(" /\\ %s" % D_), rest[-200:]
    C_ = rest[:-len(" /\\ %s" % D_)]
    assert SPJx == "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (A_, B_, C_, D_)
    return SPJx, A_, B_, C_, D_


def gfacts(p, c, NNl, B, Bl, A_, Al, D_, Dl, G, N):
    """G = the arguments of the spine B listed from the last: G e. _V, A. k ( G ` k ) e. KEx, A. k NM ( G ` k )"""
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (N, G)
    gK = c.st("syl3anc", [Bl, NNl, Al, p.st("kgkx", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (B, N, A_, GKX))], GKX)
    GNM = "A. k e. %s %s" % (N, NM("( %s ` k )" % G, YE))
    gN = kasm.apply(p, c, "kgnm", tinst(KGNM_H, {"N": N, "M": YE, "B": B}), GNM, {D_: Dl, "%s e. _om" % N: NNl})
    gV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % G)], "%s e. _V" % G)
    return {"%s e. _V" % G: gV, GKX: gK, GNM: gN}


def gen_kmlsjb():
    p = P("kmlsjb", "At a constructor of a mutual block, the result type's index arguments do not depend on the recursive fields and have the owner's binder types, at the level valuation "
          "and at the type's levels.")
    c = Ctx(p, KMLSJ_H)
    F = jfacts(p, c)
    F.update(owner_facts(p, c, F))
    sl = c.get("S e. %s" % D1)
    sg = sg_d1S(p, c, sl)
    SPJx, A_, B_, C_, D_ = spj_parts()
    sA = c.st("simpld", [c.st("simpld", [F[SPJx]], "( %s /\\ %s )" % (A_, B_))], A_)
    sD = c.st("simprd", [c.st("simprd", [F[SPJx]], "( %s /\\ %s )" % (C_, D_))], D_)
    bK = c.st("syl3anc", [F["%s e. KEx" % TJ], F["%s e. _om" % PF], F[KPS(TJ, PF)], p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (TJ, PF, KPS(TJ, PF), BJF))], "%s e. KEx" % BJF)
    f = LL(p, F, [c.H])
    for k, v in gfacts(p, c, F["%s e. _om" % NNO], BJF, bK, A_, sA, D_, sD, GCJ, NNO).items():
        f[k] = v
    f[k49b.SPNJ] = sA
    f[k49b.R1DJ] = F[k49b.R1DJ]
    l1 = kasm.apply(p, c, "kmsrx", k49b.KMSRX_H, LSJx[1], f)
    l2 = kasm.apply(p, c, "ktyg", tinst(K35C.KTYG_H, TYGMAP), LSJx[2], f)
    f2 = f.copy()
    f2["%s e. %s" % (SGS, D1)] = sg
    mp7 = dict(TYGMAP)
    mp7["S"] = SGS
    assert tsub(K35C.KTYG, mp7) == LSJx[7]
    l7 = kasm.apply(p, c, "ktyg", tinst(K35C.KTYG_H, mp7), LSJx[7], f2)
    c.st("3jca", [l1, l2, l7], "( %s /\\ %s /\\ %s )" % (LSJx[1], LSJx[2], LSJx[7]))
    p.done()


def gen_kmlsjc():
    p = P("kmlsjc", "At a constructor of a mutual block, the recursive fields' rebased branch valuations, branch tuple sets and codomain index values, and the typing of the codomain "
          "index arguments at the assignment.")
    c = Ctx(p, KMLSJ_H)
    F = jfacts(p, c)
    g = c.get
    XTm = K35C.XTs(TJ, Pp, "S", Z0, "U")
    toks = set(c.H.split()) | set(" ".join(LSJx).split()) | set(tstr(K35C.KTYK_H).split()) | set("abcdefghijklmnopqrstuvwxyz")
    MV, KV = pick(toks, 2)
    mpz = lambda m: {"Z": m, "Y": YE}
    RZ = lambda m: tsub(k49b.KMRECZ, mpz(m))
    HB1z, HBRz, HCODz = (lambda m: tsub(k49b.HB1p, mpz(m))), (lambda m: tsub(k49b.HBRp, mpz(m))), (lambda m: tsub(k49b.HCODp, mpz(m)))
    assert RZ("m") == "( %s /\\ %s /\\ %s )" % (HB1z("m"), HBRz("m"), HCODz("m"))
    jl = g("J e. %s" % Mm)
    F[YEF(k49b.SPKp)] = rsp_at(p, c, "j'", "J", Mm, lambda j: YEF(tinst(k49b.SPKp, {"J": j})), g(YEF(SPKA)), jl)

    def pm(cm):
        f = LL(p, F, [c.H, cm.H])
        ml = cm.get("%s e. %s" % (MV, XTm))
        f["%s e. %s" % (MV, D2)] = cm.st("simpld", [xtshr_b(p, cm, TJ, f["%s e. KEx" % TJ], Pp, cm.get("%s e. _om" % Pp), f[KPS(TJ, Pp)], Z0, cm.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2)), MV, ml,
                                                       "S", cm.get("S e. %s" % D1), "U", cm.get("U e. %s" % D3))], "%s e. %s" % (MV, D2))
        KH = tinst(k49b.KMRECZ_H, mpz(MV))
        miss = kasm.missing(cm, KH, f)
        assert not miss, [m_[:150] for m_ in miss]
        return kasm.apply(p, cm, "kmrecz", KH, RZ(MV), f)
    rz = ral_intro(p, c, "m", MV, XTm, RZ, pm)
    AR = "A. m e. %s %s" % (XTm, RZ("m"))
    outs = []
    for k_, (sel, part) in enumerate([("simp2", HBRz), ("simp1", HB1z), ("simp3", HCODz)]):
        im = p.st(sel, [], "( %s -> %s )" % (RZ("m"), part("m")))
        outs.append(c.st("syl", [rz, p.st("ralimi", [im], "( %s -> A. m e. %s %s )" % (AR, XTm, part("m")))], "A. m e. %s %s" % (XTm, part("m"))))
        assert "A. m e. %s %s" % (XTm, part("m")) == LSJx[3 + k_], k_
    MAPKU = lambda kv: {"U": "U", "E": TJ, "N": Pp, "K": kv, "B": dmK(kv), "L": NYK(kv), "A": Ak(kv), "M": NNk(kv), "G": GSB(BK(kv), NNk(kv)), "F": EIM, "Y": YE}
    TYKC = lambda kv: tsub(K35C.KTYK, MAPKU(kv))

    def pk(ck):
        f = LL(p, F, [c.H, ck.H])
        kR = ck.get("%s e. %s" % (KV, RPJ))
        rps = ck.st("syl2anc", [ck.get("D e. _V"), f["J e. _V"], p.st("kmrpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, FJ))], "%s C_ %s" % (RPJ, FJ))
        kF = ck.st("sseldd", [rps, kR], "%s e. %s" % (KV, FJ))
        ko = ck.st("syl2anc", [kF, f["%s e. _om" % FJ], p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KV, FJ, FJ, KV))], "%s e. _om" % KV)
        kss = ck.st("syl2anc", [ck.st("syl", [f["%s e. _om" % FJ], p.st("nnord", [], "( %s e. _om -> Ord %s )" % (FJ, FJ))], "Ord %s" % FJ), kF,
                                p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (FJ, KV, FJ, KV, FJ))], "%s C_ %s" % (KV, FJ))
        f["%s e. _om" % KV] = ko
        f[KPS(BJ, KV)] = ck.st("mpd", [f[KPS(BJ, FJ)], ck.st("syl", [kss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (KV, FJ, KPS(BJ, FJ), KPS(BJ, KV)))], "( %s -> %s )" % (KPS(BJ, FJ), KPS(BJ, KV)))], KPS(BJ, KV))
        dk, ny, bk = dmK(KV), NYK(KV), BK(KV)
        rf = rsp_at(p, ck, WV, KV, RPJ, lambda k: k50c.L9b("J", k), f[KDAx[0]], kR)
        f["%s e. KEx" % dk] = ck.st("simp1d", [rf], "%s e. KEx" % dk)
        f["%s e. _om" % ny] = ck.st("simp2d", [rf], "%s e. _om" % ny)
        kpj = ck.st("simp3d", [rf], KPS(dk, ny, "j"))
        f[KPS(dk, ny)] = ck.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (dk, dk))],
                                                         "( %s <-> %s )" % (KPS(dk, ny, "j"), KPS(dk, ny)))], KPS(dk, ny))
        BKs, (A_, B_, C_, D_) = k50c.mspk_parts(KV, YE)
        spk = rsp_at(p, ck, WV, KV, RPJ, lambda k: YEF(SPKb(k)), f[KDAx[1]], kR)
        sA = ck.st("simpld", [ck.st("simpld", [spk], "( %s /\\ %s )" % (A_, B_))], A_)
        sD = ck.st("simprd", [ck.st("simprd", [spk], "( %s /\\ %s )" % (C_, D_))], D_)
        bK = ck.st("syl3anc", [f["%s e. KEx" % dk], f["%s e. _om" % ny], f[KPS(dk, ny)], p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (dk, ny, KPS(dk, ny), bk))], "%s e. KEx" % bk)
        tk = rsp_at(p, ck, "k", KV, RPJ, lambda k: "%s e. %s" % (TGk(k), NF), f[TGF], kR)
        for k2, v2 in k50c.tgl_facts(p, ck, KV, tk, ck.get(FORM), ck.get(CLAA), f[NMAE(YE)], ck.get(IXA), ck.get("%s e. _om" % Pp), YY=YE).items():
            f[k2] = v2
        for k2, v2 in gfacts(p, ck, f["%s e. _om" % NNk(KV)], bk, bK, A_, sA, D_, sD, GSB(bk, NNk(KV)), NNk(KV)).items():
            f[k2] = v2
        DW = lambda w: tsub(k50c.DERK, {"F": EIM, "K": w})
        f[DW(KV)] = rsp_at(p, ck, WV, KV, RPJ, DW, f[KDAx[2]], kR)
        KH = tinst(K35C.KTYK_H, MAPKU(KV))
        miss = kasm.missing(ck, KH, f)
        assert not miss, [m_[:150] for m_ in miss]
        return kasm.apply(p, ck, "ktyk", KH, TYKC(KV), f)
    tk = ral_intro(p, c, "k", KV, RPJ, TYKC, pk)
    pre = "A. m e. %s " % XTm
    assert TYKC("k").startswith(pre)
    BODY = TYKC("k")[len(pre):]
    assert "A. m e. %s A. k e. %s %s" % (XTm, RPJ, BODY) == LSJx[6]
    rc = p.st("ralcom", [], "( A. k e. %s A. m e. %s %s <-> %s )" % (RPJ, XTm, BODY, LSJx[6]))
    l6 = c.st("sylib", [tk, rc], LSJx[6])
    c.st("jca", [c.st("3jca", outs, "( %s /\\ %s /\\ %s )" % (LSJx[3], LSJx[4], LSJx[5])), l6], "( ( %s /\\ %s /\\ %s ) /\\ %s )" % (LSJx[3], LSJx[4], LSJx[5], LSJx[6]))
    p.done()


assert k49b.SRXa == LSJx[1]


def gen_kmlsj():
    p = P("kmlsj", "At a constructor of a mutual block, the per-constructor semantic leaves of the environment step, at every level valuation and assignment that agrees with ` T ` "
          "and gives the formers their values.")
    c = Ctx(p, KMLSJ_H)
    a = kasm.apply(p, c, "kmlsja", KMLSJ_H, "( %s /\\ %s )" % (LSJx[0], LSJx[8]), {})
    b = kasm.apply(p, c, "kmlsjb", KMLSJ_H, "( %s /\\ %s /\\ %s )" % (LSJx[1], LSJx[2], LSJx[7]), {})
    d = kasm.apply(p, c, "kmlsjc", KMLSJ_H, "( ( %s /\\ %s /\\ %s ) /\\ %s )" % (LSJx[3], LSJx[4], LSJx[5], LSJx[6]), {})
    f = {}
    split_tree(p, c, a, (LSJx[0], LSJx[8]), f)
    split_tree(p, c, b, (LSJx[1], LSJx[2], LSJx[7]), f)
    split_tree(p, c, d, ((LSJx[3], LSJx[4], LSJx[5]), LSJx[6]), f)
    kasm.build(p, c, grp(LSJx), f)
    assert tstr(grp(LSJx)) == CJl(LSJx, "J")
    p.done()


KMLSJA_H = (KMADM_H, ("S e. %s" % D1, "U e. %s" % D3, AGRU), UIVU)
KMLSJA = "A. %s e. %s %s" % (CVJ, Mm, CJl(LSJx, CVJ))


def gen_kmlsjall():
    p = P("kmlsjall", "At every constructor of a mutual block, the per-constructor semantic leaves of the environment step.")
    c = Ctx(p, KMLSJA_H)
    toks = set(c.H.split()) | set(KMLSJA.split()) | set("abcdefghijklmnopqrstuvwxyz")
    JV, = pick(toks, 1)
    ral_intro(p, c, CVJ, JV, Mm, lambda j: CJl(LSJx, j), lambda c2: kasm.apply(p, c2, "kmlsj", tinst(KMLSJ_H, {"J": JV}), CJl(LSJx, JV), {}))
    p.done()


if __name__ == "__main__":
    gen_kmlsja()
    gen_kmlsjb()
    gen_kmlsjc()
    gen_kmlsj()
    gen_kmlsjall()
    open("k51b.msrc", "w").write("\n".join(kh.L) + "\n")
