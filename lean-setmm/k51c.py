#!/usr/bin/env python3
"""Step 4c, M5 (k51, third part), ported from k36c: the per-former leaves
of ` kmindexr ` 's context that mention the assignment ` U ` ( ` LSEU ` ,
stated for every former ` W ` , every parameters' valuation ` z ` of ` W `
at the type's levels and every constructor ` m ` ) at every assignment that
agrees with ` T ` and gives the formers their values ( kmlsua , kmlsub ,
kmlsuz , kmlsus ), the semantic hypothesis ` HSEM ` ( kmlsx ), and the
environment step for a mutual block under the admissibility conditions
( kmindexar ).  Writes k51c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, up, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k15b import R0
from k16a import BD, DM
import k16d
from k19a import NM, PM
from k30o import grp, xtshr_b
from k33a import split_tree
import k35c as K35C
from k35e import GSB
from k40a import MVI
import k40d
from k41h import Pp, NF, Mm, Cs, Fs, Ie, Ae, Qe
from k42h import CJ, dmK, NYK, BK, SPKb, NNk, Ak, TGk, TGF
from k45d import FORM, IXA, TGFA, SPKA
from k45b import pick
import k48a
import k48b
from k48a import CVJ, CVE, CE, LV, CJ as CJl
import k49a
import k49b
import k50a
import k50b
import k50c
from k50a import EIM, NMAE, CLAA
import k51a
from k51a import KMADM0_H, YE, YEF, UTt, mcommon, sg_d1S, SGS
import k51b
from k51b import (KMADM_H, KMADM_L, AGRU, UIVU, AGUU, AGU, TJ, FJ, PF, BJ, BJF, RPJ, LJXY, LL, jfacts, owner_facts, spj_parts, gfacts, KDAx, WV, NNO, GCJ, TYGMAP,
                  KMLSJA_H, KMLSJA, LSJx)
del kh.L[:]

FV = "W"
Z0 = K35C.Z0
assert Z0 == R0
XPZw = lambda w: K35C.XTs(Ae(w), Pp, SGS, R0, "U")
XPZ = XPZw(FV)
LSEUW = [tsub(l, {"Y": YE, "E": FV}) for l in k48b.LSEU]
PRE = "A. z e. %s A. m e. %s " % (XPZ, Mm)
NZ = 11
assert all(l.startswith(PRE) for l in LSEUW[:NZ]) and not LSEUW[NZ].startswith(PRE)
BZ = lambda i, z, j: tsub(LSEUW[i][len(PRE):], {"z": z, "m": j})
IA = [0, 1, 2, 6, 9, 10]
IB = [4, 5, 8, 7]
CA = lambda z, j: tstr(grp([BZ(i, z, j) for i in IA]))
CB = lambda z, j: tstr(grp([BZ(i, z, j) for i in IB]))
KMLSZ_H = (KMADM_H, ("S e. %s" % D1, "U e. %s" % D3, AGRU), (UIVU, ("%s e. %s" % (FV, NF), "J e. %s" % Mm), "Z e. %s" % XPZ))
AW, QW = Ae(FV), Qe(FV)
NNW = "( %s +o %s )" % (Pp, QW)
UNIFW = tsub(k50b.UNIFE, {"E": FV})
UNIFb = lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(AW, "k"))
assert UNIFW == "A. j e. %s %s" % (Mm, UNIFb("j"))
NMAW = "A. k e. %s %s" % (NNW, NM(DM(AW, "k"), YE))


def wfacts(p, c, F):
    """the facts of former W : A_W e. KEx , Q_W e. _om , KPS , NN_W e. _om , P C_ NN_W , KPS ( A_W , P ) , and the per-former leaves at W ( UNIFE , NMAF )"""
    g = c.get
    wN = g("%s e. %s" % (FV, NF))
    f = k48b.pere_facts(p, c, c, [c.H], FV, wN, YE)
    out = dict(f)
    out["%s e. _om" % NNW] = c.st("syl2anc", [g("%s e. _om" % Pp), f["%s e. _om" % QW], p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, QW, NNW))], "%s e. _om" % NNW)
    pN = c.st("syl2anc", [g("%s e. _om" % Pp), f["%s e. _om" % QW], p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, QW, Pp, NNW))], "%s C_ %s" % (Pp, NNW))
    out["%s C_ %s" % (Pp, NNW)] = pN
    out[KPS(AW, Pp)] = k16d.kps_le_n(p, c, AW, Pp, NNW, g("%s e. _om" % Pp), out["%s e. _om" % NNW], pN, f[KPS(AW, NNW)])
    return out


def zfacts(p, c, F, W_):
    """SG ( S ) e. D1 , R0 e. D2 , Z e. D2"""
    g = c.get
    sg = sg_d1S(p, c, g("S e. %s" % D1))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    zD = c.st("simpld", [xtshr_b(p, c, AW, W_["%s e. KEx" % AW], Pp, g("%s e. _om" % Pp), W_[KPS(AW, Pp)], R0, r0, "Z", g("Z e. %s" % XPZ), SGS, sg, "U", g("U e. %s" % D3))], "Z e. %s" % D2)
    return sg, r0, zD


def cbv_gh(p, c, lab, old, new):
    """the blanking leaf with its inner bound variable g renamed to h"""
    pre = "A. i e. %s ( -. i e. %s -> " % (FJ, RPJ)
    assert old.startswith(pre) and old.endswith(" )") and new.startswith(pre) and new.endswith(" )")
    io, inn = old[len(pre):-2], new[len(pre):-2]
    to, tn = io.split(), inn.split()
    assert to[:3] == ["A.", "g", "e."] and tn[:3] == ["A.", "h", "e."]
    j, depth = 3, 0
    while True:
        w = to[j]
        if w in ("(", "<.", "{"):
            depth += 1
        elif w in (")", ">.", "}"):
            depth -= 1
        j += 1
        if depth == 0:
            break
    X = " ".join(to[3:j])
    BG, BH = " ".join(to[j:]), " ".join(tn[j:])
    assert " ".join(tn[3:j]) == X and tsub(BG, {"g": "h"}) == BH and "h" not in BG.split() and "g" not in BH.split()
    cb = p.st("cbvralvw", [p.st("!cong", [], "( g = h -> ( %s <-> %s ) )" % (BG, BH))], "( %s <-> %s )" % (io, inn))
    PH = "-. i e. %s" % RPJ
    im = p.st("imbi2i", [cb], "( ( %s -> %s ) <-> ( %s -> %s ) )" % (PH, io, PH, inn))
    rb = p.st("ralbii", [im], "( %s <-> %s )" % (old, new))
    return c.st("sylib", [lab, rb], new)


def gen_kmlsua():
    p = P("kmlsua", "At a parameters' valuation of a former of a mutual block and a constructor: the names of the parameters' types, the targets of the recursive fields, the blanking of the "
          "non-recursive fields, the recursive fields' spines, the result type's spine and the shape of the result type's index arguments, at the type's levels.")
    c = Ctx(p, KMLSZ_H)
    g = c.get
    F = jfacts(p, c)
    W_ = wfacts(p, c, F)
    sg, r0, zD = zfacts(p, c, F, W_)
    jl = g("J e. %s" % Mm)
    out = {}
    # 0: the parameters' types mention only old names
    uj = rsp_at(p, c, "j", "J", Mm, UNIFb, W_[UNIFW], jl)
    toks = set(c.H.split()) | set("abcdefghijklmnopqrstuvwxyz") | set(" ".join(BZ(i, "Z", "J") for i in IA).split())
    KV, = pick(toks, 1)

    def pk(c2):
        ch = [c.H, c2.H]
        kl = c2.get("%s e. %s" % (KV, Pp))
        kN = c2.st("sseldd", [up(p, W_["%s C_ %s" % (Pp, NNW)], "%s C_ %s" % (Pp, NNW), ch), kl], "%s e. %s" % (KV, NNW))
        u = rsp_at(p, c2, "k", KV, Pp, lambda k: "%s = %s" % (DM(TJ, k), DM(AW, k)), up(p, uj, UNIFb("J"), ch), kl)
        n = rsp_at(p, c2, "k", KV, NNW, lambda k: NM(DM(AW, k), YE), up(p, W_[NMAW], NMAW, ch), kN)
        return c2.st("mpbird", [n, c2.st("syl", [u, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (DM(TJ, KV), DM(AW, KV), NM(DM(TJ, KV), YE), NM(DM(AW, KV), YE)))],
                                         "( %s <-> %s )" % (NM(DM(TJ, KV), YE), NM(DM(AW, KV), YE)))], NM(DM(TJ, KV), YE))
    out[BZ(0, "Z", "J")] = ral_intro(p, c, "k", KV, Pp, lambda k: NM(DM(TJ, k), YE), pk)
    assert "A. k e. %s %s" % (Pp, NM(DM(TJ, "k"), YE)) == BZ(0, "Z", "J")
    # 1: the targets of the recursive fields are formers
    assert BZ(1, "Z", "J") == TGF, BZ(1, "Z", "J")[:200]
    out[TGF] = F[TGF]
    # 2: the blanking of the non-recursive fields
    mp = {"Z": "Z", "Y": YE, "S": SGS}
    f = LL(p, F, [c.H])
    f["Z e. %s" % D2] = zD
    f["%s e. %s" % (SGS, D1)] = sg
    snr = kasm.apply(p, c, "kmsnr", tinst(k49a.KMSNR_H, mp), tsub(k49a.SNR, mp), f)
    out[BZ(2, "Z", "J")] = cbv_gh(p, c, snr, tsub(k49a.SNR, mp), BZ(2, "Z", "J"))
    # 6, 9: the spines
    spk = rsp_at(p, c, "j'", "J", Mm, lambda j: YEF(tinst(k49b.SPKp, {"J": j})), g(YEF(SPKA)), jl)
    assert BZ(6, "Z", "J") == YEF(k49b.SPKp)
    out[BZ(6, "Z", "J")] = spk
    SPJx, A_, B_, C_, D_ = spj_parts()
    assert BZ(9, "Z", "J") == SPJx
    out[SPJx] = F[SPJx]
    # 10: the index arguments of the result type at the type's levels
    F.update(owner_facts(p, c, F))
    sA = c.st("simpld", [c.st("simpld", [F[SPJx]], "( %s /\\ %s )" % (A_, B_))], A_)
    f2 = f.copy()
    f2[k49b.SPNJ] = sA
    f2[k49b.R1DJ] = F[k49b.R1DJ]
    f2["%s e. _om" % k49b.Qq] = F["%s e. _om" % k49b.Qq]
    assert tsub(LSJx[1], {"S": SGS}) == BZ(10, "Z", "J")
    out[BZ(10, "Z", "J")] = kasm.apply(p, c, "kmsrx", tinst(k49b.KMSRX_H, {"S": SGS}), BZ(10, "Z", "J"), f2)
    kasm.build(p, c, grp([BZ(i, "Z", "J") for i in IA]), out)
    p.done()


def gen_kmlsub():
    p = P("kmlsub", "At a parameters' valuation of a former of a mutual block and a constructor: the recursive fields' rebased branch valuations, branch tuple sets and codomain index values, "
          "and the typing of the codomain index arguments, at the type's levels.")
    c = Ctx(p, KMLSZ_H)
    g = c.get
    F = jfacts(p, c)
    W_ = wfacts(p, c, F)
    sg, r0, zD = zfacts(p, c, F, W_)
    jl = g("J e. %s" % Mm)
    out = {}
    mp = {"Z": "Z", "Y": YE, "S": SGS}
    f = LL(p, F, [c.H])
    f["Z e. %s" % D2] = zD
    f["%s e. %s" % (SGS, D1)] = sg
    f[YEF(k49b.SPKp)] = rsp_at(p, c, "j'", "J", Mm, lambda j: YEF(tinst(k49b.SPKp, {"J": j})), g(YEF(SPKA)), jl)
    HB1, HBR, HCOD = tsub(k49b.HB1p, mp), tsub(k49b.HBRp, mp), tsub(k49b.HCODp, mp)
    assert tsub(k49b.KMRECZ, mp) == "( %s /\\ %s /\\ %s )" % (HB1, HBR, HCOD)
    assert (HB1, HCOD, HBR) == (BZ(4, "Z", "J"), BZ(5, "Z", "J"), BZ(8, "Z", "J"))
    KH = tinst(k49b.KMRECZ_H, mp)
    miss = kasm.missing(c, KH, f)
    assert not miss, [m_[:150] for m_ in miss]
    rz = kasm.apply(p, c, "kmrecz", KH, tsub(k49b.KMRECZ, mp), f)
    out[HB1] = c.st("simp1d", [rz], HB1)
    out[HBR] = c.st("simp2d", [rz], HBR)
    out[HCOD] = c.st("simp3d", [rz], HCOD)
    # 7: the typing of the codomain index arguments at the parameters' valuation Z
    uj = rsp_at(p, c, "j", "J", Mm, UNIFb, W_[UNIFW], jl)
    xe = k16d.kxtdm_inst(p, c, TJ, F["%s e. KEx" % TJ], AW, W_["%s e. KEx" % AW], Pp, g("%s e. _om" % Pp), F[KPS(TJ, Pp)], W_[KPS(AW, Pp)], uj, R0, r0, s=SGS, sl=sg, t="U", tl=g("U e. %s" % D3))
    XTJ = k16d.XTl(TJ, Pp, R0, SGS, "U")
    zJ = c.st("eleqtrrd", [g("Z e. %s" % XPZ), xe], "Z e. %s" % XTJ)
    MAPKS = lambda kv: {"U": "U", "E": TJ, "N": Pp, "K": kv, "B": dmK(kv), "L": NYK(kv), "A": Ak(kv), "M": NNk(kv), "G": GSB(BK(kv), NNk(kv)), "F": EIM, "Y": YE, "S": SGS}
    TYKC = lambda kv: tsub(K35C.KTYK, MAPKS(kv))
    pre = "A. m e. %s " % XTJ

    def TYKZ(kv):
        t = TYKC(kv)
        assert t.startswith(pre)
        rest = t[len(pre):]
        assert rest.split().count("m") == 1
        return tsub(rest, {"m": "Z"})
    toks = set(c.H.split()) | set(" ".join(BZ(i, "Z", "J") for i in IB).split()) | set(tstr(K35C.KTYK_H).split()) | set(K35C.KTYK.split()) | set("abcdefghijklmnopqrstuvwxyz")
    KV, = pick(toks, 1)

    def pk(ck):
        ch = [c.H, ck.H]
        fk = LL(p, F, ch)
        kR = ck.get("%s e. %s" % (KV, RPJ))
        rps = ck.st("syl2anc", [ck.get("D e. _V"), fk["J e. _V"], p.st("kmrpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, FJ))], "%s C_ %s" % (RPJ, FJ))
        kF = ck.st("sseldd", [rps, kR], "%s e. %s" % (KV, FJ))
        ko = ck.st("syl2anc", [kF, fk["%s e. _om" % FJ], p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KV, FJ, FJ, KV))], "%s e. _om" % KV)
        kss = ck.st("syl2anc", [ck.st("syl", [fk["%s e. _om" % FJ], p.st("nnord", [], "( %s e. _om -> Ord %s )" % (FJ, FJ))], "Ord %s" % FJ), kF,
                                p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (FJ, KV, FJ, KV, FJ))], "%s C_ %s" % (KV, FJ))
        fk["%s e. _om" % KV] = ko
        fk[KPS(BJ, KV)] = ck.st("mpd", [fk[KPS(BJ, FJ)], ck.st("syl", [kss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (KV, FJ, KPS(BJ, FJ), KPS(BJ, KV)))], "( %s -> %s )" % (KPS(BJ, FJ), KPS(BJ, KV)))], KPS(BJ, KV))
        dk, ny, bk = dmK(KV), NYK(KV), BK(KV)
        rf = rsp_at(p, ck, WV, KV, RPJ, lambda k: k50c.L9b("J", k), fk[KDAx[0]], kR)
        fk["%s e. KEx" % dk] = ck.st("simp1d", [rf], "%s e. KEx" % dk)
        fk["%s e. _om" % ny] = ck.st("simp2d", [rf], "%s e. _om" % ny)
        kpj = ck.st("simp3d", [rf], KPS(dk, ny, "j"))
        fk[KPS(dk, ny)] = ck.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (dk, dk))],
                                                          "( %s <-> %s )" % (KPS(dk, ny, "j"), KPS(dk, ny)))], KPS(dk, ny))
        BKs, (A_, B_, C_, D_) = k50c.mspk_parts(KV, YE)
        spk = rsp_at(p, ck, WV, KV, RPJ, lambda k: YEF(SPKb(k)), fk[KDAx[1]], kR)
        sA = ck.st("simpld", [ck.st("simpld", [spk], "( %s /\\ %s )" % (A_, B_))], A_)
        sD = ck.st("simprd", [ck.st("simprd", [spk], "( %s /\\ %s )" % (C_, D_))], D_)
        bK = ck.st("syl3anc", [fk["%s e. KEx" % dk], fk["%s e. _om" % ny], fk[KPS(dk, ny)], p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (dk, ny, KPS(dk, ny), bk))], "%s e. KEx" % bk)
        tk = rsp_at(p, ck, "k", KV, RPJ, lambda k: "%s e. %s" % (TGk(k), NF), fk[TGF], kR)
        for k2, v2 in k50c.tgl_facts(p, ck, KV, tk, ck.get(FORM), ck.get(CLAA), fk[NMAE(YE)], ck.get(IXA), ck.get("%s e. _om" % Pp), YY=YE).items():
            fk[k2] = v2
        for k2, v2 in gfacts(p, ck, fk["%s e. _om" % NNk(KV)], bk, bK, A_, sA, D_, sD, GSB(bk, NNk(KV)), NNk(KV)).items():
            fk[k2] = v2
        DW = lambda w: tsub(k50c.DERK, {"F": EIM, "K": w})
        fk[DW(KV)] = rsp_at(p, ck, WV, KV, RPJ, DW, fk[KDAx[2]], kR)
        fk["%s e. %s" % (SGS, D1)] = up(p, sg, "%s e. %s" % (SGS, D1), ch)
        KH = tinst(K35C.KTYK_H, MAPKS(KV))
        miss = kasm.missing(ck, KH, fk)
        assert not miss, [m_[:150] for m_ in miss]
        t = kasm.apply(p, ck, "ktyk", KH, TYKC(KV), fk)
        rest = TYKC(KV)[len(pre):]
        return rsp_at(p, ck, "m", "Z", XTJ, lambda m: tsub(rest, {"m": m}), t, up(p, zJ, "Z e. %s" % XTJ, ch))
    assert "A. k e. %s %s" % (RPJ, TYKZ("k")) == BZ(7, "Z", "J"), BZ(7, "Z", "J")[:300]
    out[BZ(7, "Z", "J")] = ral_intro(p, c, "k", KV, RPJ, TYKZ, pk)
    kasm.build(p, c, grp([BZ(i, "Z", "J") for i in IB]), out)
    p.done()


KMLSUZ_H = (KMADM_H, ("S e. %s" % D1, "U e. %s" % D3, AGRU), (UIVU, "%s e. %s" % (FV, NF)))
KMLSUZ = "A. z e. %s A. m e. %s ( %s /\\ %s )" % (XPZ, Mm, CA("z", "m"), CB("z", "m"))


def gen_kmlsuz():
    p = P("kmlsuz", "At every parameters' valuation of a former of a mutual block and every constructor, the leaves of the environment step that mention the assignment, at the type's levels.")
    c = Ctx(p, KMLSUZ_H)
    toks = set(c.H.split()) | set(KMLSUZ.split()) | set("abcdefghijklmnopqrstuvwxyz")
    ZV, MV = pick(toks, 2)

    def pz(c2):
        def pm(c3):
            h = tinst(KMLSZ_H, {"J": MV, "Z": ZV})
            a = kasm.apply(p, c3, "kmlsua", h, CA(ZV, MV), {})
            b = kasm.apply(p, c3, "kmlsub", h, CB(ZV, MV), {})
            return c3.st("jca", [a, b], "( %s /\\ %s )" % (CA(ZV, MV), CB(ZV, MV)))
        return ral_intro(p, c2, "m", MV, Mm, lambda m: "( %s /\\ %s )" % (CA(ZV, m), CB(ZV, m)), pm)
    ral_intro(p, c, "z", ZV, XPZ, lambda z: "A. m e. %s ( %s /\\ %s )" % (Mm, CA(z, "m"), CB(z, "m")), pz)
    p.done()


def gen_kmlsus():
    p = P("kmlsus", "At every level valuation and every assignment that agrees with ` T ` and gives the formers their values, the per-former semantic leaves of the environment step for "
          "a mutual block, at former ` W ` .")
    c = Ctx(p, KMLSUZ_H)
    g = c.get
    out = {}
    zl = kasm.apply(p, c, "kmlsuz", KMLSUZ_H, KMLSUZ, {})
    cp = Ctx(p, (grp([BZ(i, "z", "m") for i in IA]), grp([BZ(i, "z", "m") for i in IB])))
    assert cp.H == "( %s /\\ %s )" % (CA("z", "m"), CB("z", "m"))
    for i in IA + IB:
        pr = cp.get(BZ(i, "z", "m"))
        r1 = p.st("ralimi", [pr], "( A. m e. %s %s -> A. m e. %s %s )" % (Mm, cp.H, Mm, BZ(i, "z", "m")))
        r2 = p.st("ralimi", [r1], "( %s -> %s )" % (KMLSUZ, LSEUW[i]))
        out[LSEUW[i]] = c.st("syl", [zl, r2], LSEUW[i])
    F = mcommon(p, c)
    sg = sg_d1S(p, c, g("S e. %s" % D1))
    W_ = wfacts(p, c, F)
    f = dict(F)
    f.update(W_)
    toks = set(c.H.split()) | set("abcdefghijklmnopqrstuvwxyz")
    OV, = pick(toks, 1)

    def po(c2):
        ol = c2.get("%s e. %s" % (OV, YE))
        a1 = rsp_at(p, c2, "o", OV, YE, lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), c2.get(AGRU), ol)
        a2 = rsp_at(p, c2, "o", OV, YE, lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UTt, o), up(p, F[AGU], AGU, [c.H, c2.H]), ol)
        return c2.st("eqtr3d", [a1, a2], "( U ` %s ) = ( %s ` %s )" % (OV, UTt, OV))
    f[AGUU] = ral_intro(p, c, "o", OV, YE, lambda o: "( U ` %s ) = ( %s ` %s )" % (o, UTt, o), po)
    f["%s e. %s" % (SGS, D1)] = sg
    f["%s KMod %s" % (UTt, EIM)] = F[k50a.KMUTMOD]
    mp = {"S": SGS, "F": EIM, "Y": YE, "E": FV}
    assert tsub(k50c.KMHR0, mp) == LSEUW[3]
    KH = tinst(k50c.KMHR0_H, mp)
    miss = kasm.missing(c, KH, f)
    assert not miss, [m_[:150] for m_ in miss]
    out[LSEUW[3]] = kasm.apply(p, c, "kmhr0", KH, LSEUW[3], f)
    # the former's value at the type's levels
    VIBt = MVI("D", "T", FV)
    VIBB = tsub(k40d.VIBbody("D", "T"), {"E": FV})
    tV = c.st("elexd", [F["T e. %s" % D3]], "T e. _V")
    wN = g("%s e. %s" % (FV, NF))
    vi = c.st("syl3anc", [g("D e. _V"), tV, c.st("elexd", [wN], "%s e. _V" % FV),
                          p.st("kmvival", [], "( ( D e. _V /\\ T e. _V /\\ %s e. _V ) -> %s = %s )" % (FV, VIBt, VIBB))], "%s = %s" % (VIBt, VIBB))
    pre_v = "( s e. %s |-> " % D1
    assert VIBB.startswith(pre_v) and VIBB.endswith(" )")
    BS = VIBB[len(pre_v):-2]
    CUSs = tsub(BS, {"s": SGS})
    assert LSEUW[11] == "( ( U ` %s ) ` %s ) = %s" % (Ie(FV), SGS, CUSs), LSEUW[11][:300]
    f1 = c.st("fveq1d", [vi], "( %s ` %s ) = ( %s ` %s )" % (VIBt, SGS, VIBB, SGS))
    f2 = c.st("syl", [sg, p.st("fvmpt", [p.st("!cong", [], "( s = %s -> %s = %s )" % (SGS, BS, CUSs)), p.st("eqid", [], "%s = %s" % (VIBB, VIBB)), p.st("fvex", [], "%s e. _V" % CUSs)],
                                  "( %s e. %s -> ( %s ` %s ) = %s )" % (SGS, D1, VIBB, SGS, CUSs))], "( %s ` %s ) = %s" % (VIBB, SGS, CUSs))
    ui = rsp_at(p, c, "e", FV, NF, lambda e: "( U ` %s ) = %s" % (Ie(e), MVI("D", "T", e)), g(UIVU), wN)
    u1 = c.st("fveq1d", [ui], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Ie(FV), SGS, VIBt, SGS))
    e1 = c.st("eqtrd", [u1, f1], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Ie(FV), SGS, VIBB, SGS))
    out[LSEUW[11]] = c.st("eqtrd", [e1, f2], LSEUW[11])
    kasm.build(p, c, grp(LSEUW), out)
    p.done()


GV = k48b.GV
AGRg = YEF(k48b.AGRx(GV))
UIVg = k48b.UIVx(GV)
HBg = lambda u, z: YEF(k48b.HB(u, z))
HSEMx = YEF(k48b.HSEM)
assert HSEMx == "A. %s e. %s ( ( %s /\\ %s ) -> A. %s e. %s %s )" % (GV, D3, AGRg, UIVg, LV, D1, HBg(GV, LV))
assert tinst(KMLSJA_H, {"U": GV, "S": LV}) == (KMADM_H, ("%s e. %s" % (LV, D1), "%s e. %s" % (GV, D3), AGRg), UIVg)
assert tstr(k48b.HBt(GV, LV)) == k48b.HB(GV, LV)


def gen_kmlsx():
    p = P("kmlsx", "The semantic hypothesis of the environment step for a mutual block, under the admissibility conditions.")
    c = Ctx(p, KMADM_H)
    assert GV not in c.H.split() and LV not in c.H.split()
    toks = set(c.H.split()) | set(HSEMx.split()) | set("abcdefghijklmnopqrstuvwxyz")
    EV, = pick(toks, 1)
    AJ, AE_ = [YEF(x) for x in k48b.HBt(GV, LV)]

    def pg(c2):
        c3 = Ctx(p, (c2.t, (AGRg, UIVg)))

        def pl(c4):
            mp = {"U": GV, "S": LV}
            aj = kasm.apply(p, c4, "kmlsjall", tinst(KMLSJA_H, mp), tsub(KMLSJA, mp), {})
            assert tsub(KMLSJA, mp) == AJ
            body = lambda e: tsub(CE(k48b.LSEU, e), {"S": LV, "U": GV, "Y": YE})
            ae = ral_intro(p, c4, CVE, EV, NF, body,
                           lambda c5: kasm.apply(p, c5, "kmlsus", tinst(KMLSUZ_H, {"U": GV, "S": LV, FV: EV}), tsub(tstr(grp(LSEUW)), {"U": GV, "S": LV, FV: EV}), {}))
            assert "A. %s e. %s %s" % (CVE, NF, body(CVE)) == AE_
            assert tsub(tstr(grp(LSEUW)), {"U": GV, "S": LV, FV: EV}) == body(EV)
            return c4.st("jca", [aj, ae], HBg(GV, LV))
        r = ral_intro(p, c3, LV, LV, D1, lambda l: HBg(GV, l), pl)
        return p.st("ex", [r], "( %s -> ( ( %s /\\ %s ) -> A. %s e. %s %s ) )" % (c2.H, AGRg, UIVg, LV, D1, HBg(GV, LV)))
    ral_intro(p, c, GV, GV, D3, lambda u: "( ( %s /\\ %s ) -> A. %s e. %s %s )" % (YEF(k48b.AGRx(u)), k48b.UIVx(u), LV, D1, HBg(u, LV)), pg)
    p.done()


def gen_kmindexar():
    p = P("kmindexar", "The environment extended by an admissible mutual block has a model.")
    c = Ctx(p, KMADM_H)
    F = mcommon(p, c)
    f = dict(F)
    f[k51a.SEMTx] = kasm.apply(p, c, "kmls0", KMADM0_H, k51a.SEMTx, {})
    f[HSEMx] = kasm.apply(p, c, "kmlsx", KMADM_H, HSEMx, {})
    miss = kasm.missing(c, k48b.KMINDXR_H, f)
    assert not miss, [m_[:150] for m_ in miss]
    kasm.apply(p, c, "kmindexr", k48b.KMINDXR_H, k48b.KMINDXR, f)
    p.done()


if __name__ == "__main__":
    gen_kmlsua()
    gen_kmlsub()
    gen_kmlsuz()
    gen_kmlsus()
    gen_kmlsx()
    gen_kmindexar()
    open("k51c.msrc", "w").write("\n".join(kh.L) + "\n")
