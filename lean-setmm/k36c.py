#!/usr/bin/env python3
"""Step 4b (k36, assembly, third part): the leaves of k33b's context that
mention the assignment ` U ` and no constructor ( LSU : stated for every
parameters' valuation ` z ` of the type former and every constructor ` m ` )
at every assignment that agrees with the constants and gives the type
former its value ( klsua , klsub , klsuz , klsus ), the semantic hypothesis
` HSEM ` ( klsx ), and the environment step for a declaration with
recursive fields under the admissibility conditions ( kindexar ).  Writes
k36c.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import up, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k19a import NM
from k30o import grp, xtshr_b
from k30y import pick
from k21a import As, Pp, Qq, NN, Mm, Cs, DM
import k13b as K13B
import k15b
import k16d
from k16d import sgp_d1, SGp
import k24a
import k24n
import k28o
import k33a
import k33b
import k34d
import k34e
import k35c as K35C
import k35d
import k35e
import k36a
import k36b
from k33a import _norm
del kh.L[:]

YE, EI, UTt, Is = k36a.YE, k36a.EI, k36a.UTt, k36a.Is
YEF = k36b.YEF
TJ, FJ, RPJ, BJ, BJF, PF = k36b.TJ, k36b.FJ, k36b.RPJ, k36b.BJ, k36b.BJF, k36b.PF
R0 = k15b.R0
assert k35d.Z0 == R0
XPZ = k33b.XPZN
assert XPZ == K35C.XTs(As, Pp, SGp, R0, "U")
XTJ = K35C.XTs(TJ, Pp, SGp, R0, "U")
# LSU[i] is the PJSEM[IX[i]] of k28o at the levels SG ( S ), stated for every z and m
IX = [0, 1, 2, 3, 4, 5, 6, 7, 9, 10]
BZ = lambda i, z, j: YEF(_norm(tinst(k28o.PJSEM[IX[i]], {"S": k28o.SG, "Z": z, "J": j})))
LSUx = [YEF(l) for l in k33b.LSU]
for _i in range(10):
    assert LSUx[_i] == "A. z e. %s A. m e. %s %s" % (XPZ, Mm, BZ(_i, "z", "m"))
IA = [0, 1, 5, 8, 9]
IB = [3, 4, 7, 6]
CA = lambda z, j: tstr(grp([BZ(i, z, j) for i in IA]))
CB = lambda z, j: tstr(grp([BZ(i, z, j) for i in IB]))
KLSZ_H = (k36b.KADM_H, ("S e. %s" % D1, "U e. %s" % D3, k36b.AGRU), (k36b.UIVU, "J e. %s" % Mm, "Z e. %s" % XPZ))
UNIFb = lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k"))
assert "A. j e. %s %s" % (Mm, UNIFb("j")) == k16d.UNIF and k16d.UNIF in k36b.KADM_L
NMAx = "A. k e. %s %s" % (NN, NM(DM(As, "k"), YE))
assert NMAx in k36b.KADM_L
AGUU = "A. o e. %s ( U ` o ) = ( %s ` o )" % (YE, UTt)
AGU = "A. o e. %s ( T ` o ) = ( %s ` o )" % (YE, UTt)


def zfacts(p, c, F):
    """SG ( S ) e. D1 , P C_ ( P +o Q ) , KPS ( A , P ) , R0 e. D2 , Z e. D2"""
    g = c.get
    sg = sgp_d1(p, c, g("S e. %s" % D1))
    pN = c.st("syl2anc", [g("%s e. _om" % Pp), g("%s e. _om" % Qq), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN))
    kA = k16d.kps_le_n(p, c, As, Pp, NN, g("%s e. _om" % Pp), F["%s e. _om" % NN], pN, g(KPS(As, NN)))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    zD = c.st("simpld", [xtshr_b(p, c, As, g("%s e. KEx" % As), Pp, g("%s e. _om" % Pp), kA, R0, r0, "Z", g("Z e. %s" % XPZ), SGp, sg, "U", g("U e. %s" % D3))], "Z e. %s" % D2)
    return sg, pN, kA, r0, zD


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


def gen_klsua():
    p = P("klsua", "At a parameters' valuation of the type former and a constructor: the names of the parameters' types, the blanking of the non-recursive fields, the recursive fields' spines, the result type's spine and the shape of the result type's index arguments, at the type's levels.")
    c = Ctx(p, KLSZ_H)
    g = c.get
    F = k36b.jfacts(p, c)
    sg, pN, kA, r0, zD = zfacts(p, c, F)
    jl = g("J e. %s" % Mm)
    out = {}
    # 0: the parameters' types mention only old names
    uj = rsp_at(p, c, "j", "J", Mm, UNIFb, g(k16d.UNIF), jl)
    toks = set(c.H.split()) | set("abcdefghijklmnopqrstuvwxyz") | set(" ".join(BZ(i, "Z", "J") for i in IA).split())
    KV, = pick(toks, 1)

    def pk(c2):
        ch = [c.H, c2.H]
        kl = c2.get("%s e. %s" % (KV, Pp))
        kN = c2.st("sseldd", [up(p, pN, "%s C_ %s" % (Pp, NN), ch), kl], "%s e. %s" % (KV, NN))
        u = rsp_at(p, c2, "k", KV, Pp, lambda k: "%s = %s" % (DM(TJ, k), DM(As, k)), up(p, uj, UNIFb("J"), ch), kl)
        n = rsp_at(p, c2, "k", KV, NN, lambda k: NM(DM(As, k), YE), c2.get(NMAx), kN)
        r, st = K13B.rw(p, c2, n, NM(DM(As, KV), YE), c2.st("eqcomd", [u], "%s = %s" % (DM(As, KV), DM(TJ, KV))), DM(As, KV), DM(TJ, KV))
        assert st == NM(DM(TJ, KV), YE)
        return r
    out[BZ(0, "Z", "J")] = ral_intro(p, c, "k", KV, Pp, lambda k: NM(DM(TJ, k), YE), pk)
    assert "A. k e. %s %s" % (Pp, NM(DM(TJ, "k"), YE)) == BZ(0, "Z", "J")
    # 1: the blanking of the non-recursive fields
    mp = {"Z": "Z", "Y": YE, "S": SGp}
    f = dict(F)
    f["Z e. %s" % D2] = zD
    f["%s e. %s" % (SGp, D1)] = sg
    snr = kasm.apply(p, c, "ksnr", tinst(k34d.KSNR_H, mp), tsub(k34d.SNR, mp), f)
    out[BZ(1, "Z", "J")] = cbv_gh(p, c, snr, tsub(k34d.SNR, mp), BZ(1, "Z", "J"))
    # 5, 8: the spines
    assert BZ(5, "Z", "J") == YEF(k24n.SPK)
    out[BZ(5, "Z", "J")] = F[YEF(k24n.SPK)]
    SPJx, A_, B_, C_, D_ = k36b.spj_parts()
    assert BZ(8, "Z", "J") == SPJx
    out[SPJx] = F[SPJx]
    # 9: the index arguments of the result type at the type's levels
    sA = c.st("simpld", [c.st("simpld", [F[SPJx]], "( %s /\\ %s )" % (A_, B_))], A_)
    sD = c.st("simprd", [c.st("simprd", [F[SPJx]], "( %s /\\ %s )" % (C_, D_))], D_)
    bK = c.st("syl3anc", [F["%s e. KEx" % TJ], F["%s e. _om" % PF], F[KPS(TJ, PF)], p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (TJ, PF, KPS(TJ, PF), BJF))], "%s e. KEx" % BJF)
    f2 = dict(f)
    f2.update(k36b.gfacts(p, c, F, BJF, bK, A_, sA, D_, sD, k36b.GCJ))
    f2[k34e.SPNJ] = sA
    f2[k34e.R1DJ] = F[k34e.R1DJ]
    assert tsub(k36b.LSJx[1], {"S": SGp}) == BZ(9, "Z", "J")
    out[BZ(9, "Z", "J")] = kasm.apply(p, c, "ksrx", tinst(k34e.KSRX_H, {"S": SGp}), BZ(9, "Z", "J"), f2)
    kasm.build(p, c, grp([BZ(i, "Z", "J") for i in IA]), out)
    p.done()


def gen_klsub():
    p = P("klsub", "At a parameters' valuation of the type former and a constructor: the recursive fields' rebased branch valuations, branch tuple sets and codomain index values, and the typing of the codomain index arguments, at the type's levels.")
    c = Ctx(p, KLSZ_H)
    g = c.get
    F = k36b.jfacts(p, c)
    sg, pN, kA, r0, zD = zfacts(p, c, F)
    jl = g("J e. %s" % Mm)
    out = {}
    mp = {"Z": "Z", "Y": YE, "S": SGp}
    f = dict(F)
    f["Z e. %s" % D2] = zD
    f["%s e. %s" % (SGp, D1)] = sg
    HB1, HBR, HCOD = tsub(k34e.HB1p, mp), tsub(k34e.HBRp, mp), tsub(k34e.HCODp, mp)
    assert tsub(k34e.KRECZ, mp) == "( %s /\\ %s /\\ %s )" % (HB1, HBR, HCOD)
    assert (HB1, HCOD, HBR) == (BZ(3, "Z", "J"), BZ(4, "Z", "J"), BZ(7, "Z", "J"))
    rz = kasm.apply(p, c, "krecz", tinst(k34e.KRECZ_H, mp), tsub(k34e.KRECZ, mp), f)
    out[HB1] = c.st("simp1d", [rz], HB1)
    out[HBR] = c.st("simp2d", [rz], HBR)
    out[HCOD] = c.st("simp3d", [rz], HCOD)
    # 6: the typing of the codomain index arguments at the parameters' valuation Z
    uj = rsp_at(p, c, "j", "J", Mm, UNIFb, g(k16d.UNIF), jl)
    xe = k16d.kxtdm_inst(p, c, TJ, F["%s e. KEx" % TJ], As, g("%s e. KEx" % As), Pp, g("%s e. _om" % Pp), F[KPS(TJ, Pp)], kA, uj, R0, r0, s=SGp, sl=sg, t="U", tl=g("U e. %s" % D3))
    assert XTJ == k16d.XTl(TJ, Pp, R0, SGp, "U")
    zJ = c.st("eleqtrrd", [g("Z e. %s" % XPZ), xe], "Z e. %s" % XTJ)
    MAPKS = lambda kv: {"U": "U", "E": TJ, "N": Pp, "K": kv, "B": k24n.dmK(kv), "L": k24n.NYK(kv), "A": As, "M": NN, "G": k35e.GSB(k24n.BK(kv), NN), "F": EI, "Y": YE, "S": SGp}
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
        fk = k36b.LL(p, F, ch)
        kR = ck.get("%s e. %s" % (KV, RPJ))
        rps = ck.st("syl2anc", [ck.get("D e. _V"), fk["J e. _V"], p.st("krpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, FJ))], "%s C_ %s" % (RPJ, FJ))
        kF = ck.st("sseldd", [rps, kR], "%s e. %s" % (KV, FJ))
        ko = ck.st("syl2anc", [kF, fk["%s e. _om" % FJ], p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KV, FJ, FJ, KV))], "%s e. _om" % KV)
        kss = ck.st("syl2anc", [ck.st("syl", [fk["%s e. _om" % FJ], p.st("nnord", [], "( %s e. _om -> Ord %s )" % (FJ, FJ))], "Ord %s" % FJ), kF,
                                p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (FJ, KV, FJ, KV, FJ))], "%s C_ %s" % (KV, FJ))
        fk["%s e. _om" % KV] = ko
        fk[KPS(BJ, KV)] = ck.st("mpd", [fk[KPS(BJ, FJ)], ck.st("syl", [kss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (KV, FJ, KPS(BJ, FJ), KPS(BJ, KV)))], "( %s -> %s )" % (KPS(BJ, FJ), KPS(BJ, KV)))], KPS(BJ, KV))
        dk, ny, bk = k24n.dmK(KV), k24n.NYK(KV), k24n.BK(KV)
        rf = rsp_at(p, ck, "k", KV, RPJ, lambda k: k35e.L9b("J", k), fk[k35e.RFbAll], kR)
        fk["%s e. KEx" % dk] = ck.st("simp1d", [rf], "%s e. KEx" % dk)
        fk["%s e. _om" % ny] = ck.st("simp2d", [rf], "%s e. _om" % ny)
        kpj = ck.st("simp3d", [rf], KPS(dk, ny, "j"))
        fk[KPS(dk, ny)] = ck.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (dk, dk))],
                                                          "( %s <-> %s )" % (KPS(dk, ny, "j"), KPS(dk, ny)))], KPS(dk, ny))
        BKs, (A_, B_, C_, D_) = k33b.spk_parts("J", KV, YE)
        spk = rsp_at(p, ck, "k", KV, RPJ, lambda k: tsub(k24n.SPKb(k), {"Y": YE}), fk[YEF(k24n.SPK)], kR)
        sA = ck.st("simpld", [ck.st("simpld", [spk], "( %s /\\ %s )" % (A_, B_))], A_)
        sD = ck.st("simprd", [ck.st("simprd", [spk], "( %s /\\ %s )" % (C_, D_))], D_)
        bK = ck.st("syl3anc", [fk["%s e. KEx" % dk], fk["%s e. _om" % ny], fk[KPS(dk, ny)], p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (dk, ny, KPS(dk, ny), bk))], "%s e. KEx" % bk)
        for k2, v2 in k36b.gfacts(p, ck, fk, bk, bK, A_, sA, D_, sD, k35e.GSB(bk, NN)).items():
            fk[k2] = v2
        DW = lambda w: tsub(k36a.EIF(k35e.DERK), {"K": w})
        fk[DW(KV)] = rsp_at(p, ck, "w", KV, RPJ, DW, fk["A. w e. %s %s" % (RPJ, DW("w"))], kR)
        fk["%s e. %s" % (SGp, D1)] = up(p, sg, "%s e. %s" % (SGp, D1), ch)
        t = kasm.apply(p, ck, "ktyk", tinst(K35C.KTYK_H, MAPKS(KV)), TYKC(KV), fk)
        rest = TYKC(KV)[len(pre):]
        return rsp_at(p, ck, "m", "Z", XTJ, lambda m: tsub(rest, {"m": m}), t, up(p, zJ, "Z e. %s" % XTJ, ch))
    assert "A. k e. %s %s" % (RPJ, TYKZ("k")) == BZ(6, "Z", "J")
    out[BZ(6, "Z", "J")] = ral_intro(p, c, "k", KV, RPJ, TYKZ, pk)
    kasm.build(p, c, grp([BZ(i, "Z", "J") for i in IB]), out)
    p.done()


KLSUZ = "A. z e. %s A. m e. %s ( %s /\\ %s )" % (XPZ, Mm, CA("z", "m"), CB("z", "m"))


def gen_klsuz():
    p = P("klsuz", "At every parameters' valuation of the type former and every constructor, the leaves of the environment step that mention the assignment, at the type's levels.")
    c = Ctx(p, k36b.KLSJA_H)
    toks = set(c.H.split()) | set(KLSUZ.split()) | set("abcdefghijklmnopqrstuvwxyz")
    ZV, MV = pick(toks, 2)

    def pz(c2):
        def pm(c3):
            h = tinst(KLSZ_H, {"J": MV, "Z": ZV})
            a = kasm.apply(p, c3, "klsua", h, CA(ZV, MV), {})
            b = kasm.apply(p, c3, "klsub", h, CB(ZV, MV), {})
            return c3.st("jca", [a, b], "( %s /\\ %s )" % (CA(ZV, MV), CB(ZV, MV)))
        return ral_intro(p, c2, "m", MV, Mm, lambda m: "( %s /\\ %s )" % (CA(ZV, m), CB(ZV, m)), pm)
    ral_intro(p, c, "z", ZV, XPZ, lambda z: "A. m e. %s ( %s /\\ %s )" % (Mm, CA(z, "m"), CB(z, "m")), pz)
    p.done()


def aguu(p, c, F):
    """U agrees with KUt on the old names"""
    toks = set(c.H.split()) | set("abcdefghijklmnopqrstuvwxyz")
    OV, = pick(toks, 1)

    def po(c2):
        ol = c2.get("%s e. %s" % (OV, YE))
        a1 = rsp_at(p, c2, "o", OV, YE, lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), c2.get(k36b.AGRU), ol)
        a2 = rsp_at(p, c2, "o", OV, YE, lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UTt, o), up(p, F[AGU], AGU, [c.H, c2.H]), ol)
        return c2.st("eqtr3d", [a1, a2], "( U ` %s ) = ( %s ` %s )" % (OV, UTt, OV))
    return ral_intro(p, c, "o", OV, YE, lambda o: "( U ` %s ) = ( %s ` %s )" % (o, UTt, o), po)


HBxt = grp(LSUx + [YEF("A. j e. %s %s" % (Mm, k33a.CJ(k33b.LSJ, "j")))])
assert tstr(HBxt) == YEF(k33b.HB("U", "S"))
assert YEF("A. j e. %s %s" % (Mm, k33a.CJ(k33b.LSJ, "j"))) == k36b.KLSJA


def gen_klsus():
    p = P("klsus", "At every level valuation and every assignment that agrees with the constants and gives the type former its value, the semantic leaves of the environment step for a declaration with recursive fields.")
    c = Ctx(p, k36b.KLSJA_H)
    g = c.get
    out = {}
    zl = kasm.apply(p, c, "klsuz", k36b.KLSJA_H, KLSUZ, {})
    cp = Ctx(p, (grp([BZ(i, "z", "m") for i in IA]), grp([BZ(i, "z", "m") for i in IB])))
    assert cp.H == "( %s /\\ %s )" % (CA("z", "m"), CB("z", "m"))
    for i in IA + IB:
        pr = cp.get(BZ(i, "z", "m"))
        r1 = p.st("ralimi", [pr], "( A. m e. %s %s -> A. m e. %s %s )" % (Mm, cp.H, Mm, BZ(i, "z", "m")))
        r2 = p.st("ralimi", [r1], "( %s -> %s )" % (KLSUZ, LSUx[i]))
        out[LSUx[i]] = c.st("syl", [zl, r2], LSUx[i])
    F = k36a.common(p, c)
    sg = sgp_d1(p, c, g("S e. %s" % D1))
    f = dict(F)
    f[AGUU] = aguu(p, c, F)
    f["%s e. %s" % (SGp, D1)] = sg
    mp = {"S": SGp, "F": EI, "Y": YE}
    assert tsub(k35e.KHR0, mp) == LSUx[2]
    out[LSUx[2]] = kasm.apply(p, c, "khr0", tinst(k35e.KHR0_H, mp), LSUx[2], f)
    # the type former's value at the type's levels
    VIBt, VIBB = k33b.VIBt, k24a.VIBbody("D", "T")
    tV = c.st("elexd", [F["T e. %s" % D3]], "T e. _V")
    vi = c.st("syl2anc", [g("D e. _V"), tV, p.st("kvibval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (VIBt, VIBB))], "%s = %s" % (VIBt, VIBB))
    pre_v = "( s e. %s |-> " % D1
    assert VIBB.startswith(pre_v) and VIBB.endswith(" )")
    BS = VIBB[len(pre_v):-2]
    CUSs = tsub(BS, {"s": SGp})
    assert LSUx[10] == "( ( U ` %s ) ` %s ) = %s" % (Is, SGp, CUSs)
    f1 = c.st("fveq1d", [vi], "( %s ` %s ) = ( %s ` %s )" % (VIBt, SGp, VIBB, SGp))
    f2 = c.st("syl", [sg, p.st("fvmpt", [p.st("!cong", [], "( s = %s -> %s = %s )" % (SGp, BS, CUSs)), p.st("eqid", [], "%s = %s" % (VIBB, VIBB)), p.st("fvex", [], "%s e. _V" % CUSs)],
                                  "( %s e. %s -> ( %s ` %s ) = %s )" % (SGp, D1, VIBB, SGp, CUSs))], "( %s ` %s ) = %s" % (VIBB, SGp, CUSs))
    u1 = c.st("fveq1d", [g(k36b.UIVU)], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Is, SGp, VIBt, SGp))
    e1 = c.st("eqtrd", [u1, f1], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Is, SGp, VIBB, SGp))
    out[LSUx[10]] = c.st("eqtrd", [e1, f2], LSUx[10])
    out[k36b.KLSJA] = kasm.apply(p, c, "klsjall", k36b.KLSJA_H, k36b.KLSJA, {})
    kasm.build(p, c, HBxt, out)
    p.done()


GV, LVv = k33b.GV, k33b.LV
AGRg = YEF(k33b.AGRx(GV))
UIVg = k33b.UIVx(GV)
HBg = lambda u, z: YEF(k33b.HB(u, z))
assert k36a.HSEMx == "A. %s e. %s ( ( %s /\\ %s ) -> A. %s e. %s %s )" % (GV, D3, AGRg, UIVg, LVv, D1, HBg(GV, LVv))
assert tinst(k36b.KLSJA_H, {"U": GV, "S": LVv}) == (k36b.KADM_H, ("%s e. %s" % (LVv, D1), "%s e. %s" % (GV, D3), AGRg), UIVg)


def gen_klsx():
    p = P("klsx", "The semantic hypothesis of the environment step for a declaration with recursive fields, under the admissibility conditions.")
    c = Ctx(p, k36b.KADM_H)
    assert GV not in c.H.split() and LVv not in c.H.split()

    def pg(c2):
        c3 = Ctx(p, (c2.t, (AGRg, UIVg)))
        r = ral_intro(p, c3, LVv, LVv, D1, lambda l: HBg(GV, l),
                      lambda c4: kasm.apply(p, c4, "klsus", tinst(k36b.KLSJA_H, {"U": GV, "S": LVv}), HBg(GV, LVv), {}))
        return p.st("ex", [r], "( %s -> ( ( %s /\\ %s ) -> A. %s e. %s %s ) )" % (c2.H, AGRg, UIVg, LVv, D1, HBg(GV, LVv)))
    ral_intro(p, c, GV, GV, D3, lambda u: "( ( %s /\\ %s ) -> A. %s e. %s %s )" % (YEF(k33b.AGRx(u)), k33b.UIVx(u), LVv, D1, HBg(u, LVv)), pg)
    p.done()


def gen_kindexar():
    p = P("kindexar", "The environment extended by an admissible declaration with recursive fields has a model.")
    c = Ctx(p, k36b.KADM_H)
    F = k36a.common(p, c)
    f = dict(F)
    f[k36a.SEMTx] = kasm.apply(p, c, "kls0", k36a.KADM0_H, k36a.SEMTx, {})
    f[k36a.HSEMx] = kasm.apply(p, c, "klsx", k36b.KADM_H, k36a.HSEMx, {})
    kasm.apply(p, c, "kindexr", k33b.KINDXR_H, k33b.KINDXR, f)
    p.done()


if __name__ == "__main__":
    gen_klsua()
    gen_klsub()
    gen_klsuz()
    gen_klsus()
    gen_klsx()
    gen_kindexar()
    open("k36c.msrc", "w").write("\n".join(kh.L) + "\n")
