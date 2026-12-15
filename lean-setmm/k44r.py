#!/usr/bin/env python3
"""Step 4c, M5 (k44, eighteenth part): the context of rule ` J ` of a mutual
block at a valuation ` r' ` of its binders, and the constructor's tree there
(k30t for a mutual block).  The rule's own former is the owner ` O ( J ) `
of constructor ` J ` : the hypotheses are those of ` kmihfag ` at
` E := O ( J ) ` with the recursor named ` ( R ` O ( J ) ) ` .
` kmiocb ` : ` kmcbtree ` at the type's levels ` SG ( s ) ` , its hypotheses
from the rule's context ( ` PJS ` moved to constructor ` J ` 's parameter
valuations by ` UNIF ` , ` HSRC ` , ` TYJ ` ); ` kmiomv ` : the value of the
left side's major premise is the constructor's value at the constructor's
valuation, in the owner's body at the root index values ( ` kmvapp ` ).
Writes k44r.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, trep
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import DM, SPA
from k41h import Pp, Mm, NF, Cs, Fs, CSs
import k41e
from k16c import XTl
from k16d import kxtdm_inst, kps_le_n
import k40e as k24f
import k40f as k24i
import k42d as k28d
import k43b
import k43c
import k43g as k28p
import k44c as k30c
import k44f as k30f
import k44m as k30o
from k43b import GC, GCo
from k30e import rsp_self
from k30q import _uniq
import k16d
import k42m as k28m
import k44l as k30n
from k16a import PARt
from k16c import KIl
from k16d import CUl
from k16d import xtshr_g, fvmpt_at
from karith import Arith
from k13b import FD
from k44b import NJc
from k41g import MTF, MNRF
from k40c import G3
from k43g import VCB, VCBbody

OJ = k30f.OJ
TBO = lambda x: tinst(x, {"E": OJ})
Qq, NN, As = TBO(k41e.Qq), TBO(k41e.NN), TBO(k41e.As)
NFM = "( %s +o %s )" % (NF, Mm)
UNIF = TBO(k43b.UNIF)
RO = "( R ` %s )" % OJ


def _rabdom(x):
    """the domain DOM of { t e. DOM | ... } , DOM a parenthesized term"""
    t = x.split()
    assert t[:4] == ["{", "t", "e.", "("]
    d = 0
    for j in range(3, len(t)):
        d += {"(": 1, ")": -1}.get(t[j], 0)
        if d == 0:
            return " ".join(t[3:j + 1])
    raise ValueError(x[:80])


class _K28o:
    """k28o's names at the owner"""
    SG = k43b.SG
    XPz = TBO(k43b.XPz)
    PJSEM = k43b.PJSEM
    PJZ_L = [TBO(x) for x in k43b.PJZ_L]
    PJZb = staticmethod(lambda L, z: TBO(k43b.PJZb(L, z)))
    Ks, Bs = staticmethod(k43b.Ks), staticmethod(k43b.Bs)
    G3 = G3
    g3_from_gc = staticmethod(k43b.g3_from_gc)
    PR = k43b.PR
    FIB = TBO(k43c.FIB)


k28o = _K28o


grp = k30o.grp
conj_split = k30o.conj_split
SG = k28o.SG
fJ = Fs("J")
FAG0 = [tinst(l, {"E": OJ, "R": RO}) for l in leaves(k30o.KIHFAG_H) if l not in k30o.BRY and l not in k30o.FLDK and l not in k30o.RULE]
TYJ = tinst(k28p.TYJa, {"S": SG})
XCPs = tinst(k28p.XCP, {"S": SG})
XPz = k28o.XPz
SRCm = lambda m: tsub(k24f.SRC, {"Z": m, "S": SG})
SNRm = lambda m: tsub(k24f.SNR, {"Z": m, "S": SG})
HSRC = "A. m e. %s %s" % (XCPs, SRCm("m"))
KIOV_L = _uniq(FAG0 + list(leaves(k30f.KIOZC_H)) + [TYJ, HSRC])
KIOV_H = grp(KIOV_L)
assert leaves(KIOV_H) == KIOV_L
TT = k30c.kmcbtree_terms()
KCB_C = "A. q e. %s %s" % (TT["XTC"], trep(TT["TGT"], "z", "q"))
KCBs = tinst(KCB_C, {"S": SG})
XTCs = tinst(TT["XTC"], {"S": SG})
LABq = lambda q: tinst(k24i.KLAB_C, {"S": SG, "z": q})
KIOCB_C = "( %s /\\ A. q e. %s %s )" % (KCBs, XTCs, LABq("q"))
KVCBs = tinst(k28p.KVCB_H, {"S": SG})
PJS = dict(zip(k28o.PJSEM, k28o.PJZ_L))
assert XCPs == XTl(Cs("J"), Pp, R0, SG, "U")
assert tinst(k24i.HSEM, {"S": SG}) == "A. m e. %s ( %s /\\ %s )" % (XCPs, SNRm("m"), SRCm("m"))
assert k24f.SNR == tsub(k28d.HSEMp, {"h": "g"})
for _v in ("z", "m"):
    assert _v not in k24f.SNR.split() and _v not in k24f.SRC.split()


def rule_basics(p, c):
    """common facts in a context containing KIOV_L"""
    g = c.get
    f = {}
    f["sS"], f["sU"], f["sT"], f["sD"] = g("s e. %s" % D1), g("U e. %s" % D3), g("T e. %s" % D3), g("D e. _V")
    f["sP"], f["sQ"], f["sM"], f["sN"] = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("%s e. _om" % NF)
    f["gc"], f["jM"], f["unif"] = g(GC), g("J e. %s" % Mm), g(UNIF)
    f["sA"], f["kpA"] = g("%s e. KEx" % As), g(KPS(As, NN))
    f["sgd"] = k30f.sg_d1m(p, c, f["sS"])
    f["ej"] = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> ( ( KEv ` ( %s ` j ) ) ` s ) = ( ( KEv ` ( %s ` j' ) ) ` s ) )" % (k30f.USp, k30f.USp))], "%s = %s" % (k30f.SGj, SG))
    f["r0"] = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    gcj = rsp_at(p, c, "j'", "J", Mm, GCo, f["gc"], f["jM"])
    f["gcj"] = gcj
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs("J"), fJ))
    f["cK"], f["fO"] = c.st("simpld", [g1], "%s e. KEx" % Cs("J")), c.st("simprd", [g1], "%s e. _om" % fJ)
    NA = "( %s +o %s )" % (Pp, fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (k28o.Ks("J"), KPS(Cs("J"), NA), SPA(k28o.Bs("J"), Qq)))
    f["kpc"] = c.st("simp2d", [g2], KPS(Cs("J"), NA))
    f["ksO"] = c.st("simp1d", [g2], "%s e. _om" % k28o.Ks("J"))
    return f


def xcp_eq(p, c, f):
    """( H -> XT(CJ,P,R0)(SG,U) = XT(A,P,R0)(SG,U) )"""
    sP = f["sP"]
    NA = "( %s +o %s )" % (Pp, fJ)
    kpcP = kps_le_n(p, c, Cs("J"), Pp, NA, None, None, c.st("syl2anc", [sP, f["fO"], p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, NA))], "%s C_ %s" % (Pp, NA)), f["kpc"])
    kpAP = kps_le_n(p, c, As, Pp, NN, None, None, c.st("syl2anc", [sP, f["sQ"], p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN)), f["kpA"])
    f["kpcP"], f["kpAP"] = kpcP, kpAP
    unm = rsp_at(p, c, "j", "J", Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), f["unif"], f["jM"])
    return kxtdm_inst(p, c, Cs("J"), f["cK"], As, f["sA"], Pp, sP, kpcP, kpAP, unm, R0, f["r0"], s=SG, sl=f["sgd"], t="U", tl=f["sU"])


def pjs_at(p, c, L, zlab_all, zX, z, jM):
    """( H -> tinst(L, {S: SG, Z: z}) ) from PJS's leaf for L and ( H -> z e. XPz )"""
    PB = lambda z_: k28o.PJZb(L, z_)
    if z == "z":
        a = rsp_self(p, c, "z", XPz, PB("z"), zlab_all, zX)
    else:
        a = rsp_at(p, c, "z", z, XPz, PB, zlab_all, zX)
    return rsp_at(p, c, "m", "J", Mm, lambda m: tinst(L, {"S": SG, "Z": z, "J": m}), a, jM)


def kvcb_facts(p, c, f, xq, zlab, zt):
    """labels of kcbtree's hypotheses at S := SG in a context containing KIOV_L (TYJ , HSRC);
    zlab : ( c.H -> zt e. XPz ) for the facts with no parameters' valuation"""
    g = c.get
    jM = f["jM"]
    facts = {"%s e. %s" % (SG, D1): f["sgd"], "%s e. KEx" % Cs("J"): f["cK"], KPS(Cs("J"), "( %s +o %s )" % (Pp, fJ)): f["kpc"], TYJ: g(TYJ)}
    facts[k28o.G3] = k28o.g3_from_gc(p, c, f["gc"])
    # facts with no parameters' valuation: at GP
    for L in k28o.PJSEM:
        Ls = tinst(L, {"S": SG})
        if Ls in leaves(KVCBs) and "Z" not in L.split():
            facts[Ls] = pjs_at(p, c, L, g(PJS[L]), zlab, zt, jM)
    # facts for every valuation of the constructor's parameter binders
    for L in k28o.PJSEM:
        Am = "A. m e. %s %s" % (XCPs, tinst(L, {"Z": "m", "S": SG}))
        if Am not in leaves(KVCBs):
            continue

        def prove(c2, L=L):
            ch = [c.H, c2.H]
            zX = c2.st("eleqtrd", [c2.get("d e. %s" % XCPs), up(p, xq, "%s = %s" % (XCPs, XPz), ch)], "d e. %s" % XPz)
            return pjs_at(p, c2, L, up(p, g(PJS[L]), PJS[L], ch), zX, "d", up(p, jM, "J e. %s" % Mm, ch))
        facts[Am] = ral_intro(p, c, "m", "d", XCPs, lambda m, L=L: tinst(L, {"Z": m, "S": SG}), prove)
    # HSEM : the non-recursive fields from PJS ( HSEMp ) , the recursive ones from HSRC
    HSm = lambda m: "( %s /\\ %s )" % (SNRm(m), SRCm(m))
    HSi = lambda z: tinst(k28d.HSEMp, {"S": SG, "Z": z})
    k_ = HSi("d").index(" -> A. h e. ")
    INh = HSi("d")[k_ + 4:-2]
    INg = tsub(INh, {"h": "g"})
    PRE = HSi("d")[len("A. i e. %s ( " % fJ):k_]
    hdr = INh.split()
    j_ = 3
    d = 0
    for t_ in range(3, len(hdr)):
        if hdr[t_] in ("(", "<.", "{"):
            d += 1
        elif hdr[t_] in (")", ">.", "}"):
            d -= 1
        if d == 0:
            j_ = t_
            break
    XI = " ".join(hdr[3:j_ + 1])
    Bh = " ".join(hdr[j_ + 1:])
    Bg = tsub(Bh, {"h": "g"})
    assert INh == "A. h e. %s %s" % (XI, Bh) and "g" not in INh.split() and "h" not in XI.split()
    cb = p.st("cbvralvw", [p.st("!cong", [], "( h = g -> ( %s <-> %s ) )" % (Bh, Bg))], "( %s <-> %s )" % (INh, INg))
    ib = p.st("imbi2i", [cb], "( ( %s -> %s ) <-> ( %s -> %s ) )" % (PRE, INh, PRE, INg))
    rb = p.st("ralbii", [ib], "( %s <-> %s )" % (HSi("d"), SNRm("d")))

    def phs(c2):
        ch = [c.H, c2.H]
        zC = c2.get("d e. %s" % XCPs)
        zX = c2.st("eleqtrd", [zC, up(p, xq, "%s = %s" % (XCPs, XPz), ch)], "d e. %s" % XPz)
        a = pjs_at(p, c2, k28d.HSEMp, up(p, g(PJS[k28d.HSEMp]), PJS[k28d.HSEMp], ch), zX, "d", up(p, jM, "J e. %s" % Mm, ch))
        b = c2.st("sylib", [a, rb], SNRm("d"))
        r = rsp_at(p, c2, "m", "d", XCPs, SRCm, up(p, g(HSRC), HSRC, ch), zC)
        return c2.st("jca", [b, r], HSm("d"))
    facts[tinst(k24i.HSEM, {"S": SG})] = ral_intro(p, c, "m", "d", XCPs, HSm, phs)
    return facts


def gen_kmiocb():
    p = P("kmiocb", "At a valuation of the binders of rule ` J ` of a mutual block: the coherent trees that constructor ` J ` builds at the type's levels, at every valuation of its binders.")
    c = Ctx(p, KIOV_H)
    g = c.get
    f = rule_basics(p, c)
    jM = f["jM"]
    xq = xcp_eq(p, c, f)
    kz = kasm.apply(p, c, "kmiozc", k30f.KIOZC_H, k30f.KIOZC_C, {})
    KZ2 = conj_split(k30f.KIOZC_C)[1]
    assert conj_split(KZ2)[0] == "%s e. %s" % (k30f.GP, XCPs)
    gpX = c.st("simp1d", [c.st("simprd", [kz], KZ2)], "%s e. %s" % (k30f.GP, XCPs))
    gpZ = c.st("eleqtrd", [gpX, xq], "%s e. %s" % (k30f.GP, XPz))
    facts = kvcb_facts(p, c, f, xq, gpZ, k30f.GP)
    miss = kasm.missing(c, KVCBs, facts)
    assert not miss, [m_[:200] for m_ in miss]
    kt = kasm.apply(p, c, "kmcbtree", KVCBs, KCBs, facts)

    def plab(c2):
        ch = [c.H, c2.H]
        f2 = {k_: up(p, v_, k_, ch) for k_, v_ in facts.items()}
        KL = tinst(k24i.KLAB_H, {"S": SG, "z": "q"})
        for l in leaves(KL):
            if l not in f2 and l in c.paths:
                f2[l] = up(p, c.get(l), l, ch)
        return kasm.apply(p, c2, "kmlabcb", KL, LABq("q"), f2)
    la = ral_intro(p, c, "q", "q", XTCs, LABq, plab)
    c.st("jca", [kt, la], KIOCB_C)
    p.done()


# ------------------------------------------------------------------ the rule's context with the constructor's tree ( generic W , H , Z , A )
SUBZ = {"S": SG, "z": "Z"}
SHZg = k30o.SHZ
Z0jZ = tinst(TT["Z0j"], SUBZ)
MBXZ = tinst(TT["MBX"], SUBZ)
PHA = tinst(TT["PHf"]("A"), SUBZ)
TGXZ = tinst(TT["TGX"], SUBZ)
LABZZ = tinst(k24i.KLAB_C, SUBZ)
CYZZ = tinst(TT["CYZ"], SUBZ)
E0Z = tinst(TT["E0"], SUBZ)
TRFA = tinst(TT["TRF"]("A"), SUBZ)
FCxs = tinst(k28p.FCx, {"S": SG})
FCs_ = tinst(k28p.FC, {"S": SG})
CHGA = tinst(TT["CHG"]("A"), SUBZ)
assert PHA == "( %s e. %s /\\ ( -. %s -> ( %s ` Z ) = %s ) /\\ %s )" % (TRFA, CYZZ, E0Z, FCxs, TRFA, CHGA)
assert E0Z == k28o.PR
WLF = "W e. %s" % XTl(k30f.LFJ, fJ, "H", "s", "U")
ZXg = "Z e. %s" % XTl(Cs("J"), NJc, R0, SG, "U")
SHX = "%s e. %s" % (SHZg, XCPs)
SHG = "%s = %s" % (SHZg, PARt("H", NFM))
assert tsub(k30f.SHZ, {}) == trep(SHZg, "Z", k30f.ZC) and k30f.GP == PARt(k30f.G1, NFM)
KIOG_L = _uniq(FAG0 + [TYJ, HSRC] + [tinst(l, {"E": OJ}) for l in k30o.RULE] + [WLF, ZXg, SHX, SHG, "A e. %s" % MBXZ, PHA, TGXZ, LABZZ])
KIOG_H = grp(KIOG_L)
assert leaves(KIOG_H) == KIOG_L
WGg = lambda e: KIl(e, "W", "s", "U")
K2 = "( ( %s +o %s ) +o %s )" % (fJ, Mm, NF)
HJ = "( %s ` J )" % CSs
MAJm = "( ( KBa ` <. ( ( KBa ` <. <. 2o , <. ( 1st ` %s ) , %s >. >. , %s >. ) ` %s ) , %s >. ) ` (/) )" % (HJ, k30f.USp, Pp, K2, fJ)
MV = WGg(MAJm)
FIB = k28o.FIB
FIBb = lambda z: tinst(FIB[len("( z e. %s |-> " % D2):-2], {"z": z})
assert FIB == "( z e. %s |-> %s )" % (D2, FIBb("z"))
KIOMV_C = "( %s = ( %s ` Z ) /\\ %s e. ( %s ` %s ) /\\ %s e. LW )" % (MV, FCxs, MV, FIB, Z0jZ, MV)


def ag12(p, c, f):
    """( H -> A. o e. fJ ( W ` o ) = ( Z ` o ) ) and ( H -> A. o e. P ( W ` ( K2 +o o ) ) = ( Z ` ( fJ +o o ) ) ) from FVZ , PRM"""
    g = c.get
    fvz, prm = g(k30n.FVZ), g(k30n.PRM)
    AG1 = "A. o e. %s ( W ` o ) = ( Z ` o )" % fJ
    eqc = p.st("eqcom", [], "( ( Z ` o ) = ( W ` o ) <-> ( W ` o ) = ( Z ` o ) )")
    ag1 = c.st("sylib", [fvz, p.st("ralbii", [eqc], "( %s <-> %s )" % (k30n.FVZ, AG1))], AG1)
    BODY = lambda o: "( W ` ( %s +o %s ) ) = ( Z ` ( %s +o %s ) )" % (K2, o, fJ, o)

    def pa2(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        cP = c2.get("c e. %s" % Pp)
        co = c2.st("syl2anc", [cP, L(f["sP"], "%s e. _om" % Pp), p.st("elnn", [], "( ( c e. %s /\\ %s e. _om ) -> c e. _om )" % (Pp, Pp))], "c e. _om")
        PB = lambda j: "( Z ` ( %s +o %s ) ) = ( W ` ( %s +o ( %s +o %s ) ) )" % (fJ, j, fJ, NFM, j)
        r = rsp_at(p, c2, "j", "c", "_om", PB, L(prm, k30n.PRM), co)
        A = Arith(p, c2, {fJ: L(f["fO"], "%s e. _om" % fJ), Mm: L(f["sM"], "%s e. _om" % Mm), NF: L(f["sN"], "%s e. _om" % NF), "c": co})
        ar = A.eq("( %s +o c )" % K2, "( %s +o ( %s +o c ) )" % (fJ, NFM))
        e1 = c2.st("fveq2d", [ar], "( W ` ( %s +o c ) ) = ( W ` ( %s +o ( %s +o c ) ) )" % (K2, fJ, NFM))
        return c2.st("eqtr4d", [e1, r], BODY("c"))
    ag2 = ral_intro(p, c, "o", "c", Pp, BODY, pa2)
    return ag1, ag2


def gen_kmiomv():
    p = P("kmiomv", "At a valuation of the binders of rule ` J ` of a mutual block with the constructor's valuation ` Z ` and the children ` A ` of its tree: the value of the left side's major premise is the constructor's value at ` Z ` , in the type former's body at the root index values.")
    c = Ctx(p, KIOG_H)
    g = c.get
    f = rule_basics(p, c)
    sS, sU, sT, sD, jM, sP, sM, sgd = f["sS"], f["sU"], f["sT"], f["sD"], f["jM"], f["sP"], f["sM"], f["sgd"]
    xq = xcp_eq(p, c, f)
    shZ = c.st("eleqtrd", [g(SHX), xq], "%s e. %s" % (SHZg, XPz))
    facts = kvcb_facts(p, c, f, xq, shZ, SHZg)
    # the constructor's value at SG
    uk = pjs_at(p, c, k28m.UK, g(PJS[k28m.UK]), shZ, SHZg, jM)
    assert tinst(k28m.UK, {"S": SG, "Z": SHZg, "J": "J"}) == k28m.UK
    jV, tV, uV = c.st("elexd", [jM], "J e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sU], "U e. _V")
    VB = VCBbody("D", "J", "T", "U")
    vcb = c.st("syl2anc", [c.st("jca", [sD, jV], "( D e. _V /\\ J e. _V )"), c.st("jca", [tV, uV], "( T e. _V /\\ U e. _V )"),
                           p.st("kmvcval", [], "( ( ( D e. _V /\\ J e. _V ) /\\ ( T e. _V /\\ U e. _V ) ) -> %s = %s )" % (VCB("D", "J", "T", "U"), VB))],
               "%s = %s" % (VCB("D", "J", "T", "U"), VB))
    body_s = VB[len("( s e. %s |-> " % D1):-2]
    assert VB == "( s e. %s |-> %s )" % (D1, body_s) and "a" not in body_s.split()
    body_a = tsub(body_s, {"s": "a"})
    VBa = "( a e. %s |-> %s )" % (D1, body_a)
    cbv = p.st("cbvmptv", [p.st("!cong", [], "( s = a -> %s = %s )" % (body_s, body_a))], "%s = %s" % (VB, VBa))
    CUU = tsub(body_s, {"s": SG})
    v2 = c.st("syl", [sgd, p.st("fvmpt", [p.st("!cong", [], "( a = %s -> %s = %s )" % (SG, body_a, CUU)), p.st("eqid", [], "%s = %s" % (VBa, VBa)), p.st("fvex", [], "%s e. _V" % CUU)],
                                "( %s e. %s -> ( %s ` %s ) = %s )" % (SG, D1, VBa, SG, CUU))], "( %s ` %s ) = %s" % (VBa, SG, CUU))
    CUx = CUl(Cs("J"), NJc, FCxs, R0, SG, "U")
    fcx = p.st("cbvmptv", [p.st("!cong", [], "( z = h -> %s = %s )" % (tinst(k28p.IFz, {"S": SG}), tinst(k28p.IFh, {"S": SG})))], "%s = %s" % (FCs_, FCxs))
    assert CUU == CUl(Cs("J"), NJc, FCs_, R0, SG, "U"), CUU[:300]
    v3 = p.st("ax-mp", [fcx, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FCs_, FCxs, CUU, CUx))], "%s = %s" % (CUU, CUx))
    KSJ = "( U ` %s )" % k28o.Ks("J")
    assert k28o.Ks("J") == "( 1st ` %s )" % HJ
    e1 = c.st("fveq1d", [uk], "( %s ` %s ) = ( %s ` %s )" % (KSJ, SG, VCB("D", "J", "T", "U"), SG))
    e2 = c.st("fveq1d", [vcb], "( %s ` %s ) = ( %s ` %s )" % (VCB("D", "J", "T", "U"), SG, VB, SG))
    e3 = c.st("a1i", [p.st("fveq1i", [cbv], "( %s ` %s ) = ( %s ` %s )" % (VB, SG, VBa, SG))], "( %s ` %s ) = ( %s ` %s )" % (VB, SG, VBa, SG))
    VALc = "( %s ` %s ) = %s" % (KSJ, SG, CUx)
    vu = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [e1, e2], "( %s ` %s ) = ( %s ` %s )" % (KSJ, SG, VB, SG)), e3], "( %s ` %s ) = ( %s ` %s )" % (KSJ, SG, VBa, SG)), v2],
                                       "( %s ` %s ) = %s" % (KSJ, SG, CUU)), c.st("a1i", [v3], "%s = %s" % (CUU, CUx))], VALc)
    # the constructor's body is a function into LW
    fcD0 = kasm.apply(p, c, "kmfcbfd", tinst(k28p.KFCB_H, {"S": SG}), "%s e. %s" % (FCs_, FD), facts)
    fcD = c.st("eqeltrrd", [c.st("a1i", [fcx], "%s = %s" % (FCs_, FCxs)), fcD0], "%s e. %s" % (FCxs, FD))
    # kvapp at the constructor
    ag1, ag2 = ag12(p, c, f)
    A = Arith(p, c, {fJ: f["fO"], Mm: sM, NF: f["sN"]})
    k2o = A.mem(K2)
    assert k43c._NS["OUT"](HJ, Pp, fJ, K2) == MAJm
    Htc = tinst(k43c.KMVAPP_H, {"S": "s", "V": "U", "H": HJ, "P": Pp, "N": fJ, "E": Cs("J"), "F": FCxs, "Z": "Z", "R": "W", "K": K2})
    fk = {VALc: vu, "%s e. %s" % (FCxs, FD): fcD, "%s e. _om" % K2: k2o, leaves(Htc)[-2]: ag1, leaves(Htc)[-1]: ag2, KPS(Cs("J"), NJc): f["kpc"], "%s e. _om" % fJ: f["fO"], "%s e. KEx" % Cs("J"): f["cK"]}
    assert leaves(Htc)[3] == VALc, (leaves(Htc)[3][:200], VALc[:200])
    mv = kasm.apply(p, c, "kmvapp", Htc, "%s = ( %s ` Z )" % (MV, FCxs), fk)
    # the root index values and the tree
    pha = g(PHA)
    tC = c.st("simp1d", [pha], "%s e. %s" % (TRFA, CYZZ))
    tgx = g(TGXZ)
    z0X = c.st("simpld", [tgx], "%s e. %s" % (Z0jZ, XTl(As, NN, R0, SG, "T")))
    nn = c.st("syl2anc", [sP, f["sQ"], p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    z0D = c.st("simpld", [xtshr_g(p, c, As, f["sA"], NN, nn, f["kpA"], R0, f["r0"], Z0jZ, z0X, SG, sgd, "T", sT)], "%s e. %s" % (Z0jZ, D2))
    CYb = CYZZ
    KC = _rabdom(CYb)
    cyV = p.st("rabex", [p.st("fvex", [], "%s e. _V" % KC)], "%s e. _V" % CYb)
    i01 = p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % CYb)
    assert FIBb(Z0jZ) == "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (k28o.PR, CYb, CYb)
    fb = fvmpt_at(p, c, "z", FIB, FIBb, Z0jZ, z0D, p.st("ifex", [i01, cyV], "%s e. _V" % FIBb(Z0jZ)), dom=D2)
    cne = c.st("neneqd", [c.st("ne0d", [tC], "%s =/= (/)" % CYb)], "-. %s = (/)" % CYb)
    zD = g("Z e. %s" % D2)
    IFhs = tinst(k28p.IFh, {"S": SG})
    assert FCxs == "( h e. %s |-> %s )" % (D2, IFhs)
    ELSE = IFhs[len("if ( %s , (/) , " % k28o.PR):-2]
    assert IFhs == "if ( %s , (/) , %s )" % (k28o.PR, ELSE)
    elV = p.st("ovex", [], "%s e. _V" % tsub(ELSE, {"h": "Z"}))
    fcz = fvmpt_at(p, c, "h", FCxs, lambda h: tsub(IFhs, {"h": h}), "Z", zD, p.st("ifex", [p.st("0ex", [], "(/) e. _V"), elV], "%s e. _V" % tsub(IFhs, {"h": "Z"})), dom=D2)
    GOAL = "%s e. ( %s ` %s )" % (MV, FIB, Z0jZ)
    # Prop case
    c1 = Ctx(p, (c.t, k28o.PR))
    ch1 = [c.H, c1.H]
    L1 = lambda lab, st: up(p, lab, st, ch1)
    pr = c1.get(k28o.PR)
    f1 = c1.st("eqtrd", [L1(fb, "( %s ` %s ) = %s" % (FIB, Z0jZ, FIBb(Z0jZ))), c1.st("iftrued", [pr], "%s = if ( %s = (/) , (/) , 1o )" % (FIBb(Z0jZ), CYb))], "( %s ` %s ) = if ( %s = (/) , (/) , 1o )" % (FIB, Z0jZ, CYb))
    f2 = c1.st("eqtrd", [f1, c1.st("iffalsed", [L1(cne, "-. %s = (/)" % CYb)], "if ( %s = (/) , (/) , 1o ) = 1o" % CYb)], "( %s ` %s ) = 1o" % (FIB, Z0jZ))
    m1 = c1.st("eqtrd", [c1.st("eqtrd", [L1(mv, "%s = ( %s ` Z )" % (MV, FCxs)), L1(fcz, "( %s ` Z ) = %s" % (FCxs, tsub(IFhs, {"h": "Z"})))], "%s = %s" % (MV, tsub(IFhs, {"h": "Z"}))),
                         c1.st("iftrued", [pr], "%s = (/)" % tsub(IFhs, {"h": "Z"}))], "%s = (/)" % MV)
    g1 = c1.st("eleqtrrd", [c1.st("eqeltrd", [m1, c1.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o")], "%s e. 1o" % MV), f2], GOAL)
    # Type case
    c2 = Ctx(p, (c.t, "-. %s" % k28o.PR))
    ch2 = [c.H, c2.H]
    L2 = lambda lab, st: up(p, lab, st, ch2)
    npr = c2.get("-. %s" % k28o.PR)
    f3 = c2.st("eqtrd", [L2(fb, "( %s ` %s ) = %s" % (FIB, Z0jZ, FIBb(Z0jZ))), c2.st("iffalsed", [npr], "%s = %s" % (FIBb(Z0jZ), CYb))], "( %s ` %s ) = %s" % (FIB, Z0jZ, CYb))
    tre = c2.st("mpd", [npr, c2.st("simp2d", [L2(pha, PHA)], "( -. %s -> ( %s ` Z ) = %s )" % (k28o.PR, FCxs, TRFA))], "( %s ` Z ) = %s" % (FCxs, TRFA))
    m2 = c2.st("eqtrd", [L2(mv, "%s = ( %s ` Z )" % (MV, FCxs)), tre], "%s = %s" % (MV, TRFA))
    g2 = c2.st("eleqtrrd", [c2.st("eqeltrd", [m2, L2(tC, "%s e. %s" % (TRFA, CYb))], "%s e. %s" % (MV, CYb)), f3], GOAL)
    gl = p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (c.H, GOAL))
    # in LW
    fiD = g("%s e. %s" % (FIB, FD))
    fL = c.st("ffvelcdmd", [c.st("syl", [fiD, p.st("elmapi", [], "( %s e. %s -> %s : %s --> LW )" % (FIB, FD, FIB, D2))], "%s : %s --> LW" % (FIB, D2)), z0D], "( %s ` %s ) e. LW" % (FIB, Z0jZ))
    TRI = "( ( %s e. ( %s ` %s ) /\\ ( %s ` %s ) e. LW ) -> %s e. LW )" % (MV, FIB, Z0jZ, FIB, Z0jZ, MV)
    mL = c.st("syl2anc", [gl, fL, p.st("ax-mp", [p.st("lwtr", [], "Tr LW"), p.st("trel", [], "( Tr LW -> %s )" % TRI)], TRI)], "%s e. LW" % MV)
    c.st("3jca", [mv, gl, mL], KIOMV_C)
    p.done()





if __name__ == "__main__":
    gen_kmiocb()
    gen_kmiomv()
    open("k44r.msrc", "w").write("\n".join(kh.L) + "\n")
