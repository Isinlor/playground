#!/usr/bin/env python3
"""Step 4c, M5 (k44, nineteenth part): the k42 context at rule ` J ` of a
mutual block ( ` kmiorc ` , k30u's ` kiorc ` ) and the right side of the
rule ( ` kmiovr ` , k30u's ` kiovr ` ).  At a valuation ` W ` of the rule's
binders with the constructor's valuation ` Z ` , the children ` A ` of its
tree and the recursion's context at the parameters and the recursor's first
values ` H ` : the hypotheses of ` kmvrbfv ` hold, and the right side's body
is the recursor's step at the tree.  The induction hypothesis of a recursive
field ` l ` uses ` kmioih ` at the field's target former ` TGk ( l ) ` , whose
per-former facts come from the hypothesis ` ALLE ` stating them for every
former.  Writes k44s.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, trep, rw, eq_sub
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import PARt, BD
from k41h import Pp, NF, Mm, Cs, Fs
from k16c import XTl, KIl
from k44b import NJc as NJc_
from k16d import xtshr_g, fvmpt_at, kparxt2_inst, kps_le_n
import k41f
import k42d as k28d
import k42j as k28k
import k42k
import k42g
import k42n as k28n
import k42h
import k43b
import k43d
import k44o as k30q
import k44p as k30r
import k44q as k30s
import k44r as k30t
import k44m as k30o
import k44l as k30n
from k44r import SG, fJ, XCPs, XPz, PJS, SHZg, SHX, SHG, KIOG_L, PHA, TGXZ, LABZZ, CYZZ, TRFA, MBXZ, rule_basics, xcp_eq, pjs_at, OJ, TBO, Qq, NN, NFM, _rabdom
from k44o import SHZf, LABZf, BXf, MLf, MLv
from karith import Arith
from k40c import G3

k28o = k30t.k28o
MNF = "( %s +o %s )" % (Mm, NF)
NFJ = "( %s +o J )" % NF
GV_ = "g'"


grp = k30o.grp
_uniq = k30q._uniq
conj_split = k30o.conj_split
BX = k30o.BX
LABZ = k30o.LABZ
RTG2 = TBO(k43d.RTG2)
SPM = "( ( %s +o %s ) +o %s )" % (Pp, NF, Mm)
NR = TBO(k41f.NRm)
FG = "LamL d e. %s ( A ` d )" % BXf
FGy = "LamL y e. %s ( A ` y )" % BXf
RMf = {"S": SG, "Z": SHZf, "X": LABZf, "F": FG, "H": "H", "G": "G"}
MOh = "H"
FVSf = tinst(k28n.FVS, RMf)
TREESf, FSTf, MRELf, COHf = [tinst(x, RMf) for x in (k28n.TREES, k28n.FST, k28n.MREL, k28n.COH)]
GPIf = tinst(k28n.GPI, RMf)
assert GPIf == "G e. PiL i e. %s ( %s \" { ( %s \" { i } ) } )" % (BXf, MRELf, FG)
GRECf = k30q.GREC
KIOR_L = KIOG_L + [GPIf, GRECf]
KIOR_H = grp(KIOR_L)
# the facts of the k28 context at the rule
HZ2f = tinst(k28d.HZ2, RMf)
HSMf = [tinst(l, RMf) for l in leaves(k28d.HSM)]
NMPs = k43b.NMP
SGEQf = tinst(k28k.SGEQ, RMf)
KVFVi = tinst(k30r.KVFV_H, RMf)
KVFVCi = tinst(k30r.KVFV_C, RMf)
KVFV_L = [y for x in conj_split(KVFVCi) for y in conj_split(x)]
FVWf = tinst(k30q.FVW, {"C": FVSf})
FVPf = tinst(k30q.FVP, {"C": FVSf})
RCTX = _uniq(["%s e. %s" % (SG, D1), G3] + leaves(HZ2f[0]) + leaves(HZ2f[1]) + [NMPs] + HSMf + [SGEQf] + KVFV_L + [FVWf, FVPf])
KIORC_C = tstr(grp(RCTX))
assert leaves(HZ2f[0]) == ["%s e. %s" % (SHZf, D2), "%s e. %s" % (SHZf, XCPs), "%s e. %s" % (LABZf, k28d.LB("D", SG, "T", SHZf))]
assert leaves(HZ2f[1])[0] == "( 1st ` %s ) = J" % LABZf
ZLF = tinst(k28d.ZLn(fJ), RMf)
TOKR = set(tstr(KIOR_H).split())


def fresh_ok(*vs):
    for v in vs:
        assert v not in TOKR, v


def _g3_src():
    import inspect
    src = inspect.getsource(k43b.gcc) + "\n" + inspect.getsource(k43b.g3_from_gc).replace("def g3_from_gc(p, c, gc):", "def g3_from_gc(p, c, gc, FV):", 1)
    src = src.replace("def g3_from_gc(p, c, gc, FV):", "def g3_from_gc2(p, c, gc, FV):", 1).replace("def gcc(p, c, c2, gc):", "def gcc(p, c, c2, gc, FV):", 1).replace("gcc(p, c, c2, gc)", "gcc(p, c, c2, gc, FV)", 1)
    src = src.replace('"c e. %s"', '(FV + " e. %s")').replace('"c"', 'FV')
    assert '"c' not in src
    return src


def g3_from_gc2(p, c, gc, FV):
    ns = dict(vars(k43b))
    exec(_g3_src(), ns)
    return ns["g3_from_gc2"](p, c, gc, FV)


def common(p, c):
    """facts shared by the right side's lemmas in a context containing KIOR_L"""
    g = c.get
    f = rule_basics(p, c)
    xq = xcp_eq(p, c, f)
    f["xq"] = xq
    f["shZ"] = c.st("eleqtrd", [g(SHX), xq], "%s e. %s" % (SHZg, XPz))
    esf = p.st("cbvmptv", [p.st("!cong", [], "( v = f -> ( Z ` ( %s +o v ) ) = ( Z ` ( %s +o f ) ) )" % (fJ, fJ))], "%s = %s" % (SHZg, SHZf))
    f["esf"] = c.st("a1i", [esf], "%s = %s" % (SHZg, SHZf))
    MBf, MBv = MLf[len("( f e. _om |-> "):-2], MLv[len("( v e. _om |-> "):-2]
    el = p.st("cbvmptv", [p.st("!cong", [], "( v = f -> %s = %s )" % (MBv, MBf))], "%s = %s" % (MLv, MLf))
    assert trep(LABZ, MLv, MLf) == LABZf
    f["elf"] = c.st("a1i", [p.st("ax-mp", [el, p.st("!cong", [], "( %s = %s -> %s = %s )" % (MLv, MLf, LABZ, LABZf))], "%s = %s" % (LABZ, LABZf))], "%s = %s" % (LABZ, LABZf))
    f["bxe"] = c.st("a1i", [k30q.bx_eq(p)], "%s = %s" % (BXf, BX))
    f["shfZ"], _ = rw(p, c, f["shZ"], "%s e. %s" % (SHZg, XPz), f["esf"], SHZg, SHZf)
    f["shfX"], _ = rw(p, c, g(SHX), SHX, f["esf"], SHZg, SHZf)
    return f


def gen_kmiorc():
    p = P("kmiorc", "At a valuation of the binders of rule ` J ` of a mutual block: the context of the recursor's step at the constructor's tree, its children and their values under the W recursion.")
    c = Ctx(p, KIOR_H)
    g = c.get
    f = common(p, c)
    sS, sU, sT, sD, jM, sP, sM, sQ, sgd = f["sS"], f["sU"], f["sT"], f["sD"], f["jM"], f["sP"], f["sM"], f["sQ"], f["sgd"]
    fresh_ok("l", "d'", "b'")
    facts = {}
    facts["%s e. %s" % (SG, D1)] = sgd
    facts[G3] = g3_from_gc2(p, c, f["gc"], "b'")
    # the parameters' valuation
    kpcP = f["kpcP"]
    shD0 = c.st("simpld", [k30o.xtshr_b(p, c, Cs("J"), f["cK"], Pp, sP, kpcP, R0, f["r0"], SHZg, g(SHX), SG, sgd, "U", sU, bv="b")], "%s e. %s" % (SHZg, D2))
    facts["%s e. %s" % (SHZf, D2)], _ = rw(p, c, shD0, "%s e. %s" % (SHZg, D2), f["esf"], SHZg, SHZf)
    facts["%s e. %s" % (SHZf, XCPs)] = f["shfX"]
    # the label
    LBg = "%s e. %s" % (LABZ, k28d.LB("D", SG, "T", SHZg))
    lb0 = c.st("simpld", [g(LABZZ)], LBg)
    lb1, LB1 = rw(p, c, lb0, LBg, f["elf"], LABZ, LABZf)
    lb2, LB2 = rw(p, c, lb1, LB1, f["esf"], SHZg, SHZf)
    assert LB2 == leaves(HZ2f[0])[2]
    facts[LB2] = lb2
    X2 = LABZf[len("<. J , "):-3]
    assert LABZf == "<. J , %s >." % X2
    facts["( 1st ` %s ) = J" % LABZf] = c.st("syl2anc", [c.st("elexd", [jM], "J e. _V"), c.st("a1i", [p.st("ovex", [], "%s e. _V" % X2)], "%s e. _V" % X2),
                                                         p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = J )" % (X2, LABZf))], "( 1st ` %s ) = J" % LABZf)
    facts["%s e. KEx" % Cs("J")] = f["cK"]
    facts[KPS(Cs("J"), "( %s +o %s )" % (Pp, fJ))] = f["kpc"]
    facts[NMPs] = pjs_at(p, c, NMPs, g(PJS[NMPs]), f["shZ"], SHZg, jM)
    for L in leaves(k28d.HSM):
        assert tinst(L, {"S": SG, "Z": SHZf, "J": "J"}) == tinst(L, RMf)
        facts[tinst(L, RMf)] = pjs_at(p, c, L, g(PJS[L]), f["shfZ"], SHZf, jM)
    assert SGEQf == "%s = %s" % (k30n.SGj, SG)
    facts[SGEQf] = c.st("a1i", [f["ej"]], SGEQf)
    # the recursor's first values and the parameters
    rtK, kpRT = g("%s e. KEx" % RTG2), g(KPS(RTG2, NR))
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM, NF: f["sN"]})
    kpRS = kps_le_n(p, c, RTG2, SPM, NR, None, None, A.le(SPM, NR), kpRT)
    hX = g("H e. %s" % XTl(RTG2, SPM, R0, "s", "U"))
    hD = c.st("simpld", [xtshr_g(p, c, RTG2, rtK, SPM, A.mem(SPM), kpRS, R0, f["r0"], "H", hX, "s", sS, "U", sU)], "H e. %s" % D2)
    facts["H e. %s" % D2] = hD
    PH = PARt("H", NFM)
    shp = c.st("eqtr3d", [f["esf"], g(SHG)], "%s = %s" % (SHZf, PH))
    HZHf = tinst(k28n.HZH, RMf)
    HZb = lambda n: "( H ` ( %s +o %s ) ) = ( %s ` %s )" % (MNF, n, SHZf, n)
    assert HZHf == "A. n e. _om %s" % HZb("n")

    def phz(c2):
        ch = [c.H, c2.H]
        lo = c2.get("l e. _om")
        a = c2.st("fveq1d", [up(p, shp, "%s = %s" % (SHZf, PH), ch)], "( %s ` l ) = ( %s ` l )" % (SHZf, PH))
        b0 = fvmpt_at(p, c2, "w", PH, lambda w: "( H ` ( %s +o %s ) )" % (NFM, w), "l", lo, p.st("fvex", [], "( H ` ( %s +o l ) ) e. _V" % NFM))
        A2 = Arith(p, c2, {NF: up(p, f["sN"], "%s e. _om" % NF, ch), Mm: up(p, f["sM"], "%s e. _om" % Mm, ch), "l": lo})
        b = c2.st("eqtrd", [b0, c2.st("fveq2d", [A2.eq("( %s +o l )" % NFM, "( %s +o l )" % MNF)], "( H ` ( %s +o l ) ) = ( H ` ( %s +o l ) )" % (NFM, MNF))], "( %s ` l ) = ( H ` ( %s +o l ) )" % (PH, MNF))
        return c2.st("eqtr2d", [a, b], HZb("l"))
    facts[HZHf] = ral_intro(p, c, "n", "l", "_om", HZb, phz)
    # FPI : the children are trees
    BRf = BXf[2:BXf.index(' " { ')]
    assert BXf == "( %s \" { %s } )" % (BRf, LABZf)
    bxV = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BRf), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BRf, BXf))], "%s e. _V" % BXf)
    aM = g("A e. %s" % MBXZ)
    COv = MBXZ[2:MBXZ.index(" ^m ")]
    assert MBXZ == "( %s ^m %s )" % (COv, BX)
    aF = c.st("syl", [aM, p.st("elmapi", [], "( A e. %s -> A : %s --> %s )" % (MBXZ, BX, COv))], "A : %s --> %s" % (BX, COv))
    TREESg = trep(TREESf, SHZf, SHZg)
    kco = c.st("syl2anc", [c.st("3jca", [sgd, sT, sD], "( %s e. %s /\\ T e. %s /\\ D e. _V )" % (SG, D1, D3)), shD0,
                           p.st("kmcoss", [], "( ( ( %s e. %s /\\ T e. %s /\\ D e. _V ) /\\ %s e. %s ) -> %s C_ %s )" % (SG, D1, D3, SHZg, D2, COv, TREESg))], "%s C_ %s" % (COv, TREESg))
    tre = eq_sub(p, c, f["esf"], SHZg, SHZf, TREESg)[0]

    def pfp(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        dB = c2.st("eleqtrd", [c2.get("d' e. %s" % BXf), L(f["bxe"], "%s = %s" % (BXf, BX))], "d' e. %s" % BX)
        ac = c2.st("ffvelcdmd", [L(aF, "A : %s --> %s" % (BX, COv)), dB], "( A ` d' ) e. %s" % COv)
        at = c2.st("sseldd", [L(kco, "%s C_ %s" % (COv, TREESg)), ac], "( A ` d' ) e. %s" % TREESg)
        return c2.st("eleqtrd", [at, L(tre, "%s = %s" % (TREESg, TREESf))], "( A ` d' ) e. %s" % TREESf)
    allT = ral_intro(p, c, "y", "d'", BXf, lambda y: "( A ` %s ) e. %s" % (y, TREESf), pfp)
    FPIf = tinst(k28n.FPI, RMf)
    PIT = "PiL y e. %s %s" % (BXf, TREESf)
    assert FPIf == "%s e. %s" % (FG, PIT)
    fy = c.st("sylancr", [bxV, allT, p.st("lamlpi", [], "( ( %s e. _V /\\ A. y e. %s ( A ` y ) e. %s ) -> %s e. %s )" % (BXf, BXf, TREESf, FGy, PIT))], "%s e. %s" % (FGy, PIT))
    fgy = c.st("a1i", [p.st("lamlcbvfv", [], "%s = %s" % (FG, FGy))], "%s = %s" % (FG, FGy))
    facts[FPIf] = c.st("eqeltrd", [fgy, fy], FPIf)
    # COHX : the tree is coherent
    COHXf = tinst(k28n.COHX, RMf)
    XFf = "( %s LWm %s )" % (LABZf, FG)
    assert COHXf == "%s e. %s" % (XFf, COHf)
    pha = g(PHA)
    tC = c.st("simp1d", [pha], "%s e. %s" % (TRFA, CYZZ))
    KCt = _rabdom(CYZZ)
    tK = c.st("syl", [tC, p.st("elrabi", [], "( %s e. %s -> %s e. %s )" % (TRFA, CYZZ, TRFA, KCt))], "%s e. %s" % (TRFA, KCt))
    PWs = tinst(k30t.TT["PW"], k30t.SUBZ)
    pws = c.st("simprd", [g(TGXZ)], "%s = %s" % (PWs, SHZg))
    TRF1 = trep(TRFA, BX, BXf)
    tK1, K1 = rw(p, c, tK, "%s e. %s" % (TRFA, KCt), c.st("eqcomd", [f["bxe"]], "%s = %s" % (BX, BXf)), BX, BXf)
    tK2, K2 = rw(p, c, tK1, K1, pws, PWs, SHZg)
    tK3, K3 = rw(p, c, tK2, K2, f["esf"], SHZg, SHZf)
    assert K3 == "%s e. %s" % (TRF1, COHf), K3[:300]
    tK4, K4 = rw(p, c, tK3, K3, f["elf"], LABZ, LABZf)
    tK5, K5 = rw(p, c, tK4, K4, c.st("eqcomd", [fgy], "%s = %s" % (FGy, FG)), FGy, FG)
    assert K5 == COHXf, (K5[:300], COHXf[:300])
    facts[COHXf] = tK5
    # Ks ( J ) and the result type's shape
    facts["%s e. _om" % k28o.Ks("J")] = f["ksO"]
    facts[k42h.TGF] = pjs_at(p, c, k42h.TGF, g(PJS[k42h.TGF]), f["shZ"], SHZg, jM)
    facts[k28n.SPJ] = pjs_at(p, c, k28n.SPJ, g(PJS[k28n.SPJ]), f["shZ"], SHZg, jM)
    miss = kasm.missing(c, KVFVi, facts)
    assert not miss, [m_[:200] for m_ in miss]
    kv = kasm.apply(p, c, "kmvrbfv", KVFVi, KVFVCi, facts)
    parts = conj_split(KVFVCi)
    for i_, part in enumerate(parts):
        pl = c.st(("simp1d", "simp2d", "simp3d")[i_], [kv], part)
        for j_, l in enumerate(conj_split(part)):
            facts[l] = c.st(("simp1d", "simp2d", "simp3d")[j_], [pl], l)
    # the fields' valuation agrees with W ( kzlw at V := Z )
    pA, zB = kparxt2_inst(p, c, Cs("J"), f["cK"], Pp, sP, fJ, f["fO"], f["kpc"], R0, f["r0"], "Z", g(k30t.ZXg), s=SG, sl=sgd, t="U", tl=sU)
    PZf = PARt("Z", fJ)
    epz = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = f -> ( Z ` ( %s +o w ) ) = ( Z ` ( %s +o f ) ) )" % (fJ, fJ))], "%s = %s" % (PZf, SHZf))], "%s = %s" % (PZf, SHZf))
    zB2, ZB2 = rw(p, c, zB, "Z e. %s" % XTl(BD(Cs("J"), Pp), fJ, PZf, SG, "U"), epz, PZf, SHZf)
    KZW = tinst(k30s.KZLW_H, dict(RMf, V="Z"))
    kz = dict(facts)
    kz[ZB2] = zB2
    VLf = tinst(k30s.VLAB, dict(RMf, V="Z"))
    assert VLf == "%s = %s" % (LABZf, LABZ)
    kz[VLf] = c.st("eqcomd", [f["elf"]], VLf)
    kz[tinst(k28n.HBRp, RMf)] = pjs_at(p, c, k28n.HBRp, g(PJS[k28n.HBRp]), f["shfZ"], SHZf, jM)
    VCHf = tinst(k30s.VCH, dict(RMf, V="Z"))
    CHG = k30t.CHGA
    chg = c.st("simp3d", [pha], CHG)
    CHB = lambda y: k30t.TT["CHB"]("A", y)
    CHy = lambda y: tinst(k30s.CHy(y), dict(RMf, V="Z"))
    CHc = lambda y: tinst(k30t.TT["CH"](y), k30t.SUBZ)
    assert VCHf == "( -. %s -> A. y e. %s ( %s \" { y } ) = %s )" % (k28o.PR, BXf, FG, CHy("y"))
    cv = Ctx(p, (c.t, "-. %s" % k28o.PR))
    chv = [c.H, cv.H]

    def pvc(c2):
        ch = chv + [c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        dF = c2.get("d' e. %s" % BXf)
        dB = c2.st("eleqtrd", [dF, L(f["bxe"], "%s = %s" % (BXf, BX))], "d' e. %s" % BX)
        cb = rsp_at(p, c2, "y", "d'", BX, lambda y: tinst(CHB(y), k30t.SUBZ), L(chg, CHG), dB)
        CB3 = "( -. %s -> ( A ` d' ) = %s )" % (k28o.PR, CHc("d'"))
        a1 = c2.st("mpd", [L(cv.get("-. %s" % k28o.PR), "-. %s" % k28o.PR), c2.st("simp3d", [cb], CB3)], "( A ` d' ) = %s" % CHc("d'"))
        fb = c2.st("syl", [dF, p.st("lamlbeta", [p.st("!cong", [], "( d = d' -> ( A ` d ) = ( A ` d' ) )")], "( d' e. %s -> ( %s \" { d' } ) = ( A ` d' ) )" % (BXf, FG))], "( %s \" { d' } ) = ( A ` d' )" % FG)
        a2 = c2.st("eqtrd", [fb, a1], "( %s \" { d' } ) = %s" % (FG, CHc("d'")))
        a3, A3 = rw(p, c2, a2, "( %s \" { d' } ) = %s" % (FG, CHc("d'")), L(f["esf"], "%s = %s" % (SHZg, SHZf)), SHZg, SHZf)
        a4, A4 = rw(p, c2, a3, A3, L(f["elf"], "%s = %s" % (LABZ, LABZf)), LABZ, LABZf)
        assert A4 == "( %s \" { d' } ) = %s" % (FG, CHy("d'")), A4[:300]
        return a4
    vch = ral_intro(p, cv, "y", "d'", BXf, lambda y: "( %s \" { %s } ) = %s" % (FG, y, CHy(y)), pvc)
    kz[VCHf] = p.st("ex", [vch], "( %s -> %s )" % (c.H, VCHf))
    miss = kasm.missing(c, KZW, kz)
    assert not miss, [m_[:200] for m_ in miss]
    zl = kasm.apply(p, c, "kmzlw", KZW, "%s = Z" % ZLF, kz)
    W1f = tinst(k42g.W1, dict(RMf, W=FVSf))
    W1b = lambda y: "( %s ` if ( %s e. %s , %s , ( %s +o %s ) ) ) = ( %s ` %s )" % (FVSf, y, fJ, y, NFJ, y, ZLF, y)
    assert W1f == "A. y e. _om %s" % W1b("y"), W1f[-300:]
    w1 = facts[W1f]

    def pfw(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        cF = c2.get("b' e. %s" % fJ)
        co = c2.st("syl2anc", [cF, L(f["fO"], "%s e. _om" % fJ), p.st("elnn", [], "( ( b' e. %s /\\ %s e. _om ) -> b' e. _om )" % (fJ, fJ))], "b' e. _om")
        a = rsp_at(p, c2, "y", "b'", "_om", W1b, L(w1, W1f), co)
        b = c2.st("fveq2d", [c2.st("iftrued", [cF], "if ( b' e. %s , b' , ( %s +o b' ) ) = b'" % (fJ, NFJ))], "( %s ` if ( b' e. %s , b' , ( %s +o b' ) ) ) = ( %s ` b' )" % (FVSf, fJ, NFJ, FVSf))
        e = c2.st("eqtr3d", [b, a], "( %s ` b' ) = ( %s ` b' )" % (FVSf, ZLF))
        e2 = c2.st("eqtrd", [e, c2.st("fveq1d", [L(zl, "%s = Z" % ZLF)], "( %s ` b' ) = ( Z ` b' )" % ZLF)], "( %s ` b' ) = ( Z ` b' )" % FVSf)
        fz = rsp_at(p, c2, "o", "b'", fJ, lambda o: "( Z ` %s ) = ( W ` %s )" % (o, o), L(g(k30n.FVZ), k30n.FVZ), cF)
        return c2.st("eqtrd", [e2, fz], "( %s ` b' ) = ( W ` b' )" % FVSf)
    facts[FVWf] = ral_intro(p, c, "o", "b'", fJ, lambda o: "( %s ` %s ) = ( W ` %s )" % (FVSf, o, o), pfw)
    FPb = lambda y: "( -. %s e. %s -> ( %s ` ( %s +o %s ) ) = ( W ` ( %s +o %s ) ) )" % (y, fJ, FVSf, NFJ, y, NFM, y)
    assert FVPf == "A. y e. _om %s" % FPb("y")

    def pfp2(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        dO = c2.get("d' e. _om")
        c3 = Ctx(p, (c2.t, "-. d' e. %s" % fJ))
        ch3 = ch + [c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        nd = c3.get("-. d' e. %s" % fJ)
        dO3 = L3(dO, "d' e. _om")
        fO3 = L3(f["fO"], "%s e. _om" % fJ)
        a = rsp_at(p, c3, "y", "d'", "_om", W1b, L3(w1, W1f), dO3)
        b = c3.st("fveq2d", [c3.st("iffalsed", [nd], "if ( d' e. %s , d' , ( %s +o d' ) ) = ( %s +o d' )" % (fJ, NFJ, NFJ))], "( %s ` if ( d' e. %s , d' , ( %s +o d' ) ) ) = ( %s ` ( %s +o d' ) )" % (FVSf, fJ, NFJ, FVSf, NFJ))
        e = c3.st("eqtr3d", [b, a], "( %s ` ( %s +o d' ) ) = ( %s ` d' )" % (FVSf, NFJ, ZLF))
        e2 = c3.st("eqtrd", [e, c3.st("fveq1d", [L3(zl, "%s = Z" % ZLF)], "( %s ` d' ) = ( Z ` d' )" % ZLF)], "( %s ` ( %s +o d' ) ) = ( Z ` d' )" % (FVSf, NFJ))
        # d' = fJ + j
        fon = c3.st("syl", [fO3, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (fJ, fJ))], "%s e. On" % fJ)
        don = c3.st("syl", [dO3, p.st("nnon", [], "( d' e. _om -> d' e. On )")], "d' e. On")
        ss = c3.st("mpbird", [nd, c3.st("syl2anc", [fon, don, p.st("ontri1", [], "( ( %s e. On /\\ d' e. On ) -> ( %s C_ d' <-> -. d' e. %s ) )" % (fJ, fJ, fJ))], "( %s C_ d' <-> -. d' e. %s )" % (fJ, fJ))], "%s C_ d'" % fJ)
        ex = c3.st("mpbid", [ss, c3.st("syl2anc", [fO3, dO3, p.st("nnawordex", [], "( ( %s e. _om /\\ d' e. _om ) -> ( %s C_ d' <-> E. l e. _om ( %s +o l ) = d' ) )" % (fJ, fJ, fJ))], "( %s C_ d' <-> E. l e. _om ( %s +o l ) = d' )" % (fJ, fJ))],
                    "E. l e. _om ( %s +o l ) = d'" % fJ)
        GOAL = "( Z ` d' ) = ( W ` ( %s +o d' ) )" % NFM
        c4 = Ctx(p, ((c3.t, "l e. _om"), "( %s +o l ) = d'" % fJ))
        ch4 = ch3 + [tstr((c3.t, "l e. _om")), c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        jo, jd = c4.get("l e. _om"), c4.get("( %s +o l ) = d'" % fJ)
        PB = lambda j_: "( Z ` ( %s +o %s ) ) = ( W ` ( %s +o ( %s +o %s ) ) )" % (fJ, j_, fJ, NFM, j_)
        pr = rsp_at(p, c4, "j", "l", "_om", PB, L4(g(k30n.PRM), k30n.PRM), jo)
        A4 = Arith(p, c4, {fJ: L4(f["fO"], "%s e. _om" % fJ), Mm: L4(f["sM"], "%s e. _om" % Mm), NF: L4(f["sN"], "%s e. _om" % NF), "l": jo})
        ar = A4.eq("( %s +o ( %s +o l ) )" % (fJ, NFM), "( %s +o ( %s +o l ) )" % (NFM, fJ))
        q1 = c4.st("eqtrd", [pr, c4.st("fveq2d", [ar], "( W ` ( %s +o ( %s +o l ) ) ) = ( W ` ( %s +o ( %s +o l ) ) )" % (fJ, NFM, NFM, fJ))], "( Z ` ( %s +o l ) ) = ( W ` ( %s +o ( %s +o l ) ) )" % (fJ, NFM, fJ))
        q2, Q2 = rw(p, c4, q1, "( Z ` ( %s +o l ) ) = ( W ` ( %s +o ( %s +o l ) ) )" % (fJ, NFM, fJ), jd, "( %s +o l )" % fJ, "d'")
        assert Q2 == GOAL
        rl = p.st("rexlimdva", [p.st("ex", [q2], "( %s -> ( ( %s +o l ) = d' -> %s ) )" % (tstr((c3.t, "l e. _om")), fJ, GOAL))], "( %s -> ( E. l e. _om ( %s +o l ) = d' -> %s ) )" % (c3.H, fJ, GOAL))
        zw = c3.st("mpd", [ex, rl], GOAL)
        res = c3.st("eqtrd", [e2, zw], "( %s ` ( %s +o d' ) ) = ( W ` ( %s +o d' ) )" % (FVSf, NFJ, NFM))
        return p.st("ex", [res], "( %s -> %s )" % (c2.H, FPb("d'")))
    facts[FVPf] = ral_intro(p, c, "y", "d'", "_om", FPb, pfp2)
    miss = [l for l in RCTX if l not in facts and l not in c.paths]
    assert not miss, [m_[:200] for m_ in miss]
    kasm.build(p, c, grp(RCTX), facts)
    p.done()







# ------------------------------------------------------------------ the per-former facts of kmioih , for every former
ED = [l for l in leaves(k30q.KIOIH_H) if "E" in l.split() and l != "%s = E" % k42h.TGk("K")]
for _l in ED:
    assert "f'" not in _l.split()
PSIg = lambda e: grp([tsub(l, {"E": e}) for l in ED])
PSI = lambda e: tstr(PSIg(e))
ALLE = "A. f' e. %s %s" % (NF, PSI("f'"))


def split_conj(p, c, lab, tree):
    """labels of the leaves of the conjunction tree ( a grp tuple ) from ( c.H -> tstr ( tree ) )"""
    out = {}

    def go(l_, t):
        if isinstance(t, str):
            out[t] = l_
            return
        names = ("simpld", "simprd") if len(t) == 2 else ("simp1d", "simp2d", "simp3d")
        for nm, sub in zip(names, t):
            go(c.st(nm, [l_], tstr(sub)), sub)
    go(lab, tree)
    return out



# ------------------------------------------------------------------ kiovr : the right side
import k41h as k27h
import k44i as k30i
import k44j as k30k
Ks = k43b.Ks
KIOVR_H = (KIOR_H, grp(RCTX), ALLE)
VALf = tinst(k28n.VAL, RMf)
WGr = lambda e: KIl(e, "W", "s", "U")
KSJ = "( KSb ` <. %s , suc J >. )" % Mm
FKV = "( W ` ( %s +o %s ) )" % (fJ, KSJ)
assert FKV == k30i.FKV
RHSi = k30i.AW(FKV, "( %s +o %s )" % (fJ, k30i.NRV), tsub(k30i.IAS(fJ), {"S": "s", "X": FVSf}))
assert trep(RHSi, FKV, "( H ` %s )" % KSJ) == VALf
KIOVR_C = "%s = %s" % (WGr(k30i.XRm), VALf)
IHBi = lambda t: tsub(k30i.IHB(t), {"S": "s", "X": FVSf})


def gen_kmiovr():
    p = P("kmiovr", "At a valuation ` W ` of the binders of rule ` J ` of a mutual block: the value of the right side's body is the recursor's step at the constructor's tree, its children and their values ` G ` .")
    c = Ctx(p, KIOVR_H)
    g = c.get
    f = common(p, c)
    sS, sU, sT, sD, jM, sP, sM, sQ, sgd = f["sS"], f["sU"], f["sT"], f["sD"], f["jM"], f["sP"], f["sM"], f["sQ"], f["sgd"]
    jo = c.st("syl2anc", [jM, sM, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    base = {"J e. _om": jo, "%s e. KEx" % Cs("J"): f["cK"], KPS(Cs("J"), NJc_): f["kpc"], "%s e. _om" % fJ: f["fO"]}
    base["%s e. _om" % NF] = f["sN"]
    nmq = kasm.apply(p, c, "kmiotst", k30k.KIOTST_H, k30k.KIOTST_C, base)
    base[k42h.TGF] = pjs_at(p, c, k42h.TGF, g(PJS[k42h.TGF]), f["shZ"], SHZg, jM)
    base[k30q.LABL] = c.st("simpld", [g(LABZZ)], k30q.LABL)
    base[k30q.CHGA] = c.st("simp3d", [g(PHA)], k30q.CHGA)
    MI = {"C": FVSf, "G": "G", "F": FG, "O": MOh, "K": "l", "E": GV_}
    KIOIHl = tinst(k30q.KIOIH_H, MI)
    KIASKl = tinst(k30r.KIASK_H, dict(RMf, O=MOh, W=FVSf, K="l"))
    KIASKCl = tinst(k30r.KIASK_C, dict(RMf, O=MOh, W=FVSf, K="l"))

    def pih(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        lF = c2.get("l e. %s" % fJ)
        NOR = k27h.NOREC("J", "l")
        c3 = Ctx(p, (c2.t, "-. %s" % NOR))
        ch3 = ch + [c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        b3 = {k_: L3(v_, k_) for k_, v_ in base.items()}
        b3["l e. %s" % fJ] = up(p, lF, "l e. %s" % fJ, [c2.H, c3.H])
        kr = kasm.apply(p, c3, "kmnrrp", tinst(k42k.KNRRP_H, {"K": "l"}), tsub(k42k.KNRRP_C, {"K": "l"}), b3)
        lR = c3.st("mpd", [c3.get("-. %s" % NOR), kr], "l e. %s" % k28k.RPJ)
        fx = dict(b3)
        fx["l e. %s" % k28k.RPJ] = lR
        ka = kasm.apply(p, c3, "kmiask", KIASKl, KIASKCl, fx)
        for i_, part in enumerate(conj_split(KIASKCl)):
            fx[part] = c3.st(("simp1d", "simp2d", "simp3d")[i_], [ka], part)
        # kmioih at every former g' that is the field's target ( the per-former facts from ALLE ) , then at the target itself
        TGl = k42h.TGk("l")
        tgl = rsp_at(p, c3, "k", "l", k28k.RPJ, lambda k_: "%s e. %s" % (k42h.TGk(k_), NF), L3(base[k42h.TGF], k42h.TGF), lR)
        IHC = tinst(k30q.KIOIH_C, MI)
        assert "g'" not in IHC.split()
        BG = lambda e: "( %s = %s -> %s )" % (TGl, e, IHC)

        def pg(cg):
            chg = ch3 + [cg.H]
            gN = cg.get("g' e. %s" % NF)
            ct = Ctx(p, (cg.t, "%s = g'" % TGl))
            cht = chg + [ct.H]
            ps = rsp_at(p, ct, "f'", "g'", NF, PSI, up(p, g(ALLE), ALLE, cht), up(p, gN, "g' e. %s" % NF, [cg.H, ct.H]))
            fxg = {k_: up(p, v_, k_, [c3.H, cg.H, ct.H]) for k_, v_ in fx.items()}
            for k_, v_ in split_conj(p, ct, ps, PSIg("g'")).items():
                fxg[k_] = v_
            fxg["%s = g'" % TGl] = ct.get("%s = g'" % TGl)
            miss = kasm.missing(ct, KIOIHl, fxg)
            assert not miss, [m_[:200] for m_ in miss]
            rr = kasm.apply(p, ct, "kmioih", KIOIHl, IHC, fxg)
            return p.st("ex", [rr], "( %s -> %s )" % (cg.H, BG("g'")))
        alg = ral_intro(p, c3, "g'", "g'", NF, BG, pg)
        r = c3.st("mpd", [c3.st("eqidd", [], "%s = %s" % (TGl, TGl)), rsp_at(p, c3, "g'", TGl, NF, BG, alg, tgl)], IHC)
        assert IHBi("l") == "( -. %s -> %s )" % (NOR, IHC), (IHBi("l")[:200], IHC[:200])
        return p.st("ex", [r], "( %s -> %s )" % (c2.H, IHBi("l")))
    ihq = ral_intro(p, c, "t", "l", fJ, IHBi, pih)
    KRH = tinst(k30i.KIORHS_H, {"S": "s", "X": FVSf})
    fr = {k30i.NMQ(fJ): nmq, "A. t e. %s %s" % (fJ, IHBi("t")): ihq, "J e. _om": jo, "%s e. _om" % fJ: f["fO"]}
    fr[tinst(k30i.FVW, {"X": FVSf})] = g(FVWf)
    miss = kasm.missing(c, KRH, fr)
    assert not miss, [m_[:200] for m_ in miss]
    rh = kasm.apply(p, c, "kmiorhs", KRH, "%s = %s" % (WGr(k30i.XRm), RHSi), fr)
    # the minor premise's value
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = J )" % (KSJ, Mm, Mm, KSJ)
    kr_ = c.st("syl2anc", [sM, jM, p.st("ksbreg", [], "( ( %s e. _om /\\ J e. %s ) -> %s )" % (Mm, Mm, KR))], KR)
    kM = c.st("simpld", [kr_], "%s e. %s" % (KSJ, Mm))
    kO = c.st("syl2anc", [kM, sM, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KSJ, Mm, Mm, KSJ))], "%s e. _om" % KSJ)
    wsh = g(k30o.WSH)
    mv = rsp_at(p, c, "v", KSJ, "_om", lambda v: "( W ` ( %s +o %s ) ) = ( H ` %s )" % (fJ, v, v), wsh, kO)
    r2, R2 = rw(p, c, rh, "%s = %s" % (WGr(k30i.XRm), RHSi), mv, FKV, "( H ` %s )" % KSJ)
    assert R2 == KIOVR_C
    p.done()





if __name__ == "__main__":
    gen_kmiorc()
    gen_kmiovr()
    open("k44s.msrc", "w").write("\n".join(kh.L) + "\n")
