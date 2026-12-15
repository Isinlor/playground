#!/usr/bin/env python3
"""v2 (k92, fifteenth part): kontreeb, the onto direction's constructor tree
for a former with a Step 4b container (k68c's ` kontree ` with ` KTw ` ).  At a
fields valuation ` H ` of an auxiliary constructor ` J ` at ` U ` (the block
without parameters) whose former is in ` K ` , Step 4c's constructor tree
(` kmcbtree ` ) is a coherent tree of ` J ` 's former whose image under ` KTw `
( ` ktwin1b ` through k92l's ` tree_facts ` , ` case_b ` ) is the tree with the
label ` <. ( M ` J ) , ( CV_GW ( fJ , H ) KTu fJ ) >. ` and, at each branch
` <. k , (/) >. ` of a field targeting the own former, the image under ` Q `
of ` H ` 's value at that field (the fields' valuation read off the tree is
` H ` , ` kmzlw ` ; at a recursive field it is the child, ` kzlfv ` ).
Writes k92o.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k57a import leaves_of
from k13b import D1, D2, D3, up, trep, rw, eq_sub
from k13c import ral_intro, rsp_at
from k15b import R0
from k24a import KXT, ROOT
from k24n import xtsh2
from k40c import G3, g3_at
from k40f import KLAB_H, KLAB_C
from k40a import MRX, MZR, TGK as k42n_TGK
from k65c import KTOIN1_H, PFX
from k66a import KBR0_H
from k42d import HF
from k65b import C4
from k64a import TRH, BRH
from k41h import Os
import k42n
from k42c import CJ, fJ, BJ, Pp, Mm
from k42d import XTh, PRs, ZLn
from k43g import KVCB_H, SHv, LABz, XTC
from k44c import kmcbtree_terms
from k44q import KZLW_H, KZLW_C, VLAB, VCH, CHy
from k64a import CVG
from k65b import ZN
from k65c import KTOV
from k66b import COt, RXt, CXt, RF, BAa, LLa, CONDa, LBt, Glob, top_op, fst_pair, nest, PJL0
import k64a
import k92b
from k92a import SELF
from k92c import CVG as CVW
from k92j import KTWIN1B_H
from k92l import KTWIN_H, KTWIN_C, HS, tree_facts, case_b
from k92m import GKTO
from k92n import split_lwm
from k67a import KZLFV_H, KZLFV_C, ZIF, FB
from k42d import RPJ
from k30o import conj_split
del kh.L[:]

VNP = "%s = (/)" % Pp
XTB = "H e. %s" % XTh(fJ, "U")
_KT = set(leaves_of(KTWIN_H))
_PJ = set(k42n.PJL)
EXTRA = []
for _l in leaves_of(KVCB_H):
    if _l not in _KT and _l not in _PJ and _l not in EXTRA:
        EXTRA.append(_l)
KONT_H = (KTWIN_H, nest(EXTRA), (VNP, ("-. %s e. N" % Os("J"), "%s e. K" % Os("J")), XTB))
KTW = k92b.KTW
CHQ = lambda j: "( Q ` ( H ` ( KSb ` <. %s , suc ( 1st ` y ) >. ) ) )" % fJ.replace("J", j)
VBB = lambda j: "( <. ( M ` %s ) , ( %s KTu %s ) >. LWm LamL y e. ( %s X. { (/) } ) %s )" % (j, tinst(CVW(fJ, "H"), {"J": j}), tinst(fJ, {"J": j}), SELF("D", j), CHQ(j))
KONTV = VBB("J")
KONTB = lambda t: "( %s = %s /\\ %s = %s )" % (RF(t), Os("J"), KTW(t), KONTV)
KONT_C = "E. t e. %s %s" % (COt, KONTB("t"))
CANDS = ("f", "h'", "a'", "b'", "d'", "f'", "g'", "j'", "l'", "m'", "p'", "r'", "u'", "x'", "z'", "t0", "z0", "d0", "l0", "a0", "b0", "e0")


def fresh(k, *ss):
    used = set()
    for s in ss:
        used |= set(s.split())
    return [v for v in CANDS if v not in used][:k]


def gen_kontreeb():
    p = P("kontreeb", "v2: at a fields valuation of an auxiliary constructor of a block without parameters whose former has a Step 4b container, a coherent tree of the former converts under ` KTw ` into the tree with the recorded constructor's label at the converted valuation and the images of the valuation's values at the fields targeting the former.")
    c = Ctx(p, KONT_H)
    g = c.get
    T = kmcbtree_terms()
    HT = tstr(KONT_H)
    assert "H" not in set(tstr(KTWIN_H).split()) | set(tstr(KVCB_H).split())
    assert "t" not in set(KONTB("t").replace(RF("t"), "").replace(KTW("t"), "").split())
    sS, sU, sZ, jM = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm)
    vnp, nOJ, bX, npr = g(VNP), g("-. %s e. N" % Os("J")), g(XTB), g("-. %s" % PRs)
    G0 = Glob(p, c)
    # the per-constructor facts at J
    need = set(leaves_of(KVCB_H))
    pj = {}
    for l in PJL0:
        if l in need or l == "Z e. %s" % KXT(CJ, Pp, "S", R0, "U"):
            pj[l] = rsp_at(p, c, "m", "J", Mm, lambda m, l=l: tinst(l, {"J": m}), g(k42n.PJm(l)), jM)
    cK = pj["%s e. KEx" % CJ]
    fO, bK, kpb = g3_at(p, c, "J", jM, g(G3))
    # no parameters: Z is the base, BJ is CJ, and the binders are the fields
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    ZXP = "Z e. %s" % KXT(CJ, Pp, "S", R0, "U")
    zX0, ZX0 = rw(p, c, pj[ZXP], ZXP, vnp, Pp, "(/)")
    X0 = KXT(CJ, "(/)", "S", R0, "U")
    assert ZX0 == "Z e. %s" % X0
    zx0 = c.st("syl2anc", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), cK,
                           p.st("kxt0r", [], "( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx ) -> %s = { %s } )" % (D1, R0, D2, D3, CJ, X0, R0))], "%s = { %s }" % (X0, R0))
    zr = c.st("syl", [c.st("eleqtrd", [zX0, zx0], "Z e. { %s }" % R0), p.st("elsni", [], "( Z e. { %s } -> Z = %s )" % (R0, R0))], "Z = %s" % R0)
    BJ0 = "( ( KBd ` %s ) ` (/) )" % CJ
    bj = c.st("eqtrd", [c.st("fveq2d", [vnp], "%s = %s" % (BJ, BJ0)), c.st("syl", [cK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (CJ, BJ0, CJ))], "%s = %s" % (BJ0, CJ))], "%s = %s" % (BJ, CJ))
    PF = "( %s +o %s )" % (Pp, fJ)
    pf = c.st("eqtrd", [c.st("oveq1d", [vnp], "%s = ( (/) +o %s )" % (PF, fJ)), c.st("syl", [fO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (fJ, fJ, fJ))], "( (/) +o %s ) = %s" % (fJ, fJ))],
               "%s = %s" % (PF, fJ))
    b1, B1 = rw(p, c, bX, XTB, bj, BJ, CJ)
    b2, B2 = rw(p, c, b1, B1, zr, "Z", R0)
    b3, B3 = rw(p, c, b2, B2, c.st("eqcomd", [pf], "%s = %s" % (fJ, PF)), fJ, PF)
    assert B3 == "H e. %s" % XTC, B3[:300]
    # the parameters' shift of H is Z
    SB = lambda s: trep(s, "z", "H")
    SHB = SB(SHv)
    vsh = xtsh2(p, c, BJ, bK, "Z", sZ, fJ, fO, kpb, "U", sU, "H", bX)
    VSH = "A. t e. _om ( H ` ( %s +o t ) ) = ( Z ` t )" % fJ
    vs = c.st("simprd", [vsh], VSH)
    av = fresh(1, HT, SHB)[0]
    ca = Ctx(p, (c.t, "%s e. _om" % av))
    e2 = rsp_at(p, ca, "t", av, "_om", lambda t: "( H ` ( %s +o %s ) ) = ( Z ` %s )" % (fJ, t, t), up(p, vs, VSH, [c.H, ca.H]), ca.get("%s e. _om" % av))
    LA = "( %s e. _om |-> ( H ` ( %s +o %s ) ) )" % (av, fJ, av)
    LZ = "( %s e. _om |-> ( Z ` %s ) )" % (av, av)
    mp = p.st("mpteq2dva", [e2], "( %s -> %s = %s )" % (c.H, LA, LZ))
    assert SHB == "( v e. _om |-> ( H ` ( %s +o v ) ) )" % fJ
    cb = p.st("cbvmptv", [p.st("!cong", [], "( v = %s -> ( H ` ( %s +o v ) ) = ( H ` ( %s +o %s ) ) )" % (av, fJ, fJ, av))], "%s = %s" % (SHB, LA))
    zfn = c.st("syl", [c.st("syl", [sZ, p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW"), p.st("ffn", [], "( Z : _om --> LW -> Z Fn _om )")], "Z Fn _om")
    zm = c.st("sylib", [zfn, p.st("dffn5", [], "( Z Fn _om <-> Z = %s )" % LZ)], "Z = %s" % LZ)
    shz = c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cb], "%s = %s" % (SHB, LA)), mp], "%s = %s" % (SHB, LZ)), zm], "%s = Z" % SHB)
    zsh = c.st("eqcomd", [shz], "Z = %s" % SHB)
    ZZ = lambda s: trep(s, SHB, "Z")
    # Step 4c's constructor tree at H
    facts = dict(pj)
    facts[B3] = b3
    KCB = "A. q e. %s %s" % (XTC, trep(T["TGT"], "z", "q"))
    miss = kasm.missing(c, KVCB_H, facts)
    assert not miss, [m_[:200] for m_ in miss]
    kct = kasm.apply(p, c, "kmcbtree", KVCB_H, KCB, facts)
    tgt = rsp_at(p, c, "q", "H", XTC, lambda q: trep(T["TGT"], "z", q), kct, b3)
    TGX, TGE = SB(T["TGX"]), SB(T["TGE"])
    PW = SB(T["PW"])
    assert SB(T["TGT"]) == "( %s /\\ %s )" % (TGX, TGE) and conj_split(TGX)[1] == "%s = %s" % (PW, SHB)
    pw = c.st("simprd", [c.st("simpld", [tgt], TGX)], "%s = %s" % (PW, SHB))
    pwz = c.st("eqtrd", [pw, shz], "%s = Z" % PW)
    tge = c.st("simprd", [tgt], TGE)
    # its label is a label
    LABb = SB(LABz)
    # the label with a binder no template binds, for substitution under their binders
    ZRb = MZR("D", "J", "H")
    assert LABb == "<. J , ( %s KTu %s ) >." % (ZRb, fJ) and ZRb.startswith("( v e. _om |-> ") and ZRb.endswith(" )")
    TPL = " ".join([tstr(KTWIN1B_H), KONTV, tstr(KTOIN1_H), tstr(KZLW_H), " ".join(k42n.PJL), tstr(KBR0_H), KTOV, CVG(fJ, "H"), HS, HF, C4, TRH, BRH, PFX, T["CHB"]("g", "y"), T["TGT"], HT])
    LBV = [v for v in ("j'", "l'", "m'", "p'", "r'", "u'", "x'", "z'", "t0", "z0", "d0", "l0", "e0") if v not in set(TPL.split())][0]
    ZR2 = trep(ZRb, "v", LBV)
    LAB2 = "<. J , ( %s KTu %s ) >." % (ZR2, fJ)
    IFv = lambda v: trep(ZRb[len("( v e. _om |-> "):-2], "v", v)
    zr2 = p.st("cbvmptv", [p.st("!cong", [], "( v = %s -> %s = %s )" % (LBV, IFv("v"), IFv(LBV)))], "%s = %s" % (ZRb, ZR2))
    la = p.st("ax-mp", [zr2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (ZRb, ZR2, LABb, LAB2))], "%s = %s" % (LABb, LAB2))
    la2 = p.st("eqcomi", [la], "%s = %s" % (LAB2, LABb))
    zv = fresh(1, HT, KLAB_C, tstr(KLAB_H))[0]
    KLC = lambda z: tinst(KLAB_C, {"z": z})

    def klab(cv):
        KLH = tinst(KLAB_H, {"z": zv})
        fl = dict((k, up(p, v, k, [c.H, cv.H])) for k, v in pj.items())
        miss = kasm.missing(cv, KLH, fl)
        assert not miss, [m_[:200] for m_ in miss]
        return kasm.apply(p, cv, "kmlabcb", KLH, KLC(zv), fl)
    kl = rsp_at(p, c, "z", "H", XTC, KLC, ral_intro(p, c, "z", zv, XTC, KLC, klab), b3)
    LB0 = conj_split(tinst(KLAB_C, {"z": "H"}))[0]
    lb0 = c.st("simpld", [kl], LB0)
    aLc0, ALc0 = rw(p, c, lb0, LB0, shz, SHB, "Z")
    aLc, ALc = rw(p, c, aLc0, ALc0, c.st("a1i", [la], "%s = %s" % (LABb, LAB2)), LABb, LAB2)
    assert ALc == "%s e. %s" % (LAB2, LBt)
    # the label's constructor is J
    TUb = "( %s KTu %s )" % (ZR2, fJ)
    J1 = "( 1st ` %s )" % LAB2
    jj = c.st("syl2anc", [c.st("elexd", [jM], "J e. _V"), c.st("a1i", [p.st("ovex", [], "%s e. _V" % TUb)], "%s e. _V" % TUb),
                          p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> %s = J )" % (TUb, J1))], "%s = J" % J1)

    def to_j1(cx, chain, lab, stJ, st1):
        """from ( cx.H -> stJ ) get ( cx.H -> st1 ) , stJ being st1 with J1 replaced by J"""
        assert trep(st1, J1, "J") == stJ
        bi = cx.st("syl", [up(p, jj, "%s = J" % J1, chain), p.st("!cong", [], "( %s = J -> ( %s <-> %s ) )" % (J1, st1, stJ))], "( %s <-> %s )" % (st1, stJ))
        return cx.st("mpbird", [lab, bi], st1)
    kin = kasm.apply(p, c, "ktwin", KTWIN_H, KTWIN_C, {})
    # the children: pick them
    MBX = SB(T["MBX"])
    PHf = lambda f_: SB(T["PHf"](f_))
    assert TGE == "E. g e. %s %s" % (MBX, PHf("g"))
    G1 = fresh(1, HT, TGE, KONT_C, LAB2)[0]
    rn = p.st("cbvrexvw", [p.st("!cong", [], "( g = %s -> ( %s <-> %s ) )" % (G1, PHf("g"), PHf(G1)))], "( %s <-> E. %s e. %s %s )" % (TGE, G1, MBX, PHf(G1)))
    tg1 = c.st("sylib", [tge, rn], "E. %s e. %s %s" % (G1, MBX, PHf(G1)))
    cg = Ctx(p, (c.t, "%s e. %s" % (G1, MBX)))
    cy = Ctx(p, (cg.t, PHf(G1)))
    ch = [c.H, cg.H, cy.H]
    L = lambda lab, st: up(p, lab, st, ch)
    ph = cy.get(PHf(G1))
    TRF, CYZ, CHG = SB(T["TRF"](G1)), SB(T["CYZ"]), SB(T["CHG"](G1))
    assert PHf(G1) == "( %s e. %s /\\ %s /\\ %s )" % (TRF, CYZ, conj_split(PHf(G1))[1], CHG)
    BX = SB(T["BX"])
    LL = LLa(LAB2, G1, "y")
    T0 = "( %s LWm %s )" % (LAB2, LL)
    BA = BAa(LAB2)
    assert trep(ZZ(BX), LABb, LAB2) == BA and ZZ(SB(T["COv"])) == COt
    laL = lambda c4: up(p, c.st("a1i", [la], "%s = %s" % (LABb, LAB2)), "%s = %s" % (LABb, LAB2), c4)
    # the tree is coherent with root former Os ( J )
    tk0 = cy.st("simp1d", [ph], "%s e. %s" % (TRF, CYZ))
    tk1, K1 = rw(p, cy, tk0, "%s e. %s" % (TRF, CYZ), L(pwz, "%s = Z" % PW), PW, "Z")
    tk20, K20 = rw(p, cy, tk1, K1, L(shz, "%s = Z" % SHB), SHB, "Z")
    tk2, K2 = rw(p, cy, tk20, K20, laL(ch), LABb, LAB2)
    CYt = trep(CYZ, PW, "Z")
    assert K2 == "%s e. %s" % (T0, CYt)
    PRE = "{ t e. %s | %s = " % (COt, RXt(ROOT("t")))
    assert CYt.startswith(PRE) and CYt.endswith(" }")
    OIX = CYt[len(PRE):-2]
    assert top_op(OIX)[0] == Os("J") and "t" not in OIX.split()
    CJT = "( %s e. %s /\\ %s = %s )" % (T0, COt, RXt(ROOT(T0)), OIX)
    el = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s = %s <-> %s = %s ) )" % (T0, RXt(ROOT("t")), OIX, RXt(ROOT(T0)), OIX))], "( %s e. %s <-> %s )" % (T0, CYt, CJT))
    cjt = cy.st("sylib", [tk2, el], CJT)
    tC = cy.st("simpld", [cjt], "%s e. %s" % (T0, COt))
    rf = fst_pair(p, cy, cy.st("simprd", [cjt], "%s = %s" % (RXt(ROOT(T0)), OIX)), RXt(ROOT(T0)), OIX)
    # the children are coherent trees with the right root indices, and their values the Step 4c children
    g1m0, G1M0 = rw(p, cg, cg.get("%s e. %s" % (G1, MBX)), "%s e. %s" % (G1, MBX), up(p, shz, "%s = Z" % SHB, [c.H, cg.H]), SHB, "Z")
    g1m, G1M = rw(p, cg, g1m0, G1M0, laL([c.H, cg.H]), LABb, LAB2)
    assert G1M == "%s e. ( %s ^m %s )" % (G1, COt, BA)
    g1f = cg.st("syl", [g1m, p.st("elmapi", [], "( %s -> %s : %s --> %s )" % (G1M, G1, BA, COt))], "%s : %s --> %s" % (G1, BA, COt))
    CHB = lambda y: SB(T["CHB"](G1, y))
    assert CHG == "A. y e. %s %s" % (BX, CHB("y"))
    CHz = lambda y: tinst(CHy(y), {"X": LAB2, "V": "H"})
    CHb = lambda y: tinst(CHy(y), {"X": LABb, "V": "H"})
    PER = lambda y: "( ( %s ` %s ) e. %s /\\ %s = %s /\\ ( %s ` %s ) = %s )" % (G1, y, COt, RXt(ROOT("( %s ` %s )" % (G1, y))), CXt("<. %s , %s >." % (LAB2, y)), G1, y, CHz(y))
    v1 = fresh(1, cy.H, CHB("y"), PER("y"), LL)[0]

    def per(cv):
        c4 = ch + [cv.H]
        vB = cv.get("%s e. %s" % (v1, BA))
        vBX0, VBX0 = rw(p, cv, vB, "%s e. %s" % (v1, BA), up(p, zsh, "Z = %s" % SHB, c4), "Z", SHB)
        vBX, VBX = rw(p, cv, vBX0, VBX0, up(p, cv.st("a1i", [la2], "%s = %s" % (LAB2, LABb)), "%s = %s" % (LAB2, LABb), [cv.H]), LAB2, LABb)
        assert VBX == "%s e. %s" % (v1, BX)
        chb = rsp_at(p, cv, "y", v1, BX, CHB, up(p, cy.st("simp3d", [ph], CHG), CHG, [cy.H, cv.H]), vBX)
        KC2, MEM, CHI = conj_split(CHB(v1))
        k2 = cv.st("simp1d", [chb], KC2)
        KR = conj_split(KC2)[1]
        kr = cv.st("simprd", [k2], KR)
        PEQ, CEQ = conj_split(KR)
        PARW = PEQ[:-len(" = %s" % SHB)]
        assert PEQ == "%s = %s" % (PARW, SHB)
        peq, ceq = cv.st("simpld", [kr], PEQ), cv.st("simprd", [kr], CEQ)
        mem = cv.st("simp2d", [chb], MEM)
        m1, M1 = rw(p, cv, mem, MEM, peq, PARW, SHB)
        GV = "( %s ` %s )" % (G1, v1)
        PRE1 = "%s e. { t e. %s | " % (GV, SB(T["COv"]))
        assert M1.startswith(PRE1) and M1.endswith(" }")
        CND = M1[len(PRE1):-2]
        CNV = tsub(CND, {"t": GV})
        CL1 = MRX("D", "S", "T", SHB, ROOT(GV))
        assert CNV.startswith("%s = " % CL1)
        CR1 = CNV[len(CL1) + 3:]
        assert CEQ.startswith("%s = " % CR1)
        el1 = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (GV, CND, CNV))], "( %s <-> ( %s e. %s /\\ %s ) )" % (M1, GV, SB(T["COv"]), CNV))
        cn = cv.st("simprd", [cv.st("sylib", [m1, el1], "( %s e. %s /\\ %s )" % (GV, SB(T["COv"]), CNV))], CNV)
        CXB = CEQ[len(CR1) + 3:]
        rx = cv.st("eqtrd", [cn, ceq], "%s = %s" % (CL1, CXB))
        rx1, RX1 = rw(p, cv, rx, "%s = %s" % (CL1, CXB), up(p, shz, "%s = Z" % SHB, c4), SHB, "Z")
        rx2, RX2 = rw(p, cv, rx1, RX1, laL(c4), LABb, LAB2)
        assert RX2 == conj_split(PER(v1))[1], RX2[:300]
        gco = cv.st("ffvelcdmd", [up(p, g1f, "%s : %s --> %s" % (G1, BA, COt), [cg.H, cy.H, cv.H]), vB], "%s e. %s" % (GV, COt))
        CH1 = CHI[len("( -. %s -> " % PRs):-2]
        assert CHI == "( -. %s -> %s )" % (PRs, CH1)
        chi = cv.st("mpd", [up(p, npr, "-. %s" % PRs, c4), cv.st("simp3d", [chb], CHI)], CH1)
        ch1, CH1z = rw(p, cv, chi, CH1, up(p, shz, "%s = Z" % SHB, c4), SHB, "Z")
        assert CH1z == "%s = %s" % (GV, CHb(v1)), CH1z[:300]
        ch2, CH2 = rw(p, cv, ch1, CH1z, laL(c4), LABb, LAB2)
        assert CH2 == "%s = %s" % (GV, CHz(v1)), CH2[:300]
        return cv.st("3jca", [gco, rx2, ch2], PER(v1))
    allper = ral_intro(p, cy, "y", v1, BA, PER, per)

    def per_at(cv, v, vB, i):
        x = rsp_at(p, cv, "y", v, BA, PER, up(p, allper, "A. y e. %s %s" % (BA, PER("y")), [cy.H, cv.H]), vB)
        return cv.st(("simp1d", "simp2d", "simp3d")[i], [x], conj_split(PER(v))[i])
    CB = lambda b: "%s = %s" % (RXt(ROOT("( %s ` %s )" % (G1, b))), CXt("<. %s , %s >." % (LAB2, b)))
    cnd = ral_intro(p, cy, "b", v1, BA, CB, lambda cv: per_at(cv, v1, cv.get("%s e. %s" % (v1, BA)), 1))
    assert "A. b e. %s %s" % (BA, CB("b")) == CONDa(LAB2, G1)

    def gco(cv, v, vB):
        assert cv.t[0] == cy.t
        return cv.st("ffvelcdmd", [up(p, g1f, "%s : %s --> %s" % (G1, BA, COt), [cg.H, cy.H, cv.H]), vB], "( %s ` %s ) e. %s" % (G1, v, COt))

    def memb(cv, v, vB):
        return cv.st("sseldd", [up(p, kin, "%s C_ %s" % (COt, HS), ch + [cv.H]), gco(cv, v, vB)], "( %s ` %s ) e. %s" % (G1, v, HS))
    nO1 = to_j1(cy, ch, L(nOJ, "-. %s e. N" % Os("J")), "-. %s e. N" % Os("J"), "-. %s e. N" % Os(J1))
    labs = {"aV": p.st("opex", [], "%s e. _V" % LAB2), "aL": L(aLc, ALc), "cnd": cnd, "nO": nO1, "tC": tC, "gco": gco}
    TF = tree_facts(G0, cy, ch, LAB2, G1, labs, memb)
    fx, MAP = TF["fx"], TF["MAP"]
    # the fields' valuation read off the tree is H ( kmzlw , with the children's lambda binding z : VCH binds y )
    LZ = LLa(LAB2, G1, "z")
    yz = cy.st("a1i", [p.st("cbvlamlv", [p.st("!cong", [], "( y = z -> ( %s ` y ) = ( %s ` z ) )" % (G1, G1))], "%s = %s" % (LL, LZ))], "%s = %s" % (LL, LZ))
    MAPZ = dict(MAP, F=LZ, V="H")
    KZW = tinst(KZLW_H, MAPZ)
    nz = leaves_of(KZW)
    ky_ = dict(fx)
    j1m = fx["%s e. %s" % (J1, Mm)]
    for l in PJL0:
        if tinst(l, {"J": J1}) in nz and tinst(l, {"J": J1}) not in ky_:
            ky_[tinst(l, {"J": J1})] = rsp_at(p, cy, "m", J1, Mm, lambda m, l=l: tinst(l, {"J": m}), L(g(k42n.PJm(l)), k42n.PJm(l)), j1m)
    XT1 = tinst("V e. %s" % XTh(fJ, "U"), MAPZ)
    ky_[XT1] = to_j1(cy, ch, L(bX, XTB), XTB, XT1)
    VL1 = tinst(VLAB, MAPZ)
    ky_[VL1] = to_j1(cy, ch, cy.st("a1i", [la2], "%s = %s" % (LAB2, LABb)), "%s = %s" % (LAB2, LABb), VL1)

    def vch(cv):
        vB = cv.get("%s e. %s" % (v1, BA))
        bt = cv.st("syl", [vB, p.st("lamlbeta", [p.st("!cong", [], "( z = %s -> ( %s ` z ) = ( %s ` %s ) )" % (v1, G1, G1, v1))], "( %s e. %s -> ( %s \" { %s } ) = ( %s ` %s ) )" % (v1, BA, LZ, v1, G1, v1))],
                   "( %s \" { %s } ) = ( %s ` %s )" % (LZ, v1, G1, v1))
        return cv.st("eqtrd", [bt, per_at(cv, v1, vB, 2)], "( %s \" { %s } ) = %s" % (LZ, v1, CHz(v1)))
    VB = lambda y: "( %s \" { %s } ) = %s" % (LZ, y, CHz(y))
    vca = ral_intro(p, cy, "y", v1, BA, VB, vch)
    VCJ = "( -. %s -> A. y e. %s %s )" % (PRs, BA, VB("y"))
    assert VCJ == tinst(VCH, dict(MAPZ, J="J"))
    VC1 = tinst(VCH, MAPZ)
    ky_[VC1] = to_j1(cy, ch, cy.st("a1d", [vca], VCJ), VCJ, VC1)
    kz = {}
    for l in nz:
        ly = trep(l, LZ, LL)
        if l in ky_:
            kz[l] = ky_[l]
        elif ly in ky_:
            lz, LZs = rw(p, cy, ky_[ly], ly, yz, LL, LZ)
            assert LZs == l
            kz[l] = lz
    miss = kasm.missing(cy, KZW, kz)
    assert not miss, [m_[:200] for m_ in miss]
    ZNz = tinst(ZN, MAPZ)
    assert tinst(KZLW_C, MAPZ) == "%s = H" % ZNz and tinst(ZLn(fJ), MAPZ) == ZNz
    zlz = kasm.apply(p, cy, "kmzlw", KZW, "%s = H" % ZNz, kz)
    # the image: ktwin1b at the tree
    oK1 = to_j1(cy, ch, L(g("%s e. K" % Os("J")), "%s e. K" % Os("J")), "%s e. K" % Os("J"), "%s e. K" % Os(J1))
    rb, _kbz, VBz = case_b(G0, TF, cy, [cy.H], oK1, nO1)
    TZ = TF["TZ"]
    vbz = cy.st("simpld", [rb], "%s = %s" % (KTW(TZ), VBz))
    t0z = cy.st("a1i", [p.st("ax-mp", [TF["yz"], p.st("!cong", [], "( %s = %s -> %s = %s )" % (LL, LZ, KTW(T0), KTW(TZ)))], "%s = %s" % (KTW(T0), KTW(TZ)))], "%s = %s" % (KTW(T0), KTW(TZ)))
    kv0 = cy.st("eqtrd", [t0z, vbz], "%s = %s" % (KTW(T0), VBz))
    LBz, CHz_ = split_lwm(VBz)
    fJ1 = tinst(fJ, {"J": J1})
    TUz = "( %s KTu %s )" % (tinst(CVW(fJ, ZN), TF["MAPz"]), fJ1)
    assert LBz == "<. ( M ` %s ) , %s >." % (J1, TUz)
    # the label at H
    e1, LBb = eq_sub(p, cy, zlz, ZNz, "H", LBz)
    assert LBb == "<. ( M ` %s ) , ( %s KTu %s ) >." % (J1, tinst(CVW(fJ, "H"), {"J": J1}), fJ1)
    # the children: at a branch <. k , (/) >. of a field targeting the own former, Q at B's value there
    SELF1 = SELF("D", J1)
    SX1 = "( %s X. { (/) } )" % SELF1
    GLz = TF["GLz"]
    BAz = TF["BA"]
    assert CHz_ == "LamL y e. %s ( %s \" { y } )" % (SX1, GLz)
    CB1 = CHQ(J1)
    CHB1 = "LamL y e. %s %s" % (SX1, CB1)
    RPJ1 = tinst(RPJ, {"J": J1})
    SCb = lambda k: "%s = %s" % (k42n_TGK("D", J1, k), Os(J1))
    assert SELF1 == "{ k e. %s | %s }" % (RPJ1, SCb("k"))
    w0 = fresh(1, cy.H, CHB1, CHz_, tstr(KZLFV_H), KZLFV_C, "y")[0]
    BRi = tinst(BRH, MAP)
    assert BRi == "A. k e. %s <. k , (/) >. e. %s" % (RPJ1, BAz)
    jV = cy.st("elexd", [fx["%s e. %s" % (J1, Mm)]], "%s e. _V" % J1)
    rps = cy.st("syl2anc", [L(G0.vD, "D e. _V"), jV, p.st("kmrpss", [], "( ( D e. _V /\\ %s e. _V ) -> %s C_ %s )" % (J1, RPJ1, fJ1))], "%s C_ %s" % (RPJ1, fJ1))
    ZTF = lambda t: tinst(tinst(KZLFV_C, TF["MAPz"]), {"t": t})
    tv = fresh(1, cy.H, CHB1, CHz_, tstr(KZLFV_H), KZLFV_C, ZTF("t"), "y t", w0)[0]
    mNM = dict(TF["MAPz"], N="(/)", M="(/)")
    mG = dict(mNM, G=tinst(GKTO, mNM))

    def pz(ct):
        TTv = {"t": tv}
        HZ = tinst(tinst(KZLFV_H, mG), TTv)
        gd = tinst(tinst(k64a.GDEF, mG), TTv)
        fz = dict((k_, up(p, v_, k_, [cy.H, ct.H])) for k_, v_ in TF["fz"].items())
        fz[gd] = ct.st("a1i", [p.st("eqid", [], gd)], gd)
        fz["(/) e. _V"] = ct.st("a1i", [p.st("0ex", [], "(/) e. _V")], "(/) e. _V")
        fz["%s e. %s" % (tv, fJ1)] = ct.get("%s e. %s" % (tv, fJ1))
        fz["-. %s" % PRs] = up(p, npr, "-. %s" % PRs, ch + [ct.H])
        assert tinst(tinst(KZLFV_C, mG), TTv) == ZTF(tv)
        return kasm.apply(p, ct, "kzlfv", HZ, ZTF(tv), fz)
    alz = ral_intro(p, cy, tv, tv, fJ1, ZTF, pz)
    PT = lambda y: "( %s \" { %s } ) = %s" % (GLz, y, tinst(CB1, {"y": y}))

    def pw(cw):
        Lw = lambda lab, st: up(p, lab, st, [cy.H, cw.H])
        wS = cw.get("%s e. %s" % (w0, SX1))
        K1 = "( 1st ` %s )" % w0
        kS = cw.st("syl", [wS, p.st("xp1st", [], "( %s e. %s -> %s e. %s )" % (w0, SX1, K1, SELF1))], "%s e. %s" % (K1, SELF1))
        k2 = cw.st("syl", [cw.st("syl", [wS, p.st("xp2nd", [], "( %s e. %s -> ( 2nd ` %s ) e. { (/) } )" % (w0, SX1, w0))], "( 2nd ` %s ) e. { (/) }" % w0),
                           p.st("elsni", [], "( ( 2nd ` %s ) e. { (/) } -> ( 2nd ` %s ) = (/) )" % (w0, w0))], "( 2nd ` %s ) = (/)" % w0)
        BK = "<. %s , (/) >." % K1
        wk = cw.st("eqtrd", [cw.st("syl", [wS, p.st("1st2nd2", [], "( %s e. %s -> %s = <. %s , ( 2nd ` %s ) >. )" % (w0, SX1, w0, K1, w0))], "%s = <. %s , ( 2nd ` %s ) >." % (w0, K1, w0)),
                             cw.st("opeq2d", [k2], "<. %s , ( 2nd ` %s ) >. = %s" % (K1, w0, BK))], "%s = %s" % (w0, BK))
        kR = cw.st("simpld", [cw.st("sylib", [kS, p.st("elrab", [p.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (K1, SCb("k"), SCb(K1)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (K1, SELF1, K1, RPJ1, SCb(K1)))],
                                       "( %s e. %s /\\ %s )" % (K1, RPJ1, SCb(K1)))], "%s e. %s" % (K1, RPJ1))
        bB = rsp_at(p, cw, "k", K1, RPJ1, lambda k: "<. %s , (/) >. e. %s" % (k, BAz), Lw(fx[BRi], BRi), kR)
        wB = cw.st("eqeltrd", [wk, bB], "%s e. %s" % (w0, BAz))
        QLZ = lambda v: "( Q ` ( %s \" { %s } ) )" % (LZ, v)
        g1 = cw.st("syl", [wB, p.st("lamlbeta", [p.st("!cong", [], "( x = %s -> %s = %s )" % (w0, QLZ("x"), QLZ(w0)))], "( %s e. %s -> ( %s \" { %s } ) = %s )" % (w0, BAz, GLz, w0, QLZ(w0)))],
                   "( %s \" { %s } ) = %s" % (GLz, w0, QLZ(w0)))
        g2 = cw.st("syl", [wk, p.st("!cong", [], "( %s = %s -> %s = %s )" % (w0, BK, QLZ(w0), QLZ(BK)))], "%s = %s" % (QLZ(w0), QLZ(BK)))
        # kzlfv at the field K1 (z-form, from the field-wise statement alz)
        kF = cw.st("sseldd", [up(p, rps, "%s C_ %s" % (RPJ1, fJ1), [cy.H, cw.H]), kR], "%s e. %s" % (K1, fJ1))
        TT = {"t": K1}
        zf = rsp_at(p, cw, tv, K1, fJ1, ZTF, up(p, alz, "A. %s e. %s %s" % (tv, fJ1, ZTF(tv)), [cy.H, cw.H]), kF)
        ZC = ZTF(K1)
        ZIz = tinst(tinst(ZIF("t"), TF["MAPz"]), TT)
        FBz = tinst(tinst(FB("t"), TF["MAPz"]), TT)
        assert FBz == "( %s \" { %s } )" % (LZ, BK)
        ZTz = ZC[:-len(" = %s" % ZIz)]
        assert ZC == "%s = %s" % (ZTz, ZIz) and ZTz == "( %s ` ( KSb ` <. %s , suc %s >. ) )" % (ZNz, fJ1, K1)
        zk = cw.st("eqtrd", [zf, cw.st("iftrued", [kR], "%s = %s" % (ZIz, FBz))], "%s = %s" % (ZTz, FBz))
        zb, ZTb = eq_sub(p, cw, Lw(zlz, "%s = H" % ZNz), ZNz, "H", ZTz)
        fb = cw.st("eqtr3d", [zk, zb], "%s = %s" % (FBz, ZTb))
        g3 = cw.st("fveq2d", [fb], "( Q ` %s ) = ( Q ` %s )" % (FBz, ZTb))
        assert "( Q ` %s )" % ZTb == tinst(CB1, {"y": w0}).replace("( 1st ` %s )" % w0, K1) and tinst(CB1, {"y": w0}) == "( Q ` ( H ` ( KSb ` <. %s , suc %s >. ) ) )" % (fJ1, K1)
        return cw.st("eqtrd", [cw.st("eqtrd", [g1, g2], "( %s \" { %s } ) = %s" % (GLz, w0, QLZ(BK))), g3], PT(w0))
    alw = ral_intro(p, cy, "y", w0, SX1, PT, pw)
    lq = cy.st("syl", [alw, p.st("lamleq", [], "( A. y e. %s %s -> %s = %s )" % (SX1, PT("y"), CHz_, CHB1))], "%s = %s" % (CHz_, CHB1))
    vb1 = cy.st("oveq12d", [e1, lq], "%s = ( %s LWm %s )" % (VBz, LBb, CHB1))
    assert "( %s LWm %s )" % (LBb, CHB1) == VBB(J1)
    e2, KV3 = eq_sub(p, cy, L(jj, "%s = J" % J1), J1, "J", VBB(J1))
    assert KV3 == KONTV, KV3[:300]
    kv3 = cy.st("eqtrd", [cy.st("eqtrd", [kv0, vb1], "%s = %s" % (KTW(T0), VBB(J1))), e2], "%s = %s" % (KTW(T0), KV3))
    rsc = p.st("rspcev", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (T0, KONTB("t"), KONTB(T0)))], "( ( %s e. %s /\\ %s ) -> %s )" % (T0, COt, KONTB(T0), KONT_C))
    fin = cy.st("syl2anc", [tC, cy.st("jca", [rf, kv3], KONTB(T0)), rsc], KONT_C)
    im = p.st("ex", [fin], "( %s -> ( %s -> %s ) )" % (cg.H, PHf(G1), KONT_C))
    rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c.H, G1, MBX, PHf(G1), KONT_C))
    c.st("mpd", [tg1, rl], KONT_C)
    p.done()


if __name__ == "__main__":
    gen_kontreeb()
    open("k92o.msrc", "w").write("\n".join(kh.L) + "\n")
