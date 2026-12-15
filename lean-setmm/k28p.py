#!/usr/bin/env python3
"""Step 4b (k28, sixteenth part): the constructors' typing with the
semantic hypotheses restated ( ` kchcb ` , ` kvcbtyp ` , replacing k24n's and
k24p's).  The earlier ` kchcb ` assumed that the valuations reached through
a recursive field's domain from the earlier fields at ` U ` and from their
blanking at ` KUt ` are the same sets; those sets have different bases and
are disjoint once a recursive field with a value precedes (binary trees),
so the hypothesis could not hold.  Here only the branch tuple sets agree
( ` HBR ` , as in ` kzltree ` ): the branch's tuple is moved onto the earlier
fields at ` U ` ( ` kxtio ` ), where the recursive field applies
( ` krcapp ` ), and ` kchild ` reads off the codomain's valuation; the
child at the label's branch valuation is the same ( ` kawext ` ).
` kblsh ` : blanking the first ` K ` fields of a valuation is the blanked
valuation shifted.  Writes k28p.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k15d import KIg
from k24a import KXT, SH, KSB, UT, LB, RP, NY, VQ, BR, VY, CX, CHV, ZR, LAB, PAR, KCU, DM
from k24b import Aa, Pp, Qq, Mm, Co, fo, I_, NN, G3, G3R, UTD3, g3_at
from karith import Arith
import k28c
from k28c import BL, RB

CJ, fJ = Co("J"), fo("J")
RPJ = RP("D", "J")
BJ = "( ( KBd ` %s ) ` %s )" % (CJ, Pp)
UTt = UT("D", "T")
SHg = lambda Z, K, b="n": "( %s e. _om |-> ( %s ` ( %s +o %s ) ) )" % (b, Z, KSB(fJ, K), b)
ZRg = lambda Z, b="n": "( %s e. _om |-> if ( ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s ) , (/) , ( %s ` %s ) ) )" % (b, b, fJ, fJ, b, RPJ, Z, b)
assert ZRg("z", "v") == ZR("D", "J", "z")
KBLSH_C = "( ( %s e. _om /\\ K e. %s ) -> %s = %s )" % (fJ, fJ, BL(SHg("Z", "K"), "K"), SH(ZRg("Z"), KSB(fJ, "K")))


def gen_kblsh():
    p = P("kblsh", "Blanking the recursive positions among the first ` K ` fields of a valuation shifted past the later fields is shifting "
          "the valuation blanked at the recursive positions.")
    c = Ctx(p, ("%s e. _om" % fJ, "K e. %s" % fJ))
    fO, kF = c.get("%s e. _om" % fJ), c.get("K e. %s" % fJ)
    SBK = KSB(fJ, "K")
    kO = c.st("syl2anc", [kF, fO, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    kk = c.st("syl2anc", [fO, kF, p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, SBK, SBK, fJ))], "( %s e. _om /\\ ( K +o %s ) = %s )" % (SBK, SBK, fJ))
    sbO, ke = c.st("simpld", [kk], "%s e. _om" % SBK), c.st("simprd", [kk], "( K +o %s ) = %s" % (SBK, fJ))
    se = c.st("eqtr3d", [c.st("syl2anc", [kO, sbO, p.st("nnacom", [], "( ( K e. _om /\\ %s e. _om ) -> ( K +o %s ) = ( %s +o K ) )" % (SBK, SBK, SBK))], "( K +o %s ) = ( %s +o K )" % (SBK, SBK)), ke],
               "( %s +o K ) = %s" % (SBK, fJ))
    cv = Ctx(p, (c.t, "v e. _om"))
    ch = [c.H, cv.H]
    L = lambda lab, st: up(p, lab, st, ch)
    vO = cv.get("v e. _om")
    A = Arith(p, cv, {SBK: L(sbO, "%s e. _om" % SBK), "v": vO})
    sv = A.mem("( %s +o v )" % SBK)
    f1 = cv.st("syl", [vO, p.st("fvmpt", [p.st("!cong", [], "( n = v -> ( Z ` ( %s +o n ) ) = ( Z ` ( %s +o v ) ) )" % (SBK, SBK)), p.st("eqid", [], "%s = %s" % (SHg("Z", "K"), SHg("Z", "K"))),
                                          p.st("fvex", [], "( Z ` ( %s +o v ) ) e. _V" % SBK)], "( v e. _om -> ( %s ` v ) = ( Z ` ( %s +o v ) ) )" % (SHg("Z", "K"), SBK))], "( %s ` v ) = ( Z ` ( %s +o v ) )" % (SHg("Z", "K"), SBK))
    X = "( %s +o v )" % SBK
    IFz = lambda x: "if ( ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s ) , (/) , ( Z ` %s ) )" % (x, fJ, fJ, x, RPJ, x)
    f2 = cv.st("syl", [sv, p.st("fvmpt", [p.st("!cong", [], "( n = %s -> %s = %s )" % (X, IFz("n"), IFz(X))), p.st("eqid", [], "%s = %s" % (ZRg("Z"), ZRg("Z"))),
                                          p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("fvex", [], "( Z ` %s ) e. _V" % X)], "%s e. _V" % IFz(X))], "( %s e. _om -> ( %s ` %s ) = %s )" % (X, ZRg("Z"), X, IFz(X)))],
               "( %s ` %s ) = %s" % (ZRg("Z"), X, IFz(X)))
    CL = "( v e. K /\\ ( KSb ` <. K , suc v >. ) e. %s )" % RPJ
    CR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s )" % (X, fJ, fJ, X, RPJ)
    # v e. K <-> SBK + v e. fJ
    no = cv.st("syl3anc", [vO, L(kO, "K e. _om"), L(sbO, "%s e. _om" % SBK), p.st("nnaord", [], "( ( v e. _om /\\ K e. _om /\\ %s e. _om ) -> ( v e. K <-> ( %s +o v ) e. ( %s +o K ) ) )" % (SBK, SBK, SBK))],
               "( v e. K <-> ( %s +o v ) e. ( %s +o K ) )" % (SBK, SBK))
    no2 = cv.st("bitrd", [no, cv.st("eleq2d", [L(se, "( %s +o K ) = %s" % (SBK, fJ))], "( ( %s +o v ) e. ( %s +o K ) <-> ( %s +o v ) e. %s )" % (SBK, SBK, SBK, fJ))], "( v e. K <-> %s e. %s )" % (X, fJ))
    # case v e. K
    c1 = Ctx(p, (cv.t, "v e. K"))
    ch1 = ch + [c1.H]
    L1 = lambda lab, st: up(p, lab, st, [cv.H, c1.H])
    vK = c1.get("v e. K")
    KS = "( KSb ` <. K , suc v >. )"
    kre = c1.st("syl2anc", [up(p, kO, "K e. _om", ch1), vK, p.st("ksbreg", [], "( ( K e. _om /\\ v e. K ) -> ( %s e. K /\\ ( KSb ` <. K , suc %s >. ) = v ) )" % (KS, KS))], "( %s e. K /\\ ( KSb ` <. K , suc %s >. ) = v )" % (KS, KS))
    ksK = c1.st("simpld", [kre], "%s e. K" % KS)
    ksO = c1.st("syl2anc", [ksK, up(p, kO, "K e. _om", ch1), p.st("elnn", [], "( ( %s e. K /\\ K e. _om ) -> %s e. _om )" % (KS, KS))], "%s e. _om" % KS)
    inv = c1.st("syl2anc", [up(p, kO, "K e. _om", ch1), vK, p.st("ksbinvg", [], "( ( K e. _om /\\ v e. K ) -> ( suc v +o %s ) = K )" % KS)], "( suc v +o %s ) = K" % KS)
    A1 = Arith(p, c1, {SBK: up(p, sbO, "%s e. _om" % SBK, ch1), "v": L1(vO, "v e. _om"), KS: ksO})
    a1 = A1.eq("( suc %s +o %s )" % (X, KS), "( %s +o ( suc v +o %s ) )" % (SBK, KS))
    a2 = c1.st("eqtrd", [a1, c1.st("oveq2d", [inv], "( %s +o ( suc v +o %s ) ) = ( %s +o K )" % (SBK, KS, SBK))], "( suc %s +o %s ) = ( %s +o K )" % (X, KS, SBK))
    a3 = c1.st("eqtrd", [a2, up(p, se, "( %s +o K ) = %s" % (SBK, fJ), ch1)], "( suc %s +o %s ) = %s" % (X, KS, fJ))
    sX = A1.mem("suc %s" % X)
    kb = c1.st("syl2anc", [sX, ksO, p.st("ksbadd", [], "( ( suc %s e. _om /\\ %s e. _om ) -> ( KSb ` <. ( suc %s +o %s ) , suc %s >. ) = %s )" % (X, KS, X, KS, X, KS))],
               "( KSb ` <. ( suc %s +o %s ) , suc %s >. ) = %s" % (X, KS, X, KS))
    kb2 = c1.st("eqtr3d", [c1.st("syl", [a3, p.st("!cong", [], "( ( suc %s +o %s ) = %s -> ( KSb ` <. ( suc %s +o %s ) , suc %s >. ) = ( KSb ` <. %s , suc %s >. ) )" % (X, KS, fJ, X, KS, X, fJ, X))],
                                   "( KSb ` <. ( suc %s +o %s ) , suc %s >. ) = ( KSb ` <. %s , suc %s >. )" % (X, KS, X, fJ, X)), kb], "( KSb ` <. %s , suc %s >. ) = %s" % (fJ, X, KS))
    b1 = c1.st("syl", [kb2, p.st("!cong", [], "( ( KSb ` <. %s , suc %s >. ) = %s -> ( ( KSb ` <. %s , suc %s >. ) e. %s <-> %s e. %s ) )" % (fJ, X, KS, fJ, X, RPJ, KS, RPJ))],
               "( ( KSb ` <. %s , suc %s >. ) e. %s <-> %s e. %s )" % (fJ, X, RPJ, KS, RPJ))
    e1 = c1.st("anbi12d", [L1(no2, "( v e. K <-> %s e. %s )" % (X, fJ)), c1.st("bicomd", [b1], "( %s e. %s <-> ( KSb ` <. %s , suc %s >. ) e. %s )" % (KS, RPJ, fJ, X, RPJ))], "( %s <-> %s )" % (CL, CR))
    # case -. v e. K
    c2 = Ctx(p, (cv.t, "-. v e. K"))
    nK = c2.get("-. v e. K")
    nl = c2.st("intnanrd", [nK], "-. %s" % CL)
    nr = c2.st("intnanrd", [c2.st("mtbid", [nK, up(p, no2, "( v e. K <-> %s e. %s )" % (X, fJ), [cv.H, c2.H])], "-. %s e. %s" % (X, fJ))], "-. %s" % CR)
    e2 = c2.st("2falsed", [nl, nr], "( %s <-> %s )" % (CL, CR))
    eq = p.st("pm2.61dan", [e1, e2], "( %s -> ( %s <-> %s ) )" % (cv.H, CL, CR))
    IFL = "if ( %s , (/) , ( %s ` v ) )" % (CL, SHg("Z", "K"))
    pt = cv.st("eqtr4d", [cv.st("eqtrd", [cv.st("ifbid", [eq], "%s = if ( %s , (/) , ( %s ` v ) )" % (IFL, CR, SHg("Z", "K"))),
                                          cv.st("ifeq2d", [f1], "if ( %s , (/) , ( %s ` v ) ) = %s" % (CR, SHg("Z", "K"), IFz(X)))], "%s = %s" % (IFL, IFz(X))), f2],
               "%s = ( %s ` %s )" % (IFL, ZRg("Z"), X))
    m = p.st("mpteq2dva", [pt], "( %s -> ( v e. _om |-> %s ) = ( v e. _om |-> ( %s ` %s ) ) )" % (c.H, IFL, ZRg("Z"), X))
    assert BL(SHg("Z", "K"), "K") == "( v e. _om |-> %s )" % IFL and SH(ZRg("Z"), SBK) == "( v e. _om |-> ( %s ` %s ) )" % (ZRg("Z"), X)
    p.done()


from k24i import KLAB_H, KLAB_C, SHv, SHw, PF
from k24n import (xtsh2, SPKb, TYKb, GK, BK, dmK, NYK, IC, AGR, CLA, UIV, NMP, CHVy, PRy, VYy, FI, CXy, LABz, ZRz, K1, SPK, BRY)
from k24h import KSP_H, CONC as KSP_C
from k24l import KVYXT_H, KVYXT_C
from k24m import KXTFLD_H, KXTFLD_C
from k24b import INNER
from k16d import kparxt2_inst
from k28k import xtshr
from k28l import HBRp, kawext
from k28d import HB1p, HCODp, TYKp
from k28c import KCHILD_H, KCHILD_C, Wq, CXB as CXBc, BB as BBc
from k15d import LL

SHn = "( n e. _om |-> ( z ` ( %s +o n ) ) )" % fJ
SBK1 = KSB(fJ, K1)
SHkn = SHg("z", K1)
ZRn = ZRg("z")
LABn = "<. J , ( %s KTu %s ) >." % (ZRn, fJ)
assert LABz == "<. J , ( %s KTu %s ) >." % (ZRz, fJ)
N1 = NYK(K1)
XTU = KXT(dmK(K1), N1, "S", SHkn, "U")
IOn = "( iota_ m e. %s ( 2nd ` y ) = ( m KTu %s ) )" % (XTU, N1)
Wn = tsub(Wq, {"V": IOn, "K": K1})
SZn = {"Z": SHn}
HBRn, HB1n, HCODn, TYKn = tinst(HBRp, SZn), tinst(HB1p, SZn), tinst(HCODp, SZn), tinst(TYKp, SZn)
KCHCB_H = (KLAB_H, ((G3R, "%s e. _om" % Mm, CLA), (UIV, ("Y e. ~P _om", AGR, "-. %s e. Y" % I_)), NMP), ((HBRn, HB1n, HCODn), (SPK, TYKn), BRY))
KCHCB_C = "( ( %s e. %s /\\ %s e. ( %s ` %s ) ) /\\ ( %s = %s /\\ ( i e. %s |-> ( %s ` i ) ) = %s ) )" % (Wn, KXT(Aa, NN, "S", R0, "T"), CHVy, FI, Wn, PAR("D", Wn), SHv, Qq, Wn, CXy)
CHMAP = {"Z": SHn, "X": LABn, "K": K1, "H": SHkn, "V": IOn}


def gen_kchcb():
    p = P("kchcb", "The children of the tree built by a constructor: the recursive field at a branch applied to the branch's values lies in "
          "the former's body at the valuation of the field's codomain arguments, which has the constructor's parameters and the index "
          "values the branch asks.")
    c = Ctx(p, KCHCB_H)
    g = c.get
    sS, sT, sU = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3)
    sD, jM, ut = g("D e. _V"), g("J e. %s" % Mm), g(UTD3)
    sP, sQ = g("%s e. _om" % Pp), g("%s e. _om" % Qq)
    g3, cK, kpc = g(G3), g("%s e. KEx" % CJ), g(KPS(CJ, PF))
    zX = g("z e. %s" % KXT(CJ, PF, "S", R0, "U"))
    g3r, yB = g(G3R), g(BRY)
    hbr, hb1, hcod, spk, tyk = g(HBRn), g(HB1n), g(HCODn), g(SPK), g(TYKn)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    nPF = c.st("syl2anc", [sP, fO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, fJ, PF))], "%s e. _om" % PF)
    jV = c.st("elexd", [jM], "J e. _V")
    # bound-variable conversions
    e_vn = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = n -> ( z ` ( %s +o v ) ) = ( z ` ( %s +o n ) ) )" % (fJ, fJ))], "%s = %s" % (SHv, SHn))], "%s = %s" % (SHv, SHn))
    e_wn = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = n -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o n ) ) )" % (fJ, fJ))], "%s = %s" % (SHw, SHn))], "%s = %s" % (SHw, SHn))
    IFv = lambda b: "if ( ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s ) , (/) , ( z ` %s ) )" % (b, fJ, fJ, b, RPJ, b)
    zrq = p.st("cbvmptv", [p.st("!cong", [], "( v = n -> %s = %s )" % (IFv("v"), IFv("n")))], "%s = %s" % (ZRz, ZRn))
    e_zr = c.st("a1i", [zrq], "%s = %s" % (ZRz, ZRn))
    e_lab = c.st("a1i", [p.st("ax-mp", [zrq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (ZRz, ZRn, LABz, LABn))], "%s = %s" % (LABz, LABn))], "%s = %s" % (LABz, LABn))

    def cv2(lab, st, pairs):
        """rewrite st by the equalities ( label , a , b ) in turn"""
        cur, cst = lab, st
        for eql, a_, b_ in pairs:
            nst = cst.replace(a_, b_)
            cur = c.st("mpbid", [cur, c.st("syl", [eql, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (a_, b_, cst, nst))], "( %s <-> %s )" % (cst, nst))], nst)
            cst = nst
        return cur, cst
    # the label
    lab = kasm.apply(p, c, "klabcb", KLAB_H, KLAB_C, {})
    lL = c.st("simpld", [lab], "%s e. %s" % (LABz, LB("D", "S", "T", SHv)))
    vq = c.st("simprd", [lab], "%s = %s" % (VQ("D", "S", "T", SHv, LABz), ZRz))
    lLn, _ = cv2(lL, "%s e. %s" % (LABz, LB("D", "S", "T", SHv)), [(e_vn, SHv, SHn), (e_lab, LABz, LABn)])
    vqn0, VQN0 = cv2(vq, "%s = %s" % (VQ("D", "S", "T", SHv, LABz), ZRz), [(e_vn, SHv, SHn), (e_lab, LABz, LABn)])
    vqn = c.st("eqtrd", [vqn0, e_zr], "%s = %s" % (VQ("D", "S", "T", SHn, LABn), ZRn))
    # parameters and fields of z
    m = {"R": R0, "T": "U", "E": CJ, "N": Pp, "K": fJ, "X": "z"}
    ks = kasm.apply(p, c, "kxtsplit", tinst(KSP_H, m), tsub(KSP_C, m), {"%s e. %s" % (R0, D2): r0, "%s e. KEx" % BJ: bK, "%s e. _om" % fJ: fO})
    shwP = c.st("simpld", [ks], "%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "U")))
    zF = c.st("simprd", [ks], "z e. %s" % KXT(BJ, fJ, "S", SHw, "U"))
    shnP, _ = cv2(shwP, "%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "U")), [(e_wn, SHw, SHn)])
    zFn, _ = cv2(zF, "z e. %s" % KXT(BJ, fJ, "S", SHw, "U"), [(e_wn, SHw, SHn)])
    zD = c.st("simpld", [xtsh2(p, c, CJ, cK, R0, r0, PF, nPF, kpc, "U", sU, "z", zX)], "z e. %s" % D2)
    shwD = c.st("syl2anc", [zD, fO, p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, SHw, D2))], "%s e. %s" % (SHw, D2))
    shnD, _ = cv2(shwD, "%s e. %s" % (SHw, D2), [(e_wn, SHw, SHn)])
    # the branch: its constructor index K1 is a recursive position and its tuple is in the label's branch set
    INNERn = tinst(INNER(LABn), {"Z": SHn})
    BIM = "%s = %s" % ("( %s \" { %s } )" % (BR("D", "S", "T", SHn), LABn), INNERn)
    bim = kasm.apply(p, c, "kbrim", (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), "%s e. %s" % (SHn, D2), "%s e. %s" % (LABn, LB("D", "S", "T", SHn))), BIM,
                     {"%s e. %s" % (SHn, D2): shnD, "%s e. %s" % (LABn, LB("D", "S", "T", SHn)): lLn})
    TUn = "( %s KTu %s )" % (ZRn, fJ)
    X1n = "( 1st ` %s )" % LABn
    o1 = c.st("syl2anc", [jV, c.st("a1i", [p.st("ovex", [], "%s e. _V" % TUn)], "%s e. _V" % TUn), p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> %s = J )" % (TUn, X1n))], "%s = J" % X1n)
    yBn, BRYn = cv2(yB, BRY, [(e_vn, SHv, SHn), (e_lab, LABz, LABn)])
    yI0 = c.st("eleqtrd", [yBn, bim], "y e. %s" % INNERn)
    yI1, YI1 = cv2(yI0, "y e. %s" % INNERn, [(o1, X1n, "J")])
    yI, YI = cv2(yI1, YI1, [(vqn, VQ("D", "S", "T", SHn, LABn), ZRn)])
    INb = lambda k: KCU(dmK(k), NYK(k), "( h e. ( LW ^m _om ) |-> 1o )", "S", SH(ZRn, KSB(fJ, k)), UTt)
    assert YI == "y e. LamL k e. %s %s" % (RPJ, INb("k")), YI[:400]
    li = c.st("syl", [yI, p.st("lamlinv", [p.st("!cong", [], "( k = %s -> %s = %s )" % (K1, INb("k"), INb(K1)))],
                               "( y e. LamL k e. %s %s -> ( y = <. %s , ( 2nd ` y ) >. /\\ ( %s e. %s /\\ ( 2nd ` y ) e. %s ) ) )" % (RPJ, INb("k"), K1, K1, RPJ, INb(K1)))],
              "( y = <. %s , ( 2nd ` y ) >. /\\ ( %s e. %s /\\ ( 2nd ` y ) e. %s ) )" % (K1, K1, RPJ, INb(K1)))
    yeq = c.st("simpld", [li], "y = <. %s , ( 2nd ` y ) >." % K1)
    kR = c.st("simprld", [li], "%s e. %s" % (K1, RPJ))
    tB = c.st("simprrd", [li], "( 2nd ` y ) e. %s" % INb(K1))
    RAB = "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ { %s } ) ) = 1o }" % (fJ, dmK("k"), I_)
    rpv = c.st("syl2anc", [sD, jV, p.st("krpval", [], "( ( D e. _V /\\ J e. _V ) -> %s = %s )" % (RPJ, RAB))], "%s = %s" % (RPJ, RAB))
    rss = c.st("eqsstrd", [rpv, c.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (RAB, fJ))], "%s C_ %s" % (RAB, fJ))], "%s C_ %s" % (RPJ, fJ))
    kF = c.st("sseldd", [rss, kR], "%s e. %s" % (K1, fJ))
    sK = c.st("syl2anc", [kF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (K1, fJ, fJ, K1))], "%s e. _om" % K1)
    kk = c.st("syl2anc", [fO, kF, p.st("ksbkg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (fJ, K1, fJ, SBK1, K1, SBK1, fJ))],
              "( %s e. _om /\\ ( %s +o %s ) = %s )" % (SBK1, K1, SBK1, fJ))
    sbo, sbe = c.st("simpld", [kk], "%s e. _om" % SBK1), c.st("simprd", [kk], "( %s +o %s ) = %s" % (K1, SBK1, fJ))
    # the earlier fields' valuation at U and its blanking
    KSUM = "( %s +o %s )" % (K1, SBK1)
    fq = c.st("eqcomd", [sbe], "%s = %s" % (fJ, KSUM))
    REST = "<. S , <. %s , U >. >." % SHn
    e_cnt = c.st("fveq2d", [c.st("opeq1d", [fq], "<. %s , %s >. = <. %s , %s >." % (fJ, REST, KSUM, REST))], "%s = %s" % (KXT(BJ, fJ, "S", SHn, "U"), KXT(BJ, KSUM, "S", SHn, "U")))
    zF2 = c.st("eleqtrd", [zFn, e_cnt], "z e. %s" % KXT(BJ, KSUM, "S", SHn, "U"))
    kps2, _ = cv2(kpb, KPS(BJ, fJ), [(c.st("eqcomd", [sbe], "%s = %s" % (fJ, KSUM)), fJ, KSUM)])
    pz, _ = kparxt2_inst(p, c, BJ, bK, K1, sK, SBK1, sbo, kps2, SHn, shnD, "z", zF2, s="S", sl=sS, t="U", tl=sU)
    PZk = "( w e. _om |-> ( z ` ( %s +o w ) ) )" % SBK1
    e_kn = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = n -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o n ) ) )" % (SBK1, SBK1))], "%s = %s" % (PZk, SHkn))], "%s = %s" % (PZk, SHkn))
    hX, _ = cv2(pz, "%s e. %s" % (PZk, KXT(BJ, K1, "S", SHn, "U")), [(e_kn, PZk, SHkn)])
    blq = c.st("syl2anc", [fO, kF, p.st("kblsh", [], "( ( %s e. _om /\\ %s e. %s ) -> %s = %s )" % (fJ, K1, fJ, BL(SHkn, K1), SH(ZRn, SBK1)))], "%s = %s" % (BL(SHkn, K1), SH(ZRn, SBK1)))
    # the branch's tuple at U ( HBR ) and the reached valuation with it ( kxtio )
    ONE = "( h e. ( LW ^m _om ) |-> 1o )"
    from k28l import HBRb, XTh as XTh28
    h1 = rsp_at(p, c, "k", K1, RPJ, lambda k: "A. r e. %s %s" % (tinst(XTh28(k, "U"), SZn), HBRb(k, "r")), hbr, kR)
    h2 = rsp_at(p, c, "r", SHkn, KXT(BJ, K1, "S", SHn, "U"), lambda r: HBRb(K1, r), h1, hX)
    h3, H3 = cv2(h2, HBRb(K1, SHkn), [(blq, BL(SHkn, K1), SH(ZRn, SBK1))])
    tU = c.st("eleqtrrd", [tB, h3], "( 2nd ` y ) e. %s" % KCU(dmK(K1), N1, ONE, "S", SHkn, "U"))
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM("D", o, k), NY(DM("D", o, k)), KPS(DM("D", o, k), NY(DM("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (RP("D", o), G3Rb(o, "k")), g3r, jM)
    gK = rsp_at(p, c, "k", K1, RPJ, lambda k: G3Rb("J", k), gJ, kR)
    dK, nY, kpd = c.st("simp1d", [gK], "%s e. KEx" % dmK(K1)), c.st("simp2d", [gK], "%s e. _om" % N1), c.st("simp3d", [gK], KPS(dmK(K1), N1, "j"))
    kpdk = c.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (dmK(K1), dmK(K1)))],
                                     "( %s <-> %s )" % (KPS(dmK(K1), N1, "j"), KPS(dmK(K1), N1)))], KPS(dmK(K1), N1))
    ordf = c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    kss = c.st("syl2anc", [ordf, kF, p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (fJ, K1, fJ, K1, fJ))], "%s C_ %s" % (K1, fJ))
    kpbK = c.st("mpd", [kpb, c.st("syl", [kss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (K1, fJ, KPS(BJ, fJ), KPS(BJ, K1)))], "( %s -> %s )" % (KPS(BJ, fJ), KPS(BJ, K1)))], KPS(BJ, K1))
    hsh = xtsh2(p, c, BJ, bK, SHn, shnD, K1, sK, kpbK, "U", sU, SHkn, hX)
    hD = c.st("simpld", [hsh], "%s e. %s" % (SHkn, D2))
    IOC = "( %s e. %s /\\ ( 2nd ` y ) = ( %s KTu %s ) )" % (IOn, XTU, IOn, N1)
    io = c.st("syl3anc", [c.st("3jca", [sS, hD, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, SHkn, D2, D3)),
                          c.st("3jca", [dK, nY, kpdk], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (dmK(K1), N1, KPS(dmK(K1), N1))), tU,
                          p.st("kxtio", [], "( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( 2nd ` y ) e. %s ) -> %s )" % (
                              D1, SHkn, D2, D3, dmK(K1), N1, KPS(dmK(K1), N1), KCU(dmK(K1), N1, ONE, "S", SHkn, "U"), IOC))], IOC)
    ioX, ioT = c.st("simpld", [io], "%s e. %s" % (IOn, XTU)), c.st("simprd", [io], "( 2nd ` y ) = ( %s KTu %s )" % (IOn, N1))
    iosh = xtshr(p, c, "S", sS, SHkn, hD, "U", sU, dmK(K1), dK, N1, nY, kpdk, IOn, ioX)
    ioD = c.st("simpld", [iosh], "%s e. %s" % (IOn, D2))
    # the semantic hypotheses at K1 , the earlier fields and the reached valuation
    from k28d import XTh, XTy, RBy, KIAk
    XThn = lambda k: tinst(XTh(k, "U"), SZn)
    def at3(lab, body):
        a1 = rsp_at(p, c, "k", K1, RPJ, lambda k: "A. h e. %s A. y' e. %s %s" % (XThn(k), XTy(k, "h"), body(k, "h", "y'")), lab, kR)
        a2 = rsp_at(p, c, "h", SHkn, XThn(K1), lambda h: "A. y' e. %s %s" % (XTy(K1, h), body(K1, h, "y'")), a1, hX)
        return rsp_at(p, c, "y'", IOn, XTy(K1, SHkn), lambda y_: body(K1, SHkn, y_), a2, ioX)
    assert XTy(K1, SHkn) == XTU
    hb1K = at3(hb1, lambda k, h, y_: "%s e. %s" % (RBy(k, y_, h), KXT(dmK(k), NYK(k), "S", BL(h, k), UTt)))
    hcK = at3(hcod, lambda k, h, y_: "A. x e. %s %s = %s" % (Qq, KIAk(k, "x", y_, "T"), KIAk(k, "x", RBy(k, y_, h), UTt)))
    tyK = at3(tyk, lambda k, h, y_: TYKb(k, y_))
    spK = rsp_at(p, c, "k", K1, RPJ, SPKb, spk, kR)
    # kchild
    CHH = tinst(KCHILD_H, CHMAP)
    CHC = tinst(KCHILD_C, CHMAP)
    VQn = VQ("D", "S", "T", SHn, LABn)
    shq = c.st("syl", [vqn, p.st("!cong", [], "( %s = %s -> %s = %s )" % (VQn, ZRn, SH(VQn, SBK1), SH(ZRn, SBK1)))], "%s = %s" % (SH(VQn, SBK1), SH(ZRn, SBK1)))
    blS = c.st("eqtr4d", [blq, shq], "%s = %s" % (BL(SHkn, K1), SH(VQn, SBK1)))
    facts = {"%s e. %s" % (SHn, D2): shnD, "%s e. %s" % (SHn, KXT(CJ, Pp, "S", R0, "U")): shnP, "%s e. %s" % (LABn, LB("D", "S", "T", SHn)): lLn,
             "( 1st ` %s ) = J" % LABn: o1, "%s e. %s" % (K1, RPJ): kR, "%s e. %s" % (SHkn, KXT(BJ, K1, "S", SHn, "U")): hX,
             "%s = %s" % (BL(SHkn, K1), SH(VQn, SBK1)): blS, "%s e. %s" % (IOn, XTU): ioX,
             "%s e. %s" % (RBy(K1, IOn, SHkn), KXT(dmK(K1), N1, "S", BL(SHkn, K1), UTt)): hb1K,
             "A. x e. %s %s = %s" % (Qq, KIAk(K1, "x", IOn, "T"), KIAk(K1, "x", RBy(K1, IOn, SHkn), UTt)): hcK, SPKb(K1): spK, TYKb(K1, IOn): tyK}
    miss = kasm.missing(c, CHH, facts)
    assert not miss, [m_[:200] for m_ in miss]
    kc = kasm.apply(p, c, "kchild", CHH, CHC, facts)
    BBn, CXBn = tinst(BBc, CHMAP), tinst(CXBc, CHMAP)
    from k28c import BRX as BRXc, IXV as IXVc
    W2 = "( %s e. %s /\\ %s = ( %s ` %s ) )" % (Wn, KXT(Aa, NN, "S", R0, "T"), KIg(BK(K1), IOn, "U"), FI, Wn)
    W3 = "( %s = %s /\\ ( i e. %s |-> ( %s ` i ) ) = %s /\\ %s )" % (PAR("D", Wn), SHn, Qq, Wn, CXBn, tinst(IXVc, CHMAP))
    assert CHC == "( %s e. %s /\\ %s /\\ %s )" % (BBn, tinst(BRXc, CHMAP), W2, W3), CHC[:300]
    w2, w3 = c.st("simp2d", [kc], W2), c.st("simp3d", [kc], W3)
    wX, bfi = c.st("simpld", [w2], "%s e. %s" % (Wn, KXT(Aa, NN, "S", R0, "T"))), c.st("simprd", [w2], "%s = ( %s ` %s )" % (KIg(BK(K1), IOn, "U"), FI, Wn))
    par, cxb = c.st("simp1d", [w3], "%s = %s" % (PAR("D", Wn), SHn)), c.st("simp2d", [w3], "( i e. %s |-> ( %s ` i ) ) = %s" % (Qq, Wn, CXBn))
    # the recursive field applied at the reached valuation ( krcapp )
    m4 = {"R": SHn, "T": "U", "E": BJ, "N": fJ, "X": "z", "K": K1}
    FV = "( z ` %s )" % KSB(fJ, "suc %s" % K1)
    fld = kasm.apply(p, c, "kxtfld", tinst(KXTFLD_H, m4), tsub(KXTFLD_C, m4),
                     {"%s e. %s" % (SHn, D2): shnD, "%s e. KEx" % BJ: bK, "%s e. _om" % fJ: fO, KPS(BJ, fJ): kpb, "z e. %s" % KXT(BJ, fJ, "S", SHn, "U"): zFn, "%s e. %s" % (K1, fJ): kF})
    SHkv = SH("z", SBK1)
    assert tsub(KXTFLD_C, m4) == "%s e. %s" % (FV, KIg(dmK(K1), SHkv, "U")), tsub(KXTFLD_C, m4)[:300]
    e_kv = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = n -> ( z ` ( %s +o v ) ) = ( z ` ( %s +o n ) ) )" % (SBK1, SBK1))], "%s = %s" % (SHkv, SHkn))], "%s = %s" % (SHkv, SHkn))
    fldn, _ = cv2(fld, "%s e. %s" % (FV, KIg(dmK(K1), SHkv, "U")), [(e_kv, SHkv, SHkn)])
    RC = "( ( KRc ` %s ) ` <. %s , %s >. )" % (dmK(K1), N1, BK(K1))
    rcs = c.st("syl3anc", [dK, nY, kpd, p.st("krcself", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s = %s )" % (dmK(K1), N1, KPS(dmK(K1), N1, "j"), RC, dmK(K1)))], "%s = %s" % (RC, dmK(K1)))
    fld2 = c.st("eleqtrrd", [fldn, c.st("fveq1d", [c.st("fveq2d", [rcs], "( KI ` %s ) = ( KI ` %s )" % (RC, dmK(K1)))], "%s = %s" % (KIg(RC, SHkn, "U"), KIg(dmK(K1), SHkn, "U")))],
                "%s e. %s" % (FV, KIg(RC, SHkn, "U")))
    bkK = c.st("syl3anc", [dK, nY, kpd, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (dmK(K1), N1, KPS(dmK(K1), N1, "j"), BK(K1)))], "%s e. KEx" % BK(K1))
    bkL = c.st("sseldd", [c.st("a1i", [p.st("kexss", [], "KEx C_ LW")], "KEx C_ LW"), bkK], "%s e. LW" % BK(K1))
    RCe = lambda e: "( ( KRc ` %s ) ` <. %s , %s >. )" % (e, N1, BK(K1))
    APB = lambda e, r: "( %s -> A. q e. %s A. z' e. %s ( KAw ` <. z' , <. %s , q >. >. ) e. %s )" % (KPS(e, N1, "j"), KXT(e, N1, "S", r, "U"), KIg(RCe(e), r, "U"), N1, KIg(BK(K1), "q", "U"))
    ka = p.st("krcapp", [], "( %s e. _om -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. LW ) -> A. e e. KEx A. r e. %s %s ) )" % (N1, D1, D3, BK(K1), D2, APB("e", "r")))
    ka1 = c.st("sylc", [nY, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), bkL], "( ( S e. %s /\\ U e. %s ) /\\ %s e. LW )" % (D1, D3, BK(K1))), ka],
               "A. e e. KEx A. r e. %s %s" % (D2, APB("e", "r")))
    ka2 = rsp_at(p, c, "r", SHkn, D2, lambda r: APB(dmK(K1), r), rsp_at(p, c, "e", dmK(K1), "KEx", lambda e: "A. r e. %s %s" % (D2, APB(e, "r")), ka1, dK), hD)
    ka3 = c.st("mpd", [kpd, ka2], "A. q e. %s A. z' e. %s ( KAw ` <. z' , <. %s , q >. >. ) e. %s" % (XTU, KIg(RC, SHkn, "U"), N1, KIg(BK(K1), "q", "U")))
    ka4 = rsp_at(p, c, "q", IOn, XTU, lambda q: "A. z' e. %s ( KAw ` <. z' , <. %s , %s >. >. ) e. %s" % (KIg(RC, SHkn, "U"), N1, q, KIg(BK(K1), q, "U")), ka3, ioX)
    chv0 = rsp_at(p, c, "z'", FV, KIg(RC, SHkn, "U"), lambda zz: "( KAw ` <. %s , <. %s , %s >. >. ) e. %s" % (zz, N1, IOn, KIg(BK(K1), IOn, "U")), ka4, fld2)
    # the child at the label's branch valuation is the same ( kawext )
    m2 = {"Z": SHn, "X": LABn, "Y": "y"}
    VYC = tsub(KVYXT_C, m2)
    vy = kasm.apply(p, c, "kvyxt", tinst(KVYXT_H, m2), VYC, {"%s e. %s" % (SHn, D2): shnD, "%s e. %s" % (LABn, LB("D", "S", "T", SHn)): lLn, BRYn: yBn})
    VYn = VY("D", "S", "T", SHn, "<. %s , y >." % LABn)
    DMy = DM("D", X1n, K1)
    XTy0 = KXT(DMy, NY(DMy), "S", SH(VQn, KSB(fo(X1n), K1)), UTt)
    vyX0 = c.st("simprld", [vy], "%s e. %s" % (VYn, XTy0))
    vyT0 = c.st("simprrd", [vy], "( 2nd ` y ) = ( %s KTu %s )" % (VYn, NY(DMy)))
    vyX1, VYX1 = cv2(vyX0, "%s e. %s" % (VYn, XTy0), [(o1, X1n, "J")])
    vyX, VYX = cv2(vyX1, VYX1, [(vqn, VQn, ZRn)])
    vyT, _ = cv2(vyT0, "( 2nd ` y ) = ( %s KTu %s )" % (VYn, NY(DMy)), [(o1, X1n, "J")])
    BZ = SH(ZRn, SBK1)
    assert VYX == "%s e. %s" % (VYn, KXT(dmK(K1), N1, "S", BZ, UTt)), VYX[:300]
    zrD0 = c.st("syl", [zD, p.st("kzrd2", [], "( z e. %s -> %s e. %s )" % (D2, ZRz, D2))], "%s e. %s" % (ZRz, D2))
    zrD = c.st("eqeltrd", [c.st("eqcomd", [e_zr], "%s = %s" % (ZRn, ZRz)), zrD0], "%s e. %s" % (ZRn, D2))
    BZw = "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (ZRn, SBK1)
    bzw = c.st("syl2anc", [zrD, sbo, p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (ZRn, D2, SBK1, BZw, D2))], "%s e. %s" % (BZw, D2))
    bzD = c.st("eqeltrrid", [p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o v ) ) )" % (ZRn, SBK1, ZRn, SBK1))], "%s = %s" % (BZw, BZ)), bzw], "%s e. %s" % (BZ, D2))
    vysh = xtsh2(p, c, dmK(K1), dK, BZ, bzD, N1, nY, kpdk, UTt, ut, VYn, vyX)
    vyD = c.st("simpld", [vysh], "%s e. %s" % (VYn, D2))
    tt = c.st("eqtr3d", [vyT, ioT], "( %s KTu %s ) = ( %s KTu %s )" % (VYn, N1, IOn, N1))
    ag = c.st("mpd", [tt, c.st("syl2anc", [c.st("jca", [c.st("elexd", [vyD], "%s e. _V" % VYn), c.st("elexd", [ioD], "%s e. _V" % IOn)], "( %s e. _V /\\ %s e. _V )" % (VYn, IOn)), nY,
                                          p.st("ktuinj", [], "( ( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om ) -> ( ( %s KTu %s ) = ( %s KTu %s ) -> A. k e. %s ( %s ` k ) = ( %s ` k ) ) )" % (
                                              VYn, IOn, N1, VYn, N1, IOn, N1, N1, VYn, IOn))],
                                  "( ( %s KTu %s ) = ( %s KTu %s ) -> A. k e. %s ( %s ` k ) = ( %s ` k ) )" % (VYn, N1, IOn, N1, N1, VYn, IOn))],
               "A. k e. %s ( %s ` k ) = ( %s ` k )" % (N1, VYn, IOn))
    ago = c.st("sylib", [ag, p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( ( %s ` k ) = ( %s ` k ) <-> ( %s ` o ) = ( %s ` o ) ) )" % (VYn, IOn, VYn, IOn))],
                                  "( A. k e. %s ( %s ` k ) = ( %s ` k ) <-> A. o e. %s ( %s ` o ) = ( %s ` o ) )" % (N1, VYn, IOn, N1, VYn, IOn))], "A. o e. %s ( %s ` o ) = ( %s ` o )" % (N1, VYn, IOn))
    fvV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % FV)], "%s e. _V" % FV)
    kx = kawext(p, c, N1, nY, IOn, ioD, FV, fvV, VYn, vyD, ago)
    assert CHVy == "( KAw ` <. %s , <. %s , %s >. >. )" % (FV, N1, VYy), CHVy[:300]
    VY1 = VY("D", "S", "T", SHn, PRy)
    vq1 = c.st("syl", [e_vn, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SHv, SHn, VYy, VY1))], "%s = %s" % (VYy, VY1))
    vq2 = c.st("syl", [e_lab, p.st("!cong", [], "( %s = %s -> %s = %s )" % (LABz, LABn, VY1, VYn))], "%s = %s" % (VY1, VYn))
    vyq = c.st("eqtrd", [vq1, vq2], "%s = %s" % (VYy, VYn))
    KAn = "( KAw ` <. %s , <. %s , %s >. >. )" % (FV, N1, VYn)
    chq = c.st("syl", [vyq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (VYy, VYn, CHVy, KAn))], "%s = %s" % (CHVy, KAn))
    chv = c.st("eqeltrd", [c.st("eqtrd", [chq, kx], "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (CHVy, FV, N1, IOn)), chv0], "%s e. %s" % (CHVy, KIg(BK(K1), IOn, "U")))
    chf = c.st("eleqtrd", [chv, bfi], "%s e. ( %s ` %s )" % (CHVy, FI, Wn))
    # parameters and index values
    parv = c.st("eqtr4d", [par, e_vn], "%s = %s" % (PAR("D", Wn), SHv))
    bb1 = c.st("opeq2d", [c.st("eqcomd", [ioT], "( %s KTu %s ) = ( 2nd ` y )" % (IOn, N1))], "%s = <. %s , ( 2nd ` y ) >." % (BBn, K1))
    bby = c.st("eqtr4d", [bb1, yeq], "%s = y" % BBn)
    PRn = "<. %s , y >." % LABn
    CXn = CX("D", "S", "T", SHn, PRn)
    cxa = c.st("syl", [bby, p.st("!cong", [], "( %s = y -> %s = %s )" % (BBn, CXBn, CXn))], "%s = %s" % (CXBn, CXn))
    CX1 = CX("D", "S", "T", SHn, PRy)
    cx1 = c.st("syl", [e_vn, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SHv, SHn, CXy, CX1))], "%s = %s" % (CXy, CX1))
    cx2 = c.st("syl", [e_lab, p.st("!cong", [], "( %s = %s -> %s = %s )" % (LABz, LABn, CX1, CXn))], "%s = %s" % (CX1, CXn))
    cxv = c.st("eqtr4d", [c.st("eqtrd", [cxb, cxa], "( i e. %s |-> ( %s ` i ) ) = %s" % (Qq, Wn, CXn)), c.st("eqtrd", [cx1, cx2], "%s = %s" % (CXy, CXn))],
               "( i e. %s |-> ( %s ` i ) ) = %s" % (Qq, Wn, CXy))
    c.st("jca", [c.st("jca", [wX, chf], "( %s e. %s /\\ %s e. ( %s ` %s ) )" % (Wn, KXT(Aa, NN, "S", R0, "T"), CHVy, FI, Wn)),
                 c.st("jca", [parv, cxv], "( %s = %s /\\ ( i e. %s |-> ( %s ` i ) ) = %s )" % (PAR("D", Wn), SHv, Qq, Wn, CXy))], KCHCB_C)
    p.done()


# ------------------------------------------------------------------ kvcbtyp (moved from k24p, with the restated hypotheses)
import k24p as _K
for _n in ["BDy", "BR", "Bj", "CHV", "CO", "CY", "EVu", "FC", "FCb", "FCx", "FIB", "FIBh", "FIh", "Gj", "IFh", "IFz", "KCYMK_C", "KCYMK_H", "KFCB_H", "KFIBFD_H",
           "KPVPOS_C", "KPVPOS_H", "KSPF_C", "KSPF_H", "KVCB_C", "ROOT", "RX", "RXbody", "SPJ", "SRXa", "SRXb", "TYJa", "TYJb", "VCB", "VCBbody", "XTC", "Z0J"]:
    globals()[_n] = getattr(_K, _n)
XCP = KXT(CJ, Pp, "S", R0, "U")
for _L in (HBRp, HB1p, HCODp, TYKp):
    assert "m" not in _L.split()
HBRm, HB1m, HCODm, TYKm = ["A. m e. %s %s" % (XCP, tinst(_L, {"Z": "m"})) for _L in (HBRp, HB1p, HCODp, TYKp)]
assert tinst(tinst(HBRp, {"Z": "m"}), {"m": SHn}) == HBRn
_KH = _K.KVCB_H
assert _KH[2][1] == ((_K.SPJ, _K.SRXa, _K.TYJa), (_K.HBRa, _K.SPK, _K.TYKa))
KVCB_H = (_KH[0], _KH[1], (_KH[2][0], ((SPJ, SRXa, TYJa), ((HBRm, HB1m), SPK, (HCODm, TYKm)))))
Wy_ = Wn
for _v in ["z", "y", "a", "b", "t", "f", "d"]:
    assert _v not in set(tstr(KVCB_H).split()), _v


def gen_kvcbtyp():
    p = P("kvcbtyp", "The value of a constructor of an inductive declaration with recursive fields lies in the value of its type.")
    c = Ctx(p, KVCB_H)
    g = c.get
    sS, sT, sU = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3)
    sD, jM, ut = g("D e. _V"), g("J e. %s" % Mm), g(UTD3)
    sA, sP, sQ, kpa = g("%s e. KEx" % Aa), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g(KPS(Aa, NN))
    g3, cK, kpc = g(G3), g("%s e. KEx" % CJ), g(KPS(CJ, PF))
    uI, sY, agr, nI, nmp = g(UIV), g("Y e. ~P _om"), g(AGR), g("-. %s e. Y" % I_), g(NMP)
    spj, srxa, tyja = g(SPJ), g(SRXa), g(TYJa)
    hbrm, hb1m, hcodm, tykm = g(HBRm), g(HB1m), g(HCODm), g(TYKm)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    nNN = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    nPF = c.st("syl2anc", [sP, fO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, fJ, PF))], "%s e. _om" % PF)
    jV, tV, uV = c.st("elexd", [jM], "J e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sU], "U e. _V")
    # the constructor's value at S
    vcb = c.st("syl2anc", [c.st("jca", [sD, jV], "( D e. _V /\\ J e. _V )"), c.st("jca", [tV, uV], "( T e. _V /\\ U e. _V )"),
                           p.st("kvcbval", [], "( ( ( D e. _V /\\ J e. _V ) /\\ ( T e. _V /\\ U e. _V ) ) -> %s = %s )" % (VCB("D", "J", "T", "U"), VCBbody("D", "J", "T", "U")))],
               "%s = %s" % (VCB("D", "J", "T", "U"), VCBbody("D", "J", "T", "U")))
    CUU = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (CJ, PF, FC, R0)
    CUx = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (CJ, PF, FCx, R0)
    body_s = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , U >. >. >. >. )" % (CJ, PF, FCb("D", "J", "s", "T"), R0)
    assert VCBbody("D", "J", "T", "U") == "( s e. %s |-> %s )" % (D1, body_s)
    v1 = c.st("fveq1d", [vcb], "( %s ` S ) = ( %s ` S )" % (VCB("D", "J", "T", "U"), VCBbody("D", "J", "T", "U")))
    v2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (body_s, CUU)), p.st("eqid", [], "%s = %s" % (VCBbody("D", "J", "T", "U"), VCBbody("D", "J", "T", "U"))),
                                         p.st("fvex", [], "%s e. _V" % CUU)], "( S e. %s -> ( %s ` S ) = %s )" % (D1, VCBbody("D", "J", "T", "U"), CUU))], "( %s ` S ) = %s" % (VCBbody("D", "J", "T", "U"), CUU))
    fcx = p.st("cbvmptv", [p.st("!cong", [], "( z = h -> %s = %s )" % (IFz, IFh))], "%s = %s" % (FC, FCx))
    v3 = c.st("a1i", [p.st("ax-mp", [fcx, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FC, FCx, CUU, CUx))], "%s = %s" % (CUU, CUx))], "%s = %s" % (CUU, CUx))
    vS = c.st("eqtrd", [c.st("eqtrd", [v1, v2], "( %s ` S ) = %s" % (VCB("D", "J", "T", "U"), CUU)), v3], "( %s ` S ) = %s" % (VCB("D", "J", "T", "U"), CUx))
    fcD0 = kasm.apply(p, c, "kfcbfd", KFCB_H, "%s e. %s" % (FC, FD), {})
    fcD = c.st("eqeltrrd", [c.st("a1i", [fcx], "%s = %s" % (FC, FCx)), fcD0], "%s e. %s" % (FCx, FD))
    fih = p.st("cbvmptv", [p.st("!cong", [], "( z = h -> %s = %s )" % (FIB, FIBh))], "%s = %s" % (FI, FIh))
    fiD = kasm.apply(p, c, "kfibfd", KFIBFD_H, "%s e. %s" % (FI, FD), {})
    CUS = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (Aa, NN, FI, R0)
    from k24a import VIB
    vs = c.st("syl3anc", [sS, sD, tV, p.st("kvibs", [], "( ( S e. %s /\\ D e. _V /\\ T e. _V ) -> ( %s ` S ) = %s )" % (D1, VIB("D", "T"), CUS))], "( %s ` S ) = %s" % (VIB("D", "T"), CUS))
    uis = c.st("eqtrd", [c.st("fveq1d", [uI], "( ( U ` %s ) ` S ) = ( %s ` S )" % (I_, VIB("D", "T"))), vs], "( ( U ` %s ) ` S ) = %s" % (I_, CUS))
    bjK = c.st("syl3anc", [cK, nPF, kpc, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CJ, PF, KPS(CJ, PF), Bj))], "%s e. KEx" % Bj)
    SPH = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, Bj)
    sph = c.st("simplld", [spj], SPH)
    spn = c.st("simplrd", [spj], "( %s KSp %s ) = %s" % (Bj, NN, IC))
    SPP = "A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( %s +o w ) >." % (Pp, Bj, Qq, fJ)
    spp = c.st("simprld", [spj], SPP)
    NMB = "A. o e. %s ( ( KNm ` ( %s KAg o ) ) ` Y ) = 1o" % (NN, Bj)
    nmb = c.st("simprrd", [spj], NMB)
    SHG = "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( %s ` k ) )" % (NN, NN, NN, Bj, Gj)
    shg = c.st("syl", [nNN, p.st("kgsh", [], "( %s e. _om -> %s )" % (NN, SHG))], SHG)
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (NN, Gj)
    gkx = c.st("syl3anc", [bjK, nNN, sph, p.st("kgkx", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (Bj, NN, SPH, GKX))], GKX)
    NMG = "A. k e. %s ( ( KNm ` ( %s ` k ) ) ` Y ) = 1o" % (NN, Gj)

    def pnm(c2):
        ch = [c.H, c2.H]
        kN = c2.get("d e. %s" % NN)
        nN2 = up(p, nNN, "%s e. _om" % NN, ch)
        ko = c2.st("syl2anc", [kN, nN2, p.st("elnn", [], "( ( d e. %s /\\ %s e. _om ) -> d e. _om )" % (NN, NN))], "d e. _om")
        SBN = "( KSb ` <. %s , suc d >. )" % NN
        IT = lambda x: "( %s KAg ( KSb ` <. %s , suc %s >. ) )" % (Bj, NN, x)
        gk = c2.st("syl", [ko, p.st("fvmpt", [p.st("!cong", [], "( c' = d -> %s = %s )" % (IT("c'"), IT("d"))), p.st("eqid", [], "%s = %s" % (Gj, Gj)), p.st("ovex", [], "%s e. _V" % IT("d"))],
                                        "( d e. _om -> ( %s ` d ) = %s )" % (Gj, IT("d")))], "( %s ` d ) = %s" % (Gj, IT("d")))
        sre = c2.st("syl2anc", [nN2, kN, p.st("ksbreg", [], "( ( %s e. _om /\\ d e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = d ) )" % (NN, NN, SBN, NN, NN, SBN))],
                    "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = d )" % (SBN, NN, NN, SBN))
        sN = c2.st("simpld", [sre], "%s e. %s" % (SBN, NN))
        nm = rsp_at(p, c2, "o", SBN, NN, lambda o: "( ( KNm ` ( %s KAg %s ) ) ` Y ) = 1o" % (Bj, o), up(p, nmb, NMB, ch), sN)
        return c2.st("eqtrd", [c2.st("fveq1d", [c2.st("fveq2d", [gk], "( KNm ` ( %s ` d ) ) = ( KNm ` %s )" % (Gj, IT("d")))], "( ( KNm ` ( %s ` d ) ) ` Y ) = ( ( KNm ` %s ) ` Y )" % (Gj, IT("d"))), nm],
                       "( ( KNm ` ( %s ` d ) ) ` Y ) = 1o" % Gj)
    nmg = ral_intro(p, c, "k", "d", NN, lambda k: "( ( KNm ` ( %s ` %s ) ) ` Y ) = 1o" % (Gj, k), pnm)
    agK = c.st("simprd", [c.st("syl3anc", [bjK, nNN, sph, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (Bj, NN, SPH, Bj, NN, NN, Bj))],
                                    "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (Bj, NN, NN, Bj))], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, Bj))
    agu = c.st("syl2anc", [c.st("jca", [sD, tV], "( D e. _V /\\ T e. _V )"), c.st("jca", [sY, nI], "( Y e. ~P _om /\\ -. %s e. Y )" % I_),
                           p.st("kutagr", [], "( ( ( D e. _V /\\ T e. _V ) /\\ ( Y e. ~P _om /\\ -. %s e. Y ) ) -> A. o e. Y ( T ` o ) = ( %s ` o ) )" % (I_, UTt))],
               "A. o e. Y ( T ` o ) = ( %s ` o )" % UTt)
    qsN = c.st("syl2anc", [sQ, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
    kpcP = c.st("mpd", [kpc, c.st("syl", [c.st("syl2anc", [sP, fO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, PF))], "%s C_ %s" % (Pp, PF)),
                                         p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, PF, KPS(CJ, PF), KPS(CJ, Pp)))], "( %s -> %s )" % (KPS(CJ, PF), KPS(CJ, Pp)))], KPS(CJ, Pp))
    kpaP = c.st("mpd", [kpa, c.st("syl", [c.st("syl2anc", [sP, sQ, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN)),
                                         p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NN, KPS(Aa, NN), KPS(Aa, Pp)))], "( %s -> %s )" % (KPS(Aa, NN), KPS(Aa, Pp)))], KPS(Aa, Pp))
    XN = "( ( ( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) ) -> %s = %s )" % (
        D1, R0, D2, D3, D3, CJ, Pp, KPS(CJ, Pp), AGR, NMP, KXT(CJ, Pp, "S", R0, "T"), KXT(CJ, Pp, "S", R0, "U"))
    xn = c.st("syl2anc", [c.st("jca", [c.st("jca", [sS, r0], "( S e. %s /\\ %s e. %s )" % (D1, R0, D2)), c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3))],
                                     "( ( S e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (D1, R0, D2, D3, D3)),
                          c.st("jca", [c.st("3jca", [cK, sP, kpcP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, Pp, KPS(CJ, Pp))), c.st("3jca", [sY, agr, nmp], "( Y e. ~P _om /\\ %s /\\ %s )" % (AGR, NMP))],
                                "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (CJ, Pp, KPS(CJ, Pp), AGR, NMP)), p.st("kxtnm", [], XN)],
              "%s = %s" % (KXT(CJ, Pp, "S", R0, "T"), KXT(CJ, Pp, "S", R0, "U")))
    bdc = c.st("syl2anc", [c.st("jca", [cK, kpcP], "( %s e. KEx /\\ %s )" % (CJ, KPS(CJ, Pp))), c.st("jca", [sP, fO], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ)),
                           p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> ( ( KBd ` %s ) ` %s ) = %s )" % (CJ, KPS(CJ, Pp), Pp, fJ, BJ, fJ, Bj))],
               "( ( KBd ` %s ) ` %s ) = %s" % (BJ, fJ, Bj))
    BX = "( %s \" { %s } )" % (BR("D", "S", "T", SHv), LABz)
    COv = CO("D", "S", "T", SHv)
    CH = lambda y: CHV("D", "J", "S", "T", "z", y)
    TR = "( %s LWm LamL y e. %s %s )" % (LABz, BX, CH("y"))
    IFZ = lambda W: tsub(FIBh, {"h": W})

    def pz(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        zX = c2.get("z e. %s" % XTC)
        zD = c2.st("simpld", [xtsh2(p, c2, CJ, L2(cK, "%s e. KEx" % CJ), R0, L2(r0, "%s e. %s" % (R0, D2)), PF, L2(nPF, "%s e. _om" % PF), L2(kpc, KPS(CJ, PF)), "U", L2(sU, "U e. %s" % D3), "z", zX)],
                   "z e. %s" % D2)
        # the parameters' valuation of z , and the semantic hypotheses there
        MKS = {"R": R0, "T": "U", "E": CJ, "N": Pp, "K": fJ, "X": "z"}
        ks0 = kasm.apply(p, c2, "kxtsplit", tinst(KSP_H, MKS), tsub(KSP_C, MKS),
                         {"%s e. %s" % (R0, D2): L2(r0, "%s e. %s" % (R0, D2)), "%s e. KEx" % BJ: L2(bK, "%s e. KEx" % BJ), "%s e. _om" % fJ: L2(fO, "%s e. _om" % fJ)})
        shw0 = c2.st("simpld", [ks0], "%s e. %s" % (SHw, XCP))
        swn = p.st("cbvmptv", [p.st("!cong", [], "( w = n -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o n ) ) )" % (fJ, fJ))], "%s = %s" % (SHw, SHn))
        shn0 = c2.st("eqeltrrd", [c2.st("a1i", [swn], "%s = %s" % (SHw, SHn)), shw0], "%s e. %s" % (SHn, XCP))
        semn = {}
        for lab_, L_, Ln_ in ((hbrm, HBRm, HBRn), (hb1m, HB1m, HB1n), (hcodm, HCODm, HCODn), (tykm, TYKm, TYKn)):
            semn[Ln_] = rsp_at(p, c2, "m", SHn, XCP, lambda m, L_=L_: tinst(L_[len("A. m e. %s " % XCP):], {"m": m}), L2(lab_, L_), shn0)
        srx = rsp_at(p, c2, "x", "z", XTC, SRXb, L2(srxa, SRXa), zX)
        tyj = rsp_at(p, c2, "x", "z", XTC, TYJb, L2(tyja, TYJa), zX)
        # the children at every branch
        def py(c3):
            return kasm.apply(p, c3, "kchcb", KCHCB_H, KCHCB_C, dict((k_, up(p, v_, k_, [c2.H, c3.H])) for k_, v_ in semn.items()))
        KC = lambda y: tsub(KCHCB_C, {"y": y})
        kch = ral_intro(p, c2, "y", "y", BX, KC, py)
        lab = kasm.apply(p, c2, "klabcb", KLAB_H, KLAB_C, {})
        lL = c2.st("simpld", [lab], "%s e. %s" % (LABz, LB("D", "S", "T", SHv)))
        vq = c2.st("simprd", [lab], "%s = %s" % (VQ("D", "S", "T", SHv, LABz), ZRz))
        # FC at z
        fc1 = c2.st("syl", [zD, p.st("fvmpt", [p.st("!cong", [], "( h = z -> %s = %s )" % (IFh, IFz)), p.st("eqid", [], "%s = %s" % (FCx, FCx)),
                                                p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("ovex", [], "%s e. _V" % TR)], "%s e. _V" % IFz)],
                                         "( z e. %s -> ( %s ` z ) = %s )" % (D2, FCx, IFz))], "( %s ` z ) = %s" % (FCx, IFz))
        # the result type's value at z (kspfi)
        M5 = {"A": Aa, "N": NN, "F": FI, "R": "z", "G": Gj, "B": Bj}
        Z0j = tsub(Z0J, M5)
        gV = c2.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % Gj)], "%s e. _V" % Gj)
        ty3 = c2.st("sylib", [tyj, p.st("cbvralvw", [p.st("!cong", [], "( k' = k -> ( %s <-> %s ) )" % (TYJb("z")[len("A. k' e. %s " % NN):], TYJb("z", "k")[len("A. k e. %s " % NN):]))],
                                       "( %s <-> %s )" % (TYJb("z"), TYJb("z", "k")))], TYJb("z", "k"))
        Hs = tinst(KSPF_H, M5)
        facts = {"z e. %s" % D2: zD, "%s e. _V" % Gj: gV, "%s e. %s" % (FI, FD): L2(fiD, "%s e. %s" % (FI, FD)), "( ( U ` %s ) ` S ) = %s" % (I_, CUS): L2(uis, "( ( U ` %s ) ` S ) = %s" % (I_, CUS)),
                 "%s e. _om" % NN: L2(nNN, "%s e. _om" % NN), "%s e. KEx" % Bj: L2(bjK, "%s e. KEx" % Bj), SPH: L2(sph, SPH), "( %s KSp %s ) = %s" % (Bj, NN, IC): L2(spn, "( %s KSp %s ) = %s" % (Bj, NN, IC)),
                 SHG: L2(shg, SHG), GKX: L2(gkx, GKX), NMG: L2(nmg, NMG), TYJb("z", "k"): ty3}
        miss = kasm.missing(c2, Hs, facts)
        assert not miss, miss
        KSPC = tsub(KSPF_C, M5)
        assert KSPC == "( %s e. %s /\\ %s = ( %s ` %s ) )" % (Z0j, KXT(Aa, NN, "S", R0, "T"), KIg(Bj, "z", "U"), FI, Z0j), KSPC
        sf = kasm.apply(p, c2, "kspfi", Hs, KSPC, facts)
        z0X = c2.st("simpld", [sf], "%s e. %s" % (Z0j, KXT(Aa, NN, "S", R0, "T")))
        kib = c2.st("simprd", [sf], "%s = ( %s ` %s )" % (KIg(Bj, "z", "U"), FI, Z0j))
        z0D = c2.st("simpld", [xtsh2(p, c2, Aa, L2(sA, "%s e. KEx" % Aa), R0, L2(r0, "%s e. %s" % (R0, D2)), NN, L2(nNN, "%s e. _om" % NN), L2(kpa, KPS(Aa, NN)), "T", L2(sT, "T e. %s" % D3), Z0j, z0X)],
                    "%s e. %s" % (Z0j, D2))
        fihe = c2.st("a1i", [fih], "%s = %s" % (FI, FIh))

        def fi_at(cc, chc, W, Wl):
            """( H -> ( FI ` W ) = body at W )"""
            e1 = cc.st("fveq1d", [up(p, fihe, "%s = %s" % (FI, FIh), chc[1:])], "( %s ` %s ) = ( %s ` %s )" % (FI, W, FIh, W))
            CYW = CY("D", "S", "T", W)
            e2 = cc.st("syl", [Wl, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> %s = %s )" % (W, FIBh, IFZ(W))), p.st("eqid", [], "%s = %s" % (FIh, FIh)),
                                                  p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % CYW),
                                                                p.st("rabex", [p.st("fvex", [], "%s e. _V" % CO("D", "S", "T", PAR("D", W)))], "%s e. _V" % CYW)], "%s e. _V" % IFZ(W))],
                                           "( %s e. %s -> ( %s ` %s ) = %s )" % (W, D2, FIh, W, IFZ(W)))], "( %s ` %s ) = %s" % (FIh, W, IFZ(W)))
            return cc.st("eqtrd", [e1, e2], "( %s ` %s ) = %s" % (FI, W, IFZ(W)))
        fiz = fi_at(c2, ch2, Z0j, z0D)
        # the parameters of Z0
        POSH = lambda cc, ch, C, Cl: kasm.apply(p, cc, "kpvpos", tinst(KPVPOS_H, {"R": "z", "N": NN, "G": Gj, "B": Bj, "C": C}), tsub(KPVPOS_C, {"R": "z", "N": NN, "G": Gj, "B": Bj, "C": C}),
                                             {"z e. %s" % D2: up(p, zD, "z e. %s" % D2, ch[1:]), "%s e. _om" % NN: up(p, nNN, "%s e. _om" % NN, ch), "%s e. _V" % Gj: up(p, gV, "%s e. _V" % Gj, ch[1:]),
                                              SHG: up(p, shg, SHG, [c.H] + ch[1:]), GKX: up(p, gkx, GKX, [c.H] + ch[1:]), "%s e. %s" % (C, NN): Cl})
        HP = "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ %s e. %s )" % (D1, R0, D2, D3, Aa, KPS(Aa, NN), Pp, Qq, Z0j, KXT(Aa, NN, "S", R0, "T"))
        hp = kasm.build(p, c2, (((("S e. %s" % D1, "%s e. %s" % (R0, D2), "T e. %s" % D3)), (("%s e. KEx" % Aa, KPS(Aa, NN)), ("%s e. _om" % Pp, "%s e. _om" % Qq))), "%s e. %s" % (Z0j, KXT(Aa, NN, "S", R0, "T"))),
                        {"%s e. %s" % (R0, D2): L2(r0, "%s e. %s" % (R0, D2)), "%s e. %s" % (Z0j, KXT(Aa, NN, "S", R0, "T")): z0X})
        PW = PAR("D", Z0j)
        pwX = c2.st("syl", [hp, p.st("kparxt", [], "( %s -> %s e. %s )" % (HP, PW, KXT(Aa, Pp, "S", R0, "T")))], "%s e. %s" % (PW, KXT(Aa, Pp, "S", R0, "T")))
        ks = kasm.apply(p, c2, "kxtsplit", tinst(KSP_H, {"R": R0, "T": "U", "E": CJ, "N": Pp, "K": fJ, "X": "z"}), tsub(KSP_C, {"R": R0, "T": "U", "E": CJ, "N": Pp, "K": fJ, "X": "z"}),
                        {"%s e. %s" % (R0, D2): L2(r0, "%s e. %s" % (R0, D2)), "%s e. KEx" % BJ: L2(bK, "%s e. KEx" % BJ), "%s e. _om" % fJ: L2(fO, "%s e. _om" % fJ)})
        shwP = c2.st("simpld", [ks], "%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "U")))
        shwT = c2.st("eleqtrrd", [shwP, L2(xn, "%s = %s" % (KXT(CJ, Pp, "S", R0, "T"), KXT(CJ, Pp, "S", R0, "U")))], "%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "T")))

        def ppar(c6):
            ch = [c.H, c2.H, c6.H]
            L = lambda lab, st: up(p, lab, st, ch)
            dP = c6.get("d e. %s" % Pp)
            sP2, sQ2 = L(sP, "%s e. _om" % Pp), L(sQ, "%s e. _om" % Qq)
            do = c6.st("syl2anc", [dP, sP2, p.st("elnn", [], "( ( d e. %s /\\ %s e. _om ) -> d e. _om )" % (Pp, Pp))], "d e. _om")
            l = c6.st("syl", [do, p.st("fvmpt", [p.st("!cong", [], "( w = d -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o d ) ) )" % (fJ, fJ)), p.st("eqid", [], "%s = %s" % (SHw, SHw)), p.st("fvex", [], "( z ` ( %s +o d ) ) e. _V" % fJ)],
                                             "( d e. _om -> ( %s ` d ) = ( z ` ( %s +o d ) ) )" % (SHw, fJ))], "( %s ` d ) = ( z ` ( %s +o d ) )" % (SHw, fJ))
            r = c6.st("syl", [do, p.st("fvmpt", [p.st("!cong", [], "( w = d -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o d ) ) )" % (Z0j, Qq, Z0j, Qq)), p.st("eqid", [], "%s = %s" % (PW, PW)), p.st("fvex", [], "( %s ` ( %s +o d ) ) e. _V" % (Z0j, Qq))],
                                             "( d e. _om -> ( %s ` d ) = ( %s ` ( %s +o d ) ) )" % (PW, Z0j, Qq))], "( %s ` d ) = ( %s ` ( %s +o d ) )" % (PW, Z0j, Qq))
            qd1 = c6.st("mpd", [dP, c6.st("syl2anc", [sP2, sQ2, p.st("nnaordi", [], "( ( %s e. _om /\\ %s e. _om ) -> ( d e. %s -> ( %s +o d ) e. ( %s +o %s ) ) )" % (Pp, Qq, Pp, Qq, Qq, Pp))],
                                             "( d e. %s -> ( %s +o d ) e. ( %s +o %s ) )" % (Pp, Qq, Qq, Pp))], "( %s +o d ) e. ( %s +o %s )" % (Qq, Qq, Pp))
            qd = c6.st("eleqtrd", [qd1, c6.st("syl2anc", [sQ2, sP2, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = %s )" % (Qq, Pp, Qq, Pp, NN))], "( %s +o %s ) = %s" % (Qq, Pp, NN))], "( %s +o d ) e. %s" % (Qq, NN))
            QD = "( %s +o d )" % Qq
            ps = POSH(c6, ch, QD, qd)
            sh = rsp_at(p, c6, "w", "d", Pp, lambda w: "( %s KAg ( %s +o %s ) ) = <. (/) , ( %s +o %s ) >." % (Bj, Qq, w, fJ, w), L(spp, SPP), dP)
            FD_ = "( %s +o d )" % fJ
            kb1 = c6.st("fveq1d", [c6.st("fveq2d", [sh], "( KI ` ( %s KAg %s ) ) = ( KI ` <. (/) , %s >. )" % (Bj, QD, FD_))], "%s = %s" % (KIg("( %s KAg %s )" % (Bj, QD), "z", "T"), KIg("<. (/) , %s >." % FD_, "z", "T")))
            kb2 = c6.st("syl", [c6.st("3jca", [L(sS, "S e. %s" % D1), up(p, zD, "z e. %s" % D2, [c2.H, c6.H]), L(sT, "T e. %s" % D3)], "( S e. %s /\\ z e. %s /\\ T e. %s )" % (D1, D2, D3)),
                                p.st("kibt", [p.st("ovex", [], "%s e. _V" % FD_)], "( ( S e. %s /\\ z e. %s /\\ T e. %s ) -> %s = ( z ` %s ) )" % (D1, D2, D3, KIg("<. (/) , %s >." % FD_, "z", "T"), FD_))],
                        "%s = ( z ` %s )" % (KIg("<. (/) , %s >." % FD_, "z", "T"), FD_))
            chain = r
            for lab_, rhs in [(ps, KIg("( %s KAg %s )" % (Bj, QD), "z", "T")), (kb1, KIg("<. (/) , %s >." % FD_, "z", "T")), (kb2, "( z ` %s )" % FD_)]:
                chain = c6.st("eqtrd", [chain, lab_], "( %s ` d ) = %s" % (PW, rhs))
            return c6.st("eqtr4d", [l, chain], "( %s ` d ) = ( %s ` d )" % (SHw, PW))
        pa = ral_intro(p, c2, "a", "d", Pp, lambda a: "( %s ` %s ) = ( %s ` %s )" % (SHw, a, PW, a), ppar)
        XH = ((("S e. %s" % D1, "%s e. %s" % (R0, D2), "T e. %s" % D3), ("%s e. KEx" % CJ, "%s e. KEx" % Aa, "%s e. _om" % Pp), (KPS(CJ, Pp), KPS(Aa, Pp))),
              ("%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "T")), "%s e. %s" % (PW, KXT(Aa, Pp, "S", R0, "T")), "A. a e. %s ( %s ` a ) = ( %s ` a )" % (Pp, SHw, PW)))
        xe = kasm.apply(p, c2, "kxteq", XH, "%s = %s" % (SHw, PW), {"%s e. %s" % (R0, D2): L2(r0, "%s e. %s" % (R0, D2)), KPS(CJ, Pp): L2(kpcP, KPS(CJ, Pp)), KPS(Aa, Pp): L2(kpaP, KPS(Aa, Pp)),
                                                                  "%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "T")): shwT, "%s e. %s" % (PW, KXT(Aa, Pp, "S", R0, "T")): pwX, "A. a e. %s ( %s ` a ) = ( %s ` a )" % (Pp, SHw, PW): pa})
        cbvw = p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o v ) ) )" % (fJ, fJ))], "%s = %s" % (SHw, SHv))
        pe0 = c2.st("eqtr3d", [xe, c2.st("a1i", [cbvw], "%s = %s" % (SHw, SHv))], "%s = %s" % (PW, SHv))
        shvD = c2.st("eqeltrrid", [cbvw, c2.st("syl2anc", [zD, L2(fO, "%s e. _om" % fJ), p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, SHw, D2))], "%s e. %s" % (SHw, D2))],
                       "%s e. %s" % (SHv, D2))
        # the root index values of the label
        RXb = RXbody("D", "S", "T", SHv, LABz)
        rxv = c2.st("syl", [c2.st("jca", [c2.st("jca", [L2(sD, "D e. _V"), c2.st("elexd", [L2(sS, "S e. %s" % D1)], "S e. _V")], "( D e. _V /\\ S e. _V )"),
                                          c2.st("3jca", [L2(tV, "T e. _V"), c2.st("elexd", [shvD], "%s e. _V" % SHv), c2.st("elexd", [lL], "%s e. _V" % LABz)], "( T e. _V /\\ %s e. _V /\\ %s e. _V )" % (SHv, LABz))],
                               "( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V /\\ %s e. _V ) )" % (SHv, LABz)),
                            p.st("krxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V /\\ %s e. _V ) ) -> %s = %s )" % (SHv, LABz, RX("D", "S", "T", SHv, LABz), RXb))],
                    "%s = %s" % (RX("D", "S", "T", SHv, LABz), RXb))
        X1z = "( 1st ` %s )" % LABz
        TUz = "( %s KTu %s )" % (ZRz, fJ)
        o1z = c2.st("syl2anc", [L2(jV, "J e. _V"), c2.st("a1i", [p.st("ovex", [], "%s e. _V" % TUz)], "%s e. _V" % TUz), p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> %s = J )" % (TUz, X1z))], "%s = J" % X1z)
        RXb1 = RXb.replace(X1z, "J")
        RXb2 = RXb1.replace(VQ("D", "S", "T", SHv, LABz), ZRz)
        RXb3 = RXb2.replace("( ( KBd ` %s ) ` %s )" % (BJ, fJ), Bj)
        KIZ = lambda i, t: KIg("( %s KAg %s )" % (Bj, i), ZRz, t)
        assert RXb3 == "( i e. %s |-> %s )" % (Qq, KIZ("i", UTt)), (RXb3, KIZ("i", UTt))
        x1 = c2.st("syl", [o1z, p.st("!cong", [], "( %s = J -> %s = %s )" % (X1z, RXb, RXb1))], "%s = %s" % (RXb, RXb1))
        x2 = c2.st("syl", [vq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (VQ("D", "S", "T", SHv, LABz), ZRz, RXb1, RXb2))], "%s = %s" % (RXb1, RXb2))
        x3 = c2.st("syl", [L2(bdc, "( ( KBd ` %s ) ` %s ) = %s" % (BJ, fJ, Bj)), p.st("!cong", [], "( ( ( KBd ` %s ) ` %s ) = %s -> %s = %s )" % (BJ, fJ, Bj, RXb2, RXb3))], "%s = %s" % (RXb2, RXb3))
        rxe = c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [rxv, x1], "%s = %s" % (RX("D", "S", "T", SHv, LABz), RXb1)), x2], "%s = %s" % (RX("D", "S", "T", SHv, LABz), RXb2)), x3],
                    "%s = %s" % (RX("D", "S", "T", SHv, LABz), RXb3))
        zrD = c2.st("syl", [zD, p.st("kzrd2", [], "( z e. %s -> %s e. %s )" % (D2, ZRz, D2))], "%s e. %s" % (ZRz, D2))

        def pidx(c6):
            ch = [c.H, c2.H, c6.H]
            L = lambda lab, st: up(p, lab, st, ch)
            dQ = c6.get("d e. %s" % Qq)
            dN = c6.st("sseldd", [L(qsN, "%s C_ %s" % (Qq, NN)), dQ], "d e. %s" % NN)
            aK = rsp_at(p, c6, "o", "d", NN, lambda o: "( %s KAg %s ) e. KEx" % (Bj, o), L(agK, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, Bj)), dN)
            an = rsp_at(p, c6, "o", "d", NN, lambda o: "( ( KNm ` ( %s KAg %s ) ) ` Y ) = 1o" % (Bj, o), L(nmb, NMB), dN)
            km = c6.st("syl3anc", [c6.st("3jca", [aK, L(sY, "Y e. ~P _om"), an], "( ( %s KAg d ) e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` ( %s KAg d ) ) ` Y ) = 1o )" % (Bj, Bj)),
                                   c6.st("jca", [L(sS, "S e. %s" % D1), up(p, zrD, "%s e. %s" % (ZRz, D2), [c2.H, c6.H])], "( S e. %s /\\ %s e. %s )" % (D1, ZRz, D2)),
                                   c6.st("jca", [c6.st("jca", [L(sT, "T e. %s" % D3), L(ut, UTD3)], "( T e. %s /\\ %s e. %s )" % (D3, UTt, D3)), L(agu, "A. o e. Y ( T ` o ) = ( %s ` o )" % UTt)],
                                         "( ( T e. %s /\\ %s e. %s ) /\\ A. o e. Y ( T ` o ) = ( %s ` o ) )" % (D3, UTt, D3, UTt)),
                                   p.st("kinmo", [], "( ( ( ( %s KAg d ) e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` ( %s KAg d ) ) ` Y ) = 1o ) /\\ ( S e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ %s e. %s ) /\\ A. o e. Y ( T ` o ) = ( %s ` o ) ) ) -> %s = %s )" % (
                                       Bj, Bj, D1, ZRz, D2, D3, UTt, D3, UTt, KIZ("d", "T"), KIZ("d", UTt)))], "%s = %s" % (KIZ("d", "T"), KIZ("d", UTt)))
            sr = rsp_at(p, c6, "i", "d", Qq, lambda i: "%s = %s" % (KIg("( %s KAg %s )" % (Bj, i), "z", "T"), KIZ(i, "T")), up(p, srx, SRXb("z"), [c2.H, c6.H]), dQ)
            ps = POSH(c6, ch, "d", dN)
            e = c6.st("eqtrd", [c6.st("eqtrd", [ps, sr], "( %s ` d ) = %s" % (Z0j, KIZ("d", "T"))), km], "( %s ` d ) = %s" % (Z0j, KIZ("d", UTt)))
            return c6.st("eqcomd", [e], "%s = ( %s ` d )" % (KIZ("d", UTt), Z0j))
        c6i = Ctx(p, (c2.t, "d e. %s" % Qq))
        pi = pidx(c6i)
        mix = p.st("mpteq2dva", [pi], "( %s -> ( d e. %s |-> %s ) = ( d e. %s |-> ( %s ` d ) ) )" % (c2.H, Qq, KIZ("d", UTt), Qq, Z0j))
        cv1 = p.st("cbvmptv", [p.st("!cong", [], "( i = d -> %s = %s )" % (KIZ("i", UTt), KIZ("d", UTt)))], "( i e. %s |-> %s ) = ( d e. %s |-> %s )" % (Qq, KIZ("i", UTt), Qq, KIZ("d", UTt)))
        cv2 = p.st("cbvmptv", [p.st("!cong", [], "( i = d -> ( %s ` i ) = ( %s ` d ) )" % (Z0j, Z0j))], "( i e. %s |-> ( %s ` i ) ) = ( d e. %s |-> ( %s ` d ) )" % (Qq, Z0j, Qq, Z0j))
        ri = c2.st("eqtr4d", [c2.st("eqtrd", [c2.st("a1i", [cv1], "( i e. %s |-> %s ) = ( d e. %s |-> %s )" % (Qq, KIZ("i", UTt), Qq, KIZ("d", UTt))), mix],
                                            "( i e. %s |-> %s ) = ( d e. %s |-> ( %s ` d ) )" % (Qq, KIZ("i", UTt), Qq, Z0j)),
                              c2.st("a1i", [cv2], "( i e. %s |-> ( %s ` i ) ) = ( d e. %s |-> ( %s ` d ) )" % (Qq, Z0j, Qq, Z0j))], "%s = ( i e. %s |-> ( %s ` i ) )" % (RXb3, Qq, Z0j))
        rxz = c2.st("eqtrd", [rxe, ri], "%s = ( i e. %s |-> ( %s ` i ) )" % (RX("D", "S", "T", SHv, LABz), Qq, Z0j))
        bxV = c2.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BR("D", "S", "T", SHv)), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BR("D", "S", "T", SHv), BX))], "%s e. _V" % BX)], "%s e. _V" % BX)
        coV = c2.st("a1i", [p.st("fvex", [], "%s e. _V" % COv)], "%s e. _V" % COv)
        E0 = "%s = (/)" % EVu
        GOAL = "( %s ` z ) e. ( %s ` %s )" % (FCx, FI, Z0j)
        CYZ = CY("D", "S", "T", Z0j)
        # facts from the children at a branch b, in a context cc extending c2
        def kch_at(cc, chc, b, bl):
            KCb = tsub(KCHCB_C, {"y": b})
            kall = up(p, kch, "A. y e. %s %s" % (BX, KCHCB_C), chc[1:])
            if b == "y":
                k = cc.st("sylc", [kall, bl, p.st("rsp", [], "( A. y e. %s %s -> ( y e. %s -> %s ) )" % (BX, KCHCB_C, BX, KCHCB_C))], KCHCB_C)
            else:
                k = rsp_at(p, cc, "y", b, BX, lambda y: tsub(KCHCB_C, {"y": y}), kall, bl)
            Wb = tsub(Wy_, {"y": b})
            wX = cc.st("simplld", [k], "%s e. %s" % (Wb, KXT(Aa, NN, "S", R0, "T")))
            chv = cc.st("simplrd", [k], "%s e. ( %s ` %s )" % (CH(b), FI, Wb))
            pe = cc.st("simprld", [k], "%s = %s" % (PAR("D", Wb), SHv))
            idx = cc.st("simprrd", [k], "( i e. %s |-> ( %s ` i ) ) = %s" % (Qq, Wb, CX("D", "S", "T", SHv, "<. %s , %s >." % (LABz, b))))
            wD = cc.st("simpld", [xtsh2(p, cc, Aa, up(p, sA, "%s e. KEx" % Aa, [c.H] + chc[1:]), R0, up(p, r0, "%s e. %s" % (R0, D2), [c.H] + chc[1:]), NN, up(p, nNN, "%s e. _om" % NN, [c.H] + chc[1:]),
                                             up(p, kpa, KPS(Aa, NN), [c.H] + chc[1:]), "T", up(p, sT, "T e. %s" % D3, [c.H] + chc[1:]), Wb, wX)], "%s e. %s" % (Wb, D2))
            fw = fi_at(cc, chc, Wb, wD)
            return Wb, chv, pe, idx, fw

        def cy_el(cc, X, W, lab):
            """from ( H -> X e. CY(W) ) get ( H -> ( X e. CO(PAR W) /\\ RX(PAR W, ROOT X) = ( i e. Q |-> ( W ` i ) ) ) )"""
            PWW = PAR("D", W)
            el = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s = ( i e. %s |-> ( %s ` i ) ) <-> %s = ( i e. %s |-> ( %s ` i ) ) ) )" % (X, RX("D", "S", "T", PWW, ROOT("t")), Qq, W, RX("D", "S", "T", PWW, ROOT(X)), Qq, W))],
                      "( %s e. %s <-> ( %s e. %s /\\ %s = ( i e. %s |-> ( %s ` i ) ) ) )" % (X, CY("D", "S", "T", W), X, CO("D", "S", "T", PWW), RX("D", "S", "T", PWW, ROOT(X)), Qq, W))
            return cc.st("sylib", [lab, el], "( %s e. %s /\\ %s = ( i e. %s |-> ( %s ` i ) ) )" % (X, CO("D", "S", "T", PWW), RX("D", "S", "T", PWW, ROOT(X)), Qq, W))

        def coh_conv(cc, X, W, b, pe, idx, lab):
            """from CY facts get ( X e. COv /\\ RX(SHv, ROOT X) = CX(SHv, <LABz, b>) )"""
            PWW = PAR("D", W)
            CXb = CX("D", "S", "T", SHv, "<. %s , %s >." % (LABz, b))
            A0 = "( %s e. %s /\\ %s = ( i e. %s |-> ( %s ` i ) ) )" % (X, CO("D", "S", "T", PWW), RX("D", "S", "T", PWW, ROOT(X)), Qq, W)
            A1 = "( %s e. %s /\\ %s = ( i e. %s |-> ( %s ` i ) ) )" % (X, COv, RX("D", "S", "T", SHv, ROOT(X)), Qq, W)
            A2 = "( %s e. %s /\\ %s = %s )" % (X, COv, RX("D", "S", "T", SHv, ROOT(X)), CXb)
            a1 = cc.st("mpbid", [lab, cc.st("syl", [pe, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (PWW, SHv, A0, A1))], "( %s <-> %s )" % (A0, A1))], A1)
            return cc.st("mpbid", [a1, cc.st("syl", [idx, p.st("!cong", [], "( ( i e. %s |-> ( %s ` i ) ) = %s -> ( %s <-> %s ) )" % (Qq, W, CXb, A1, A2))], "( %s <-> %s )" % (A1, A2))], A2)
        PHI = lambda b: "( %s e. %s /\\ %s = %s )" % (CH(b), COv, RX("D", "S", "T", SHv, ROOT(CH(b))), CX("D", "S", "T", SHv, "<. %s , %s >." % (LABz, b)))
        KCYH = lambda F: tinst(KCYMK_H, {"Z": SHv, "X": LABz, "F": F, "W": Z0j})
        KCYC = lambda F: tsub(KCYMK_C, {"Z": SHv, "X": LABz, "F": F, "W": Z0j})
        COHF = lambda F: "A. b e. %s %s = %s" % (BX, RX("D", "S", "T", SHv, ROOT("( %s ` b )" % F)), CX("D", "S", "T", SHv, "<. %s , b >." % LABz))
        # ---------------- Type case
        c4 = Ctx(p, (c2.t, "-. %s" % E0))
        ch4 = [c.H, c2.H, c4.H]
        M4 = lambda lab, st: up(p, lab, st, [c2.H, c4.H])

        def pty(c7):
            ch7 = ch4 + [c7.H]
            yB = c7.get("y e. %s" % BX)
            Wb, chv, pe, idx, fw = kch_at(c7, ch7, "y", yB)
            fw2 = c7.st("eqtrd", [fw, c7.st("iffalsed", [up(p, c4.get("-. %s" % E0), "-. %s" % E0, [c4.H, c7.H])], "%s = %s" % (IFZ(Wb), CY("D", "S", "T", Wb)))], "( %s ` %s ) = %s" % (FI, Wb, CY("D", "S", "T", Wb)))
            inC = c7.st("eleqtrd", [chv, fw2], "%s e. %s" % (CH("y"), CY("D", "S", "T", Wb)))
            return coh_conv(c7, CH("y"), Wb, "y", pe, idx, cy_el(c7, CH("y"), Wb, inC))
        pt = ral_intro(p, c4, "y", "y", BX, PHI, pty)
        Fm = "( a e. %s |-> %s )" % (BX, CH("a"))
        c8 = Ctx(p, (c4.t, "a e. %s" % BX))
        pa_ = rsp_at(p, c8, "y", "a", BX, PHI, up(p, pt, "A. y e. %s %s" % (BX, PHI("y")), [c4.H, c8.H]), c8.get("a e. %s" % BX))
        fa = c8.st("simpld", [pa_], "%s e. %s" % (CH("a"), COv))
        fmf = p.st("fmptd", [fa, p.st("eqid", [], "%s = %s" % (Fm, Fm))], "( %s -> %s : %s --> %s )" % (c4.H, Fm, BX, COv))
        mg = c4.st("syl2anc", [M4(coV, "%s e. _V" % COv), M4(bxV, "%s e. _V" % BX), p.st("elmapg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( %s e. ( %s ^m %s ) <-> %s : %s --> %s ) )" % (COv, BX, Fm, COv, BX, Fm, BX, COv))],
                   "( %s e. ( %s ^m %s ) <-> %s : %s --> %s )" % (Fm, COv, BX, Fm, BX, COv))
        fmM = c4.st("mpbird", [fmf, mg], "%s e. ( %s ^m %s )" % (Fm, COv, BX))

        def pcoh(c9):
            bB = c9.get("b e. %s" % BX)
            fb = c9.st("syl", [bB, p.st("fvmpt", [p.st("!cong", [], "( a = b -> %s = %s )" % (CH("a"), CH("b"))), p.st("eqid", [], "%s = %s" % (Fm, Fm)), p.st("fvex", [], "%s e. _V" % CH("b"))],
                                         "( b e. %s -> ( %s ` b ) = %s )" % (BX, Fm, CH("b")))], "( %s ` b ) = %s" % (Fm, CH("b")))
            pb = rsp_at(p, c9, "y", "b", BX, PHI, up(p, pt, "A. y e. %s %s" % (BX, PHI("y")), [c4.H, c9.H]), bB)
            rb = c9.st("simprd", [pb], "%s = %s" % (RX("D", "S", "T", SHv, ROOT(CH("b"))), CX("D", "S", "T", SHv, "<. %s , b >." % LABz)))
            e = c9.st("syl", [fb, p.st("!cong", [], "( ( %s ` b ) = %s -> %s = %s )" % (Fm, CH("b"), RX("D", "S", "T", SHv, ROOT("( %s ` b )" % Fm)), RX("D", "S", "T", SHv, ROOT(CH("b")))))],
                      "%s = %s" % (RX("D", "S", "T", SHv, ROOT("( %s ` b )" % Fm)), RX("D", "S", "T", SHv, ROOT(CH("b")))))
            return c9.st("eqtrd", [e, rb], "%s = %s" % (RX("D", "S", "T", SHv, ROOT("( %s ` b )" % Fm)), CX("D", "S", "T", SHv, "<. %s , b >." % LABz)))
        cohm = ral_intro(p, c4, "b", "b", BX, lambda b: "%s = %s" % (RX("D", "S", "T", SHv, ROOT("( %s ` %s )" % (Fm, b))), CX("D", "S", "T", SHv, "<. %s , %s >." % (LABz, b))), pcoh)
        cfacts = {"%s e. %s" % (SHv, D2): M4(shvD, "%s e. %s" % (SHv, D2)), "%s e. %s" % (LABz, LB("D", "S", "T", SHv)): M4(lL, "%s e. %s" % (LABz, LB("D", "S", "T", SHv))),
                  "%s = %s" % (PW, SHv): M4(pe0, "%s = %s" % (PW, SHv)), "%s = ( i e. %s |-> ( %s ` i ) )" % (RX("D", "S", "T", SHv, LABz), Qq, Z0j): M4(rxz, "%s = ( i e. %s |-> ( %s ` i ) )" % (RX("D", "S", "T", SHv, LABz), Qq, Z0j))}
        f1 = dict(cfacts)
        f1.update({"%s e. ( %s ^m %s )" % (Fm, COv, BX): fmM, COHF(Fm): cohm})
        km = kasm.apply(p, c4, "kcymk", KCYH(Fm), KCYC(Fm), f1)
        TRm = "( %s LWm LamL y e. %s ( %s ` y ) )" % (LABz, BX, Fm)
        def pfm(c9):
            yB = c9.get("y e. %s" % BX)
            return c9.st("syl", [yB, p.st("fvmpt", [p.st("!cong", [], "( a = y -> %s = %s )" % (CH("a"), CH("y"))), p.st("eqid", [], "%s = %s" % (Fm, Fm)), p.st("fvex", [], "%s e. _V" % CH("y"))],
                                          "( y e. %s -> ( %s ` y ) = %s )" % (BX, Fm, CH("y")))], "( %s ` y ) = %s" % (Fm, CH("y")))
        fmy = ral_intro(p, c4, "y", "y", BX, lambda y: "( %s ` %s ) = %s" % (Fm, y, CH(y)), pfm)
        le = c4.st("syl", [fmy, p.st("lamleq", [], "( A. y e. %s ( %s ` y ) = %s -> LamL y e. %s ( %s ` y ) = LamL y e. %s %s )" % (BX, Fm, CH("y"), BX, Fm, BX, CH("y")))],
                   "LamL y e. %s ( %s ` y ) = LamL y e. %s %s" % (BX, Fm, BX, CH("y")))
        tre = c4.st("oveq2d", [le], "%s = %s" % (TRm, TR))
        trC = c4.st("eqeltrrd", [tre, km], "%s e. %s" % (TR, CYZ))
        fcT = c4.st("eqtrd", [M4(fc1, "( %s ` z ) = %s" % (FCx, IFz)), c4.st("iffalsed", [c4.get("-. %s" % E0)], "%s = %s" % (IFz, TR))], "( %s ` z ) = %s" % (FCx, TR))
        fiT = c4.st("eqtrd", [M4(fiz, "( %s ` %s ) = %s" % (FI, Z0j, IFZ(Z0j))), c4.st("iffalsed", [c4.get("-. %s" % E0)], "%s = %s" % (IFZ(Z0j), CYZ))], "( %s ` %s ) = %s" % (FI, Z0j, CYZ))
        gT = c4.st("eleqtrrd", [c4.st("eqeltrd", [fcT, trC], "( %s ` z ) e. %s" % (FCx, CYZ)), fiT], GOAL)
        # ---------------- Prop case
        c5 = Ctx(p, (c2.t, E0))
        ch5 = [c.H, c2.H, c5.H]
        M5_ = lambda lab, st: up(p, lab, st, [c2.H, c5.H])
        PSI = lambda y: "E. x' e. %s x' e. %s" % (COv, CY("D", "S", "T", tsub(Wy_, {"y": y})))

        def ppy(c7):
            ch7 = ch5 + [c7.H]
            yB = c7.get("y e. %s" % BX)
            Wb, chv, pe, idx, fw = kch_at(c7, ch7, "y", yB)
            CYW = CY("D", "S", "T", Wb)
            IF1 = "if ( %s = (/) , (/) , 1o )" % CYW
            fw2 = c7.st("eqtrd", [fw, c7.st("iftrued", [up(p, c5.get(E0), E0, [c5.H, c7.H])], "%s = %s" % (IFZ(Wb), IF1))], "( %s ` %s ) = %s" % (FI, Wb, IF1))
            inI = c7.st("eleqtrd", [chv, fw2], "%s e. %s" % (CH("y"), IF1))
            n0 = c7.st("syl", [inI, p.st("n0i", [], "( %s e. %s -> -. %s = (/) )" % (CH("y"), IF1, IF1))], "-. %s = (/)" % IF1)
            it = c7.st("a1i", [p.st("iftrue", [], "( %s = (/) -> %s = (/) )" % (CYW, IF1))], "( %s = (/) -> %s = (/) )" % (CYW, IF1))
            nc = c7.st("mtod", [n0, it], "-. %s = (/)" % CYW)
            ex = c7.st("sylib", [nc, p.st("neq0", [], "( -. %s = (/) <-> E. x' x' e. %s )" % (CYW, CYW))], "E. x' x' e. %s" % CYW)
            ss0 = c7.st("a1i", [p.st("ssrab2", [], "%s C_ %s" % (CYW, CO("D", "S", "T", PAR("D", Wb))))], "%s C_ %s" % (CYW, CO("D", "S", "T", PAR("D", Wb))))
            ss = c7.st("sseqtrd", [ss0, c7.st("syl", [pe, p.st("!cong", [], "( %s = %s -> %s = %s )" % (PAR("D", Wb), SHv, CO("D", "S", "T", PAR("D", Wb)), COv))], "%s = %s" % (CO("D", "S", "T", PAR("D", Wb)), COv))],
                           "%s C_ %s" % (CYW, COv))
            im = c7.st("jcad", [c7.st("sseld", [ss], "( x' e. %s -> x' e. %s )" % (CYW, COv)), c7.st("a1i", [p.st("id", [], "( x' e. %s -> x' e. %s )" % (CYW, CYW))], "( x' e. %s -> x' e. %s )" % (CYW, CYW))],
                       "( x' e. %s -> ( x' e. %s /\\ x' e. %s ) )" % (CYW, COv, CYW))
            ex2 = c7.st("mpd", [ex, p.st("eximdv", [im], "( %s -> ( E. x' x' e. %s -> E. x' ( x' e. %s /\\ x' e. %s ) ) )" % (c7.H, CYW, COv, CYW))], "E. x' ( x' e. %s /\\ x' e. %s )" % (COv, CYW))
            return c7.st("sylibr", [ex2, p.st("df-rex", [], "( E. x' e. %s x' e. %s <-> E. x' ( x' e. %s /\\ x' e. %s ) )" % (COv, CYW, COv, CYW))], PSI("y"))
        pp = ral_intro(p, c5, "y", "y", BX, PSI, ppy)
        CYy = CY("D", "S", "T", Wy_)
        CYfy = "( f ` y ) e. %s" % CYy
        AC = "E. f ( f : %s --> %s /\\ A. y e. %s %s )" % (BX, COv, BX, CYfy)
        ac = p.st("ac6sg", [p.st("!cong", [], "( x' = ( f ` y ) -> ( x' e. %s <-> %s ) )" % (CYy, CYfy))], "( %s e. _V -> ( A. y e. %s %s -> %s ) )" % (BX, BX, PSI("y"), AC))
        exf = c5.st("sylc", [M5_(bxV, "%s e. _V" % BX), pp, ac], AC)
        c10 = Ctx(p, (c5.t, AC[len("E. f "):]))
        ch10 = ch5 + [c10.H]
        H10 = c10.get(AC[len("E. f "):])
        ff = c10.st("simpld", [H10], "f : %s --> %s" % (BX, COv))
        fA = c10.st("simprd", [H10], "A. y e. %s %s" % (BX, CYfy))
        mg2 = c10.st("syl2anc", [up(p, coV, "%s e. _V" % COv, [c2.H, c5.H, c10.H]), up(p, bxV, "%s e. _V" % BX, [c2.H, c5.H, c10.H]),
                                 p.st("elmapg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( f e. ( %s ^m %s ) <-> f : %s --> %s ) )" % (COv, BX, COv, BX, BX, COv))], "( f e. ( %s ^m %s ) <-> f : %s --> %s )" % (COv, BX, BX, COv))
        fM = c10.st("mpbird", [ff, mg2], "f e. ( %s ^m %s )" % (COv, BX))

        def pcf(c11):
            ch11 = ch10 + [c11.H]
            bB = c11.get("b e. %s" % BX)
            fb = rsp_at(p, c11, "y", "b", BX, lambda y: "( f ` %s ) e. %s" % (y, CY("D", "S", "T", tsub(Wy_, {"y": y}))), up(p, fA, "A. y e. %s %s" % (BX, CYfy), [c10.H, c11.H]), bB)
            Wb, chv, pe, idx, fw = kch_at(c11, ch11, "b", bB)
            cc_ = coh_conv(c11, "( f ` b )", Wb, "b", pe, idx, cy_el(c11, "( f ` b )", Wb, fb))
            return c11.st("simprd", [cc_], "%s = %s" % (RX("D", "S", "T", SHv, ROOT("( f ` b )")), CX("D", "S", "T", SHv, "<. %s , b >." % LABz)))
        cohf = ral_intro(p, c10, "b", "b", BX, lambda b: "%s = %s" % (RX("D", "S", "T", SHv, ROOT("( f ` %s )" % b)), CX("D", "S", "T", SHv, "<. %s , %s >." % (LABz, b))), pcf)
        f2 = {"%s e. %s" % (SHv, D2): up(p, shvD, "%s e. %s" % (SHv, D2), [c2.H, c5.H, c10.H]), "%s e. %s" % (LABz, LB("D", "S", "T", SHv)): up(p, lL, "%s e. %s" % (LABz, LB("D", "S", "T", SHv)), [c2.H, c5.H, c10.H]),
              "%s = %s" % (PW, SHv): up(p, pe0, "%s = %s" % (PW, SHv), [c2.H, c5.H, c10.H]),
              "%s = ( i e. %s |-> ( %s ` i ) )" % (RX("D", "S", "T", SHv, LABz), Qq, Z0j): up(p, rxz, "%s = ( i e. %s |-> ( %s ` i ) )" % (RX("D", "S", "T", SHv, LABz), Qq, Z0j), [c2.H, c5.H, c10.H]),
              "f e. ( %s ^m %s )" % (COv, BX): fM, COHF("f"): cohf}
        kf = kasm.apply(p, c10, "kcymk", KCYH("f"), KCYC("f"), f2)
        TRf = "( %s LWm LamL y e. %s ( f ` y ) )" % (LABz, BX)
        nz = c10.st("syl", [kf, p.st("n0i", [], "( %s e. %s -> -. %s = (/) )" % (TRf, CYZ, CYZ))], "-. %s = (/)" % CYZ)
        IF0 = "if ( %s = (/) , (/) , 1o )" % CYZ
        fiP = c10.st("eqtrd", [c10.st("eqtrd", [up(p, fiz, "( %s ` %s ) = %s" % (FI, Z0j, IFZ(Z0j)), [c2.H, c5.H, c10.H]), c10.st("iftrued", [up(p, c5.get(E0), E0, [c5.H, c10.H])], "%s = %s" % (IFZ(Z0j), IF0))],
                                                "( %s ` %s ) = %s" % (FI, Z0j, IF0)), c10.st("iffalsed", [nz], "%s = 1o" % IF0)], "( %s ` %s ) = 1o" % (FI, Z0j))
        fcP = c10.st("eqtrd", [up(p, fc1, "( %s ` z ) = %s" % (FCx, IFz), [c2.H, c5.H, c10.H]), c10.st("iftrued", [up(p, c5.get(E0), E0, [c5.H, c10.H])], "%s = (/)" % IFz)], "( %s ` z ) = (/)" % FCx)
        gP0 = c10.st("eleqtrrd", [c10.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), fiP], "(/) e. ( %s ` %s )" % (FI, Z0j))
        gP1 = c10.st("eqeltrd", [fcP, gP0], GOAL)
        gP = c5.st("mpd", [exf, p.st("exlimdv", [p.st("ex", [gP1], "( %s -> ( %s -> %s ) )" % (c5.H, AC[len("E. f "):], GOAL))], "( %s -> ( %s -> %s ) )" % (c5.H, AC, GOAL))], GOAL)
        gg = p.st("pm2.61dan", [gP, gT], "( %s -> %s )" % (c2.H, GOAL))
        return c2.st("eleqtrrd", [gg, kib], "( %s ` z ) e. %s" % (FCx, KIg(Bj, "z", "U")))
    hyp = ral_intro(p, c, "q", "z", XTC, lambda q: "( %s ` %s ) e. %s" % (FCx, q, KIg(Bj, q, "U")), pz)
    KCB = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> ( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. ) e. %s )" % (
        KPS(e, PF), KXT(e, PF, "S", r, "U"), FCx, KIg(BDy(e, PF), "q", "U"), e, PF, FCx, r, KIg(e, r, "U"))
    k = p.st("kcutyp", [], "( %s e. _om -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (PF, D1, D3, FCx, FD, D2, KCB("e", "r")))
    allr = c.st("sylc", [nPF, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), fcD], "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FCx, FD)), k],
                "A. e e. KEx A. r e. %s %s" % (D2, KCB("e", "r")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (CJ, KCB("e", "r"), KCB(CJ, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, KCB(CJ, "r"), KCB(CJ, R0)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (CJ, R0, D2, D2, KCB("e", "r"), KCB(CJ, R0)))
    b = c.st("sylc", [c.st("jca", [cK, r0], "( %s e. KEx /\\ %s e. %s )" % (CJ, R0, D2)), allr, r2s], KCB(CJ, R0))
    cn = c.st("mpd", [c.st("jca", [kpc, hyp], "( %s /\\ A. q e. %s ( %s ` q ) e. %s )" % (KPS(CJ, PF), XTC, FCx, KIg(Bj, "q", "U"))), b], "%s e. %s" % (CUx, KIg(CJ, R0, "U")))
    c.st("eqeltrd", [vS, cn], KVCB_C)
    p.done()



if __name__ == "__main__":
    gen_kblsh()
    gen_kchcb()
    gen_kvcbtyp()
    open("k28p.msrc", "w").write("\n".join(kh.L) + "\n")
