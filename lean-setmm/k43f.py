#!/usr/bin/env python3
"""Step 4c, M4 (k43, sixth part), ported from k28p: blanking the recursive
positions among the first ` K ` fields of a shifted valuation ( kmblsh ), and
the children of the tree built by constructor ` J ` of a mutual block
( kmchcb ): the recursive field at a branch applied to the branch's values
lies in the body of the value of the field's target former ` TGk ( K ) ` at
the valuation of the field's codomain arguments, which has the
constructor's parameters and the root ` <. TGk ( K ) , idx >. ` the branch
asks.  The target's facts come from the block-level hypotheses
( ` target_facts ` ).  Writes k43f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k15d import KIg, LL
from k24a import KXT, SH, KSB, NY, KCU
from k24h import KSP_H, CONC as KSP_C
from k24m import KXTFLD_H, KXTFLD_C
from k24n import xtsh2
from k16d import kparxt2_inst
from k28k import xtshr
from k40a import mpr, DM, MUT as UT, MLB as LB, MRP as RP, MVQ as VQ, MBR as BR, MVY as VY, MCX as CX, MCHV as CHV, MZR as ZR, MFI, MPAR
from k40b import UTD3, FORM
from k40c import G3, G3R, INNER, g3_at
from k40f import KLAB_H, KLAB_C, SHv, SHw, PF, KVYXT_H, KVYXT_C
from k42h import SPKb, TYKb, GK, BK, dmK, NYK, AGR, NMP, LABz, ZRz, K1, SPK, BRY, CLA, UIV, NI, TGF, TGk, Ak, Qk, NNk, target_facts
from k42l import HBRp, kawext
from k42d import HB1p, HCODp, TYKp
from k42c import KCHILD_H, KCHILD_C, Wq, CXB as CXBc, BB as BBc, BL, RB
from karith import Arith

Dq = mpr("D")
Pp, Mm, Co, fo, NMS = Dq["P"], Dq["M"], Dq["C"], Dq["f"], Dq["NMS"]
TG1 = TGk(K1)
Aa, Qq, NN = Ak(K1), Qk(K1), NNk(K1)
FI = MFI("D", "S", "T", TG1)


def PAR(D, z):
    return MPAR(D, z, TG1)


PRy = "<. %s , y >." % LABz
VYy = VY("D", "S", "T", SHv, PRy)
CHVy = CHV("D", "J", "S", "T", "z", "y")
CXy = CX("D", "S", "T", SHv, PRy)


CJ, fJ = Co("J"), fo("J")


RPJ = RP("D", "J")


BJ = "( ( KBd ` %s ) ` %s )" % (CJ, Pp)


UTt = UT("D", "T")


SHg = lambda Z, K, b="n": "( %s e. _om |-> ( %s ` ( %s +o %s ) ) )" % (b, Z, KSB(fJ, K), b)


ZRg = lambda Z, b="n": "( %s e. _om |-> if ( ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s ) , (/) , ( %s ` %s ) ) )" % (b, b, fJ, fJ, b, RPJ, Z, b)


KBLSH_C = "( ( %s e. _om /\\ K e. %s ) -> %s = %s )" % (fJ, fJ, BL(SHg("Z", "K"), "K"), SH(ZRg("Z"), KSB(fJ, "K")))


def gen_kmblsh():
    p = P("kmblsh", "Blanking the recursive positions among the first ` K ` fields of a valuation shifted past the later fields is shifting "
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


SHn = "( n e. _om |-> ( z ` ( %s +o n ) ) )" % fJ


SBK1 = KSB(fJ, K1)


SHkn = SHg("z", K1)


ZRn = ZRg("z")


LABn = "<. J , ( %s KTu %s ) >." % (ZRn, fJ)


N1 = NYK(K1)


XTU = KXT(dmK(K1), N1, "S", SHkn, "U")


IOn = "( iota_ m e. %s ( 2nd ` y ) = ( m KTu %s ) )" % (XTU, N1)


Wn = tsub(Wq, {"V": IOn, "K": K1})


SZn = {"Z": SHn}


HBRn, HB1n, HCODn, TYKn = tinst(HBRp, SZn), tinst(HB1p, SZn), tinst(HCODp, SZn), tinst(TYKp, SZn)


KCHCB_H = (KLAB_H, ((G3R, "%s e. _om" % Mm, CLA), (UIV, ("Y e. ~P _om", AGR, NI)), (NMP, FORM, TGF)), ((HBRn, HB1n, HCODn), (SPK, TYKn), BRY))


KCHCB_C = "( ( %s e. %s /\\ %s e. ( %s ` %s ) /\\ %s e. %s ) /\\ ( %s = %s /\\ <. %s , ( i e. %s |-> ( %s ` i ) ) >. = %s ) )" % (Wn, KXT(Aa, NN, "S", R0, "T"), CHVy, FI, Wn, Wn, D2, PAR("D", Wn), SHv, TG1, Qq, Wn, CXy)


CHMAP = {"Z": SHn, "X": LABn, "K": K1, "H": SHkn, "V": IOn}


def gen_kmchcb():
    p = P("kmchcb", "The children of the tree built by a constructor: the recursive field at a branch applied to the branch's values lies in "
          "the former's body at the valuation of the field's codomain arguments, which has the constructor's parameters and the index "
          "values the branch asks.")
    c = Ctx(p, KCHCB_H)
    g = c.get
    sS, sT, sU = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3)
    sD, jM, ut = g("D e. _V"), g("J e. %s" % Mm), g(UTD3)
    sP = g("%s e. _om" % Pp)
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
    lab = kasm.apply(p, c, "kmlabcb", KLAB_H, KLAB_C, {})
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
    bim = kasm.apply(p, c, "kmbrim", (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), "%s e. %s" % (SHn, D2), "%s e. %s" % (LABn, LB("D", "S", "T", SHn))), BIM,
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
    RAB = "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ %s ) ) = 1o }" % (fJ, dmK("k"), NMS)
    rpv = c.st("syl2anc", [sD, jV, p.st("kmrpval", [], "( ( D e. _V /\\ J e. _V ) -> %s = %s )" % (RPJ, RAB))], "%s = %s" % (RPJ, RAB))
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
    blq = c.st("syl2anc", [fO, kF, p.st("kmblsh", [], "( ( %s e. _om /\\ %s e. %s ) -> %s = %s )" % (fJ, K1, fJ, BL(SHkn, K1), SH(ZRn, SBK1)))], "%s = %s" % (BL(SHkn, K1), SH(ZRn, SBK1)))
    # the branch's tuple at U ( HBR ) and the reached valuation with it ( kxtio )
    ONE = "( h e. ( LW ^m _om ) |-> 1o )"
    from k42l import HBRb, XTh as XTh28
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
    from k42d import XTh, XTy, RBy, KIAk
    XThn = lambda k: tinst(XTh(k, "U"), SZn)
    def at3(lab, body):
        a1 = rsp_at(p, c, "k", K1, RPJ, lambda k: "A. h e. %s A. y' e. %s %s" % (XThn(k), XTy(k, "h"), body(k, "h", "y'")), lab, kR)
        a2 = rsp_at(p, c, "h", SHkn, XThn(K1), lambda h: "A. y' e. %s %s" % (XTy(K1, h), body(K1, h, "y'")), a1, hX)
        return rsp_at(p, c, "y'", IOn, XTy(K1, SHkn), lambda y_: body(K1, SHkn, y_), a2, ioX)
    assert XTy(K1, SHkn) == XTU
    hb1K = at3(hb1, lambda k, h, y_: "%s e. %s" % (RBy(k, y_, h), KXT(dmK(k), NYK(k), "S", BL(h, k), UTt)))
    hcK = at3(hcod, lambda k, h, y_: "A. x e. %s %s = %s" % (Qk(k), KIAk(k, "x", y_, "T"), KIAk(k, "x", RBy(k, y_, h), UTt)))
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
    tf = target_facts(p, c, K1, kR)
    facts.update(tf)
    miss = kasm.missing(c, CHH, facts)
    assert not miss, [m_[:200] for m_ in miss]
    kc = kasm.apply(p, c, "kmchild", CHH, CHC, facts)
    BBn, CXBn = tinst(BBc, CHMAP), tinst(CXBc, CHMAP)
    from k42c import BRX as BRXc, IXV as IXVc
    W2 = "( %s e. %s /\\ %s = ( %s ` %s ) )" % (Wn, KXT(Aa, NN, "S", R0, "T"), KIg(BK(K1), IOn, "U"), FI, Wn)
    W3 = "( %s = %s /\\ <. %s , ( i e. %s |-> ( %s ` i ) ) >. = %s /\\ %s )" % (PAR("D", Wn), SHn, TG1, Qq, Wn, CXBn, tinst(IXVc, CHMAP))
    assert CHC == "( %s e. %s /\\ %s /\\ %s )" % (BBn, tinst(BRXc, CHMAP), W2, W3), CHC[:300]
    w2, w3 = c.st("simp2d", [kc], W2), c.st("simp3d", [kc], W3)
    wX, bfi = c.st("simpld", [w2], "%s e. %s" % (Wn, KXT(Aa, NN, "S", R0, "T"))), c.st("simprd", [w2], "%s = ( %s ` %s )" % (KIg(BK(K1), IOn, "U"), FI, Wn))
    par, cxb = c.st("simp1d", [w3], "%s = %s" % (PAR("D", Wn), SHn)), c.st("simp2d", [w3], "<. %s , ( i e. %s |-> ( %s ` i ) ) >. = %s" % (TG1, Qq, Wn, CXBn))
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
    vy = kasm.apply(p, c, "kmvyxt", tinst(KVYXT_H, m2), VYC, {"%s e. %s" % (SHn, D2): shnD, "%s e. %s" % (LABn, LB("D", "S", "T", SHn)): lLn, BRYn: yBn})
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
    zrD0 = c.st("syl", [zD, p.st("kmzrd2", [], "( z e. %s -> %s e. %s )" % (D2, ZRz, D2))], "%s e. %s" % (ZRz, D2))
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
    cxv = c.st("eqtr4d", [c.st("eqtrd", [cxb, cxa], "<. %s , ( i e. %s |-> ( %s ` i ) ) >. = %s" % (TG1, Qq, Wn, CXn)), c.st("eqtrd", [cx1, cx2], "%s = %s" % (CXy, CXn))],
               "<. %s , ( i e. %s |-> ( %s ` i ) ) >. = %s" % (TG1, Qq, Wn, CXy))
    nNN = c.st("syl2anc", [sP, tf["%s e. _om" % Qq], p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    wD = c.st("simpld", [xtsh2(p, c, Aa, tf["%s e. KEx" % Aa], R0, r0, NN, nNN, tf[KPS(Aa, NN)], "T", sT, Wn, wX)], "%s e. %s" % (Wn, D2))
    c.st("jca", [c.st("3jca", [wX, chf, wD], "( %s e. %s /\\ %s e. ( %s ` %s ) /\\ %s e. %s )" % (Wn, KXT(Aa, NN, "S", R0, "T"), CHVy, FI, Wn, Wn, D2)),
                 c.st("jca", [parv, cxv], "( %s = %s /\\ <. %s , ( i e. %s |-> ( %s ` i ) ) >. = %s )" % (PAR("D", Wn), SHv, TG1, Qq, Wn, CXy))], KCHCB_C)
    p.done()


assert ZRg("z", "v") == ZR("D", "J", "z")
assert LABz == "<. J , ( %s KTu %s ) >." % (ZRz, fJ)


if __name__ == "__main__":
    gen_kmblsh()
    gen_kmchcb()
    open("k43f.msrc", "w").write("\n".join(kh.L) + "\n")
