#!/usr/bin/env python3
"""Step 4b (k28, fourteenth part): ` kvrbcoh ` , the step of the recursor's
value at a coherent tree, with the field valuation ` W ` of ` kvrbmin `
the iota ` FVS ` of the definition: the children are trees in ` LW ` and
coherent ( ` kcoinv ` ), their values lie in the motive ( the relation of
the recursion at a coherent tree), ` FVS ` is reached through the minor
premise's field binders from the valuation ` YJ ( J ) ` before it and
reindexes to the fields' valuation ` ZL ` ( ` kfvs ` , with ` kzlxt ` carried
over the level instantiation, ` kbdinsl ` , ` kdminsl ` , ` kxtinsl ` , and the
base shifted past the minor premises and the motive, ` ksbinvg ` ), and its
entry after the fields and the first ` J ` minor premises is the motive.
The recursor's values before the major premise are a class ` H ` (the
minor premises, the motive, the parameters) whose part after the motive is
the parameters' valuation ` Z ` .  Writes k28n.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, KPS, KI, up
from k13c import ral_intro, rsp_at
from k16a import BD, INSL, LIFT
from k16b import USp, KLO, Ks, Lj, Cp, kmn_hyp, kmn_out
from k24a import KXT, LB, BR, CO, WT, RX, ROOT
from k24b import Aa, Pp, Qq, Mm, NN, G3, G3R, g3_at, KBR_H
from k24c import WTH
from k24p import SPJ, SRXa, Bj
from k16a import SPA
import k28c
from k28c import fJ, CJ, BJ, PF, HA, HN
from k28d import KZL_CTX, ZLn, XTh, CLn, HF, HZ2, HSM, INV
import k28d
from k28b import KCOINV_H, KCOINV_C
from k28e import KFVS_H, KFVS_C, MAPl
from k28k import fd2, xtshr, SGEQ, HG, W1, W1b, W2, MOTVg
from k28l import HBRp, FETA
from k28m import KVM_H, KVM_C, UK, LJ, MNR
from k28a import vrbg, trep
from karith import Arith

MINh = lambda j: "( H ` ( KSb ` <. %s , suc %s >. ) )" % (Mm, j)
KSJ = "( KSb ` <. %s , suc J >. )" % Mm
YJb = lambda v: "( H ` ( suc %s +o %s ) )" % (KSJ, v)
YJh = lambda j: "( y0 e. _om |-> ( H ` ( suc ( KSb ` <. %s , suc %s >. ) +o y0 ) ) )" % (Mm, j)
MOh = "( H ` %s )" % Mm
GV = vrbg("D", "s", "T", "U", None, MOh, MINh, YJh, SGo="S", PZo="Z", lab="X", ch="F", vl="G", Jo="J")
TREES, COH, MREL, MOTV, FVS, VAL = GV["TREES"], GV["COH"], GV["MREL"], GV["MOTV"], GV["FVS"], GV["VAL"]
assert GV["ZL"] == ZLn(fJ) and COH == CO("D", "S", "T", "Z") and TREES == WT("D", "S", "T", "Z")
BRX = k28d.BRX
FPI = "F e. PiL y e. %s %s" % (BRX, TREES)
GPI = "G e. PiL i e. %s ( %s \" { ( F \" { i } ) } )" % (BRX, MREL)
COHX = "( X LWm F ) e. %s" % COH
HZH = "A. n e. _om ( H ` ( suc %s +o n ) ) = ( Z ` n )" % Mm
MJh = "%s e. %s" % (MINh("J"), KI(MNR, "<. s , <. %s , U >. >." % YJh("J")))
KVC_H = (((HA, HN), (HZ2[0], HZ2[1]), HSM), (("s e. %s" % D1, SGEQ), ("H e. %s" % D2, HZH), (FPI, GPI, COHX)),
         ((HBRp, MJh), ("%s e. _om" % Ks("J"), UK), (SPJ, SRXa)))
KVC_C = "%s e. %s" % (VAL, MOTV("( X LWm F )"))
MVW = {"M": MINh("J"), "V": YJh("J"), "W": FVS, "O": MOh}
assert tinst(KVM_C, MVW) == KVC_C
EE = BD(Cp("J"), Pp)
assert Lj("J") == LIFT(EE, "suc J", "(/)") == LJ
RSH = "( w e. _om |-> ( %s ` ( suc J +o w ) ) )" % YJh("J")
ZLF = ZLn(fJ)
FVM = {"S": "s", "R": YJh("J"), "E": EE, "N": fJ, "L": "suc J", "W": ZLF}
PRh = GV["PR"]
KAWO = lambda w: "( KAw ` <. %s , <. %s , ( l' e. _om |-> ( %s ` l' ) ) >. >. )" % (MOh, Qq, RX("D", "S", "T", "Z", ROOT(w)))
assert MOTV("w'") == "( %s \" { if ( %s , (/) , w' ) } )" % (KAWO("w'"), PRh)
assert BJ == BD(CJ, Pp)


def gen_kvrbcoh():
    p = P("kvrbcoh", "The value of the recursor's step at a coherent tree (the minor premise of "
          "the label's constructor applied to the fields' valuation ` FVS ` and the induction "
          "hypotheses' values) lies in the motive at that tree.")
    c = Ctx(p, KVC_H)
    g = c.get
    sS, sT, sU, sD, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm)
    g3, mO, sP, sQ, sZ = g(G3), g("%s e. _om" % Mm), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("Z e. %s" % D2)
    cK, kpc, xL = g("%s e. KEx" % CJ), g(KPS(CJ, PF)), g("X e. %s" % LB("D", "S", "T", "Z"))
    ss, sgeq, sH, hzh, fpi, gpi, cohx = g("s e. %s" % D1), g(SGEQ), g("H e. %s" % D2), g(HZH), g(FPI), g(GPI), g(COHX)
    spj = g(SPJ)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    sJ = c.st("syl2anc", [jM, mO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    trl = c.st("a1i", [p.st("lwtr", [], "Tr LW")], "Tr LW")

    def in_lw(cc, ch, x, xl, A, al):
        """( cc.H -> x e. LW ) from x e. A and A e. LW"""
        TR = "( ( %s e. %s /\\ %s e. LW ) -> %s e. LW )" % (x, A, A, x)
        tr = cc.st("syl", [up(p, trl, "Tr LW", ch), p.st("trel", [], "( Tr LW -> %s )" % TR)], TR)
        return cc.st("mpd", [cc.st("jca", [xl, al], "( %s e. %s /\\ %s e. LW )" % (x, A, A)), tr], "%s e. LW" % x)

    # trees and branch sets in LW
    wtl = kasm.apply(p, c, "kwtlw", WTH, "%s e. LW" % TREES, {})
    brl = kasm.apply(p, c, "kbrlw", KBR_H, "%s e. LW" % BRX, {})

    # F e. LW and the eta rule
    PFz = "PiL t e. %s %s" % (BRX, TREES)
    fz = c.st("eleqtrd", [fpi, c.st("a1i", [p.st("kupilcbv", [p.st("!cong", [], "( y = t -> %s = %s )" % (TREES, TREES))], "PiL y e. %s %s = %s" % (BRX, TREES, PFz))],
                                    "PiL y e. %s %s = %s" % (BRX, TREES, PFz))], "F e. %s" % PFz)
    def child(cb, ch, b, bl):
        """( cb.H -> ( F " { b } ) e. TREES )"""
        return cb.st("syl2anc", [up(p, fz, "F e. %s" % PFz, ch), bl, p.st("pilapp", [p.st("!cong", [], "( t = %s -> %s = %s )" % (b, TREES, TREES))],
                                                                       "( ( F e. %s /\\ %s e. %s ) -> ( F \" { %s } ) e. %s )" % (PFz, b, BRX, b, TREES))], "( F \" { %s } ) e. %s" % (b, TREES))
    eta = c.st("syl", [fz, p.st("pileta", [], "( F e. %s -> %s )" % (PFz, FETA))], FETA)
    assert FETA == "LamL y e. %s ( F \" { y } ) = F" % BRX

    def pf(cy):
        ch = [c.H, cy.H]
        yl = cy.get("z e. %s" % BRX)
        return in_lw(cy, ch, "( F \" { z } )", child(cy, ch, "z", yl), TREES, up(p, wtl, "%s e. LW" % TREES, ch))
    fal = ral_intro(p, c, "y", "z", BRX, lambda y: "( F \" { %s } ) e. LW" % y, pf)
    LF = "LamL y e. %s ( F \" { y } )" % BRX
    kul = c.st("syl2anc", [brl, fal, p.st("kulaml", [], "( ( %s e. LW /\\ A. y e. %s ( F \" { y } ) e. LW ) -> %s e. LW )" % (BRX, BRX, LF))], "%s e. LW" % LF)
    fL = c.st("eqeltrrd", [eta, kul], "F e. LW")
    # coherence of the children (kcoinv)
    xV = c.st("elexd", [xL], "X e. _V")
    fV = c.st("elexd", [fL], "F e. _V")
    hf = kasm.apply(p, c, "kcoinv", tinst(KCOINV_H, {"H": "F"}), tinst(KCOINV_C, {"H": "F"}), {"X e. _V": xV, "F e. _V": fV})
    assert tinst(KCOINV_C, {"H": "F"}) == HF
    # the children's values lie in the motive
    MOTh = lambda w: tinst(MOTVg(w), {"O": MOh})
    assert MOTh("( F \" { b } )") == MOTV("( F \" { b } )")
    IFB = lambda w: "if ( %s e. %s , %s , LW )" % (w, COH, MOTV(w))
    assert MREL == "LamL w' e. %s %s" % (TREES, IFB("w'"))

    def pg(cb):
        ch = [c.H, cb.H]
        bl = cb.get("d e. %s" % BRX)
        FB = "( F \" { d } )"
        gb = cb.st("syl2anc", [up(p, gpi, GPI, ch), bl, p.st("pilapp", [p.st("!cong", [], "( i = d -> ( %s \" { ( F \" { i } ) } ) = ( %s \" { %s } ) )" % (MREL, MREL, FB))],
                                                                "( ( %s /\\ d e. %s ) -> ( G \" { d } ) e. ( %s \" { %s } ) )" % (GPI, BRX, MREL, FB))],
                   "( G \" { d } ) e. ( %s \" { %s } )" % (MREL, FB))
        fb = child(cb, ch, "d", bl)
        lb = cb.st("syl", [fb, p.st("lamlbeta", [p.st("!cong", [], "( w' = %s -> %s = %s )" % (FB, IFB("w'"), IFB(FB)))], "( %s e. %s -> ( %s \" { %s } ) = %s )" % (FB, TREES, MREL, FB, IFB(FB)))],
                   "( %s \" { %s } ) = %s" % (MREL, FB, IFB(FB)))
        inv = rsp_at(p, cb, "b", "d", BRX, lambda b: INV("X", "F", b), up(p, hf, HF, ch), bl)
        cb_ = cb.st("simpld", [inv], "%s e. %s" % (FB, COH))
        it = cb.st("iftrued", [cb_], "%s = %s" % (IFB(FB), MOTV(FB)))
        return cb.st("eleqtrd", [gb, cb.st("eqtrd", [lb, it], "( %s \" { %s } ) = %s" % (MREL, FB, MOTV(FB)))], "( G \" { d } ) e. %s" % MOTV(FB))
    HGh = tinst(HG, {"O": MOh})
    hg = ral_intro(p, c, "b", "d", BRX, lambda b: "( G \" { %s } ) e. %s" % (b, MOTV("( F \" { %s } )" % b)), pg)
    assert HGh == "A. b e. %s ( G \" { b } ) e. %s" % (BRX, MOTV("( F \" { b } )"))
    # G e. LW
    GB = lambda i: "( %s \" { ( F \" { %s } ) } )" % (MREL, i)
    geta = c.st("syl", [gpi, p.st("pileta", [], "( %s -> LamL y e. %s ( G \" { y } ) = G )" % (GPI, BRX))], "LamL y e. %s ( G \" { y } ) = G" % BRX)
    oL = c.st("syl", [sH, p.st("kfvlw", [], "( H e. %s -> %s e. LW )" % (D2, MOh))], "%s e. LW" % MOh)

    def pgl(cy):
        ch = [c.H, cy.H]
        yl = cy.get("z e. %s" % BRX)
        FY = "( F \" { z } )"
        gy = rsp_at(p, cy, "b", "z", BRX, lambda b: "( G \" { %s } ) e. %s" % (b, MOTV("( F \" { %s } )" % b)), up(p, hg, HGh, ch), yl)
        RF = "( l' e. _om |-> ( %s ` l' ) )" % RX("D", "S", "T", "Z", ROOT(FY))
        rV = cy.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % RF)], "%s e. _V" % RF)
        aw = cy.st("syl3anc", [up(p, sQ, "%s e. _om" % Qq, ch), up(p, oL, "%s e. LW" % MOh, ch), rV,
                               p.st("kawlw2", [], "( ( %s e. _om /\\ %s e. LW /\\ %s e. _V ) -> %s e. LW )" % (Qq, MOh, RF, KAWO(FY)))], "%s e. LW" % KAWO(FY))
        im = cy.st("syl", [aw, p.st("kimalw", [], "( %s e. LW -> %s e. LW )" % (KAWO(FY), MOTV(FY)))], "%s e. LW" % MOTV(FY))
        return in_lw(cy, ch, "( G \" { z } )", gy, MOTV(FY), im)
    gal = ral_intro(p, c, "y", "z", BRX, lambda y: "( G \" { %s } ) e. LW" % y, pgl)
    LG = "LamL y e. %s ( G \" { y } )" % BRX
    gul = c.st("syl2anc", [brl, gal, p.st("kulaml", [], "( ( %s e. LW /\\ A. y e. %s ( G \" { y } ) e. LW ) -> %s e. LW )" % (BRX, BRX, LG))], "%s e. LW" % LG)
    gL = c.st("eqeltrrd", [geta, gul], "G e. LW")
    # the valuation before the minor premise
    KSR = "( KSb ` <. %s , suc %s >. ) = J" % (Mm, KSJ)
    sK_ = c.st("syl2anc", [mO, jM, p.st("ksbreg", [], "( ( %s e. _om /\\ J e. %s ) -> ( %s e. %s /\\ %s ) )" % (Mm, Mm, KSJ, Mm, KSR))],
               "( %s e. %s /\\ %s )" % (KSJ, Mm, KSR))
    kM = c.st("simpld", [sK_], "%s e. %s" % (KSJ, Mm))
    kO = c.st("syl2anc", [kM, mO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KSJ, Mm, Mm, KSJ))], "%s e. _om" % KSJ)
    inv = c.st("syl2anc", [mO, jM, p.st("ksbinvg", [], "( ( %s e. _om /\\ J e. %s ) -> ( suc J +o %s ) = %s )" % (Mm, Mm, KSJ, Mm))], "( suc J +o %s ) = %s" % (KSJ, Mm))

    def yb_lw(cv):
        ch = [c.H, cv.H]
        return cv.st("syl", [up(p, sH, "H e. %s" % D2, ch), p.st("kfvlw", [], "( H e. %s -> %s e. LW )" % (D2, YJb("l")))], "%s e. LW" % YJb("l"))
    vDl = fd2(p, c, "l", YJb("l"), yb_lw)
    cby = p.st("cbvmptv", [p.st("!cong", [], "( l = y0 -> %s = %s )" % (YJb("l"), YJb("y0")))], "( l e. _om |-> %s ) = %s" % (YJb("l"), YJh("J")))
    vD = c.st("eqeltrrd", [c.st("a1i", [cby], "( l e. _om |-> %s ) = %s" % (YJb("l"), YJh("J"))), vDl], "%s e. %s" % (YJh("J"), D2))

    def yj_at(cc, ch, x, xl):
        """( cc.H -> ( YJh ` x ) = ( H ` ( suc KSJ +o x ) ) )"""
        return cc.st("syl", [xl, p.st("fvmpt", [p.st("!cong", [], "( y0 = %s -> %s = %s )" % (x, YJb("y0"), YJb(x))), p.st("eqid", [], "%s = %s" % (YJh("J"), YJh("J"))), p.st("fvex", [], "%s e. _V" % YJb(x))],
                                              "( %s e. _om -> ( %s ` %s ) = %s )" % (x, YJh("J"), x, YJb(x)))], "( %s ` %s ) = %s" % (YJh("J"), x, YJb(x)))
    # the shifted base is Z
    cn = Ctx(p, (c.t, "l e. _om"))
    chn = [c.H, cn.H]
    nl = cn.get("l e. _om")
    An = Arith(p, cn, {KSJ: up(p, kO, "%s e. _om" % KSJ, chn), "J": up(p, sJ, "J e. _om", chn), "l": nl})
    jn = An.mem("( suc J +o l )")
    a1 = yj_at(cn, chn, "( suc J +o l )", jn)
    ar = An.eq("( suc %s +o ( suc J +o l ) )" % KSJ, "( suc ( suc J +o %s ) +o l )" % KSJ)
    ar2 = cn.st("eqtrd", [ar, cn.st("oveq1d", [cn.st("suceqd", [up(p, inv, "( suc J +o %s ) = %s" % (KSJ, Mm), chn)], "suc ( suc J +o %s ) = suc %s" % (KSJ, Mm))],
                                    "( suc ( suc J +o %s ) +o l ) = ( suc %s +o l )" % (KSJ, Mm))], "( suc %s +o ( suc J +o l ) ) = ( suc %s +o l )" % (KSJ, Mm))
    hz = rsp_at(p, cn, "n", "l", "_om", lambda v: "( H ` ( suc %s +o %s ) ) = ( Z ` %s )" % (Mm, v, v), up(p, hzh, HZH, chn), nl)
    pt = cn.st("eqtrd", [cn.st("eqtrd", [a1, cn.st("fveq2d", [ar2], "%s = ( H ` ( suc %s +o l ) )" % (YJb("( suc J +o l )"), Mm))], "( %s ` ( suc J +o l ) ) = ( H ` ( suc %s +o l ) )" % (YJh("J"), Mm)), hz],
                     "( %s ` ( suc J +o l ) ) = ( Z ` l )" % YJh("J"))
    RSn = "( l e. _om |-> ( %s ` ( suc J +o l ) ) )" % YJh("J")
    ZS = "( l e. _om |-> ( Z ` l ) )"
    m1 = p.st("mpteq2dva", [pt], "( %s -> %s = %s )" % (c.H, RSn, ZS))
    cbr = p.st("cbvmptv", [p.st("!cong", [], "( l = w -> ( %s ` ( suc J +o l ) ) = ( %s ` ( suc J +o w ) ) )" % (YJh("J"), YJh("J")))], "%s = %s" % (RSn, RSH))
    fnZ = c.st("syl", [c.st("syl", [sZ, p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW"), p.st("ffn", [], "( Z : _om --> LW -> Z Fn _om )")], "Z Fn _om")
    zs = c.st("sylib", [fnZ, p.st("dffn5", [], "( Z Fn _om <-> Z = %s )" % ZS)], "Z = %s" % ZS)
    rshz = c.st("eqtr4d", [c.st("eqtr3d", [c.st("a1i", [cbr], "%s = %s" % (RSn, RSH)), m1], "%s = %s" % (RSH, ZS)), zs], "%s = Z" % RSH)
    rD = c.st("eqeltrd", [rshz, sZ], "%s e. %s" % (RSH, D2))
    # the minor premise's field binders: E = BD ( Cp ( J ) , P ) = INSL ( BJ , USp )
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    pPF = c.st("syl2anc", [sP, fO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, PF))], "%s C_ %s" % (Pp, PF))
    kpP = c.st("mpd", [kpc, c.st("syl", [pPF, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, PF, KPS(CJ, PF), KPS(CJ, Pp)))], "( %s -> %s )" % (KPS(CJ, PF), KPS(CJ, Pp)))], KPS(CJ, Pp))
    IB = INSL(BJ, USp)
    ebd = c.st("syl2anc", [c.st("3jca", [cK, sP, kpP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, Pp, KPS(CJ, Pp))), us,
                           p.st("kbdinsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s = %s )" % (CJ, Pp, KPS(CJ, Pp), USp, KLO, EE, IB))], "%s = %s" % (EE, IB))
    DMI = "( %s e. KEx /\\ %s /\\ ( A. k e. %s ( 1st ` ( 2nd ` ( ( KBd ` %s ) ` k ) ) ) = %s /\\ %s = %s ) )" % (
        IB, KPS(IB, fJ), fJ, IB, INSL("( 1st ` ( 2nd ` ( ( KBd ` %s ) ` k ) ) )" % BJ, USp), BD(IB, fJ), INSL(BD(BJ, fJ), USp))
    dmi = c.st("syl2anc", [c.st("3jca", [bK, fO, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BJ, fJ, KPS(BJ, fJ))), us,
                           p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (BJ, fJ, KPS(BJ, fJ), USp, KLO, DMI))], DMI)
    eK = c.st("eqeltrd", [ebd, c.st("simp1d", [dmi], "%s e. KEx" % IB)], "%s e. KEx" % EE)
    kpE = c.st("mpbird", [c.st("simp2d", [dmi], KPS(IB, fJ)), c.st("syl", [ebd, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (EE, IB, KPS(EE, fJ), KPS(IB, fJ)))], "( %s <-> %s )" % (KPS(EE, fJ), KPS(IB, fJ)))], KPS(EE, fJ))
    # ZL is reached through E from the shifted base
    zx = kasm.apply(p, c, "kzlxt", KZL_CTX, CLn(fJ), {"F e. LW": fL, HF: hf})
    zlX = c.st("simpld", [zx], "%s e. %s" % (ZLF, XTh(fJ, "U")))
    SGG = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp
    XI = "( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s )" % (D1, RSH, D2, D3, BJ, fJ, KPS(BJ, fJ), USp, KLO)
    xi = c.st("syl", [c.st("3jca", [c.st("3jca", [ss, rD, sU], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, RSH, D2, D3)), c.st("3jca", [bK, fO, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BJ, fJ, KPS(BJ, fJ))), us], XI),
                      p.st("kxtinsl", [], "( %s -> %s = %s )" % (XI, KXT(IB, fJ, "s", RSH, "U"), KXT(BJ, fJ, SGG, RSH, "U")))], "%s = %s" % (KXT(IB, fJ, "s", RSH, "U"), KXT(BJ, fJ, SGG, RSH, "U")))
    assert SGEQ == "%s = S" % SGG
    x1_ = c.st("syl", [ebd, p.st("!cong", [], "( %s = %s -> %s = %s )" % (EE, IB, KXT(EE, fJ, "s", RSH, "U"), KXT(IB, fJ, "s", RSH, "U")))], "%s = %s" % (KXT(EE, fJ, "s", RSH, "U"), KXT(IB, fJ, "s", RSH, "U")))
    x3 = c.st("syl", [sgeq, p.st("!cong", [], "( %s = S -> %s = %s )" % (SGG, KXT(BJ, fJ, SGG, RSH, "U"), KXT(BJ, fJ, "S", RSH, "U")))], "%s = %s" % (KXT(BJ, fJ, SGG, RSH, "U"), KXT(BJ, fJ, "S", RSH, "U")))
    x4 = c.st("syl", [rshz, p.st("!cong", [], "( %s = Z -> %s = %s )" % (RSH, KXT(BJ, fJ, "S", RSH, "U"), XTh(fJ, "U")))], "%s = %s" % (KXT(BJ, fJ, "S", RSH, "U"), XTh(fJ, "U")))
    xall = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [x1_, xi], "%s = %s" % (KXT(EE, fJ, "s", RSH, "U"), KXT(BJ, fJ, SGG, RSH, "U"))), x3], "%s = %s" % (KXT(EE, fJ, "s", RSH, "U"), KXT(BJ, fJ, "S", RSH, "U"))), x4],
                "%s = %s" % (KXT(EE, fJ, "s", RSH, "U"), XTh(fJ, "U")))
    zlE = c.st("eleqtrrd", [zlX, xall], "%s e. %s" % (ZLF, KXT(EE, fJ, "s", RSH, "U")))
    # FVS (kfvs)
    sjO = c.st("syl", [sJ, p.st("peano2", [], "( J e. _om -> suc J e. _om )")], "suc J e. _om")
    KFh, KFc = tinst(KFVS_H, FVM), tinst(KFVS_C, FVM)
    kf = kasm.apply(p, c, "kfvs", KFh, KFc, {"%s e. %s" % (YJh("J"), D2): vD, "%s e. KEx" % EE: eK, KPS(EE, fJ): kpE, "suc J e. _om": sjO, "%s e. %s" % (ZLF, KXT(EE, fJ, "s", RSH, "U")): zlE, "%s e. _om" % fJ: fO})
    XLh = KXT(LJ, fJ, "s", YJh("J"), "U")
    MPL = tinst(MAPl(FVS), {"N": fJ, "L": "suc J"})
    fvX = c.st("simpld", [kf], "%s e. %s" % (FVS, XLh))
    mpl = c.st("simprd", [kf], "%s = %s" % (MPL, ZLF))
    assert KFc == "( %s e. %s /\\ %s = %s )" % (FVS, XLh, MPL, ZLF)
    # W1
    W1h = tinst(W1, {"W": FVS})
    IFl = lambda v: "( %s ` if ( %s e. %s , %s , ( suc J +o %s ) ) )" % (FVS, v, fJ, v, v)

    def pw1(cy):
        yl = cy.get("z e. _om")
        fv = cy.st("syl", [yl, p.st("fvmpt", [p.st("!cong", [], "( l = z -> %s = %s )" % (IFl("l"), IFl("z"))), p.st("eqid", [], "%s = %s" % (MPL, MPL)), p.st("fvex", [], "%s e. _V" % IFl("z"))],
                                    "( z e. _om -> ( %s ` z ) = %s )" % (MPL, IFl("z")))], "( %s ` z ) = %s" % (MPL, IFl("z")))
        m = cy.st("fveq1d", [up(p, mpl, "%s = %s" % (MPL, ZLF), [c.H, cy.H])], "( %s ` z ) = ( %s ` z )" % (MPL, ZLF))
        return cy.st("eqtr3d", [fv, m], "%s = ( %s ` z )" % (IFl("z"), ZLF))
    w1 = ral_intro(p, c, "y", "z", "_om", lambda y: tinst(W1b(y), {"W": FVS}), pw1)
    assert W1h == "A. y e. _om %s" % tinst(W1b("y"), {"W": FVS}) and tinst(W1b("y"), {"W": FVS}) == "%s = ( %s ` y )" % (IFl("y"), ZLF)
    # W2: the entry after the fields and the first J minor premises is the motive
    # kmn gives LJ e. KEx and KPS ( LJ , f )
    SPH = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, Bj)
    sph = c.st("simplld", [spj], SPH)
    qN = c.st("syl2anc", [sQ, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
    spq = c.st("mpd", [sph, c.st("syl", [qN, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Qq, NN, SPH, SPA(Bj, Qq)))], "( %s -> %s )" % (SPH, SPA(Bj, Qq)))], SPA(Bj, Qq))
    km = kasm.apply(p, c, "kmn", kmn_hyp("J"), kmn_out("J"), {"J e. _om": sJ, "%s e. _om" % fJ: fO, SPA(Bj, Qq): spq})
    from k16b import MNk, CODs
    o1 = c.st("simp1d", [km], "( %s e. KEx /\\ %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (LJ, KPS(LJ, fJ), MNk("J"), CODs("J")))
    lK, kpL = c.st("simp1d", [o1], "%s e. KEx" % LJ), c.st("simp2d", [o1], KPS(LJ, fJ))
    fsh = xtshr(p, c, "s", ss, YJh("J"), vD, "U", sU, LJ, lK, fJ, fO, kpL, FVS, fvX, bv="r")
    fD = c.st("simpld", [fsh], "%s e. %s" % (FVS, D2))
    FSH = "A. r e. _om ( %s ` ( %s +o r ) ) = ( %s ` r )" % (FVS, fJ, YJh("J"))
    f2 = rsp_at(p, c, "r", "J", "_om", lambda r: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (FVS, fJ, r, YJh("J"), r), c.st("simprd", [fsh], FSH), sJ)
    yjJ = yj_at(c, [c.H], "J", sJ)
    Ac = Arith(p, c, {KSJ: kO, "J": sJ})
    a2 = c.st("eqtrd", [Ac.eq("( suc %s +o J )" % KSJ, "( suc J +o %s )" % KSJ), inv], "( suc %s +o J ) = %s" % (KSJ, Mm))
    w2 = c.st("eqtrd", [c.st("eqtrd", [f2, yjJ], "( %s ` ( %s +o J ) ) = %s" % (FVS, fJ, YJb("J"))), c.st("fveq2d", [a2], "%s = %s" % (YJb("J"), MOh))], "( %s ` ( %s +o J ) ) = %s" % (FVS, fJ, MOh))
    assert tinst(W2, {"W": FVS, "O": MOh}) == "( %s ` ( %s +o J ) ) = %s" % (FVS, fJ, MOh)
    # kvrbmin
    facts = {"F e. LW": fL, HF: hf, HGh: hg, "%s e. %s" % (FVS, D2): fD, W1h: w1, tinst(W2, MVW): w2, FETA: eta, "G e. LW": gL,
             "%s e. %s" % (YJh("J"), D2): vD, "%s e. %s" % (FVS, XLh): fvX}
    Hm = tinst(KVM_H, MVW)
    miss = kasm.missing(c, Hm, facts)
    assert not miss, [m[:200] for m in miss]
    kasm.apply(p, c, "kvrbmin", Hm, KVC_C, facts)
    p.done()


import k27h as H
from k28a import RRd
from k24n import NMP
from k15b import R0
from kasm import leaves

SQJ = lambda n: H.SQF("J", n)


def gen_ksqom():
    p = P("ksqom", "The number of induction hypotheses after ` N ` fields of a minor premise is a natural number.")
    CL = lambda m: "( 1st ` %s ) e. _om" % SQJ(m)
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, CL("m"), CL(v))) for v in ("(/)", "n", "suc n", "N")]
    s0 = p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (H.SEQF("J"), H.SEQF("J")))], "( %s e. _V -> %s = %s )" % (H.S0, SQJ("(/)"), H.S0))
    s0b = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % H.S0), s0], "%s = %s" % (SQJ("(/)"), H.S0))
    o1 = p.st("op1st", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "%s e. _V" % H.B0)], "( 1st ` %s ) = (/)" % H.S0)
    e0 = p.st("eqtri", [p.st("fveq2i", [s0b], "( 1st ` %s ) = ( 1st ` %s )" % (SQJ("(/)"), H.S0)), o1], "( 1st ` %s ) = (/)" % SQJ("(/)"))
    base = p.st("eqeltri", [e0, p.st("peano1", [], "(/) e. _om")], CL("(/)"))
    c = Ctx(p, ("n e. _om", CL("n")))
    sn, ih = c.get("n e. _om"), c.get(CL("n"))
    Sn = SQJ("n")
    St = H.STEPF("J", "n", Sn, "m'")
    fs = c.st("syl", [sn, p.st("kseqfs", [], "( n e. _om -> %s = %s )" % (SQJ("suc n"), St))], "%s = %s" % (SQJ("suc n"), St))
    f1 = c.st("fveq2d", [fs], "( 1st ` %s ) = ( 1st ` %s )" % (SQJ("suc n"), St))
    NR = H.NOREC("J", "n")
    RRn = "( 1st ` %s )" % Sn
    CH2 = St[len("if ( %s , %s , <. suc %s , " % (NR, Sn, RRn)):-len(" >. )")]
    NEW = "<. suc %s , %s >." % (RRn, CH2)
    assert St == "if ( %s , %s , %s )" % (NR, Sn, NEW)
    c1 = Ctx(p, (c.t, NR))
    ch1 = [c.H, c1.H]
    t1 = c1.st("fveq2d", [c1.st("iftrued", [c1.get(NR)], "%s = %s" % (St, Sn))], "( 1st ` %s ) = %s" % (St, RRn))
    g1 = c1.st("eqeltrd", [t1, up(p, ih, CL("n"), ch1)], "( 1st ` %s ) e. _om" % St)
    c2 = Ctx(p, (c.t, "-. %s" % NR))
    ch2 = [c.H, c2.H]
    t2 = c2.st("fveq2d", [c2.st("iffalsed", [c2.get("-. %s" % NR)], "%s = %s" % (St, NEW))], "( 1st ` %s ) = ( 1st ` %s )" % (St, NEW))
    on = c2.st("a1i", [p.st("op1st", [p.st("sucex", [p.st("fvex", [], "%s e. _V" % RRn)], "suc %s e. _V" % RRn), p.st("fvex", [], "%s e. _V" % CH2)], "( 1st ` %s ) = suc %s" % (NEW, RRn))],
               "( 1st ` %s ) = suc %s" % (NEW, RRn))
    sc = c2.st("syl", [up(p, ih, CL("n"), ch2), p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (RRn, RRn))], "suc %s e. _om" % RRn)
    g2 = c2.st("eqeltrd", [c2.st("eqtrd", [t2, on], "( 1st ` %s ) = suc %s" % (St, RRn)), sc], "( 1st ` %s ) e. _om" % St)
    g = p.st("pm2.61dan", [g1, g2], "( %s -> ( 1st ` %s ) e. _om )" % (c.H, St))
    st = c.st("eqeltrd", [f1, g], CL("suc n"))
    s1 = p.st("ex", [st], "( n e. _om -> ( %s -> %s ) )" % (CL("n"), CL("suc n")))
    p.st("finds", f + [base, s1], "( N e. _om -> %s )" % CL("N"))
    p.done()


KVS_H = (KVC_H[0], (KVC_H[1][0], KVC_H[1][1], (FPI, GPI)), KVC_H[2])
XF = "( X LWm F )"
KVS_C = "%s e. ( %s \" { %s } )" % (VAL, MREL, XF)
NRV = RRd("D", "J", fJ)
IAS = GV["IAS"]
assert VAL == "( KAw ` <. %s , <. ( %s +o %s ) , %s >. >. )" % (MINh("J"), fJ, NRV, IAS)


def gen_kvrbstep():
    p = P("kvrbstep", "The value of the recursor's step at a tree lies in the relation of the recursion at that tree: "
          "in the motive at a coherent tree, in ` LW ` at any other.")
    c = Ctx(p, KVS_H)
    g = c.get
    jM, g3, sD, mO = g("J e. %s" % Mm), g(G3), g("D e. _V"), g("%s e. _om" % Mm)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    LBX = LB("D", "S", "T", "Z")
    tm = c.st("syl2anc", [g("X e. %s" % LBX), g(FPI), p.st("lwtmk", [p.st("fvex", [], "%s e. _V" % LBX), p.st("fvex", [], "%s e. _V" % BR("D", "S", "T", "Z"))], "( ( X e. %s /\\ %s ) -> %s e. %s )" % (LBX, FPI, XF, TREES))], "%s e. %s" % (XF, TREES))
    IFB = lambda w: "if ( %s e. %s , %s , LW )" % (w, COH, MOTV(w))
    lb = c.st("syl", [tm, p.st("lamlbeta", [p.st("!cong", [], "( w' = %s -> %s = %s )" % (XF, IFB("w'"), IFB(XF)))], "( %s e. %s -> ( %s \" { %s } ) = %s )" % (XF, TREES, MREL, XF, IFB(XF)))],
              "( %s \" { %s } ) = %s" % (MREL, XF, IFB(XF)))
    c1 = Ctx(p, (c.t, COHX))
    ch1 = [c.H, c1.H]
    vm = kasm.apply(p, c1, "kvrbcoh", KVC_H, KVC_C, {})
    i1 = c1.st("iftrued", [c1.get(COHX)], "%s = %s" % (IFB(XF), MOTV(XF)))
    g1 = c1.st("eleqtrrd", [vm, c1.st("eqtrd", [up(p, lb, "( %s \" { %s } ) = %s" % (MREL, XF, IFB(XF)), ch1), i1], "( %s \" { %s } ) = %s" % (MREL, XF, MOTV(XF)))], KVS_C)
    c2 = Ctx(p, (c.t, "-. %s" % COHX))
    ch2 = [c.H, c2.H]
    L2 = lambda lab, st: up(p, lab, st, ch2)
    jV = c2.st("elexd", [L2(jM, "J e. %s" % Mm)], "J e. _V")
    fV = c2.st("elexd", [L2(fO, "%s e. _om" % fJ)], "%s e. _V" % fJ)
    from k28a import SQd
    sq = c2.st("syl3anc", [L2(sD, "D e. _V"), jV, fV, p.st("ksqval", [], "( ( D e. _V /\\ J e. _V /\\ %s e. _V ) -> %s = %s )" % (fJ, SQd("D", "J", fJ), SQJ(fJ)))], "%s = %s" % (SQd("D", "J", fJ), SQJ(fJ)))
    assert NRV == "( 1st ` %s )" % SQd("D", "J", fJ)
    nr = c2.st("eqeltrd", [c2.st("fveq2d", [sq], "%s = ( 1st ` %s )" % (NRV, SQJ(fJ))), c2.st("syl", [L2(fO, "%s e. _om" % fJ), p.st("ksqom", [], "( %s e. _om -> ( 1st ` %s ) e. _om )" % (fJ, SQJ(fJ)))], "( 1st ` %s ) e. _om" % SQJ(fJ))],
               "%s e. _om" % NRV)
    NA = "( %s +o %s )" % (fJ, NRV)
    na = c2.st("syl2anc", [L2(fO, "%s e. _om" % fJ), nr, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (fJ, NRV, NA))], "%s e. _om" % NA)
    mL = c2.st("syl", [L2(g("H e. %s" % D2), "H e. %s" % D2), p.st("kfvlw", [], "( H e. %s -> %s e. LW )" % (D2, MINh("J")))], "%s e. LW" % MINh("J"))
    iV = c2.st("a1i", [p.st("fvex", [], "%s e. _V" % IAS)], "%s e. _V" % IAS)
    vL = c2.st("syl3anc", [na, mL, iV, p.st("kawlw2", [], "( ( %s e. _om /\\ %s e. LW /\\ %s e. _V ) -> %s e. LW )" % (NA, MINh("J"), IAS, VAL))], "%s e. LW" % VAL)
    i2 = c2.st("iffalsed", [c2.get("-. %s" % COHX)], "%s = LW" % IFB(XF))
    g2 = c2.st("eleqtrrd", [vL, c2.st("eqtrd", [L2(lb, "( %s \" { %s } ) = %s" % (MREL, XF, IFB(XF))), i2], "( %s \" { %s } ) = LW" % (MREL, XF))], KVS_C)
    p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (c.H, KVS_C))
    p.done()


# the recursion: per-constructor hypotheses quantified over the constructors
PJL = ["Z e. %s" % KXT(CJ, Pp, "S", R0, "U"), "%s e. KEx" % CJ, KPS(CJ, PF), NMP] + leaves(HSM) + [HBRp, MJh, "%s e. _om" % Ks("J"), UK, SPJ, SRXa]
PJm = lambda l: "A. m e. %s %s" % (Mm, tinst(l, {"J": "m"}))
_PA = [PJm(l) for l in PJL]
PJALL = ((tuple(_PA[0:3]), tuple(_PA[3:6]), tuple(_PA[6:8])), (tuple(_PA[8:10]), tuple(_PA[10:13])), (tuple(_PA[13:16])))
assert len(_PA) == 16
HA0 = (HA[0], (HA[1][0], HA[1][2]), HA[2])
HN0 = (HN[0], HN[1], HN[2][1])
KVR_H = ((HA0, HN0), (("Z e. %s" % D2, "s e. %s" % D1, SGEQ), ("H e. %s" % D2, HZH)), PJALL)
GA = vrbg("D", "s", "T", "U", None, MOh, MINh, YJh, SGo="S", PZo="Z")
FST, LBX0, BRK = GA["FST"], GA["LBX"], GA["BRX"]
assert GA["MREL"] == MREL and GA["TREES"] == TREES
REC = "( %s LWr <. %s , W >. )" % (TREES, FST)
KVR_C = "%s e. ( %s \" { W } )" % (REC, MREL)
AFG = {"X": "a", "J": "( 1st ` a )", "F": "f", "G": "g"}
PFa = "PiL y e. ( %s \" { a } ) %s" % (BRK, TREES)
PGa = "PiL i e. ( %s \" { a } ) ( %s \" { ( f \" { i } ) } )" % (BRK, MREL)
VALa = tinst(VAL, AFG)
assert FST == "LamL a e. %s LamL f e. %s LamL g e. %s %s" % (LBX0, PFa, PGa, VALa)


def gen_kvrbrec():
    p = P("kvrbrec", "The recursion of the recursor's value sends every tree into the relation of the recursion at "
          "that tree (the motive at a coherent tree).")
    c = Ctx(p, KVR_H)
    g = c.get
    ALL5 = "A. a e. %s A. f e. %s A. g e. %s %s e. ( %s \" { ( a LWm f ) } )" % (LBX0, PFa, PGa, VALa, MREL)

    def pa(ca):
        cha = [c.H, ca.H]
        aL = ca.get("a e. %s" % LBX0)
        kl = ca.st("syl3anc", [ca.st("3jca", [up(p, g("S e. %s" % D1), "S e. %s" % D1, cha), up(p, g("T e. %s" % D3), "T e. %s" % D3, cha), up(p, g("D e. _V"), "D e. _V", cha)], "( S e. %s /\\ T e. %s /\\ D e. _V )" % (D1, D3)),
                               up(p, g("Z e. %s" % D2), "Z e. %s" % D2, cha), aL,
                               p.st("klbel", [], "( ( ( S e. %s /\\ T e. %s /\\ D e. _V ) /\\ Z e. %s /\\ a e. %s ) -> ( ( 1st ` a ) e. %s /\\ ( 2nd ` a ) e. %s ) )" % (D1, D3, D2, LBX0, Mm,
                                    "( ( KCu ` ( ( KBd ` ( 1st ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) ` ( 1st ` a ) ) ) ) ) ` ( 1st ` ( 1st ` ( 2nd ` D ) ) ) ) ) ` <. ( 2nd ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) ` ( 1st ` a ) ) ) ) , <. ( h e. ( LW ^m _om ) |-> 1o ) , <. S , <. Z , ( KUt ` <. D , T >. ) >. >. >. >. )"))],
                    "( ( 1st ` a ) e. %s /\\ ( 2nd ` a ) e. %s )" % (Mm, "( ( KCu ` ( ( KBd ` ( 1st ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) ` ( 1st ` a ) ) ) ) ) ` ( 1st ` ( 1st ` ( 2nd ` D ) ) ) ) ) ` <. ( 2nd ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) ` ( 1st ` a ) ) ) ) , <. ( h e. ( LW ^m _om ) |-> 1o ) , <. S , <. Z , ( KUt ` <. D , T >. ) >. >. >. >. )"))
        jm = ca.st("simpld", [kl], "( 1st ` a ) e. %s" % Mm)
        facts = {"( 1st ` a ) e. %s" % Mm: jm}
        facts["( 1st ` a ) = ( 1st ` a )"] = ca.st("a1i", [p.st("eqid", [], "( 1st ` a ) = ( 1st ` a )")], "( 1st ` a ) = ( 1st ` a )")
        for l in PJL:
            facts[tinst(l, {"J": "( 1st ` a )"})] = rsp_at(p, ca, "m", "( 1st ` a )", Mm, lambda m, l=l: tinst(l, {"J": m}), up(p, g(PJm(l)), PJm(l), cha), jm)

        def pf(cf):
            def pg(cg):
                ch = [ca.H, cf.H, cg.H]
                fx = dict((k, up(p, v, k, ch)) for k, v in facts.items())
                fx[tinst(FPI, AFG)] = up(p, cf.get("f e. %s" % PFa), "f e. %s" % PFa, [cf.H, cg.H])
                fx[tinst(GPI, AFG)] = cg.get("g e. %s" % PGa)
                assert tinst(FPI, AFG) == "f e. %s" % PFa and tinst(GPI, AFG) == "g e. %s" % PGa
                fx["a e. %s" % LBX0] = up(p, aL, "a e. %s" % LBX0, ch)
                Hs = tinst(KVS_H, AFG)
                miss = kasm.missing(cg, Hs, fx)
                assert not miss, [m_[:150] for m_ in miss]
                return kasm.apply(p, cg, "kvrbstep", Hs, tinst(KVS_C, AFG), fx)
            return ral_intro(p, cf, "g", "g", PGa, lambda g_: tinst(KVS_C, dict(AFG, G=g_)), pg)
        return ral_intro(p, ca, "f", "f", PFa, lambda f_: "A. g e. %s %s" % (tinst(PGa, {"f": f_}), tinst(KVS_C, dict(AFG, F=f_))), pf)
    al = ral_intro(p, c, "a", "a", LBX0, lambda a_: "A. f e. %s A. g e. %s %s" % (tinst(PFa, {"a": a_}), tinst(PGa, {"a": a_}), tinst(KVS_C, dict(AFG, X=a_, J="( 1st ` %s )" % a_))), pa)
    assert tinst(KVS_C, AFG) == "%s e. ( %s \" { ( a LWm f ) } )" % (VALa, MREL)
    # kwrcl
    lbV = p.st("fvex", [], "%s e. _V" % LBX0)
    brV = p.st("fvex", [], "%s e. _V" % BRK)
    vV = p.st("fvex", [], "%s e. _V" % VALa)
    IFB = lambda w: "if ( %s e. %s , %s , LW )" % (w, COH, MOTV(w))
    KAW = lambda w: KAWO(w)
    mV = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % KAW("w'")), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (KAW("w'"), MOTV("w'")))], "%s e. _V" % MOTV("w'"))
    ifv = p.st("ifcli", [mV, p.st("lwex", [], "LW e. _V")], "%s e. _V" % IFB("w'"))
    rV = p.st("mp2an", [p.st("ovex", [], "%s e. _V" % TREES), p.st("rgenw", [ifv], "A. w' e. %s %s e. _V" % (TREES, IFB("w'"))),
                        p.st("lamlex", [], "( ( %s e. _V /\\ A. w' e. %s %s e. _V ) -> %s e. _V )" % (TREES, TREES, IFB("w'"), MREL))], "%s e. _V" % MREL)
    p.st("kwrcl", [lbV, brV, rV, vV, al], "( ( %s /\\ W e. %s ) -> %s )" % (c.H, TREES, KVR_C))
    p.done()


if __name__ == "__main__":
    gen_kvrbcoh()
    gen_ksqom()
    gen_kvrbstep()
    gen_kvrbrec()
    open("k28n.msrc", "w").write("\n".join(kh.L) + "\n")
