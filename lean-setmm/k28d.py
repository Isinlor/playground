#!/usr/bin/env python3
"""Step 4b (k28, fourth part): ` kcu0f ` (the iterated lambda of the
function with value ` (/) ` everywhere is ` (/) ` ).  Writes k28d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, KPS, up, trep
from k13c import TInd, Pi, CU, cu0, ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k15b import R0, dpr
from k15d import KIg
from k24a import KXT, SH, KSB, DM, UT, LB, RP, NY, VQ, BR, CX, CO, RX, ROOT, KCU, CY, PAR
from k24b import Aa, Pp, Qq, Mm, Co, fo, I_, NN, G3, G3R, UTD3, KVQXT_H, g3_at
from k24h import KSP_H, CONC as KSP_C
from k24n import xtsh2, SPKb, TYKb, GK, BK, dmK, NYK, AGR, CLA, UIV, NMP
import k28c
from k28c import BL, RB, CJ, fJ, BJ, RPJ, UTt, VQX, PF, HA, HN, KCHILD_H, KCHILD_C, X1, VQXT1, KVQXT_CX, cg

Z0F = "( z e. %s |-> (/) )" % D2


def z0f_fd(p, c):
    """( H -> Z0F e. FD ), through a closed proof"""
    z = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( T. /\\ z e. %s ) -> (/) e. LW )" % D2)
    f = p.st("fmptd", [z, p.st("eqid", [], "%s = %s" % (Z0F, Z0F))], "( T. -> %s : %s --> LW )" % (Z0F, D2))
    m = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                       p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, Z0F, FD, Z0F, D2))],
             "( %s e. %s <-> %s : %s --> LW )" % (Z0F, FD, Z0F, D2))
    cl = p.st("mpbir", [p.st("mptru", [f], "%s : %s --> LW" % (Z0F, D2)), m], "%s e. %s" % (Z0F, FD))
    return c.st("a1i", [cl], "%s e. %s" % (Z0F, FD))


def gen_kcu0f():
    p = P("kcu0f", "The iterated lambda of the function with value ` (/) ` everywhere is ` (/) ` .")
    ctx_t = ("S e. %s" % D1, "T e. %s" % D3)
    concl = lambda e, r, N: "%s = (/)" % CU(e, N, Z0F, r)
    ti = TInd(p, ctx_t, lambda e, r, N: KPS(e, N), concl)
    c = ti.base_ctx()
    sE, sR = c.get("e e. KEx"), c.get("r e. %s" % D2)
    fd = z0f_fd(p, c)
    cu = cu0(p, c, "e", sE, Z0F, "r", sR, fd)
    fv = c.st("syl", [sR, p.st("fvmpt", [p.st("!cong", [], "( z = r -> (/) = (/) )"), p.st("eqid", [], "%s = %s" % (Z0F, Z0F)), p.st("0ex", [], "(/) e. _V")],
                               "( r e. %s -> ( %s ` r ) = (/) )" % (D2, Z0F))], "( %s ` r ) = (/)" % Z0F)
    b2 = ti.base_close(c.st("eqtrd", [cu, fv], concl("e", "r", "(/)")))
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR = c.get("r e. %s" % D2)
    fd = z0f_fd(p, c)
    cueq, LAM = pi.cueq(Z0F, "r", sR, fd)
    DOM = pi.DOM("r")
    RK = "( r KCons y )"
    c2 = Ctx(p, (c.t, "y e. %s" % DOM))
    ch2 = [c.H, c2.H]
    rk, yL = pi.rkcons(c2, ch2, "r", up(p, sR, "r e. %s" % D2, ch2), c2.get("y e. %s" % DOM))
    ihl = pi.ih(c2, ch2, RK, rk, [])
    ral = p.st("ralrimiva", [ihl], "( %s -> A. y e. %s %s = (/) )" % (c.H, DOM, CU(pi.B1, "n", Z0F, RK)))
    le = c.st("syl", [ral, p.st("lamleq", [], "( A. y e. %s %s = (/) -> %s = LamL y e. %s (/) )" % (DOM, CU(pi.B1, "n", Z0F, RK), LAM, DOM))], "%s = LamL y e. %s (/)" % (LAM, DOM))
    l0 = c.st("eqtrd", [le, c.st("a1i", [p.st("laml0", [], "LamL y e. %s (/) = (/)" % DOM)], "LamL y e. %s (/) = (/)" % DOM)], "%s = (/)" % LAM)
    ti.finish(b2, ti.step_close(c.st("eqtrd", [cueq, l0], concl("e", "r", "suc n"))))
    p.done()


def dm_kex(p, c, E, El, N, Nl, kps0l, kps1l):
    """( H -> ( 1st ` ( 2nd ` ( ( KBd ` E ) ` N ) ) ) e. KEx ) from E e. KEx , N e. _om , KPS(E, N) , KPS(E, suc N)"""
    BDN = "( ( KBd ` %s ) ` %s )" % (E, N)
    bk = c.st("syl3anc", [El, Nl, kps0l, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (E, N, KPS(E, N), BDN))], "%s e. KEx" % BDN)
    ns = c.st("syl", [Nl, p.st("sucidg", [], "( %s e. _om -> %s e. suc %s )" % (N, N, N))], "%s e. suc %s" % (N, N))
    f5 = rsp_at(p, c, "k", N, "suc %s" % N, lambda k: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (E, k), kps1l, ns)
    A_, B_ = "( 1st ` ( 2nd ` %s ) )" % BDN, "( 2nd ` ( 2nd ` %s ) )" % BDN
    k5 = c.st("sylc", [bk, f5, p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> ( %s = <. 5o , <. %s , %s >. >. /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (BDN, BDN, BDN, A_, B_, A_, B_))],
               "( %s = <. 5o , <. %s , %s >. >. /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (BDN, A_, B_, A_, B_))
    return c.st("simprld", [k5], "%s e. KEx" % A_)


# ------------------------------------------------------------------ the fields' valuation
SHQ = k28c.SHQ
PRs = "( ( KEv ` %s ) ` S ) = (/)" % dpr("D")["u"]
CHFb = lambda n, qv: "( %s e. %s |-> ( F \" { <. %s , ( %s KTu %s ) >. } ) )" % (qv, D2, n, qv, NYK(n))
CHF = lambda n: CHFb(n, "q")
FLDgb = lambda n, g, qv: "if ( %s e. %s , if ( %s , (/) , %s ) , ( %s ` ( KSb ` <. %s , suc %s >. ) ) )" % (n, RPJ, PRs, KCU(dmK(n), NYK(n), CHFb(n, qv), "S", g, "U"), VQX, fJ, n)
FLDg = lambda n, g: FLDgb(n, g, "q")
BRX = "( %s \" { X } )" % BR("D", "S", "T", "Z")
COt = CO("D", "S", "T", "Z")
INV = lambda Xx, H, b: "( ( %s \" { %s } ) e. %s /\\ %s = %s )" % (H, b, COt, RX("D", "S", "T", "Z", ROOT("( %s \" { %s } )" % (H, b))), CX("D", "S", "T", "Z", "<. %s , %s >." % (Xx, b)))
HF = "A. b e. %s %s" % (BRX, INV("X", "F", "b"))
KIAk = lambda k, x, r, t: KIg("( %s KAg %s )" % (BK(k), x), r, t)
XTh = lambda k, t: KXT(BJ, k, "S", "Z", t)
XTy = lambda k, h: KXT(dmK(k), NYK(k), "S", h, "U")
RBy = lambda k, y, h: RB(y, NYK(k), BL(h, k))
HSEMp = "A. i e. %s ( -. i e. %s -> A. h e. %s %s = %s )" % (fJ, RPJ, XTh("i", "U"), KIg(DM("D", "J", "i"), "h", "U"), KIg(DM("D", "J", "i"), BL("h", "i"), UTt))
HR0 = "A. k e. %s A. h e. %s %s C_ 1o" % (RPJ, XTh("k", UTt), KIg(dmK("k"), "h", UTt))
HB1p = "A. k e. %s A. h e. %s A. y' e. %s %s e. %s" % (RPJ, XTh("k", "U"), XTy("k", "h"), RBy("k", "y'", "h"), KXT(dmK("k"), NYK("k"), "S", BL("h", "k"), UTt))
HCODp = "A. k e. %s A. h e. %s A. y' e. %s A. x e. %s %s = %s" % (RPJ, XTh("k", "U"), XTy("k", "h"), Qq, KIAk("k", "x", "y'", "T"), KIAk("k", "x", RBy("k", "y'", "h"), UTt))
SPKp = "A. k e. %s %s" % (RPJ, SPKb("k"))
TYKp = "A. k e. %s A. h e. %s A. y' e. %s %s" % (RPJ, XTh("k", "U"), XTy("k", "h"), TYKb("k", "y'"))
HZ2 = (("Z e. %s" % D2, "Z e. %s" % KXT(CJ, Pp, "S", R0, "U"), "X e. %s" % LB("D", "S", "T", "Z")), ("( 1st ` X ) = J", "%s e. KEx" % CJ, KPS(CJ, PF)), ("F e. LW", HF))
HSM = ((HSEMp, HR0), (HB1p, HCODp), (SPKp, TYKp))
KZL_CTX = ((HA, HN), HZ2, HSM)
KZS_H = (KZL_CTX, ("N e. %s" % fJ, "G e. %s" % XTh("N", "U"), "%s = %s" % (BL("G", "N"), SHQ("N"))))
GK_ = "( G KCons %s )" % FLDg("N", "G")
KZS_C = "( %s e. %s /\\ %s = %s )" % (GK_, XTh("suc N", "U"), BL(GK_, "suc N"), SHQ("suc N"))


def gen_kzlstep():
    p = P("kzlstep", "One step of the fields' valuation built from a label and its children: the value of field ` N ` lies in its domain at the valuation of the earlier fields, and blanking the recursive positions gives the label's valuation shifted.")
    c = Ctx(p, KZS_H)
    g = c.get
    sS, sT, sU, sD, jM, ut = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm), g(UTD3)
    g3, sZ, xL, x1 = g(G3), g("Z e. %s" % D2), g("X e. %s" % LB("D", "S", "T", "Z")), g("( 1st ` X ) = J")
    nF, gX, blg = g("N e. %s" % fJ), g("G e. %s" % XTh("N", "U")), g("%s = %s" % (BL("G", "N"), SHQ("N")))
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    nO = c.st("syl2anc", [nF, fO, p.st("elnn", [], "( ( N e. %s /\\ %s e. _om ) -> N e. _om )" % (fJ, fJ))], "N e. _om")
    ordf = c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    sns = c.st("mpd", [nF, c.st("syl", [ordf, p.st("ordsucss", [], "( Ord %s -> ( N e. %s -> suc N C_ %s ) )" % (fJ, fJ, fJ))], "( N e. %s -> suc N C_ %s )" % (fJ, fJ))], "suc N C_ %s" % fJ)
    kps1 = c.st("mpd", [kpb, c.st("syl", [sns, p.st("ssralv", [], "( suc N C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "suc N")))], "( %s -> %s )" % (KPS(BJ, fJ), KPS(BJ, "suc N")))], KPS(BJ, "suc N"))
    SS = "( %s -> %s )" % (KPS(BJ, "suc N"), KPS(BJ, "N"))
    ssr = p.st("ax-mp", [p.st("sssucid", [], "N C_ suc N"), p.st("ssralv", [], "( N C_ suc N -> %s )" % SS)], SS)
    kps0 = c.st("mpd", [kps1, c.st("a1i", [ssr], SS)], KPS(BJ, "N"))
    gsh = xtsh2(p, c, BJ, bK, "Z", sZ, "N", nO, kps0, "U", sU, "G", gX)
    gD = c.st("simpld", [gsh], "G e. %s" % D2)
    # the label's valuation and the position of field N in it
    vq = kasm.apply(p, c, "kvqxt", KVQXT_H, KVQXT_CX, {})
    vqX = cg(p, c, c.st("simpld", [vq], VQXT1), x1, X1, "J", VQXT1)
    vsh = xtsh2(p, c, BJ, bK, "Z", sZ, fJ, fO, kpb, UTt, ut, VQX, vqX)
    vqD = c.st("simpld", [vsh], "%s e. %s" % (VQX, D2))
    O = KSB(fJ, "suc N")
    KN = KSB(fJ, "N")
    sre = c.st("syl2anc", [fO, nF, p.st("ksbreg", [], "( ( %s e. _om /\\ N e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = N ) )" % (fJ, fJ, O, fJ, fJ, O))],
               "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = N )" % (O, fJ, fJ, O))
    oF = c.st("simpld", [sre], "%s e. %s" % (O, fJ))
    oO = c.st("syl2anc", [oF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (O, fJ, fJ, O))], "%s e. _om" % O)
    inv = c.st("syl2anc", [fO, nF, p.st("ksbinvg", [], "( ( %s e. _om /\\ N e. %s ) -> ( suc N +o %s ) = %s )" % (fJ, fJ, O, fJ))], "( suc N +o %s ) = %s" % (O, fJ))
    snO = c.st("syl", [nO, p.st("peano2", [], "( N e. _om -> suc N e. _om )")], "suc N e. _om")
    osn = c.st("eqtrd", [c.st("syl2anc", [oO, snO, p.st("nnacom", [], "( ( %s e. _om /\\ suc N e. _om ) -> ( %s +o suc N ) = ( suc N +o %s ) )" % (O, O, O))], "( %s +o suc N ) = ( suc N +o %s )" % (O, O)), inv],
               "( %s +o suc N ) = %s" % (O, fJ))
    # N +o suc O = fJ , so KSb <. fJ , N >. = suc O
    a1 = c.st("syl2anc", [nO, oO, p.st("nnasuc", [], "( ( N e. _om /\\ %s e. _om ) -> ( N +o suc %s ) = suc ( N +o %s ) )" % (O, O, O))], "( N +o suc %s ) = suc ( N +o %s )" % (O, O))
    a2 = c.st("syl2anc", [oO, nO, p.st("nnasuc", [], "( ( %s e. _om /\\ N e. _om ) -> ( %s +o suc N ) = suc ( %s +o N ) )" % (O, O, O))], "( %s +o suc N ) = suc ( %s +o N )" % (O, O))
    a3 = c.st("syl2anc", [oO, nO, p.st("nnacom", [], "( ( %s e. _om /\\ N e. _om ) -> ( %s +o N ) = ( N +o %s ) )" % (O, O, O))], "( %s +o N ) = ( N +o %s )" % (O, O))
    a4 = c.st("eqtrd", [a2, c.st("suceqd", [a3], "suc ( %s +o N ) = suc ( N +o %s )" % (O, O))], "( %s +o suc N ) = suc ( N +o %s )" % (O, O))
    nso = c.st("eqtrd", [c.st("eqtr4d", [a1, a4], "( N +o suc %s ) = ( %s +o suc N )" % (O, O)), osn], "( N +o suc %s ) = %s" % (O, fJ))
    soO = c.st("syl", [oO, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (O, O))], "suc %s e. _om" % O)
    kad = c.st("syl2anc", [nO, soO, p.st("ksbadd", [], "( ( N e. _om /\\ suc %s e. _om ) -> ( KSb ` <. ( N +o suc %s ) , N >. ) = suc %s )" % (O, O, O))], "( KSb ` <. ( N +o suc %s ) , N >. ) = suc %s" % (O, O))
    kno = c.st("eqtr3d", [c.st("syl", [nso, p.st("!cong", [], "( ( N +o suc %s ) = %s -> ( KSb ` <. ( N +o suc %s ) , N >. ) = %s )" % (O, fJ, O, KN))], "( KSb ` <. ( N +o suc %s ) , N >. ) = %s" % (O, KN)), kad],
               "%s = suc %s" % (KN, O))
    # the label's value at field N lies in its domain at the shifted label valuation
    SHO = "( w e. _om |-> ( %s ` ( suc %s +o w ) ) )" % (VQX, O)
    PTH = "( ( ( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) /\\ ( %s e. %s /\\ ( %s e. _om /\\ N e. _om ) /\\ ( %s +o suc N ) = %s ) ) -> ( %s ` %s ) e. ( %s i^i LW ) )" % (
        D1, D2, UTt, D3, BJ, fJ, KPS(BJ, fJ), VQX, KXT(BJ, fJ, "S", "Z", UTt), O, O, fJ, VQX, O, KIg(DM("D", "J", "N"), SHO, UTt))
    vpt = c.st("syl2anc", [c.st("jca", [c.st("3jca", [sS, sZ, ut], "( S e. %s /\\ Z e. %s /\\ %s e. %s )" % (D1, D2, UTt, D3)), c.st("3jca", [bK, fO, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BJ, fJ, KPS(BJ, fJ)))],
                                   "( ( S e. %s /\\ Z e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, D2, UTt, D3, BJ, fJ, KPS(BJ, fJ))),
                            c.st("3jca", [vqX, c.st("jca", [oO, nO], "( %s e. _om /\\ N e. _om )" % O), osn], "( %s e. %s /\\ ( %s e. _om /\\ N e. _om ) /\\ ( %s +o suc N ) = %s )" % (VQX, KXT(BJ, fJ, "S", "Z", UTt), O, O, fJ)),
                            p.st("kxtpt", [], PTH)], "( %s ` %s ) e. ( %s i^i LW )" % (VQX, O, KIg(DM("D", "J", "N"), SHO, UTt)))
    sho1 = c.st("syl", [c.st("eqcomd", [kno], "suc %s = %s" % (O, KN)), p.st("!cong", [], "( suc %s = %s -> %s = ( w e. _om |-> ( %s ` ( %s +o w ) ) ) )" % (O, KN, SHO, VQX, KN))],
                "%s = ( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (SHO, VQX, KN))
    sho2 = c.st("eqtrd", [sho1, c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o v ) ) )" % (VQX, KN, VQX, KN))], "( w e. _om |-> ( %s ` ( %s +o w ) ) ) = %s" % (VQX, KN, SHQ("N")))],
                                         "( w e. _om |-> ( %s ` ( %s +o w ) ) ) = %s" % (VQX, KN, SHQ("N")))], "%s = %s" % (SHO, SHQ("N")))
    VQIN = "( %s ` %s ) e. ( %s i^i LW )" % (VQX, O, KIg(DM("D", "J", "N"), SHQ("N"), UTt))
    vin = cg(p, c, vpt, sho2, SHO, SHQ("N"), "( %s ` %s ) e. ( %s i^i LW )" % (VQX, O, KIg(DM("D", "J", "N"), SHO, UTt)))
    # the shifted label valuation is reached through N fields at KUt
    nkn = c.st("syl2anc", [fO, nF, p.st("ksbkg", [], "( ( %s e. _om /\\ N e. %s ) -> ( %s e. _om /\\ ( N +o %s ) = %s ) )" % (fJ, fJ, KN, KN, fJ))], "( %s e. _om /\\ ( N +o %s ) = %s )" % (KN, KN, fJ))
    knO, nknf = c.st("simpld", [nkn], "%s e. _om" % KN), c.st("simprd", [nkn], "( N +o %s ) = %s" % (KN, fJ))
    NK = "( N +o %s )" % KN
    vqX2 = cg(p, c, vqX, c.st("eqcomd", [nknf], "%s = %s" % (fJ, NK)), fJ, NK, "%s e. %s" % (VQX, KXT(BJ, fJ, "S", "Z", UTt)))
    kpb2 = cg(p, c, kpb, c.st("eqcomd", [nknf], "%s = %s" % (fJ, NK)), fJ, NK, KPS(BJ, fJ))
    bdN = c.st("syl3anc", [bK, nO, kps0, p.st("kbdex", [], "( ( %s e. KEx /\\ N e. _om /\\ %s ) -> ( ( KBd ` %s ) ` N ) e. KEx )" % (BJ, KPS(BJ, "N"), BJ))], "( ( KBd ` %s ) ` N ) e. KEx" % BJ)
    mS = {"R": "Z", "T": UTt, "E": BJ, "N": "N", "K": KN, "X": VQX}
    ksp = kasm.apply(p, c, "kxtsplit", tinst(KSP_H, mS), tsub(KSP_C, mS), {"%s e. KEx" % BJ: bK, "N e. _om": nO, "( ( KBd ` %s ) ` N ) e. KEx" % BJ: bdN, "%s e. _om" % KN: knO, KPS(BJ, NK): kpb2, "%s e. %s" % (VQX, KXT(BJ, NK, "S", "Z", UTt)): vqX2})
    shK0 = c.st("simpld", [ksp], "( w e. _om |-> ( %s ` ( %s +o w ) ) ) e. %s" % (VQX, KN, XTh("N", UTt)))
    shK = c.st("eqeltrrd", [c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o v ) ) )" % (VQX, KN, VQX, KN))], "( w e. _om |-> ( %s ` ( %s +o w ) ) ) = %s" % (VQX, KN, SHQ("N")))],
                                           "( w e. _om |-> ( %s ` ( %s +o w ) ) ) = %s" % (VQX, KN, SHQ("N"))), shK0], "%s e. %s" % (SHQ("N"), XTh("N", UTt)))
    DOMN = "( %s i^i LW )" % KIg(DM("D", "J", "N"), "G", "U")
    FL = FLDg("N", "G")
    KIGU = KIg(DM("D", "J", "N"), "G", "U")
    dnK = dm_kex(p, c, BJ, bK, "N", nO, kps0, kps1)
    kgL = c.st("syl2anc", [dnK,
                           c.st("3jca", [sS, gD, sU], "( S e. %s /\\ G e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           p.st("kilw", [], "( ( %s e. KEx /\\ ( S e. %s /\\ G e. %s /\\ U e. %s ) ) -> %s e. LW )" % (DM("D", "J", "N"), D1, D2, D3, KIGU))], "%s e. LW" % KIGU)

    def in_dom(cc, ch, lab, X_):
        """from ( cc.H -> X_ e. KIGU ) get ( cc.H -> X_ e. DOMN )"""
        TRI = "( ( %s e. %s /\\ %s e. LW ) -> %s e. LW )" % (X_, KIGU, KIGU, X_)
        tr = p.st("ax-mp", [p.st("lwtr", [], "Tr LW"), p.st("trel", [], "( Tr LW -> %s )" % TRI)], TRI)
        lw = cc.st("syl2anc", [lab, up(p, kgL, "%s e. LW" % KIGU, ch), tr], "%s e. LW" % X_)
        return cc.st("elind", [lab, lw], "%s e. %s" % (X_, DOMN))
    # field N not recursive
    c2 = Ctx(p, (c.t, "-. N e. %s" % RPJ))
    ch2 = [c.H, c2.H]
    L2 = lambda lab, st: up(p, lab, st, ch2)
    nr = c2.get("-. N e. %s" % RPJ)
    fl2 = c2.st("syl", [nr, p.st("iffalse", [], "( -. N e. %s -> %s = ( %s ` %s ) )" % (RPJ, FL, VQX, O))], "%s = ( %s ` %s )" % (FL, VQX, O))
    hs1 = rsp_at(p, c2, "i", "N", fJ, lambda i_: "( -. %s e. %s -> A. h e. %s %s = %s )" % (i_, RPJ, XTh(i_, "U"), KIg(DM("D", "J", i_), "h", "U"), KIg(DM("D", "J", i_), BL("h", i_), UTt)),
                 L2(g(HSEMp), HSEMp), L2(nF, "N e. %s" % fJ))
    hs2 = c2.st("mpd", [nr, hs1], "A. h e. %s %s = %s" % (XTh("N", "U"), KIg(DM("D", "J", "N"), "h", "U"), KIg(DM("D", "J", "N"), BL("h", "N"), UTt)))
    hs3 = rsp_at(p, c2, "h", "G", XTh("N", "U"), lambda h: "%s = %s" % (KIg(DM("D", "J", "N"), h, "U"), KIg(DM("D", "J", "N"), BL(h, "N"), UTt)), hs2, L2(gX, "G e. %s" % XTh("N", "U")))
    hs4 = cg(p, c2, hs3, L2(blg, "%s = %s" % (BL("G", "N"), SHQ("N"))), BL("G", "N"), SHQ("N"), "%s = %s" % (KIGU, KIg(DM("D", "J", "N"), BL("G", "N"), UTt)))
    dq = c2.st("ineq1d", [hs4], "%s = ( %s i^i LW )" % (DOMN, KIg(DM("D", "J", "N"), SHQ("N"), UTt)))
    vin2 = c2.st("eleqtrrd", [L2(vin, VQIN), dq], "( %s ` %s ) e. %s" % (VQX, O, DOMN))
    m2 = c2.st("eqeltrd", [fl2, vin2], "%s e. %s" % (FL, DOMN))
    # field N recursive: the children at its branches
    c1 = Ctx(p, (c.t, "N e. %s" % RPJ))
    ch1 = [c.H, c1.H]
    L1 = lambda lab, st: up(p, lab, st, ch1)
    nR = c1.get("N e. %s" % RPJ)
    NYN = NYK("N")
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM("D", o, k), NY(DM("D", o, k)), KPS(DM("D", o, k), NY(DM("D", o, k)), "j"))
    gJ = rsp_at(p, c1, "o", "J", Mm, lambda o: "A. k e. %s %s" % (RP("D", o), G3Rb(o, "k")), L1(g(G3R), G3R), L1(jM, "J e. %s" % Mm))
    gK = rsp_at(p, c1, "k", "N", RPJ, lambda k: G3Rb("J", k), gJ, nR)
    dK, nY, kpd = c1.st("simp1d", [gK], "%s e. KEx" % dmK("N")), c1.st("simp2d", [gK], "%s e. _om" % NYN), c1.st("simp3d", [gK], KPS(dmK("N"), NYN, "j"))
    kpdk = c1.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (dmK("N"), dmK("N")))],
                                               "( %s <-> %s )" % (KPS(dmK("N"), NYN, "j"), KPS(dmK("N"), NYN)))], KPS(dmK("N"), NYN))
    # the semantic hypotheses at N and G
    def at_NG(lab, st, body):
        """st = A. k e. RPJ A. h e. XTh(k,U) body(k,h) ; returns label of body(N,G) in c1"""
        a1 = rsp_at(p, c1, "k", "N", RPJ, lambda k: "A. h e. %s %s" % (XTh(k, "U"), body(k, "h")), L1(lab, st), nR)
        return rsp_at(p, c1, "h", "G", XTh("N", "U"), lambda h: body("N", h), a1, L1(gX, "G e. %s" % XTh("N", "U")))
    b1N = at_NG(g(HB1p), HB1p, lambda k, h: "A. y' e. %s %s e. %s" % (XTy(k, h), RBy(k, "y'", h), KXT(dmK(k), NYK(k), "S", BL(h, k), UTt)))
    cdN = at_NG(g(HCODp), HCODp, lambda k, h: "A. y' e. %s A. x e. %s %s = %s" % (XTy(k, h), Qq, KIAk(k, "x", "y'", "T"), KIAk(k, "x", RBy(k, "y'", h), UTt)))
    tyN = at_NG(g(TYKp), TYKp, lambda k, h: "A. y' e. %s %s" % (XTy(k, h), TYKb(k, "y'")))
    spN = rsp_at(p, c1, "k", "N", RPJ, lambda k: SPKb(k), L1(g(SPKp), SPKp), nR)
    mK = {"K": "N", "H": "G", "V": "z'"}
    KCH_H = tinst(KCHILD_H, mK)
    KCH_C = tsub(KCHILD_C, mK)
    BBz = "<. N , ( z' KTu %s ) >." % NYN
    Wz = tsub(k28c.Wq, mK)
    FI = k28c.FI
    CYz = CY("D", "S", "T", Wz)
    CHz = "( F \" { %s } )" % BBz

    PZw = PAR("D", Wz)
    FIB = lambda z: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRs, CY("D", "S", "T", z), CY("D", "S", "T", z))
    assert FI == "( z e. %s |-> %s )" % (D2, FIB("z")), FI[:200]

    def child(cq, chq):
        """in cq (below c1 along chq = [c1.H, ..., cq.H], containing z' e. XTy(N,G)): the facts of kchild and the child in CY at Wz"""
        Lq = lambda lab, st: up(p, lab, st, chq)
        Lc = lambda lab, st: up(p, lab, st, [c.H] + chq)
        zq = cq.get("z' e. %s" % XTy("N", "G"))
        f_b1 = rsp_at(p, cq, "y'", "z'", XTy("N", "G"), lambda y: "%s e. %s" % (RBy("N", y, "G"), KXT(dmK("N"), NYN, "S", BL("G", "N"), UTt)), Lq(b1N, "A. y' e. %s %s e. %s" % (XTy("N", "G"), RBy("N", "y'", "G"), KXT(dmK("N"), NYN, "S", BL("G", "N"), UTt))), zq)
        f_cd = rsp_at(p, cq, "y'", "z'", XTy("N", "G"), lambda y: "A. x e. %s %s = %s" % (Qq, KIAk("N", "x", y, "T"), KIAk("N", "x", RBy("N", y, "G"), UTt)), Lq(cdN, "A. y' e. %s A. x e. %s %s = %s" % (XTy("N", "G"), Qq, KIAk("N", "x", "y'", "T"), KIAk("N", "x", RBy("N", "y'", "G"), UTt))), zq)
        f_ty = rsp_at(p, cq, "y'", "z'", XTy("N", "G"), lambda y: TYKb("N", y), Lq(tyN, "A. y' e. %s %s" % (XTy("N", "G"), TYKb("N", "y'"))), zq)
        facts = {"N e. %s" % RPJ: Lq(nR, "N e. %s" % RPJ), SPKb("N"): Lq(spN, SPKb("N")), "z' e. %s" % XTy("N", "G"): zq,
                 "%s e. %s" % (RBy("N", "z'", "G"), KXT(dmK("N"), NYN, "S", BL("G", "N"), UTt)): f_b1,
                 "A. x e. %s %s = %s" % (Qq, KIAk("N", "x", "z'", "T"), KIAk("N", "x", RBy("N", "z'", "G"), UTt)): f_cd, TYKb("N", "z'"): f_ty}
        miss = kasm.missing(cq, KCH_H, facts)
        assert not miss, miss
        kc = kasm.apply(p, cq, "kchild", KCH_H, KCH_C, facts)
        BRm = "%s e. %s" % (BBz, BRX)
        WXm = "%s e. %s" % (Wz, KXT(Aa, NN, "S", R0, "T"))
        WBm = "%s = ( %s ` %s )" % (KIg(BK("N"), "z'", "U"), FI, Wz)
        PEm = "%s = Z" % PZw
        IXm = "( i e. %s |-> ( %s ` i ) ) = %s" % (Qq, Wz, CX("D", "S", "T", "Z", "<. X , %s >." % BBz))
        bb = cq.st("simp1d", [kc], BRm)
        w2 = cq.st("simp2d", [kc], "( %s /\\ %s )" % (WXm, WBm))
        IXVm = tsub(k28c.IXV, mK)
        w3 = cq.st("simp3d", [kc], "( %s /\\ %s /\\ %s )" % (PEm, IXm, IXVm))
        wx, wb = cq.st("simpld", [w2], WXm), cq.st("simprd", [w2], WBm)
        pe, ix = cq.st("simp1d", [w3], PEm), cq.st("simp2d", [w3], IXm)
        hf = rsp_at(p, cq, "b", BBz, BRX, lambda b: INV("X", "F", b), Lc(g(HF), HF), bb)
        T1 = INV("X", "F", BBz)
        T2 = T1.replace(CX("D", "S", "T", "Z", "<. X , %s >." % BBz), "( i e. %s |-> ( %s ` i ) )" % (Qq, Wz))
        h2 = cg(p, cq, hf, cq.st("eqcomd", [ix], "%s = ( i e. %s |-> ( %s ` i ) )" % (CX("D", "S", "T", "Z", "<. X , %s >." % BBz), Qq, Wz)),
                CX("D", "S", "T", "Z", "<. X , %s >." % BBz), "( i e. %s |-> ( %s ` i ) )" % (Qq, Wz), T1)
        T3 = trep(T2, "Z", PZw)
        h3 = cq.st("mpbid", [h2, cq.st("syl", [cq.st("eqcomd", [pe], "Z = %s" % PZw), p.st("!cong", [], "( Z = %s -> ( %s <-> %s ) )" % (PZw, T2, T3))], "( %s <-> %s )" % (T2, T3))], T3)
        RAB = lambda t: "%s = ( i e. %s |-> ( %s ` i ) )" % (RX("D", "S", "T", PZw, ROOT(t)), Qq, Wz)
        assert T3 == "( %s e. %s /\\ %s )" % (CHz, CO("D", "S", "T", PZw), RAB(CHz)), T3[:300]
        er = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (CHz, RAB("t"), RAB(CHz)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (CHz, CYz, CHz, CO("D", "S", "T", PZw), RAB(CHz)))
        chy = cq.st("mpbird", [h3, cq.st("a1i", [er], "( %s e. %s <-> %s )" % (CHz, CYz, T3))], "%s e. %s" % (CHz, CYz))
        # the former's value at Wz
        wsh = xtsh2(p, cq, Aa, Lc(g("%s e. KEx" % Aa), "%s e. KEx" % Aa), R0, cq.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), NN,
                    cq.st("syl2anc", [Lc(g("%s e. _om" % Pp), "%s e. _om" % Pp), Lc(g("%s e. _om" % Qq), "%s e. _om" % Qq), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN),
                    Lc(g(KPS(Aa, NN)), KPS(Aa, NN)), "T", Lc(g("T e. %s" % D3), "T e. %s" % D3), Wz, wx)
        wD = cq.st("simpld", [wsh], "%s e. %s" % (Wz, D2))
        fiv = cq.st("syl", [wD, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (Wz, FIB("z"), FIB(Wz))), p.st("eqid", [], "%s = %s" % (FI, FI)),
                                                p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % CYz),
                                                              p.st("rabex", [p.st("fvex", [], "%s e. _V" % CO("D", "S", "T", PZw))], "%s e. _V" % CYz)], "%s e. _V" % FIB(Wz))],
                                     "( %s e. %s -> ( %s ` %s ) = %s )" % (Wz, D2, FI, Wz, FIB(Wz)))], "( %s ` %s ) = %s" % (FI, Wz, FIB(Wz)))
        return chy, wb, fiv, bb
    XQ = XTy("N", "G")
    KCT = lambda Fv, e, r: "( ( %s /\\ A. z' e. %s ( %s ` z' ) e. %s ) -> %s e. %s )" % (KPS(e, NYN), KXT(e, NYN, "S", r, "U"), Fv, KIg("( ( KBd ` %s ) ` %s )" % (e, NYN), "z'", "U"), KCU(e, NYN, Fv, "S", r, "U"), KIg(e, r, "U"))

    def cutyp(cc, chc, Fv, fvD, ral):
        """( cc.H -> KCU(dom_N, NYN, Fv, S, G, U) e. KIGU ) from ( cc.H -> Fv e. FD ) and the typing of Fv at the reached valuations;
        chc: the chain from c to cc (labels of c1 are lifted along chc[1:])"""
        Lx = lambda lab, st: up(p, lab, st, chc)
        Lx1 = lambda lab, st: up(p, lab, st, chc[1:])
        k = p.st("kcutyp", [], "( %s e. _om -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NYN, D1, D3, Fv, FD, D2, KCT(Fv, "e", "r")))
        k1 = cc.st("sylc", [Lx1(nY, "%s e. _om" % NYN), cc.st("jca", [cc.st("jca", [Lx(sS, "S e. %s" % D1), Lx(sU, "U e. %s" % D3)], "( S e. %s /\\ U e. %s )" % (D1, D3)), fvD], "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, Fv, FD)), k],
                   "A. e e. KEx A. r e. %s %s" % (D2, KCT(Fv, "e", "r")))
        k2 = cc.st("sylc", [cc.st("jca", [Lx1(dK, "%s e. KEx" % dmK("N")), Lx(gD, "G e. %s" % D2)], "( %s e. KEx /\\ G e. %s )" % (dmK("N"), D2)), k1,
                            p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (dmK("N"), KCT(Fv, "e", "r"), KCT(Fv, dmK("N"), "r"))),
                                            p.st("!cong", [], "( r = G -> ( %s <-> %s ) )" % (KCT(Fv, dmK("N"), "r"), KCT(Fv, dmK("N"), "G")))],
                                 "( ( %s e. KEx /\\ G e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (dmK("N"), D2, D2, KCT(Fv, "e", "r"), KCT(Fv, dmK("N"), "G")))],
                   KCT(Fv, dmK("N"), "G"))
        return cc.st("mpd", [cc.st("jca", [Lx1(kpdk, KPS(dmK("N"), NYN)), ral], "( %s /\\ A. z' e. %s ( %s ` z' ) e. %s )" % (KPS(dmK("N"), NYN), XQ, Fv, KIg(BK("N"), "z'", "U"))), k2],
                     "%s e. %s" % (KCU(dmK("N"), NYN, Fv, "S", "G", "U"), KIGU))

    def zD(cz, chz):
        zsh = xtsh2(p, cz, dmK("N"), up(p, dK, "%s e. KEx" % dmK("N"), chz), "G", up(p, gD, "G e. %s" % D2, [c.H] + chz), NYN, up(p, nY, "%s e. _om" % NYN, chz),
                    up(p, kpd, KPS(dmK("N"), NYN, "j"), chz), "U", up(p, sU, "U e. %s" % D3, [c.H] + chz), "z'", cz.get("z' e. %s" % XQ), kv="j")
        return cz.st("simpld", [zsh], "z' e. %s" % D2)
    FIBW = FIB(Wz)
    # Type: the children
    c12 = Ctx(p, (c1.t, "-. %s" % PRs))
    ch12 = [c1.H, c12.H]

    def ty_z(cz):
        chz = [c1.H, c12.H, cz.H]
        chy, wb, fiv, bb = child(cz, chz)
        npr = up(p, c12.get("-. %s" % PRs), "-. %s" % PRs, [c12.H, cz.H])
        fi2 = cz.st("eqtrd", [fiv, cz.st("syl", [npr, p.st("iffalse", [], "( -. %s -> %s = %s )" % (PRs, FIBW, CYz))], "%s = %s" % (FIBW, CYz))], "( %s ` %s ) = %s" % (FI, Wz, CYz))
        kb = cz.st("eqtrd", [wb, fi2], "%s = %s" % (KIg(BK("N"), "z'", "U"), CYz))
        fL = up(p, g("F e. LW"), "F e. LW", [c.H] + chz)
        cv = cz.st("syl", [fL, p.st("imaexg", [], "( F e. LW -> %s e. _V )" % CHz)], "%s e. _V" % CHz)
        fv = cz.st("syl2anc", [zD(cz, chz), cv, p.st("fvmptg", [p.st("!cong", [], "( q = z' -> ( F \" { <. N , ( q KTu %s ) >. } ) = %s )" % (NYN, CHz)), p.st("eqid", [], "%s = %s" % (CHF("N"), CHF("N")))],
                                                         "( ( z' e. %s /\\ %s e. _V ) -> ( %s ` z' ) = %s )" % (D2, CHz, CHF("N"), CHz))], "( %s ` z' ) = %s" % (CHF("N"), CHz))
        return cz.st("eleqtrrd", [cz.st("eqeltrd", [fv, chy], "( %s ` z' ) e. %s" % (CHF("N"), CYz)), kb], "( %s ` z' ) e. %s" % (CHF("N"), KIg(BK("N"), "z'", "U")))
    ral12 = ral_intro(p, c12, "z'", "z'", XQ, lambda z: "( %s ` %s ) e. %s" % (CHF("N"), z, KIg(BK("N"), z, "U")), ty_z)
    # CHF e. FD
    cfq = Ctx(p, (c12.t, "q e. %s" % D2))
    cfl = cfq.st("syl", [up(p, g("F e. LW"), "F e. LW", [c.H, c1.H, c12.H, cfq.H]), p.st("kuima", [], "( F e. LW -> ( F \" { <. N , ( q KTu %s ) >. } ) e. LW )" % NYN)],
                 "( F \" { <. N , ( q KTu %s ) >. } ) e. LW" % NYN)
    cff = p.st("fmptd", [cfl, p.st("eqid", [], "%s = %s" % (CHF("N"), CHF("N")))], "( %s -> %s : %s --> LW )" % (c12.H, CHF("N"), D2))
    cfm = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                         p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, CHF("N"), FD, CHF("N"), D2))], "( %s e. %s <-> %s : %s --> LW )" % (CHF("N"), FD, CHF("N"), D2))
    cfD = c12.st("mpbird", [cff, c12.st("a1i", [cfm], "( %s e. %s <-> %s : %s --> LW )" % (CHF("N"), FD, CHF("N"), D2))], "%s e. %s" % (CHF("N"), FD))
    cu12 = cutyp(c12, [c.H, c1.H, c12.H], CHF("N"), cfD, ral12)
    KC12 = KCU(dmK("N"), NYN, CHF("N"), "S", "G", "U")
    IN1 = "if ( %s , (/) , %s )" % (PRs, KC12)
    t1 = c12.st("syl", [up(p, nR, "N e. %s" % RPJ, ch12), p.st("iftrue", [], "( N e. %s -> %s = %s )" % (RPJ, FL, IN1))], "%s = %s" % (FL, IN1))
    t2 = c12.st("syl", [c12.get("-. %s" % PRs), p.st("iffalse", [], "( -. %s -> %s = %s )" % (PRs, IN1, KC12))], "%s = %s" % (IN1, KC12))
    m12 = in_dom(c12, [c.H, c1.H, c12.H], c12.st("eqeltrd", [c12.st("eqtrd", [t1, t2], "%s = %s" % (FL, KC12)), cu12], "%s e. %s" % (FL, KIGU)), FL)
    # Prop: (/) lies in the domain
    c11 = Ctx(p, (c1.t, PRs))
    ch11 = [c1.H, c11.H]

    def pr_z(cz):
        chz = [c1.H, c11.H, cz.H]
        chy, wb, fiv, bb = child(cz, chz)
        pr = up(p, c11.get(PRs), PRs, [c11.H, cz.H])
        IFC = "if ( %s = (/) , (/) , 1o )" % CYz
        f1 = cz.st("syl", [pr, p.st("iftrue", [], "( %s -> %s = %s )" % (PRs, FIBW, IFC))], "%s = %s" % (FIBW, IFC))
        ne = cz.st("neneqd", [cz.st("syl", [chy, p.st("ne0i", [], "( %s e. %s -> %s =/= (/) )" % (CHz, CYz, CYz))], "%s =/= (/)" % CYz)], "-. %s = (/)" % CYz)
        f2 = cz.st("syl", [ne, p.st("iffalse", [], "( -. %s = (/) -> %s = 1o )" % (CYz, IFC))], "%s = 1o" % IFC)
        kb = cz.st("eqtrd", [wb, cz.st("eqtrd", [fiv, cz.st("eqtrd", [f1, f2], "%s = 1o" % FIBW)], "( %s ` %s ) = 1o" % (FI, Wz))], "%s = 1o" % KIg(BK("N"), "z'", "U"))
        z0 = cz.st("syl", [zD(cz, chz), p.st("fvmpt", [p.st("!cong", [], "( z = z' -> (/) = (/) )"), p.st("eqid", [], "%s = %s" % (Z0F, Z0F)), p.st("0ex", [], "(/) e. _V")],
                                             "( z' e. %s -> ( %s ` z' ) = (/) )" % (D2, Z0F))], "( %s ` z' ) = (/)" % Z0F)
        e = cz.st("eqeltrd", [z0, cz.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o")], "( %s ` z' ) e. 1o" % Z0F)
        return cz.st("eleqtrrd", [e, kb], "( %s ` z' ) e. %s" % (Z0F, KIg(BK("N"), "z'", "U")))
    ral11 = ral_intro(p, c11, "z'", "z'", XQ, lambda z: "( %s ` %s ) e. %s" % (Z0F, z, KIg(BK("N"), z, "U")), pr_z)
    z0D = z0f_fd(p, c11)
    cu11 = cutyp(c11, [c.H, c1.H, c11.H], Z0F, z0D, ral11)
    KC11 = KCU(dmK("N"), NYN, Z0F, "S", "G", "U")
    K0B = lambda e, r: "( %s -> %s = (/) )" % (KPS(e, NYN), KCU(e, NYN, Z0F, "S", r, "U"))
    k0 = p.st("kcu0f", [], "( %s e. _om -> ( ( S e. %s /\\ U e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NYN, D1, D3, D2, K0B("e", "r")))
    L11c = lambda lab, st: up(p, lab, st, [c.H, c1.H, c11.H])
    L111 = lambda lab, st: up(p, lab, st, ch11)
    k01 = c11.st("sylc", [L111(nY, "%s e. _om" % NYN), c11.st("jca", [L11c(sS, "S e. %s" % D1), L11c(sU, "U e. %s" % D3)], "( S e. %s /\\ U e. %s )" % (D1, D3)), k0], "A. e e. KEx A. r e. %s %s" % (D2, K0B("e", "r")))
    k02 = c11.st("sylc", [c11.st("jca", [L111(dK, "%s e. KEx" % dmK("N")), L11c(gD, "G e. %s" % D2)], "( %s e. KEx /\\ G e. %s )" % (dmK("N"), D2)), k01,
                          p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (dmK("N"), K0B("e", "r"), K0B(dmK("N"), "r"))),
                                          p.st("!cong", [], "( r = G -> ( %s <-> %s ) )" % (K0B(dmK("N"), "r"), K0B(dmK("N"), "G")))],
                               "( ( %s e. KEx /\\ G e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (dmK("N"), D2, D2, K0B("e", "r"), K0B(dmK("N"), "G")))], K0B(dmK("N"), "G"))
    k03 = c11.st("mpd", [L111(kpdk, KPS(dmK("N"), NYN)), k02], "%s = (/)" % KC11)
    z11 = c11.st("eqeltrrd", [k03, cu11], "(/) e. %s" % KIGU)
    u1 = c11.st("syl", [L111(nR, "N e. %s" % RPJ), p.st("iftrue", [], "( N e. %s -> %s = %s )" % (RPJ, FL, IN1))], "%s = %s" % (FL, IN1))
    u2 = c11.st("syl", [c11.get(PRs), p.st("iftrue", [], "( %s -> %s = (/) )" % (PRs, IN1))], "%s = (/)" % IN1)
    m11 = in_dom(c11, [c.H, c1.H, c11.H], c11.st("eqeltrd", [c11.st("eqtrd", [u1, u2], "%s = (/)" % FL), z11], "%s e. %s" % (FL, KIGU)), FL)
    m1 = p.st("pm2.61dan", [m11, m12], "( %s -> %s e. %s )" % (c1.H, FL, DOMN))
    flD = p.st("pm2.61dan", [m1, m2], "( %s -> %s e. %s )" % (c.H, FL, DOMN))
    # the extended valuation is reached through suc N fields
    DOMg = "( %s i^i LW )" % KIg(DM("D", "J", "N"), "g", "U")
    IUs = "U_ g e. %s U_ y e. %s { ( g KCons y ) }" % (XTh("N", "U"), DOMg)
    XSH = "( ( ( S e. %s /\\ Z e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ N e. _om /\\ %s ) ) -> %s = %s )" % (D1, D2, D3, BJ, KPS(BJ, "suc N"), XTh("suc N", "U"), IUs)
    xs = c.st("syl2anc", [c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)), c.st("3jca", [bK, nO, kps1], "( %s e. KEx /\\ N e. _om /\\ %s )" % (BJ, KPS(BJ, "suc N"))),
                          p.st("kxtsnoc", [], XSH)], "%s = %s" % (XTh("suc N", "U"), IUs))
    IUG = "U_ y e. %s { ( G KCons y ) }" % DOMN
    sn = p.st("snid", [p.st("ovex", [], "%s e. _V" % GK_)], "%s e. { %s }" % (GK_, GK_))
    e1 = c.st("syl2anc", [flD, c.st("a1i", [sn], "%s e. { %s }" % (GK_, GK_)),
                          p.st("eliuni", [p.st("!cong", [], "( y = %s -> { ( G KCons y ) } = { %s } )" % (FL, GK_))], "( ( %s e. %s /\\ %s e. { %s } ) -> %s e. %s )" % (FL, DOMN, GK_, GK_, GK_, IUG))],
              "%s e. %s" % (GK_, IUG))
    e2 = c.st("syl2anc", [gX, e1, p.st("eliuni", [p.st("!cong", [], "( g = G -> U_ y e. %s { ( g KCons y ) } = %s )" % (DOMg, IUG))],
                                       "( ( G e. %s /\\ %s e. %s ) -> %s e. %s )" % (XTh("N", "U"), GK_, IUG, GK_, IUs))], "%s e. %s" % (GK_, IUs))
    gkX = c.st("eleqtrrd", [e2, xs], "%s e. %s" % (GK_, XTh("suc N", "U")))
    # ------------------------------------------------------------ blanking the extended valuation
    LHS = lambda m: "if ( ( %s e. suc N /\\ ( KSb ` <. suc N , suc %s >. ) e. %s ) , (/) , ( %s ` %s ) )" % (m, m, RPJ, GK_, m)
    RHS = lambda m: "( %s ` ( %s +o %s ) )" % (VQX, O, m)
    gV = c.st("elexd", [gD], "G e. _V")
    flV = c.st("elexd", [flD], "%s e. _V" % FL)
    ordn = c.st("syl", [nO, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N")
    # at (/)
    z0 = c.st("syl", [ordn, p.st("0elsuc", [], "( Ord N -> (/) e. suc N )")], "(/) e. suc N")
    s1o = c.st("a1i", [p.st("eqcomi", [p.st("df-1o", [], "1o = suc (/)")], "suc (/) = 1o")], "suc (/) = 1o")
    kb1 = c.st("eqtrd", [c.st("syl", [s1o, p.st("!cong", [], "( suc (/) = 1o -> ( KSb ` <. suc N , suc (/) >. ) = ( KSb ` <. suc N , 1o >. ) )")], "( KSb ` <. suc N , suc (/) >. ) = ( KSb ` <. suc N , 1o >. )"),
                         c.st("syl", [nO, p.st("ksb1", [], "( N e. _om -> ( KSb ` <. suc N , 1o >. ) = N )")], "( KSb ` <. suc N , 1o >. ) = N")], "( KSb ` <. suc N , suc (/) >. ) = N")
    C0 = "( (/) e. suc N /\\ ( KSb ` <. suc N , suc (/) >. ) e. %s )" % RPJ
    PS0 = "( KSb ` <. suc N , suc (/) >. ) e. %s" % RPJ
    b0a = c.st("syl", [z0, p.st("ibar", [], "( (/) e. suc N -> ( %s <-> %s ) )" % (PS0, C0))], "( %s <-> %s )" % (PS0, C0))
    b0b = c.st("eleq1d", [kb1], "( %s <-> N e. %s )" % (PS0, RPJ))
    cb0 = c.st("bitr3d", [b0a, b0b], "( %s <-> N e. %s )" % (C0, RPJ))
    gk0 = c.st("syl2anc", [gV, flV, p.st("kconsv0", [], "( ( G e. _V /\\ %s e. _V ) -> ( %s ` (/) ) = %s )" % (FL, GK_, FL))], "( %s ` (/) ) = %s" % (GK_, FL))
    ro = c.st("fveq2d", [c.st("syl", [oO, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (O, O, O))], "( %s +o (/) ) = %s" % (O, O))], "%s = ( %s ` %s )" % (RHS("(/)"), VQX, O))
    E0 = "%s = %s" % (LHS("(/)"), RHS("(/)"))
    # recursive field N: (/) on both sides
    ca = Ctx(p, (c.t, "N e. %s" % RPJ))
    cha = [c.H, ca.H]
    La = lambda lab, st: up(p, lab, st, cha)
    nRa = ca.get("N e. %s" % RPJ)
    hr1 = rsp_at(p, ca, "k", "N", RPJ, lambda k: "A. h e. %s %s C_ 1o" % (XTh(k, UTt), KIg(dmK(k), "h", UTt)), La(g(HR0), HR0), nRa)
    hr2 = rsp_at(p, ca, "h", SHQ("N"), XTh("N", UTt), lambda h: "%s C_ 1o" % KIg(dmK("N"), h, UTt), hr1, La(shK, "%s e. %s" % (SHQ("N"), XTh("N", UTt))))
    v1 = ca.st("elin1d", [La(vin, VQIN)], "( %s ` %s ) e. %s" % (VQX, O, KIg(DM("D", "J", "N"), SHQ("N"), UTt)))
    v2 = ca.st("sseldd", [hr2, v1], "( %s ` %s ) e. 1o" % (VQX, O))
    r0q = ca.st("sylib", [v2, p.st("el1o", [], "( ( %s ` %s ) e. 1o <-> ( %s ` %s ) = (/) )" % (VQX, O, VQX, O))], "( %s ` %s ) = (/)" % (VQX, O))
    ta = ca.st("syl", [ca.st("mpbird", [nRa, La(cb0, "( %s <-> N e. %s )" % (C0, RPJ))], C0), p.st("iftrue", [], "( %s -> %s = (/) )" % (C0, LHS("(/)")))], "%s = (/)" % LHS("(/)"))
    ea = ca.st("eqtr4d", [ta, ca.st("eqtrd", [La(ro, "%s = ( %s ` %s )" % (RHS("(/)"), VQX, O)), r0q], "%s = (/)" % RHS("(/)"))], E0)
    # non-recursive field N: the label's value
    cb = Ctx(p, (c.t, "-. N e. %s" % RPJ))
    chb = [c.H, cb.H]
    Lb = lambda lab, st: up(p, lab, st, chb)
    nc = cb.st("mtbird", [cb.get("-. N e. %s" % RPJ), Lb(cb0, "( %s <-> N e. %s )" % (C0, RPJ))], "-. %s" % C0)
    tb = cb.st("syl", [nc, p.st("iffalse", [], "( -. %s -> %s = ( %s ` (/) ) )" % (C0, LHS("(/)"), GK_))], "%s = ( %s ` (/) )" % (LHS("(/)"), GK_))
    fl2b = cb.st("syl", [cb.get("-. N e. %s" % RPJ), p.st("iffalse", [], "( -. N e. %s -> %s = ( %s ` %s ) )" % (RPJ, FL, VQX, O))], "%s = ( %s ` %s )" % (FL, VQX, O))
    eb = cb.st("eqtr4d", [cb.st("eqtrd", [cb.st("eqtrd", [tb, Lb(gk0, "( %s ` (/) ) = %s" % (GK_, FL))], "%s = %s" % (LHS("(/)"), FL)), fl2b], "%s = ( %s ` %s )" % (LHS("(/)"), VQX, O)),
                          Lb(ro, "%s = ( %s ` %s )" % (RHS("(/)"), VQX, O))], E0)
    e0 = p.st("pm2.61dan", [ea, eb], "( %s -> %s )" % (c.H, E0))
    # at suc l
    cm = Ctx(p, (c.t, "m e. _om"))
    cml = Ctx(p, (cm.t, "l e. _om"))
    chl = [c.H, cm.H, cml.H]
    Ll = lambda lab, st: up(p, lab, st, chl)
    lO = cml.get("l e. _om")
    nOl = Ll(nO, "N e. _om")
    gks = cml.st("syl3anc", [Ll(gV, "G e. _V"), Ll(flV, "%s e. _V" % FL), lO, p.st("kconsvs", [], "( ( G e. _V /\\ %s e. _V /\\ l e. _om ) -> ( %s ` suc l ) = ( G ` l ) )" % (FL, GK_))], "( %s ` suc l ) = ( G ` l )" % GK_)
    CS_ = "( suc l e. suc N /\\ ( KSb ` <. suc N , suc suc l >. ) e. %s )" % RPJ
    CP_ = "( l e. N /\\ ( KSb ` <. N , suc l >. ) e. %s )" % RPJ
    CM_ = "( l e. N /\\ ( KSb ` <. suc N , suc suc l >. ) e. %s )" % RPJ
    os1 = cml.st("bicomd", [cml.st("syl", [Ll(ordn, "Ord N"), p.st("ordsucelsuc", [], "( Ord N -> ( l e. N <-> suc l e. suc N ) )")], "( l e. N <-> suc l e. suc N )")], "( suc l e. suc N <-> l e. N )")
    bs1 = cml.st("anbi1d", [os1], "( %s <-> %s )" % (CS_, CM_))
    c3 = Ctx(p, (cml.t, "l e. N"))
    kss = c3.st("syl2anc", [up(p, nOl, "N e. _om", [cml.H, c3.H]), c3.get("l e. N"), p.st("ksbss", [], "( ( N e. _om /\\ l e. N ) -> ( KSb ` <. suc N , suc suc l >. ) = ( KSb ` <. N , suc l >. ) )")],
                "( KSb ` <. suc N , suc suc l >. ) = ( KSb ` <. N , suc l >. )")
    ke = c3.st("eleq1d", [kss], "( ( KSb ` <. suc N , suc suc l >. ) e. %s <-> ( KSb ` <. N , suc l >. ) e. %s )" % (RPJ, RPJ))
    ke2 = p.st("ex", [ke], "( %s -> ( l e. N -> ( ( KSb ` <. suc N , suc suc l >. ) e. %s <-> ( KSb ` <. N , suc l >. ) e. %s ) ) )" % (cml.H, RPJ, RPJ))
    bs2 = cml.st("pm5.32d", [ke2], "( %s <-> %s )" % (CM_, CP_))
    bs = cml.st("bitrd", [bs1, bs2], "( %s <-> %s )" % (CS_, CP_))
    IFP = "if ( %s , (/) , ( G ` l ) )" % CP_
    l1 = cml.st("ifbieq2d", [bs, gks], "%s = %s" % (LHS("suc l"), IFP))
    BLB = lambda v: "if ( ( %s e. N /\\ ( KSb ` <. N , suc %s >. ) e. %s ) , (/) , ( G ` %s ) )" % (v, v, RPJ, v)
    bl = cml.st("syl", [lO, p.st("fvmpt", [p.st("!cong", [], "( v = l -> %s = %s )" % (BLB("v"), BLB("l"))), p.st("eqid", [], "%s = %s" % (BL("G", "N"), BL("G", "N"))),
                                           p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("fvex", [], "( G ` l ) e. _V")], "%s e. _V" % IFP)], "( l e. _om -> ( %s ` l ) = %s )" % (BL("G", "N"), IFP))],
                "( %s ` l ) = %s" % (BL("G", "N"), IFP))
    sq = cml.st("syl", [lO, p.st("fvmpt", [p.st("!cong", [], "( v = l -> ( %s ` ( %s +o v ) ) = ( %s ` ( %s +o l ) ) )" % (VQX, KN, VQX, KN)), p.st("eqid", [], "%s = %s" % (SHQ("N"), SHQ("N"))),
                                           p.st("fvex", [], "( %s ` ( %s +o l ) ) e. _V" % (VQX, KN))], "( l e. _om -> ( %s ` l ) = ( %s ` ( %s +o l ) ) )" % (SHQ("N"), VQX, KN))],
                "( %s ` l ) = ( %s ` ( %s +o l ) )" % (SHQ("N"), VQX, KN))
    l2 = cml.st("eqtr3d", [bl, cml.st("eqtrd", [cml.st("fveq1d", [Ll(blg, "%s = %s" % (BL("G", "N"), SHQ("N")))], "( %s ` l ) = ( %s ` l )" % (BL("G", "N"), SHQ("N"))), sq],
                                      "( %s ` l ) = ( %s ` ( %s +o l ) )" % (BL("G", "N"), VQX, KN))], "%s = ( %s ` ( %s +o l ) )" % (IFP, VQX, KN))
    lhs1 = cml.st("eqtrd", [l1, l2], "%s = ( %s ` ( %s +o l ) )" % (LHS("suc l"), VQX, KN))
    oOl = Ll(oO, "%s e. _om" % O)
    r1 = cml.st("syl2anc", [oOl, lO, p.st("nnasuc", [], "( ( %s e. _om /\\ l e. _om ) -> ( %s +o suc l ) = suc ( %s +o l ) )" % (O, O, O))], "( %s +o suc l ) = suc ( %s +o l )" % (O, O))
    soOl = Ll(soO, "suc %s e. _om" % O)
    r2 = cml.st("oveq1d", [Ll(kno, "%s = suc %s" % (KN, O))], "( %s +o l ) = ( suc %s +o l )" % (KN, O))
    r3 = cml.st("syl2anc", [soOl, lO, p.st("nnacom", [], "( ( suc %s e. _om /\\ l e. _om ) -> ( suc %s +o l ) = ( l +o suc %s ) )" % (O, O, O))], "( suc %s +o l ) = ( l +o suc %s )" % (O, O))
    r4 = cml.st("syl2anc", [lO, oOl, p.st("nnasuc", [], "( ( l e. _om /\\ %s e. _om ) -> ( l +o suc %s ) = suc ( l +o %s ) )" % (O, O, O))], "( l +o suc %s ) = suc ( l +o %s )" % (O, O))
    r5 = cml.st("suceqd", [cml.st("syl2anc", [lO, oOl, p.st("nnacom", [], "( ( l e. _om /\\ %s e. _om ) -> ( l +o %s ) = ( %s +o l ) )" % (O, O, O))], "( l +o %s ) = ( %s +o l )" % (O, O))], "suc ( l +o %s ) = suc ( %s +o l )" % (O, O))
    r6 = cml.st("eqtrd", [cml.st("eqtrd", [cml.st("eqtrd", [r2, r3], "( %s +o l ) = ( l +o suc %s )" % (KN, O)), r4], "( %s +o l ) = suc ( l +o %s )" % (KN, O)), r5], "( %s +o l ) = suc ( %s +o l )" % (KN, O))
    r7 = cml.st("eqtr4d", [r6, r1], "( %s +o l ) = ( %s +o suc l )" % (KN, O))
    e1s = cml.st("eqtrd", [lhs1, cml.st("fveq2d", [r7], "( %s ` ( %s +o l ) ) = %s" % (VQX, KN, RHS("suc l")))], "%s = %s" % (LHS("suc l"), RHS("suc l")))
    # assemble pointwise
    EQ = lambda m: "%s = %s" % (LHS(m), RHS(m))
    jA = cm.st("syl5ibrcom", [up(p, e0, E0, [c.H, cm.H]), p.st("!cong", [], "( m = (/) -> ( %s <-> %s ) )" % (EQ("m"), EQ("(/)")))], "( m = (/) -> %s )" % EQ("m"))
    jB0 = cml.st("syl5ibrcom", [e1s, p.st("!cong", [], "( m = suc l -> ( %s <-> %s ) )" % (EQ("m"), EQ("suc l")))], "( m = suc l -> %s )" % EQ("m"))
    jB = p.st("rexlimdva", [jB0], "( %s -> ( E. l e. _om m = suc l -> %s ) )" % (cm.H, EQ("m")))
    jC = cm.st("syl", [cm.get("m e. _om"), p.st("nn0suc", [], "( m e. _om -> ( m = (/) \\/ E. l e. _om m = suc l ) )")], "( m = (/) \\/ E. l e. _om m = suc l )")
    pw = cm.st("mpjaod", [jA, jB, jC], EQ("m"))
    mm = p.st("mpteq2dva", [pw], "( %s -> ( m e. _om |-> %s ) = ( m e. _om |-> %s ) )" % (c.H, LHS("m"), RHS("m")))
    BLV = lambda v: "if ( ( %s e. suc N /\\ ( KSb ` <. suc N , suc %s >. ) e. %s ) , (/) , ( %s ` %s ) )" % (v, v, RPJ, GK_, v)
    cv1 = p.st("cbvmptv", [p.st("!cong", [], "( v = m -> %s = %s )" % (BLV("v"), BLV("m")))], "%s = ( m e. _om |-> %s )" % (BL(GK_, "suc N"), LHS("m")))
    cv2 = p.st("cbvmptv", [p.st("!cong", [], "( v = m -> ( %s ` ( %s +o v ) ) = ( %s ` ( %s +o m ) ) )" % (VQX, O, VQX, O))], "%s = ( m e. _om |-> %s )" % (SHQ("suc N"), RHS("m")))
    blq = c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cv1], "%s = ( m e. _om |-> %s )" % (BL(GK_, "suc N"), LHS("m"))), mm], "%s = ( m e. _om |-> %s )" % (BL(GK_, "suc N"), RHS("m"))),
                          c.st("a1i", [cv2], "%s = ( m e. _om |-> %s )" % (SHQ("suc N"), RHS("m")))], "%s = %s" % (BL(GK_, "suc N"), SHQ("suc N")))
    c.st("jca", [gkX, blq], KZS_C)
    p.done()


# binders e, c, q' of the recursion step function: none may be among the variables
# that ` kzlstep ` keeps distinct from its ` G ` , since ` G ` is instantiated with ` ZLn ( n ) `
MPF = "( e e. _om , c e. _V |-> ( c KCons %s ) )" % FLDgb("e", "c", "q'")
SEQ = "seqom ( %s , Z )" % MPF
ZLn = lambda n: "( %s ` %s )" % (SEQ, n)
CLn = lambda n: "( %s e. %s /\\ %s = %s )" % (ZLn(n), XTh(n, "U"), BL(ZLn(n), n), SHQ(n))
KZL_C = CLn(fJ)


def gen_kzlxt(upto=False):
    if upto:
        p = P("kzlm", "The fields' valuation after ` t ` fields, ` t <_ f ` , is reached through the constructor's first ` t ` field binders at ` U ` , and blanking its recursive positions gives the label's valuation shifted to the remaining fields.")
    else:
        p = P("kzlxt", "The fields' valuation built from a label and its children (Type: the iterated lambdas of the children at the recursive fields; Prop: ` (/) ` there) is reached through the constructor's field binders at ` U ` , and blanking its recursive positions gives the label's valuation.")
    CTX = tstr(KZL_CTX)
    PH = lambda m: "( %s -> ( %s C_ %s -> %s ) )" % (CTX, m, fJ, CLn(m))
    # base
    c = Ctx(p, KZL_CTX)
    g = c.get
    sS, sU, sZ, jM, g3, x1, ut = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm), g(G3), g("( 1st ` X ) = J"), g(UTD3)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    zV = c.st("elexd", [sZ], "Z e. _V")
    z0 = c.st("syl", [zV, p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQ, SEQ))], "( Z e. _V -> %s = Z )" % ZLn("(/)"))], "%s = Z" % ZLn("(/)"))
    XW = "<. S , <. Z , U >. >."
    xw = c.st("opelxpd", [sS, c.st("opelxpd", [sZ, sU], "<. Z , U >. e. ( %s X. %s )" % (D2, D3))], "%s e. ( %s X. ( %s X. %s ) )" % (XW, D1, D2, D3))
    k0 = c.st("syl2anc", [xw, bK, p.st("kxt0", [], "( ( %s e. ( %s X. ( %s X. %s ) ) /\\ %s e. KEx ) -> %s = { ( 1st ` ( 2nd ` %s ) ) } )" % (XW, D1, D2, D3, BJ, XTh("(/)", "U"), XW))],
              "%s = { ( 1st ` ( 2nd ` %s ) ) }" % (XTh("(/)", "U"), XW))
    uV = c.st("elexd", [sU], "U e. _V")
    sV = c.st("elexd", [sS], "S e. _V")
    zuV = c.st("a1i", [p.st("opex", [], "<. Z , U >. e. _V")], "<. Z , U >. e. _V")
    o2 = c.st("syl2anc", [sV, zuV, p.st("op2ndg", [], "( ( S e. _V /\\ <. Z , U >. e. _V ) -> ( 2nd ` %s ) = <. Z , U >. )" % XW)], "( 2nd ` %s ) = <. Z , U >." % XW)
    o1 = c.st("syl2anc", [zV, uV, p.st("op1stg", [], "( ( Z e. _V /\\ U e. _V ) -> ( 1st ` <. Z , U >. ) = Z )")], "( 1st ` <. Z , U >. ) = Z")
    o12 = c.st("eqtrd", [c.st("fveq2d", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. Z , U >. )" % XW), o1], "( 1st ` ( 2nd ` %s ) ) = Z" % XW)
    k0z = c.st("eqtrd", [k0, c.st("sneqd", [o12], "{ ( 1st ` ( 2nd ` %s ) ) } = { Z }" % XW)], "%s = { Z }" % XTh("(/)", "U"))
    zX0 = c.st("eleqtrrd", [c.st("syl", [zV, p.st("snidg", [], "( Z e. _V -> Z e. { Z } )")], "Z e. { Z }"), k0z], "Z e. %s" % XTh("(/)", "U"))
    # blanking at (/) , and the shift of the label's valuation by f
    vq = kasm.apply(p, c, "kvqxt", KVQXT_H, KVQXT_CX, {})
    vqX = cg(p, c, c.st("simpld", [vq], VQXT1), x1, X1, "J", VQXT1)
    vsh = xtsh2(p, c, BJ, bK, "Z", sZ, fJ, fO, kpb, UTt, ut, VQX, vqX)
    vqS = c.st("simprd", [vsh], "A. t e. _om ( %s ` ( %s +o t ) ) = ( Z ` t )" % (VQX, fJ))
    z0O = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    ka = c.st("syl2anc", [z0O, fO, p.st("ksbadd", [], "( ( (/) e. _om /\\ %s e. _om ) -> ( KSb ` <. ( (/) +o %s ) , (/) >. ) = %s )" % (fJ, fJ, fJ))], "( KSb ` <. ( (/) +o %s ) , (/) >. ) = %s" % (fJ, fJ))
    n0 = c.st("syl", [fO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (fJ, fJ, fJ))], "( (/) +o %s ) = %s" % (fJ, fJ))
    kf0 = c.st("eqtr3d", [c.st("syl", [n0, p.st("!cong", [], "( ( (/) +o %s ) = %s -> ( KSb ` <. ( (/) +o %s ) , (/) >. ) = ( KSb ` <. %s , (/) >. ) )" % (fJ, fJ, fJ, fJ))],
                                 "( KSb ` <. ( (/) +o %s ) , (/) >. ) = ( KSb ` <. %s , (/) >. )" % (fJ, fJ)), ka], "( KSb ` <. %s , (/) >. ) = %s" % (fJ, fJ))
    cm = Ctx(p, (c.t, "m e. _om"))
    mO = cm.get("m e. _om")
    B0 = lambda m: "if ( ( %s e. (/) /\\ ( KSb ` <. (/) , suc %s >. ) e. %s ) , (/) , ( Z ` %s ) )" % (m, m, RPJ, m)
    nm = cm.st("intnanrd", [cm.st("a1i", [p.st("noel", [], "-. m e. (/)")], "-. m e. (/)")], "-. ( m e. (/) /\\ ( KSb ` <. (/) , suc m >. ) e. %s )" % RPJ)
    pb = cm.st("syl", [nm, p.st("iffalse", [], "( -. ( m e. (/) /\\ ( KSb ` <. (/) , suc m >. ) e. %s ) -> %s = ( Z ` m ) )" % (RPJ, B0("m")))], "%s = ( Z ` m )" % B0("m"))
    S0 = lambda m: "( %s ` ( ( KSb ` <. %s , (/) >. ) +o %s ) )" % (VQX, fJ, m)
    ps1 = cm.st("fveq2d", [cm.st("oveq1d", [up(p, kf0, "( KSb ` <. %s , (/) >. ) = %s" % (fJ, fJ), [c.H, cm.H])], "( ( KSb ` <. %s , (/) >. ) +o m ) = ( %s +o m )" % (fJ, fJ))], "%s = ( %s ` ( %s +o m ) )" % (S0("m"), VQX, fJ))
    ps2 = rsp_at(p, cm, "t", "m", "_om", lambda t: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (VQX, fJ, t, t), up(p, vqS, "A. t e. _om ( %s ` ( %s +o t ) ) = ( Z ` t )" % (VQX, fJ), [c.H, cm.H]), mO)
    ps = cm.st("eqtrd", [ps1, ps2], "%s = ( Z ` m )" % S0("m"))
    pe = cm.st("eqtr4d", [pb, ps], "%s = %s" % (B0("m"), S0("m")))
    me = p.st("mpteq2dva", [pe], "( %s -> ( m e. _om |-> %s ) = ( m e. _om |-> %s ) )" % (c.H, B0("m"), S0("m")))
    cv1 = p.st("cbvmptv", [p.st("!cong", [], "( v = m -> %s = %s )" % (B0("v"), B0("m")))], "%s = ( m e. _om |-> %s )" % (BL("Z", "(/)"), B0("m")))
    cv2 = p.st("cbvmptv", [p.st("!cong", [], "( v = m -> %s = %s )" % (S0("v"), S0("m")))], "%s = ( m e. _om |-> %s )" % (SHQ("(/)"), S0("m")))
    blz = c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cv1], "%s = ( m e. _om |-> %s )" % (BL("Z", "(/)"), B0("m"))), me], "%s = ( m e. _om |-> %s )" % (BL("Z", "(/)"), S0("m"))),
                          c.st("a1i", [cv2], "%s = ( m e. _om |-> %s )" % (SHQ("(/)"), S0("m")))], "%s = %s" % (BL("Z", "(/)"), SHQ("(/)")))
    cz = "( Z e. %s /\\ %s = %s )" % (XTh("(/)", "U"), BL("Z", "(/)"), SHQ("(/)"))
    cl0z = c.st("jca", [zX0, blz], cz)
    cl0 = c.st("mpbird", [cl0z, c.st("syl", [z0, p.st("!cong", [], "( %s = Z -> ( %s <-> %s ) )" % (ZLn("(/)"), CLn("(/)"), cz))], "( %s <-> %s )" % (CLn("(/)"), cz))], CLn("(/)"))
    base = c.st("a1d", [cl0], "( (/) C_ %s -> %s )" % (fJ, CLn("(/)")))
    # step
    cs = Ctx(p, (("n e. _om", PH("n")), (KZL_CTX, "suc n C_ %s" % fJ)))
    gs = cs.get
    nO, ph, ss = gs("n e. _om"), gs(PH("n")), gs("suc n C_ %s" % fJ)
    nsf = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "n C_ suc n")], "n C_ suc n"), ss], "n C_ %s" % fJ)
    cln = cs.st("mpd", [nsf, cs.st("mpd", [gs(CTX), ph], "( n C_ %s -> %s )" % (fJ, CLn("n")))], CLn("n"))
    nF = cs.st("mpd", [ss, cs.st("syl", [nO, p.st("sucssel", [], "( n e. _om -> ( suc n C_ %s -> n e. %s ) )" % (fJ, fJ))], "( suc n C_ %s -> n e. %s )" % (fJ, fJ))], "n e. %s" % fJ)
    mS = {"N": "n", "G": ZLn("n")}
    zsX = cs.st("simpld", [cln], "%s e. %s" % (ZLn("n"), XTh("n", "U")))
    zsB = cs.st("simprd", [cln], "%s = %s" % (BL(ZLn("n"), "n"), SHQ("n")))
    st = kasm.apply(p, cs, "kzlstep", tinst(KZS_H, mS), tsub(KZS_C, mS), {"n e. %s" % fJ: nF, "%s e. %s" % (ZLn("n"), XTh("n", "U")): zsX, "%s = %s" % (BL(ZLn("n"), "n"), SHQ("n")): zsB})
    GKn = tsub(GK_, mS)
    sq = cs.st("syl", [nO, p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (SEQ, SEQ))], "( n e. _om -> %s = ( n %s %s ) )" % (ZLn("suc n"), MPF, ZLn("n")))], "%s = ( n %s %s )" % (ZLn("suc n"), MPF, ZLn("n")))
    # the step function at ( n , w ) for a set variable w , then w := ZLn ( n ) by vtoclg
    # (ovmpog cannot take ZLn ( n ) directly: it contains the binder c of MPF)
    GKw = "( w KCons %s )" % FLDgb("n", "w", "q'")
    GKq = "( %s KCons %s )" % (ZLn("n"), FLDgb("n", ZLn("n"), "q'"))
    Tw = lambda x, gk: "( n e. _om -> ( n %s %s ) = %s )" % (MPF, x, gk)
    ow = p.st("ovmpog", [p.st("!cong", [], "( e = n -> ( c KCons %s ) = ( c KCons %s ) )" % (FLDgb("e", "c", "q'"), FLDgb("n", "c", "q'"))),
                         p.st("!cong", [], "( c = w -> ( c KCons %s ) = %s )" % (FLDgb("n", "c", "q'"), GKw)), p.st("eqid", [], "%s = %s" % (MPF, MPF))],
              "( ( n e. _om /\\ w e. _V /\\ %s e. _V ) -> ( n %s w ) = %s )" % (GKw, MPF, GKw))
    tw = p.st("mp3an23", [p.st("vex", [], "w e. _V"), p.st("ovex", [], "%s e. _V" % GKw), ow], Tw("w", GKw))
    tz = p.st("vtoclg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (ZLn("n"), Tw("w", GKw), Tw(ZLn("n"), GKq))), tw], "( %s e. _V -> %s )" % (ZLn("n"), Tw(ZLn("n"), GKq)))
    tz2 = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % ZLn("n")), tz], Tw(ZLn("n"), GKq))
    ov0 = cs.st("syl", [nO, tz2], "( n %s %s ) = %s" % (MPF, ZLn("n"), GKq))
    cvq = p.st("cbvmptv", [p.st("!cong", [], "( q' = q -> ( F \" { <. n , ( q' KTu %s ) >. } ) = ( F \" { <. n , ( q KTu %s ) >. } ) )" % (NYK("n"), NYK("n")))], "%s = %s" % (CHFb("n", "q'"), CHFb("n", "q")))
    gkq = p.st("ax-mp", [cvq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (CHFb("n", "q'"), CHFb("n", "q"), GKq, GKn))], "%s = %s" % (GKq, GKn))
    ov = cs.st("eqtrd", [ov0, cs.st("a1i", [gkq], "%s = %s" % (GKq, GKn))], "( n %s %s ) = %s" % (MPF, ZLn("n"), GKn))
    zse = cs.st("eqtrd", [sq, ov], "%s = %s" % (ZLn("suc n"), GKn))
    CLS = tsub(KZS_C, mS)
    clsn = cs.st("mpbird", [st, cs.st("syl", [zse, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (ZLn("suc n"), GKn, CLn("suc n"), CLS))], "( %s <-> %s )" % (CLn("suc n"), CLS))], CLn("suc n"))
    s1 = p.st("ex", [clsn], "( ( n e. _om /\\ %s ) -> ( ( %s /\\ suc n C_ %s ) -> %s ) )" % (PH("n"), CTX, fJ, CLn("suc n")))
    s2 = p.st("expd", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    stp = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", fJ)]
    if upto:
        ft = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "t")]
        fin = p.st("finds", ft + [base, stp], "( t e. _om -> %s )" % PH("t"))
        ct = Ctx(p, (KZL_CTX, "t e. suc %s" % fJ))
        tS = ct.get("t e. suc %s" % fJ)
        fO2 = up(p, fO, "%s e. _om" % fJ, [c.H, ct.H])
        sfO = ct.st("syl", [fO2, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (fJ, fJ))], "suc %s e. _om" % fJ)
        tO = ct.st("syl2anc", [tS, sfO, p.st("elnn", [], "( ( t e. suc %s /\\ suc %s e. _om ) -> t e. _om )" % (fJ, fJ))], "t e. _om")
        tss = ct.st("mpbird", [tS, ct.st("syl2anc", [ct.st("syl", [tO, p.st("nnon", [], "( t e. _om -> t e. On )")], "t e. On"),
                                                     ct.st("syl", [fO2, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (fJ, fJ))], "%s e. On" % fJ),
                                                     p.st("onsssuc", [], "( ( t e. On /\\ %s e. On ) -> ( t C_ %s <-> t e. suc %s ) )" % (fJ, fJ, fJ))],
                                         "( t C_ %s <-> t e. suc %s )" % (fJ, fJ))], "t C_ %s" % fJ)
        ph = ct.st("syl", [tO, fin], PH("t"))
        ct.st("mpd", [tss, ct.st("mpd", [ct.get(CTX), ph], "( t C_ %s -> %s )" % (fJ, CLn("t")))], CLn("t"))
        p.done()
        return
    fin = p.st("finds", f + [base, stp], "( %s e. _om -> %s )" % (fJ, PH(fJ)))
    ph1 = c.st("syl", [fO, fin], PH(fJ))
    assert c.H == CTX
    ph2 = p.st("pm2.43i", [ph1], PH(fJ))
    p.st("mpi", [ph2, p.st("ssid", [], "%s C_ %s" % (fJ, fJ))], "( %s -> %s )" % (CTX, KZL_C))
    p.done()


if __name__ == "__main__":
    gen_kcu0f()
    gen_kzlstep()
    gen_kzlxt()
    gen_kzlxt(upto=True)
    open("k28d.msrc", "w").write("\n".join(kh.L) + "\n")
