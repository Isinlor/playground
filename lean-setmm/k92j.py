#!/usr/bin/env python3
"""v2 (k92, tenth part): ktwin1b, ` KTw ` 's into direction at one tree of
an auxiliary constructor ` J ` whose former has a Step 4b container.  ` J `
copies the constructor ` O ` of the Step 4b block ` E ` (no indices, sort
not zero at the level valuation ` L ` , one parameter instantiated by ` A ` ;
the model gives the former the value ` KVib ` at the witness ` W ` ); the
fields of ` J ` whose target is ` J ` 's own former are the recursive
positions of ` O ` , which have no binders.  With the induction hypothesis
on the children (k92f's ` C4 ` ), ` KTw ` of the tree is the tree with the
label ` <. O , ( CV_GW KTu fJ ) >. ` and the children's images ` ( G " { y } ) `
at the branches ` <. k , (/) >. ` , and lies in the template's value: the
converted valuation (every auxiliary child by ` Q ` ) is reached through
` O ` 's fields at ` U ` ( ` kxtcnvr ` with k92f's ` kqinfn ` , ` kqinfa ` ), its
blanking is reached at ` KUt ` ( ` kzrxt ` , under the hypotheses ` SNR ` ,
` SRC ` at the parameter valuation) and is the valuation converted by ` GW `
( ` kzrw ` ), so the label is a label ( ` klbin ` ) with the branches of
` kbrz ` ; the children lie in the coherent trees, which are the template's
value ( ` kstcob ` ); ` kcocl ` .  Writes k92j.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, D3, KPS, trep, up
from k13c import rsp_at, ral_intro
from k15b import dpr
from k40a import TGK
from k40c import G3 as G3A, g3_at
from k42c import BJ
from k42d import KZL_CTX, RPJ, fJ, PRs, Mm as MmA, CLn, XTh
from k24a import RP, LB, BR, CO, KXT, UT, RXbody, CXbody, ROOT, ZR
from k24b import G3, Bo, fo, KUT_H
from k24f import KZR_H, SNR, SRC
from k64b import RB, KXTCNVR_H, KXTCNVR_C
from k64c import KFLDINS_H, KFLDINS_C
import k65c
from k65c import SPdE, fO, PRd, TPJ, KISP, KITP
from k92a import SELF
import k92b
from k92c import KZLCV_H, ZLK, CVG as CVW, TREES, GDEF, BRH, TRH
from k92f import NF, AUX, BO, QQ, DVA, SDI, ZN, X0, KQINF_H, KQINF_C, GQ, CVQ, QF, FB, TPk, shfacts
from k92g import KSTCOB_H, KSTCOB
from k92h import KZRW_H, KZRW
from k92i import KLBIN_H, KLBIN
import k92d
del kh.L[:]

OJ = k65c.OJ
_used = set(tstr((KZLCV_H, NF, k65c.NG)).split())
Wv = [v for v in ("W", "H", "B", "V") if v not in _used][0]
mE = {"D": "E", "S": "L", "T": Wv, "Q": QQ}
HE = tinst(KSTCOB_H[0], mE)
assert tinst(KSTCOB_H[1], mE) == "-. %s" % PRd
PFX = "F e. PiL y e. ( %s \" { X } ) %s" % (k92b.BRX, k92b.TREES)
RPEO = RP("E", "O")
SELFJ = SELF("D", "J")
V0O = tinst(k92d.V0, {"D": "E"}).replace("( 1st ` X )", "O")
mZ = {"D": "E", "J": "O", "S": "L", "T": Wv, "Z": QQ}
SNRg, SRCg = tinst(SNR, mZ), tinst(SRC, mZ)
GV = [v for v in ("h", "q", "r", "f") if v not in set(SNRg.split()) | set(SRCg.split())][0]
SNRE, SRCE = trep(SNRg, "g", GV), trep(SRCg, "g", GV)
XF = "( X LWm F )"
QTW = "A. w e. %s ( Q ` w ) = %s" % (TREES, k92b.KTW("w"))
ME = dpr("E")["M"]
NGB = (HE, (("O e. %s" % ME, PFX), ("( M ` J ) = O", "%s = %s" % (fO, fJ)), ("-. %s" % PRd, TPJ, "%s e. KEx" % SPdE)),
       ((("%s e. K" % OJ, "-. %s e. N" % OJ), ("%s = %s" % (SELFJ, RPEO), V0O), (SNRE, SRCE)), (QTW, ("N e. _V", "M e. _V", "K e. _V"))))
KTWIN1B_H = (KZLCV_H, NF, NGB)
LBO = "<. O , ( %s KTu %s ) >." % (CVW(fJ, ZN), fJ)
TV = "( %s LWm LamL y e. ( %s X. { (/) } ) ( G \" { y } ) )" % (LBO, SELFJ)
KTWIN1B = "( %s = %s /\\ %s e. %s )" % (k92b.KTW(XF), TV, k92b.KTW(XF), KITP)
UTE = UT("E", Wv)
LBE = LB("E", "L", Wv, QQ)
BRE = BR("E", "L", Wv, QQ)
BRS = "( %s \" { %s } )" % (BRE, LBO)
COE = CO("E", "L", Wv, QQ)
RBQ = RB(CVQ(fJ, ZN), fJ, QQ)
RBW = RB(CVW(fJ, ZN), fJ, QQ)
XTO = lambda n, T: KXT(BO, n, "L", QQ, T)
FC = "( y1 e. %s |-> ( G \" { y1 } ) )" % BRS
KCOCL = ("( ( ( S e. ( _om ^m _om ) /\\ T e. ( ( LW ^m ( _om ^m _om ) ) ^m _om ) /\\ D e. _V ) /\\ ( Z e. ( LW ^m _om ) /\\ X e. ( KLb ` <. D , <. S , <. T , Z >. >. >. ) ) /\\ "
         "( F e. ( ( KCo ` <. D , <. S , <. T , Z >. >. >. ) ^m ( ( KBr ` <. D , <. S , <. T , Z >. >. >. ) \" { X } ) ) /\\ A. b e. ( ( KBr ` <. D , <. S , <. T , Z >. >. >. ) \" { X } ) "
         "( KRx ` <. D , <. S , <. T , <. Z , U. ( ( F ` b ) \" { (/) } ) >. >. >. >. ) = ( KCx ` <. D , <. S , <. T , <. Z , <. X , b >. >. >. >. >. ) ) ) -> "
         "( X LWm LamL y e. ( ( KBr ` <. D , <. S , <. T , Z >. >. >. ) \" { X } ) ( F ` y ) ) e. ( KCo ` <. D , <. S , <. T , Z >. >. >. ) )")
assert BO == Bo("E", "O") and fO == tinst(fo("J"), {"D": "E", "J": "O"})
assert KITP == "( ( KI ` ( C ` %s ) ) ` <. S , <. Z , U >. >. )" % OJ and KISP == "( ( KI ` %s ) ` <. L , <. %s , U >. >. )" % (SPdE, QQ)
assert tinst(KSTCOB, mE) == "%s = %s" % (KISP, COE)
assert tinst(RXbody("D", "S", "T", "Z", "A"), {"D": "E", "S": "L", "T": Wv, "Z": QQ}) == RXbody("E", "L", Wv, QQ, "A")
for _v in ("y1", "z1", "u1"):
    assert _v not in _used


def term_end(t, i):
    """the index after the balanced term starting at t[i]"""
    if t[i] not in ("(", "<.", "{"):
        return i + 1
    d = 0
    for j in range(i, len(t)):
        d += (t[j] in ("(", "<.", "{")) - (t[j] in (")", ">.", "}"))
        if d == 0:
            return j + 1
    raise ValueError(" ".join(t[i:i + 20]))


def bi_alpha(p, snew, sold):
    """|- ( snew <-> sold ) for sold = A. i e. R X , X = A. g e. B C or ( ph -> A. g e. B C ) , snew with GV for the bound g"""
    t = sold.split()
    assert t[:3] == ["A.", "i", "e."]
    r1 = term_end(t, 3)
    R1, rest = " ".join(t[3:r1]), t[r1:]

    def inner(x):
        assert x[:3] == ["A.", "g", "e."]
        b = term_end(x, 3)
        B, C = " ".join(x[3:b]), " ".join(x[b:])
        Cn = trep(C, "g", GV)
        return p.st("cbvralvw", [p.st("!cong", [], "( %s = g -> ( %s <-> %s ) )" % (GV, Cn, C))], "( A. %s e. %s %s <-> A. g e. %s %s )" % (GV, B, Cn, B, C)), "A. %s e. %s %s" % (GV, B, Cn), "A. g e. %s %s" % (B, C)
    if rest[0] == "A.":
        ib, xn, xo = inner(rest)
    else:
        assert rest[0] == "(" and rest[-1] == ")"
        k = next(j for j in range(1, len(rest)) if rest[j:j + 4] == ["->", "A.", "g", "e."])
        ant = " ".join(rest[1:k])
        ib0, xn0, xo0 = inner(rest[k + 1:-1])
        xn, xo = "( %s -> %s )" % (ant, xn0), "( %s -> %s )" % (ant, xo0)
        ib = p.st("imbi2i", [ib0], "( %s <-> %s )" % (xn, xo))
    assert "A. i e. %s %s" % (R1, xn) == snew and "A. i e. %s %s" % (R1, xo) == sold
    return p.st("ralbii", [ib], "( %s <-> %s )" % (snew, sold))


def ktw_val(p, c, sv):
    """( c.H -> KTw ( X LWm F ) = VGJ ) and the parts of VGJ"""
    g = c.get
    VX = trep(k92b.VAL, "a", "X")
    VF = trep(VX, "f", "F")
    VGv = " ".join("G" if t == "g" else t for t in VF.split())
    BX = "( %s \" { X } )" % k92b.BRX
    GK = "LamL x e. %s %s" % (BX, k92b.KTW("( F \" { x } )"))
    GQ_ = "LamL x e. %s ( Q ` ( F \" { x } ) )" % BX
    assert GDEF == "G = %s" % GQ_
    EQX = lambda x: "( Q ` ( F \" { %s } ) ) = %s" % (x, k92b.KTW("( F \" { %s } )" % x))

    def px(c2):
        ch = [c.H, c2.H]
        xB = c2.get("z1 e. %s" % BX)
        ft = rsp_at(p, c2, "b", "z1", BX, lambda b: "( F \" { %s } ) e. %s" % (b, TREES), up(p, g(TRH), TRH, ch), xB)
        return rsp_at(p, c2, "w", "( F \" { z1 } )", TREES, lambda w: "( Q ` %s ) = %s" % (w, k92b.KTW(w)), up(p, g(QTW), QTW, ch), ft)
    alx = ral_intro(p, c, "x", "z1", BX, EQX, px)
    lq = c.st("syl", [alx, p.st("lamleq", [], "( A. x e. %s %s -> %s = %s )" % (BX, EQX("x"), GQ_, GK))], "%s = %s" % (GQ_, GK))
    gk = c.st("eqtrd", [g(GDEF), lq], "G = %s" % GK)
    kt = kasm.apply(p, c, "ktweq", (k92b.CTX_V, ("X e. %s" % k92b.LBX, PFX, "G = %s" % GK)), "%s = %s" % (k92b.KTW(XF), VGv),
                    {"S e. _V": sv["S"], "T e. _V": sv["T"], "Z e. _V": sv["Z"], "G = %s" % GK: gk})
    VGJ = VGv.replace("( 1st ` X )", "J")
    vj = c.st("syl", [g("( 1st ` X ) = J"), p.st("!cong", [], "( ( 1st ` X ) = J -> %s = %s )" % (VGv, VGJ))], "%s = %s" % (VGv, VGJ))
    LBLJ = "<. ( M ` J ) , ( %s KTu %s ) >." % (ZLK(fJ), fJ)
    TREEJ = "( %s LWm LamL y e. ( %s X. { (/) } ) ( G \" { y } ) )" % (LBLJ, SELFJ)
    IF2J = "if ( %s e. K , %s , %s )" % (OJ, TREEJ, LBLJ)
    V0J = "if ( %s , (/) , %s )" % (PRs, IF2J)
    assert VGJ == "if ( %s e. LW , %s , (/) )" % (V0J, V0J), VGJ[:400]
    k1 = c.st("eqtrd", [kt, vj], "%s = %s" % (k92b.KTW(XF), VGJ))
    return k1, dict(VGJ=VGJ, V0J=V0J, IF2J=IF2J, TREEJ=TREEJ, LBLJ=LBLJ)


def rbq_xt(p, c):
    """( c.H -> RBQ e. KXt ( BO ) ( fJ ) ( L , QQ , U ) ) (kxtcnvr), QQ e. D2 , ZN e. D2 , fJ e. _om"""
    g = c.get
    sZ, sU, sS = g("Z e. %s" % D2), g("U e. %s" % D3), g("S e. %s" % D1)
    fOJ, bK, kpb = g3_at(p, c, "J", g("J e. %s" % MmA), g(G3A))
    zl = kasm.apply(p, c, "kmzlxt", KZL_CTX, CLn(fJ), {})
    zX = c.st("simpld", [zl], "%s e. %s" % (ZN, XTh(fJ, "U")))
    zD = c.st("simpld", [shfacts(p, c, sS, sU, sZ, bK, fJ, fOJ, kpb, ZN, zX)], "%s e. %s" % (ZN, D2))
    aK = g("A e. KEx")
    dvl = c.st("syl2anc", [aK, c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           p.st("kilw", [], "( ( A e. KEx /\\ ( S e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s e. LW )" % (D1, D2, D3, DVA))], "%s e. LW" % DVA)
    qd = c.st("syl2anc", [sZ, dvl, p.st("kconscl", [], "( ( Z e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, DVA, QQ, D2))], "%s e. %s" % (QQ, D2))
    mR = {"S": "S", "L": "L", "R": "Z", "Q": QQ, "T": "U", "U": "U", "E": BO, "F": BJ, "N": fJ, "Z": ZN, "G": GQ}
    HYPRi = tinst(KXTCNVR_H[2][1], mR)
    BODY = lambda k: tinst(HYPRi[len("A. k e. %s " % fJ):], {"k": k})
    assert HYPRi == "A. k e. %s %s" % (fJ, BODY("k"))

    def pt(ct):
        cd = Ctx(p, (ct.t, "%s e. %s" % (X0("t"), D2)))
        ca = Ctx(p, (cd.t, AUX("t")))
        cn = Ctx(p, (cd.t, "-. %s" % AUX("t")))
        ra = kasm.apply(p, ca, "kqinfa", (KQINF_H, AUX("t")), KQINF_C, {})
        rn = kasm.apply(p, cn, "kqinfn", (KQINF_H, "-. %s" % AUX("t")), KQINF_C, {})
        r = p.st("pm2.61dan", [ra, rn], "( %s -> %s )" % (cd.H, KQINF_C))
        return p.st("ex", [r], "( %s -> ( %s e. %s -> %s ) )" % (ct.H, X0("t"), D2, KQINF_C))
    assert BODY("t") == "( %s e. %s -> %s )" % (X0("t"), D2, KQINF_C)
    hyr = ral_intro(p, c, "k", "t", fJ, BODY, pt)
    kx = kasm.apply(p, c, "kxtcnvr", tinst(KXTCNVR_H, mR), tinst(KXTCNVR_C, mR),
                    {"%s e. %s" % (QQ, D2): qd, "%s e. KEx" % BJ: bK, KPS(BJ, fJ): kpb, "%s e. %s" % (ZN, XTh(fJ, "U")): zX, HYPRi: hyr, "%s e. _om" % fJ: fOJ})
    assert tinst(KXTCNVR_C, mR) == "%s e. %s" % (RBQ, XTO(fJ, "U"))
    return kx, qd, zD, fOJ


def lbo_lb(p, c, rbq, qd, zD, fOJ, ut):
    """( c.H -> LBO e. LBE ): the blanked converted valuation is reached at KUt and gives the label"""
    g = c.get
    foj = g("%s = %s" % (fO, fJ))
    fOo = c.st("eqeltrd", [foj, fOJ], "%s e. _om" % fO)
    oM = g("O e. %s" % ME)
    fE = lambda o: tinst(fo("J"), {"D": "E", "J": o})
    body = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (fE(o), Bo("E", o), KPS(Bo("E", o), fE(o)))
    G3E = tinst(G3, {"D": "E"})
    assert G3E == "A. o e. %s %s" % (ME, body("o"))
    go = rsp_at(p, c, "o", "O", ME, body, g(G3E), oM)
    boK = c.st("simp2d", [go], "%s e. KEx" % BO)
    kpo = c.st("simp3d", [go], KPS(BO, fO))
    rbo = c.st("mpbird", [rbq, c.st("syl", [foj, p.st("!cong", [], "( %s = %s -> ( %s e. %s <-> %s e. %s ) )" % (fO, fJ, RBQ, XTO(fO, "U"), RBQ, XTO(fJ, "U")))],
                                    "( %s e. %s <-> %s e. %s )" % (RBQ, XTO(fO, "U"), RBQ, XTO(fJ, "U")))], "%s e. %s" % (RBQ, XTO(fO, "U")))
    ZRx = lambda x: ZR("E", "O", x)
    KZC = "A. x e. %s %s e. %s" % (XTO(fO, "U"), ZRx("x"), XTO(fO, UTE))
    snr = c.st("sylib", [g(SNRE), bi_alpha(p, SNRE, SNRg)], SNRg)
    src = c.st("sylib", [g(SRCE), bi_alpha(p, SRCE, SRCg)], SRCg)
    kz = kasm.apply(p, c, "kzrxt", tinst(KZR_H, mZ), KZC,
                    {"%s e. %s" % (QQ, D2): qd, "%s e. %s" % (UTE, D3): ut, "%s e. _om" % fO: fOo, "%s e. KEx" % BO: boK, KPS(BO, fO): kpo, SNRg: snr, SRCg: src})
    zr = rsp_at(p, c, "x", RBQ, XTO(fO, "U"), lambda x: "%s e. %s" % (ZRx(x), XTO(fO, UTE)), kz, rbo)
    mW = {"V": ZN, "R": QQ}
    zw = kasm.apply(p, c, "kzrw", tinst(KZRW_H, mW), tinst(KZRW, mW), {"%s e. _om" % fJ: fOJ, "%s e. %s" % (ZN, D2): zD})
    assert tinst(KZRW, mW) == "%s = %s" % (ZRx(RBQ), RBW)
    rbw = c.st("eqeltrrd", [zw, zr], "%s e. %s" % (RBW, XTO(fO, UTE)))
    mL = {"D": "E", "S": "L", "T": Wv, "Z": QQ, "J": "O", "X": RBW}
    lb = kasm.apply(p, c, "klbin", tinst(KLBIN_H, mL), tinst(KLBIN, mL),
                    {"%s e. %s" % (UTE, D3): ut, "%s e. %s" % (QQ, D2): qd, "%s e. _om" % fO: fOo, "%s e. KEx" % BO: boK, KPS(BO, fO): kpo, "%s e. %s" % (RBW, XTO(fO, UTE)): rbw})
    TUo = "( %s KTu %s )" % (RBW, fO)
    TUj = "( %s KTu %s )" % (RBW, fJ)
    TUc = "( %s KTu %s )" % (CVW(fJ, ZN), fJ)
    assert tinst(KLBIN, mL) == "<. O , %s >. e. %s" % (TUo, LBE)
    t1 = c.st("syl", [foj, p.st("!cong", [], "( %s = %s -> %s = %s )" % (fO, fJ, TUo, TUj))], "%s = %s" % (TUo, TUj))
    t2 = c.st("syl3anc", [c.st("a1i", [kh.mptex(p, CVW(fJ, ZN))], "%s e. _V" % CVW(fJ, ZN)), c.st("elexd", [qd], "%s e. _V" % QQ), fOJ,
                          p.st("ktueqrb", [], "( ( %s e. _V /\\ %s e. _V /\\ %s e. _om ) -> %s = %s )" % (CVW(fJ, ZN), QQ, fJ, TUj, TUc))], "%s = %s" % (TUj, TUc))
    t3 = c.st("eqtrd", [t1, t2], "%s = %s" % (TUo, TUc))
    op = c.st("syl", [t3, p.st("!cong", [], "( %s = %s -> <. O , %s >. = %s )" % (TUo, TUc, TUo, LBO))], "<. O , %s >. = %s" % (TUo, LBO))
    return c.st("eqeltrd", [c.st("eqcomd", [op], "%s = <. O , %s >." % (LBO, TUo)), lb], "%s e. %s" % (LBO, LBE))


def brs_eq(p, c, lbo, qd):
    """( c.H -> BRS = ( SELFJ X. { (/) } ) ) ( kbrz )"""
    g = c.get
    oV = c.st("elexd", [g("O e. %s" % ME)], "O e. _V")
    TUc = "( %s KTu %s )" % (CVW(fJ, ZN), fJ)
    o1 = c.st("syl2anc", [oV, c.st("a1i", [p.st("ovex", [], "%s e. _V" % TUc)], "%s e. _V" % TUc),
                          p.st("op1stg", [], "( ( O e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = O )" % (TUc, LBO))], "( 1st ` %s ) = O" % LBO)
    mB = {"D": "E", "S": "L", "T": Wv, "Z": QQ, "X": LBO}
    V0X = tinst(k92d.V0, mB)
    assert V0X.replace("( 1st ` %s )" % LBO, "O") == V0O
    v0x = c.st("mpbird", [g(V0O), c.st("syl", [o1, p.st("!cong", [], "( ( 1st ` %s ) = O -> ( %s <-> %s ) )" % (LBO, V0X, V0O))], "( %s <-> %s )" % (V0X, V0O))], V0X)
    BZC = tinst(k92d.KBRZ_C, mB)
    RP1 = RP("E", "( 1st ` %s )" % LBO)
    assert BZC == "%s = ( %s X. { (/) } )" % (BRS, RP1)
    bz = kasm.apply(p, c, "kbrz", tinst(k92d.KBRZ_H, mB), BZC, {"%s e. %s" % (QQ, D2): qd, "%s e. %s" % (LBO, LBE): lbo, V0X: v0x})
    r1 = c.st("syl", [o1, p.st("!cong", [], "( ( 1st ` %s ) = O -> ( %s X. { (/) } ) = ( %s X. { (/) } ) )" % (LBO, RP1, RPEO))], "( %s X. { (/) } ) = ( %s X. { (/) } )" % (RP1, RPEO))
    r2 = c.st("xpeq1d", [c.st("eqcomd", [g("%s = %s" % (SELFJ, RPEO))], "%s = %s" % (RPEO, SELFJ))], "( %s X. { (/) } ) = ( %s X. { (/) } )" % (RPEO, SELFJ))
    return c.st("eqtrd", [c.st("eqtrd", [bz, r1], "%s = ( %s X. { (/) } )" % (BRS, RPEO)), r2], "%s = ( %s X. { (/) } )" % (BRS, SELFJ))


def kitp_isp(p, c, qd):
    """( c.H -> KITP = KISP ) (v1's template value at the recorded former applied to its parameters)"""
    g = c.get
    SHZ = "A. w e. _om ( Z ` ( (/) +o w ) ) = ( Z ` w )"

    def ps(cs):
        return cs.st("fveq2d", [cs.st("syl", [cs.get("s e. _om"), p.st("nna0r", [], "( s e. _om -> ( (/) +o s ) = s )")], "( (/) +o s ) = s")], "( Z ` ( (/) +o s ) ) = ( Z ` s )")
    shz = ral_intro(p, c, "w", "s", "_om", lambda w: "( Z ` ( (/) +o %s ) ) = ( Z ` %s )" % (w, w), ps)
    mT = {"A": "( C ` %s )" % OJ, "B": SPdE, "D": "A", "Y": "I", "K": "(/)", "S": "S", "X": "Z", "U": "U", "Z": "Z"}
    RB0 = RB("Z", "(/)", QQ)
    tv = kasm.apply(p, c, "kfldins", tinst(KFLDINS_H, mT), tinst(KFLDINS_C, mT), {"(/) e. _om": c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), SHZ: shz})
    assert tinst(KFLDINS_C, mT) == "%s = ( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (KITP, SPdE, SDI, RB0)
    rb0 = c.st("syl", [qd, p.st("krb0", [], "( %s e. %s -> %s = %s )" % (QQ, D2, RB0, QQ))], "%s = %s" % (RB0, QQ))
    KM = "( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (SPdE, SDI, QQ)
    lq = c.st("eqtr4d", [c.st("syl", [g("L = %s" % SDI), p.st("!cong", [], "( L = %s -> %s = %s )" % (SDI, KISP, KM))], "%s = %s" % (KISP, KM)),
                         c.st("syl", [rb0, p.st("!cong", [], "( %s = %s -> ( ( KI ` %s ) ` <. %s , <. %s , U >. >. ) = %s )" % (RB0, QQ, SPdE, SDI, RB0, KM))], "( ( KI ` %s ) ` <. %s , <. %s , U >. >. ) = %s" % (SPdE, SDI, RB0, KM))],
              "%s = ( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (KISP, SPdE, SDI, RB0))
    return c.st("eqtr4d", [tv, lq], "%s = %s" % (KITP, KISP))


def children(p, c, brs, kco):
    """( c.H -> FC e. ( COE ^m BRS ) ) , ( c.H -> A. y e. BRS ( FC ` y ) = ( G " { y } ) )"""
    g = c.get
    c3 = Ctx(p, (c.t, "y1 e. %s" % BRS))
    ch = [c.H, c3.H]
    L = lambda lab, st: up(p, lab, st, ch)
    yB = c3.get("y1 e. %s" % BRS)
    SX = "( %s X. { (/) } )" % SELFJ
    yS = c3.st("eleqtrd", [yB, L(brs, "%s = %s" % (BRS, SX))], "y1 e. %s" % SX)
    K1 = "( 1st ` y1 )"
    kS = c3.st("syl", [yS, p.st("xp1st", [], "( y1 e. %s -> %s e. %s )" % (SX, K1, SELFJ))], "%s e. %s" % (K1, SELFJ))
    k2 = c3.st("syl", [c3.st("syl", [yS, p.st("xp2nd", [], "( y1 e. %s -> ( 2nd ` y1 ) e. { (/) } )" % SX)], "( 2nd ` y1 ) e. { (/) }"),
                       p.st("elsni", [], "( ( 2nd ` y1 ) e. { (/) } -> ( 2nd ` y1 ) = (/) )")], "( 2nd ` y1 ) = (/)")
    yk = c3.st("eqtrd", [c3.st("syl", [yS, p.st("1st2nd2", [], "( y1 e. %s -> y1 = <. %s , ( 2nd ` y1 ) >. )" % (SX, K1))], "y1 = <. %s , ( 2nd ` y1 ) >." % K1),
                         c3.st("opeq2d", [k2], "<. %s , ( 2nd ` y1 ) >. = <. %s , (/) >." % (K1, K1))], "y1 = <. %s , (/) >." % K1)
    SCb = lambda k: "%s = %s" % (TGK("D", "J", k), OJ)
    assert SELFJ == "{ k e. %s | %s }" % (RPJ, SCb("k"))
    el = c3.st("sylib", [kS, p.st("elrab", [p.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (K1, SCb("k"), SCb(K1)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (K1, SELFJ, K1, RPJ, SCb(K1)))],
                "( %s e. %s /\\ %s )" % (K1, RPJ, SCb(K1)))
    kR = c3.st("simpld", [el], "%s e. %s" % (K1, RPJ))
    tg = c3.st("simprd", [el], SCb(K1))
    BX = "( %s \" { X } )" % k92b.BRX
    bk = rsp_at(p, c3, "k", K1, RPJ, lambda k: "<. %s , (/) >. e. %s" % (k, BX), L(g(BRH), BRH), kR)
    yX = c3.st("eqeltrd", [yk, bk], "y1 e. %s" % BX)
    GQ_ = "LamL x e. %s ( Q ` ( F \" { x } ) )" % BX
    gi = c3.st("imaeq1d", [L(g(GDEF), GDEF)], "( G \" { y1 } ) = ( %s \" { y1 } )" % GQ_)
    lb = c3.st("syl", [yX, p.st("lamlbeta", [p.st("!cong", [], "( x = y1 -> ( Q ` ( F \" { x } ) ) = ( Q ` ( F \" { y1 } ) ) )")],
                                 "( y1 e. %s -> ( %s \" { y1 } ) = ( Q ` ( F \" { y1 } ) ) )" % (BX, GQ_))], "( %s \" { y1 } ) = ( Q ` ( F \" { y1 } ) )" % GQ_)
    qk = c3.st("syl", [yk, p.st("!cong", [], "( y1 = <. %s , (/) >. -> ( Q ` ( F \" { y1 } ) ) = %s )" % (K1, QF(FB(K1))))], "( Q ` ( F \" { y1 } ) ) = %s" % QF(FB(K1)))
    gq = c3.st("eqtrd", [c3.st("eqtrd", [gi, lb], "( G \" { y1 } ) = ( Q ` ( F \" { y1 } ) )"), qk], "( G \" { y1 } ) = %s" % QF(FB(K1)))
    C4B = lambda k: "( -. %s e. N -> ( %s e. ( ( KI ` %s ) ` <. S , <. Z , U >. >. ) /\\ %s e. KEx ) )" % (TGK("D", "J", k), QF(FB(k)), TPk(k), TPk(k))
    C4 = NF[1][0]
    assert C4 == "A. k e. %s %s" % (RPJ, C4B("k"))
    c4 = rsp_at(p, c3, "k", K1, RPJ, C4B, L(g(C4), C4), kR)
    ntg = c3.st("mtbird", [L(g("-. %s e. N" % OJ), "-. %s e. N" % OJ), c3.st("eleq1d", [tg], "( %s e. N <-> %s e. N )" % (TGK("D", "J", K1), OJ))], "-. %s e. N" % TGK("D", "J", K1))
    KIK = "( ( KI ` %s ) ` <. S , <. Z , U >. >. )" % TPk(K1)
    qin = c3.st("simpld", [c3.st("mpd", [ntg, c4], "( %s e. %s /\\ %s e. KEx )" % (QF(FB(K1)), KIK, TPk(K1)))], "%s e. %s" % (QF(FB(K1)), KIK))
    assert TPk(K1) == "( C ` %s )" % TGK("D", "J", K1)
    ki = c3.st("syl", [tg, p.st("!cong", [], "( %s = %s -> %s = %s )" % (TGK("D", "J", K1), OJ, KIK, KITP))], "%s = %s" % (KIK, KITP))
    qco = c3.st("eleqtrd", [c3.st("eleqtrd", [qin, ki], "%s e. %s" % (QF(FB(K1)), KITP)), L(kco, "%s = %s" % (KITP, COE))], "%s e. %s" % (QF(FB(K1)), COE))
    gin = c3.st("eqeltrd", [gq, qco], "( G \" { y1 } ) e. %s" % COE)
    ff = p.st("fmptd", [gin, p.st("eqid", [], "%s = %s" % (FC, FC))], "( %s -> %s : %s --> %s )" % (c.H, FC, BRS, COE))
    bV = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % BRE), p.st("imaexg", [], "( %s e. _V -> %s e. _V )" % (BRE, BRS))], "%s e. _V" % BRS)
    em = p.st("mp2an", [p.st("fvex", [], "%s e. _V" % COE), bV, p.st("elmapg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( %s e. ( %s ^m %s ) <-> %s : %s --> %s ) )" % (COE, BRS, FC, COE, BRS, FC, BRS, COE))],
              "( %s e. ( %s ^m %s ) <-> %s : %s --> %s )" % (FC, COE, BRS, FC, BRS, COE))
    fm = c.st("sylibr", [ff, em], "%s e. ( %s ^m %s )" % (FC, COE, BRS))
    GIN = lambda y: "( G \" { %s } ) e. %s" % (y, COE)
    agy = c.st("sylib", [p.st("ralrimiva", [gin], "( %s -> A. y1 e. %s %s )" % (c.H, BRS, GIN("y1"))),
                         p.st("cbvralvw", [p.st("!cong", [], "( y1 = y -> ( %s <-> %s ) )" % (GIN("y1"), GIN("y")))], "( A. y1 e. %s %s <-> A. y e. %s %s )" % (BRS, GIN("y1"), BRS, GIN("y")))],
               "A. y e. %s %s" % (BRS, GIN("y")))
    FV = lambda y: "( %s ` %s ) = ( G \" { %s } )" % (FC, y, y)

    def pf(c5):
        yB5 = c5.get("u1 e. %s" % BRS)
        g5 = rsp_at(p, c5, "y", "u1", BRS, GIN, up(p, agy, "A. y e. %s %s" % (BRS, GIN("y")), [c.H, c5.H]), yB5)
        e1 = c5.st("a1i", [p.st("eqid", [], "%s = %s" % (FC, FC))], "%s = %s" % (FC, FC))
        e2 = p.st("adantl", [p.st("!cong", [], "( y1 = u1 -> ( G \" { y1 } ) = ( G \" { u1 } ) )")], "( ( %s /\\ y1 = u1 ) -> ( G \" { y1 } ) = ( G \" { u1 } ) )" % c5.H)
        return p.st("fvmptd", [e1, e2, yB5, g5], "( %s -> %s )" % (c5.H, FV("u1")))
    alf = ral_intro(p, c, "y", "u1", BRS, FV, pf)
    return fm, alf


QD0 = "%s = (/)" % dpr("D")["Q"]
KRX0_H = (("D e. _V", "S e. _V"), ("T e. _V", "Z e. _V", "A e. _V"), QD0)
KRX0 = "( KRx ` <. D , <. S , <. T , <. Z , A >. >. >. >. ) = (/)"
KCX0_H = (("D e. _V", "S e. _V"), ("T e. _V", "Z e. _V", "X e. _V"), QD0)
KCX0 = "( KCx ` <. D , <. S , <. T , <. Z , X >. >. >. >. ) = (/)"


def gen_k0(lab, desc, H, C, vlab, A, body):
    """KRx / KCx without indices: the map on no indices is empty"""
    p = P(lab, desc)
    c = Ctx(p, H)
    g = c.get
    Qd = dpr("D")["Q"]
    DS = c.st("jca", [g("D e. _V"), g("S e. _V")], "( D e. _V /\\ S e. _V )")
    TZA = c.st("3jca", [g("T e. _V"), g("Z e. _V"), g("%s e. _V" % A)], "( T e. _V /\\ Z e. _V /\\ %s e. _V )" % A)
    M = body("D", "S", "T", "Z", A)
    LHS = C.split(" = (/)")[0]
    v = c.st("syl2anc", [DS, TZA, p.st(vlab, [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) ) -> %s = %s )" % (A, LHS, M))], "%s = %s" % (LHS, M))
    head = "( i e. %s |-> " % Qd
    assert M.startswith(head)
    M0 = "( i e. (/) |-> %s" % M[len(head):]
    z = c.st("eqtrd", [c.st("syl", [g(QD0), p.st("mpteq1", [], "( %s -> %s = %s )" % (QD0, M, M0))], "%s = %s" % (M, M0)), c.st("a1i", [p.st("mpt0", [], "%s = (/)" % M0)], "%s = (/)" % M0)], "%s = (/)" % M)
    c.st("eqtrd", [v, z], C)
    p.done()


def rxcx(p, c, qd):
    """( c.H -> A. b e. BRS RX ( root of FC ` b ) = CX ( <. LBO , b >. ) ): both are maps on no indices ( krx0 , kcx0 )"""
    g = c.get
    Qe = dpr("E")["Q"]
    q0 = g("%s = (/)" % Qe)
    eV, lV = g("E e. _V"), c.st("elexd", [g("L e. %s" % D1)], "L e. _V")
    wV, qV = c.st("elexd", [g("%s e. %s" % (Wv, D3))], "%s e. _V" % Wv), c.st("elexd", [qd], "%s e. _V" % QQ)
    RXu = lambda b: "( KRx ` <. E , <. L , <. %s , <. %s , %s >. >. >. >. )" % (Wv, QQ, ROOT("( %s ` %s )" % (FC, b)))
    CXu = lambda b: "( KCx ` <. E , <. L , <. %s , <. %s , <. %s , %s >. >. >. >. >. )" % (Wv, QQ, LBO, b)
    BODY = lambda b: "%s = %s" % (RXu(b), CXu(b))

    def pb(c2):
        ch = [c.H, c2.H]
        L_ = lambda lab, st: up(p, lab, st, ch)
        RT = ROOT("( %s ` u1 )" % FC)
        rtV = c2.st("a1i", [p.st("uniex", [p.st("ax-mp", [p.st("fvex", [], "( %s ` u1 ) e. _V" % FC), p.st("imaexg", [], "( ( %s ` u1 ) e. _V -> ( ( %s ` u1 ) \" { (/) } ) e. _V )" % (FC, FC))],
                                                     "( ( %s ` u1 ) \" { (/) } ) e. _V" % FC)], "%s e. _V" % RT)], "%s e. _V" % RT)
        XB = "<. %s , u1 >." % LBO
        xV = c2.st("a1i", [p.st("opex", [], "%s e. _V" % XB)], "%s e. _V" % XB)
        F = {"E e. _V": L_(eV, "E e. _V"), "L e. _V": L_(lV, "L e. _V"), "%s e. _V" % Wv: L_(wV, "%s e. _V" % Wv), "%s e. _V" % QQ: L_(qV, "%s e. _V" % QQ), "%s = (/)" % Qe: L_(q0, "%s = (/)" % Qe)}
        mR = {"D": "E", "S": "L", "T": Wv, "Z": QQ, "A": RT}
        F["%s e. _V" % RT] = rtV
        r0 = kasm.apply(p, c2, "krx0", tinst(KRX0_H, mR), tinst(KRX0, mR), F)
        mX = {"D": "E", "S": "L", "T": Wv, "Z": QQ, "X": XB}
        F["%s e. _V" % XB] = xV
        x0 = kasm.apply(p, c2, "kcx0", tinst(KCX0_H, mX), tinst(KCX0, mX), F)
        assert tinst(KRX0, mR) == "%s = (/)" % RXu("u1") and tinst(KCX0, mX) == "%s = (/)" % CXu("u1")
        return c2.st("eqtr4d", [r0, x0], BODY("u1"))
    return ral_intro(p, c, "b", "u1", BRS, BODY, pb)


def gen_ktwin1b():
    p = P("ktwin1b", "v2: ` KTw ` of a tree of an auxiliary constructor copying a constructor of a Step 4b container, whose auxiliary children convert into the templates' values, is the tree with the recorded constructor's label and the converted children, and lies in the template's value of its former.")
    c = Ctx(p, KTWIN1B_H)
    g = c.get
    sv = {"S": c.st("elexd", [g("S e. %s" % D1)], "S e. _V"), "T": c.st("elexd", [g("T e. %s" % D3)], "T e. _V"), "Z": c.st("elexd", [g("Z e. %s" % D2)], "Z e. _V")}
    k1, V = ktw_val(p, c, sv)
    rbq, qd, zD, fOJ = rbq_xt(p, c)
    ut = kasm.apply(p, c, "kutd3", tinst(KUT_H, {"D": "E", "T": Wv}), "%s e. %s" % (UTE, D3), {})
    lbo = lbo_lb(p, c, rbq, qd, zD, fOJ, ut)
    brs = brs_eq(p, c, lbo, qd)
    kk = kitp_isp(p, c, qd)
    kco = c.st("eqtrd", [kk, kasm.apply(p, c, "kstcob", tinst(KSTCOB_H, mE), tinst(KSTCOB, mE), {})], "%s = %s" % (KITP, COE))
    fm, alf = children(p, c, brs, kco)
    rc = rxcx(p, c, qd)
    mC = {"S": "L", "T": Wv, "D": "E", "Z": QQ, "X": LBO, "F": FC}
    RXu = lambda b: "( KRx ` <. E , <. L , <. %s , <. %s , %s >. >. >. >. )" % (Wv, QQ, ROOT("( %s ` %s )" % (FC, b)))
    CXu = lambda b: "( KCx ` <. E , <. L , <. %s , <. %s , <. %s , %s >. >. >. >. >. )" % (Wv, QQ, LBO, b)
    H1s = "( L e. %s /\\ %s e. %s /\\ E e. _V )" % (D1, Wv, D3)
    H2s = "( %s e. %s /\\ %s e. %s )" % (QQ, D2, LBO, LBE)
    H3s = "( %s e. ( %s ^m %s ) /\\ A. b e. %s %s = %s )" % (FC, COE, BRS, BRS, RXu("b"), CXu("b"))
    HH = "( %s /\\ %s /\\ %s )" % (H1s, H2s, H3s)
    LG1 = "LamL y e. %s ( %s ` y )" % (BRS, FC)
    TVc = "( %s LWm %s )" % (LBO, LG1)
    CC = tinst(KCOCL, mC)
    assert CC == "( %s -> %s e. %s )" % (HH, TVc, COE)
    h1 = c.st("3jca", [g("L e. %s" % D1), g("%s e. %s" % (Wv, D3)), g("E e. _V")], H1s)
    hh = c.st("3jca", [h1, c.st("jca", [qd, lbo], H2s), c.st("jca", [fm, rc], H3s)], HH)
    kc = c.st("syl", [hh, p.st("kcocl", [], CC)], "%s e. %s" % (TVc, COE))
    SX = "( %s X. { (/) } )" % SELFJ
    LG2 = "LamL y e. %s ( G \" { y } )" % BRS
    LG3 = "LamL y e. %s ( G \" { y } )" % SX
    l1 = c.st("syl", [alf, p.st("lamleq", [], "( A. y e. %s ( %s ` y ) = ( G \" { y } ) -> %s = %s )" % (BRS, FC, LG1, LG2))], "%s = %s" % (LG1, LG2))
    l2 = c.st("syl", [brs, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BRS, SX, LG2, LG3))], "%s = %s" % (LG2, LG3))
    assert TV == "( %s LWm %s )" % (LBO, LG3)
    tvq = c.st("oveq2d", [c.st("eqtrd", [l1, l2], "%s = %s" % (LG1, LG3))], "%s = %s" % (TVc, TV))
    tvk = c.st("eleqtrrd", [c.st("eqeltrrd", [tvq, kc], "%s e. %s" % (TV, COE)), kco], "%s e. %s" % (TV, KITP))
    kil = c.st("syl2anc", [g("%s e. KEx" % SPdE), c.st("3jca", [g("L e. %s" % D1), qd, g("U e. %s" % D3)], "( L e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, QQ, D2, D3)),
                           p.st("kilw", [], "( ( %s e. KEx /\\ ( L e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s e. LW )" % (SPdE, D1, QQ, D2, D3, KISP))], "%s e. LW" % KISP)
    tvl = c.st("syl2anc", [c.st("eqeltrd", [kk, kil], "%s e. LW" % KITP), tvk, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (KITP, TV, KITP, TV))], "%s e. LW" % TV)
    zc = kasm.apply(p, c, "kzlcw", KZLCV_H, "%s = %s" % (ZLK(fJ), CVW(fJ, ZN)), {})
    TUz = "( %s KTu %s )" % (ZLK(fJ), fJ)
    TUc = "( %s KTu %s )" % (CVW(fJ, ZN), fJ)
    lj = c.st("opeq12d", [g("( M ` J ) = O"), c.st("oveq1d", [zc], "%s = %s" % (TUz, TUc))], "%s = %s" % (V["LBLJ"], LBO))
    assert V["TREEJ"] == "( %s LWm %s )" % (V["LBLJ"], LG3)
    tj = c.st("oveq1d", [lj], "%s = %s" % (V["TREEJ"], TV))
    i2 = c.st("iftrued", [g("%s e. K" % OJ)], "%s = %s" % (V["IF2J"], V["TREEJ"]))
    i1 = c.st("iffalsed", [g("-. %s" % PRs)], "%s = %s" % (V["V0J"], V["IF2J"]))
    v0 = c.st("eqtrd", [c.st("eqtrd", [i1, i2], "%s = %s" % (V["V0J"], V["TREEJ"])), tj], "%s = %s" % (V["V0J"], TV))
    vg = c.st("iftrued", [c.st("eqeltrd", [v0, tvl], "%s e. LW" % V["V0J"])], "%s = %s" % (V["VGJ"], V["V0J"]))
    kv = c.st("eqtrd", [c.st("eqtrd", [k1, vg], "%s = %s" % (k92b.KTW(XF), V["V0J"])), v0], "%s = %s" % (k92b.KTW(XF), TV))
    c.st("jca", [kv, c.st("eqeltrd", [kv, tvk], "%s e. %s" % (k92b.KTW(XF), KITP))], KTWIN1B)
    p.done()


if __name__ == "__main__":
    gen_k0("krx0", "Without indices, the root index values of a tree are the empty map.", KRX0_H, KRX0, "krxval", "A", RXbody)
    gen_k0("kcx0", "Without indices, the index values a branch asks are the empty map.", KCX0_H, KCX0, "kcxval", "X", CXbody)
    gen_ktwin1b()
    open("k92j.msrc", "w").write("\n".join(kh.L) + "\n")
