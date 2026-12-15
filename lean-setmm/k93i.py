#!/usr/bin/env python3
"""v2 (k93, ninth part): kontob2, ` KTw ` 's onto direction at one tree of a
Step 4b container.  For a label ` P ` of the container ` E ` whose
constructor ` O ` is copied by the auxiliary constructor ` J ` (whose former
` x ` has the container), children ` G ` (coherent trees) that have
preimages among ` x ` 's coherent trees, and the induction hypothesis for
the values of rank below ` P ` 's: ` kvqxt ` reads off the label's valuation
` v ` , reached through ` O ` 's fields at ` KUt ` ; ` kzrxtr ` fills its
recursive positions with the children (their domains at ` U ` are ` x ` 's
template value, ` kfldkic ` , the coherent trees, ` kstcob ` ), which gives a
fields valuation of ` O ` at ` U ` whose blanking is ` v ` ; ` kontob1 ` at it
(the preimages of its values: the children's by hypothesis, the label's
values' by the induction hypothesis, being of smaller rank than ` P ` ) gives
a coherent tree of ` x ` whose image is the tree ` ( P LWm LamL y ( G ` y ) ) `
(the label from ` v ` , the branches by ` kbrz ` ).  Writes k93i.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, up, trep, rw, eq_sub, KI, W
from k13c import rsp_at, ral_intro
from k24a import VQ, KXT, Bo, RP, LBbody
from k24b import KVQXT_H, KUT_H, G3, fo
import k24f
from k40a import TGK
from k40c import G3 as G3A, g3_at
from k42d import RPJ, fJ, Mm
from k57a import leaves_of
from k63a import D1, D2, D3, DM_
from k65c import fO, OJ, KITP
from k66b import COt, RF, KIC, nest, CEX, Glob
from k67c import MINJ
from k68b import VNP
from k69a import VNI
import k92b
import k92d
from k92f import QQ, SDI, AUX, BO
from k92g import KSTCOB_H, KSTCOB
import k92j
from k92j import GV, bi_alpha, kitp_isp, ME, RPEO, SELFJ, V0O, Wv as WvJ
from k92l import KTWIN_H, NLB
from k92o import EXTRA
from k93b import NLW, FX, PRE, PRB, PRQ, QT, XTQ, qq_d, pj_at
from k93f import KONTOB1_H, KONTOB1_C, YB, SRE
from k93g import KZRR_H, KZRR_C, FLn, SR1, CR
from k93h import KFK_H, KFK_C, XTH
del kh.L[:]

KTW = k92b.KTW
# the witness of the container's value: H ( k92j 's W is the record map here )
Wv = "H"
RWH = lambda s_: trep(s_, WvJ, Wv)
HEL = [RWH(l) for l in leaves_of(k92j.HE)]
NLBh = [RWH(l) for l in NLB]
SNRE, SNRg = RWH(k92j.SNRE), RWH(k92j.SNRg)
mZ = dict(k92j.mZ, T=Wv)
mE = dict(k92j.mE, T=Wv)
UTE, LBE, BRE, COE = RWH(k92j.UTE), RWH(k92j.LBE), RWH(k92j.BRE), RWH(k92j.COE)
BASE = (KTWIN_H, ((MINJ, VNI, VNP), nest(NLW)), (("L = %s" % SDI, "( M ` J ) = O"), ("J e. %s" % Mm, "E e. _V")))
SR1g = tinst(SR1, mZ)
SR1E = trep(SR1g, "g", GV)
_B = set(leaves_of(BASE))
MORE = []
for _l in list(EXTRA) + NLBh + HEL + ["-. %s e. N" % OJ, "%s e. K" % OJ, SRE, SR1E]:
    if _l not in _B and _l not in MORE:
        MORE.append(_l)
BRA = "( %s \" { P } )" % BRE
GF = "G e. ( %s ^m %s )" % (COE, BRA)
PRG = "A. b e. %s E. v e. %s ( %s = %s /\\ %s = ( G ` b ) )" % (BRA, COt, RF("v"), OJ, KTW("v"))
IHA = "A. y ( ( rank ` y ) e. ( rank ` P ) -> %s )" % PRE("y")
KONTOB2_H = (BASE, nest(MORE), (("P e. %s" % LBE, "( 1st ` P ) = O"), (GF, PRG), IHA))
TREE = "( P LWm LamL y e. %s ( G ` y ) )" % BRA
KONTOB2B = lambda t: "( %s = %s /\\ %s = %s )" % (RF(t), OJ, KTW(t), TREE)
KONTOB2_C = "E. v e. %s %s" % (COt, KONTOB2B("v"))
_HT = set(tstr(BASE).split()) | set(" ".join(MORE).split())
assert "P" not in _HT and "G" not in _HT and Wv not in set(tstr(BASE).split())
CF = "( j e. _om |-> ( G ` <. j , (/) >. ) )"
mK = dict(mZ, C=CF)
fE = lambda o: tinst(fo("o"), {"D": "E", "o": o})
assert fE("O") == fO and Bo("E", "O") == BO and tinst(k24f.BJ, mK) == BO and tinst(k24f.fJ, mK) == fO and tinst(k24f.RPJ, mK) == RPEO
assert KITP == KIC(OJ)
FLE = lambda x: tinst(tinst(FLn(k24f.fJ, "x"), mK), {"x": x})
ZRE = lambda x: tinst(tinst(k24f.ZRn(k24f.fJ, "x"), mK), {"x": x})
XTO = lambda n, T: KXT(BO, n, "L", QQ, T)


def gen_kontob2():
    p = P("kontob2", "v2: a tree of a Step 4b container whose children have preimages among the coherent trees of an auxiliary former with the container, and whose label's values have preimages by the induction hypothesis, has a preimage under ` KTw ` .")
    c = Ctx(p, KONTOB2_H)
    g = c.get
    jM = g("J e. %s" % Mm)
    fOJ, bK, kpb = g3_at(p, c, "J", jM, g(G3A))
    pL, p1, gF, prg, iha = g("P e. %s" % LBE), g("( 1st ` P ) = O"), g(GF), g(PRG), g(IHA)
    nOJ, sre = g("-. %s e. N" % OJ), g(SRE)
    foj = g("%s = %s" % (fO, fJ))
    fOo = c.st("eqeltrd", [foj, fOJ], "%s e. _om" % fO)
    qd = qq_d(p, c)
    oM = g("O e. %s" % ME)
    body = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (fE(o), Bo("E", o), KPS(Bo("E", o), fE(o)))
    G3E = tinst(G3, {"D": "E"})
    assert G3E == "A. o e. %s %s" % (ME, body("o"))
    go = rsp_at(p, c, "o", "O", ME, body, g(G3E), oM)
    boK = c.st("simp2d", [go], "%s e. KEx" % BO)
    kpo = c.st("simp3d", [go], KPS(BO, fO))
    ut = kasm.apply(p, c, "kutd3", tinst(KUT_H, {"D": "E", "T": Wv}), "%s e. %s" % (UTE, D3), {})
    # the label's valuation ( kvqxt ) and the label as a pair
    mV = {"D": "E", "S": "L", "T": Wv, "Z": QQ, "X": "P"}
    VQP = VQ("E", "L", Wv, QQ, "P")
    O1 = "( 1st ` P )"
    XTq = KXT(Bo("E", O1), fE(O1), "L", QQ, UTE)
    TU1 = "( 2nd ` P ) = ( %s KTu %s )" % (VQP, fE(O1))
    kv = kasm.apply(p, c, "kvqxt", tinst(KVQXT_H, mV), "( %s e. %s /\\ %s )" % (VQP, XTq, TU1), {"%s e. %s" % (QQ, D2): qd})
    vX, VX = rw(p, c, c.st("simpld", [kv], "%s e. %s" % (VQP, XTq)), "%s e. %s" % (VQP, XTq), p1, O1, "O")
    assert VX == "%s e. %s" % (VQP, XTO(fO, UTE))
    v2P, V2P = rw(p, c, c.st("simprd", [kv], TU1), TU1, p1, O1, "O")
    assert V2P == "( 2nd ` P ) = ( %s KTu %s )" % (VQP, fO)
    LBB = tinst(LBbody("D", "S", "T", "Z"), {"D": "E", "S": "L", "T": Wv, "Z": QQ})
    assert LBB.startswith("LamL o e. %s " % ME)
    LBo = lambda o: tinst(LBB[len("LamL o e. %s " % ME):], {"o": o})
    lV = c.st("elexd", [g("L e. %s" % D1)], "L e. _V")
    wV = c.st("elexd", [g("%s e. %s" % (Wv, D3))], "%s e. _V" % Wv)
    qV = c.st("elexd", [qd], "%s e. _V" % QQ)
    lbv = c.st("syl22anc", [g("E e. _V"), lV, wV, qV, p.st("klbval", [], "( ( ( E e. _V /\\ L e. _V ) /\\ ( %s e. _V /\\ %s e. _V ) ) -> %s = %s )" % (Wv, QQ, LBE, LBB))], "%s = %s" % (LBE, LBB))
    pB = c.st("eleqtrd", [pL, lbv], "P e. %s" % LBB)
    LI = "( P = <. ( 1st ` P ) , ( 2nd ` P ) >. /\\ ( ( 1st ` P ) e. %s /\\ ( 2nd ` P ) e. %s ) )" % (ME, LBo(O1))
    pp = c.st("simpld", [c.st("syl", [pB, p.st("lamlinv", [p.st("!cong", [], "( o = %s -> %s = %s )" % (O1, LBo("o"), LBo(O1)))], "( P e. %s -> %s )" % (LBB, LI))], LI)],
              "P = <. ( 1st ` P ) , ( 2nd ` P ) >.")
    PR2 = "<. ( 1st ` P ) , ( 2nd ` P ) >."
    ro = p.st("rankopel2", [p.st("fvex", [], "( 1st ` P ) e. _V"), p.st("fvex", [], "( 2nd ` P ) e. _V")], "( rank ` ( 2nd ` P ) ) e. ( rank ` %s )" % PR2)
    r2p = c.st("eleqtrrd", [c.st("a1i", [ro], "( rank ` ( 2nd ` P ) ) e. ( rank ` %s )" % PR2), c.st("fveq2d", [pp], "( rank ` P ) = ( rank ` %s )" % PR2)], "( rank ` ( 2nd ` P ) ) e. ( rank ` P )")
    ordp = p.st("ax-mp", [p.st("rankon", [], "( rank ` P ) e. On"), p.st("eloni", [], "( ( rank ` P ) e. On -> Ord ( rank ` P ) )")], "Ord ( rank ` P )")
    # the branches ( kbrz )
    mB = {"D": "E", "S": "L", "T": Wv, "Z": QQ, "X": "P"}
    V0X = tinst(k92d.V0, mB)
    assert trep(V0X, O1, "O") == V0O
    v0x = c.st("mpbird", [g(V0O), c.st("syl", [p1, p.st("!cong", [], "( %s = O -> ( %s <-> %s ) )" % (O1, V0X, V0O))], "( %s <-> %s )" % (V0X, V0O))], V0X)
    BZC = tinst(k92d.KBRZ_C, mB)
    RP1 = RP("E", O1)
    assert BZC == "%s = ( %s X. { (/) } )" % (BRA, RP1)
    bz = kasm.apply(p, c, "kbrz", tinst(k92d.KBRZ_H, mB), BZC, {"%s e. %s" % (QQ, D2): qd, V0X: v0x})
    SXE = "( %s X. { (/) } )" % RPEO
    brae = c.st("eqtrd", [bz, c.st("syl", [p1, p.st("!cong", [], "( %s = O -> ( %s X. { (/) } ) = %s )" % (O1, RP1, SXE))], "( %s X. { (/) } ) = %s" % (RP1, SXE))], "%s = %s" % (BRA, SXE))
    gfn = c.st("syl", [gF, p.st("elmapi", [], "( %s -> G : %s --> %s )" % (GF, BRA, COE))], "G : %s --> %s" % (BRA, COE))
    # the template value of x is the coherent trees
    kco = c.st("eqtrd", [kitp_isp(p, c, qd), kasm.apply(p, c, "kstcob", tinst(KSTCOB_H, mE), tinst(KSTCOB, mE), {})], "%s = %s" % (KIC(OJ), COE))
    jV = c.st("elexd", [jM], "J e. _V")
    rps = c.st("syl2anc", [Glob(p, c).vD, jV, p.st("kmrpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, fJ))], "%s C_ %s" % (RPJ, fJ))
    SCk = lambda k: "%s = %s" % (TGK("D", "J", k), OJ)
    TGF = "A. k e. %s %s e. dom ( 1st ` D )" % (RPJ, TGK("D", "J", "k"))
    pj = pj_at(p, c, set([TGF]))

    def self_facts(cx, chain, k, kE):
        """from kE : ( cx.H -> k e. RPEO ) : k e. RPJ , TGK = OJ , AUX ( k ) , k e. fJ"""
        kS = cx.st("eleqtrrd", [kE, up(p, sre, SRE, chain)], "%s e. %s" % (k, SELFJ))
        el = cx.st("sylib", [kS, p.st("elrab", [p.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (k, SCk("k"), SCk(k)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (k, SELFJ, k, RPJ, SCk(k)))],
                     "( %s e. %s /\\ %s )" % (k, RPJ, SCk(k)))
        kR = cx.st("simpld", [el], "%s e. %s" % (k, RPJ))
        tgo = cx.st("simprd", [el], SCk(k))
        nT = cx.st("mtbird", [up(p, nOJ, "-. %s e. N" % OJ, chain), cx.st("eleq1d", [tgo], "( %s e. N <-> %s e. N )" % (TGK("D", "J", k), OJ))], "-. %s e. N" % TGK("D", "J", k))
        ax = cx.st("jca", [kR, nT], AUX(k))
        kF = cx.st("sseldd", [up(p, rps, "%s C_ %s" % (RPJ, fJ), chain), kR], "%s e. %s" % (k, fJ))
        return kR, tgo, ax, kF

    def child_at(cx, chain, k, kE):
        """( cx.H -> ( CF ` k ) = ( G ` <. k , (/) >. ) ) and ( cx.H -> <. k , (/) >. e. BRA ) and the value in COE"""
        kO = cx.st("syl2anc", [cx.st("sseldd", [up(p, rps, "%s C_ %s" % (RPJ, fJ), chain), self_facts(cx, chain, k, kE)[0]], "%s e. %s" % (k, fJ)), up(p, fOJ, "%s e. _om" % fJ, chain),
                               p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (k, fJ, fJ, k))], "%s e. _om" % k)
        GK = "( G ` <. %s , (/) >. )" % k
        cf = cx.st("syl", [kO, p.st("fvmpt", [p.st("!cong", [], "( j = %s -> ( G ` <. j , (/) >. ) = %s )" % (k, GK)), p.st("eqid", [], "%s = %s" % (CF, CF)), p.st("fvex", [], "%s e. _V" % GK)],
                                    "( %s e. _om -> ( %s ` %s ) = %s )" % (k, CF, k, GK))], "( %s ` %s ) = %s" % (CF, k, GK))
        z0 = p.st("snid", [p.st("0ex", [], "(/) e. _V")], "(/) e. { (/) }")
        ox = cx.st("sylibr", [cx.st("jca", [kE, cx.st("a1i", [z0], "(/) e. { (/) }")], "( %s e. %s /\\ (/) e. { (/) } )" % (k, RPEO)),
                              p.st("opelxp", [], "( <. %s , (/) >. e. %s <-> ( %s e. %s /\\ (/) e. { (/) } ) )" % (k, SXE, k, RPEO))], "<. %s , (/) >. e. %s" % (k, SXE))
        ob = cx.st("eleqtrrd", [ox, up(p, brae, "%s = %s" % (BRA, SXE), chain)], "<. %s , (/) >. e. %s" % (k, BRA))
        gc = cx.st("ffvelcdmd", [up(p, gfn, "G : %s --> %s" % (BRA, COE), chain), ob], "%s e. %s" % (GK, COE))
        return cf, ob, gc, kO
    # the children's domains at U ( kzrxtr 's CR )
    XTi = lambda i: XTO(i, "U")
    KDi = lambda i, h: KI(DM_(BO, i), W("L", h, "U"))
    CRB = lambda i, h: "( %s ` %s ) e. ( %s i^i LW )" % (CF, i, KDi(i, h))
    CRg = tinst(CR, mK)
    assert CRg == "A. i e. %s A. g e. %s %s" % (RPEO, XTi("i"), CRB("i", "g"))
    i0, h0 = "i0", "h0"
    assert i0 not in _HT and h0 not in _HT

    def pi_(ci):
        chi = [c.H, ci.H]
        iE = ci.get("%s e. %s" % (i0, RPEO))

        def ph_(ch_):
            chh = chi + [ch_.H]
            iEh = up(p, iE, "%s e. %s" % (i0, RPEO), [ci.H, ch_.H])
            kR, tgo, ax, kF = self_facts(ch_, chh, i0, iEh)
            hX = ch_.get("%s e. %s" % (h0, XTi(i0)))
            mF = {FX: i0, "H": h0}
            assert tinst(XTH, mF) == XTi(i0)
            kfk = kasm.apply(p, ch_, "kfldkic", tinst(KFK_H, mF), tinst(KFK_C, mF), {"%s e. %s" % (i0, fJ): kF, AUX(i0): ax, "%s e. %s" % (h0, XTi(i0)): hX})
            TGi = TGK("D", "J", i0)
            assert tinst(KFK_C, mF) == "%s = %s" % (KDi(i0, h0), KIC(TGi))
            cf, _ob, gc, _kO = child_at(ch_, chh, i0, iEh)
            kic = ch_.st("syl", [tgo, p.st("!cong", [], "( %s = %s -> %s = %s )" % (TGi, OJ, KIC(TGi), KIC(OJ)))], "%s = %s" % (KIC(TGi), KIC(OJ)))
            kd = ch_.st("eqtrd", [ch_.st("eqtrd", [kfk, kic], "%s = %s" % (KDi(i0, h0), KIC(OJ))), up(p, kco, "%s = %s" % (KIC(OJ), COE), chh)], "%s = %s" % (KDi(i0, h0), COE))
            cin = ch_.st("eleqtrrd", [ch_.st("eqeltrd", [cf, gc], "( %s ` %s ) e. %s" % (CF, i0, COE)), kd], "( %s ` %s ) e. %s" % (CF, i0, KDi(i0, h0)))
            # in LW : the template value is a set of LW
            tgD = rsp_at(p, ch_, "k", i0, RPJ, lambda k: "%s e. dom ( 1st ` D )" % TGK("D", "J", k), up(p, pj[TGF], TGF, chh), kR)
            nT = ch_.st("simprd", [ax], "-. %s e. N" % TGi)
            cx_ = ch_.st("mpd", [nT, rsp_at(p, ch_, "e", TGi, "dom ( 1st ` D )", lambda e: "( -. %s e. N -> ( C ` %s ) e. KEx )" % (e, e), up(p, g(CEX), CEX, chh), tgD)], "( C ` %s ) e. KEx" % TGi)
            SZU = "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)
            kl = ch_.st("syl2anc", [cx_, ch_.st("3jca", [up(p, g("S e. %s" % D1), "S e. %s" % D1, chh), up(p, g("Z e. %s" % D2), "Z e. %s" % D2, chh), up(p, g("U e. %s" % D3), "U e. %s" % D3, chh)], SZU),
                                    p.st("kilw", [], "( ( ( C ` %s ) e. KEx /\\ %s ) -> %s e. LW )" % (TGi, SZU, KIC(TGi)))], "%s e. LW" % KIC(TGi))
            cl = ch_.st("syl2anc", [kl, ch_.st("eleqtrd", [cin, kfk], "( %s ` %s ) e. %s" % (CF, i0, KIC(TGi))),
                                    p.st("lwel", [], "( ( %s e. LW /\\ ( %s ` %s ) e. %s ) -> ( %s ` %s ) e. LW )" % (KIC(TGi), CF, i0, KIC(TGi), CF, i0))], "( %s ` %s ) e. LW" % (CF, i0))
            return ch_.st("elind", [cin, cl], CRB(i0, h0))
        return ral_intro(p, ci, "g", h0, XTi(i0), lambda h: CRB(i0, h), ph_)
    crg = ral_intro(p, c, "i", i0, RPEO, lambda i: "A. g e. %s %s" % (XTi(i), CRB(i, "g")), pi_)
    # kzrxtr : the filled valuation
    snr = c.st("sylib", [g(SNRE), bi_alpha(p, SNRE, SNRg)], SNRg)
    sr1 = c.st("sylib", [g(SR1E), bi_alpha(p, SR1E, SR1g)], SR1g)
    KZH = tinst(KZRR_H, mK)
    FBx = lambda x: "( %s e. %s /\\ %s = %s )" % (FLE(x), XTO(fO, "U"), ZRE(FLE(x)), x)
    KZC = tinst(KZRR_C, mK)
    assert KZC == "A. x e. %s %s" % (XTO(fO, UTE), FBx("x"))
    kz = kasm.apply(p, c, "kzrxtr", KZH, KZC, {"%s e. %s" % (QQ, D2): qd, "%s e. %s" % (UTE, D3): ut, "%s e. KEx" % BO: boK, "%s e. _om" % fO: fOo, KPS(BO, fO): kpo,
                                               SNRg: snr, SR1g: sr1, CRg: crg})
    fv = rsp_at(p, c, "x", VQP, XTO(fO, UTE), FBx, kz, vX)
    FLX = FLE(VQP)
    xU = c.st("simpld", [fv], "%s e. %s" % (FLX, XTO(fO, "U")))
    zrx = c.st("simprd", [fv], "%s = %s" % (ZRE(FLX), VQP))
    XQ = "%s e. %s" % (FLX, XTQ)
    assert XTQ == XTO(fJ, "U")
    xq = c.st("eleqtrd", [xU, c.st("syl", [foj, p.st("!cong", [], "( %s = %s -> %s = %s )" % (fO, fJ, XTO(fO, "U"), XTQ))], "%s = %s" % (XTO(fO, "U"), XTQ))], XQ)
    # the value of the filled valuation at an index
    IFX = lambda u: "if ( ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s ) , ( %s ` ( KSb ` <. %s , suc %s >. ) ) , ( %s ` %s ) )" % (u, fO, fO, u, RPEO, CF, fO, u, VQP, u)
    assert FLX == "( u1 e. _om |-> %s )" % IFX("u1")

    def flx_at(cx, chain, I, iO):
        return cx.st("syl2anc", [iO, cx.st("a1i", [p.st("ifex", [p.st("fvex", [], "( %s ` ( KSb ` <. %s , suc %s >. ) ) e. _V" % (CF, fO, I)), p.st("fvex", [], "( %s ` %s ) e. _V" % (VQP, I))], "%s e. _V" % IFX(I))], "%s e. _V" % IFX(I)),
                                 p.st("fvmptg", [p.st("!cong", [], "( u1 = %s -> %s = %s )" % (I, IFX("u1"), IFX(I))), p.st("eqid", [], "%s = %s" % (FLX, FLX))],
                                      "( ( %s e. _om /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (I, IFX(I), FLX, I, IFX(I)))], "( %s ` %s ) = %s" % (FLX, I, IFX(I)))

    def idx(cx, chain, k, kF):
        """for k e. fJ : I = KSb ( fJ , suc k ) e. fO , KSb ( fO , suc I ) = k , I e. _om"""
        I = "( KSb ` <. %s , suc %s >. )" % (fJ, k)
        kr = cx.st("syl2anc", [up(p, fOJ, "%s e. _om" % fJ, chain), kF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJ, k, fJ, I, fJ, fJ, I, k))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (I, fJ, fJ, I, k))
        iF = cx.st("simpld", [kr], "%s e. %s" % (I, fJ))
        iO = cx.st("syl2anc", [iF, up(p, fOJ, "%s e. _om" % fJ, chain), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (I, fJ, fJ, I))], "%s e. _om" % I)
        fjo = cx.st("eqcomd", [up(p, foj, "%s = %s" % (fO, fJ), chain)], "%s = %s" % (fJ, fO))
        iFo = cx.st("eleqtrd", [iF, fjo], "%s e. %s" % (I, fO))
        kb0 = cx.st("simprd", [kr], "( KSb ` <. %s , suc %s >. ) = %s" % (fJ, I, k))
        IO = "( KSb ` <. %s , suc %s >. )" % (fO, I)
        kb = cx.st("eqtrd", [cx.st("syl", [up(p, foj, "%s = %s" % (fO, fJ), chain), p.st("!cong", [], "( %s = %s -> %s = ( KSb ` <. %s , suc %s >. ) )" % (fO, fJ, IO, fJ, I))], "%s = ( KSb ` <. %s , suc %s >. )" % (IO, fJ, I)), kb0],
                     "%s = %s" % (IO, k))
        return I, iFo, kb, iO
    # the preimages at the recursive fields of J
    k0 = "k0"
    assert k0 not in _HT
    PRX = lambda k: tinst(PRB(k), {"X": FLX})

    def pk(ck):
        chk = [c.H, ck.H]
        kR = ck.get("%s e. %s" % (k0, RPJ))
        kF = ck.st("sseldd", [up(p, rps, "%s C_ %s" % (RPJ, fJ), chk), kR], "%s e. %s" % (k0, fJ))
        I, iFo, kb, iO = idx(ck, chk, k0, kF)
        QTX = "( %s ` %s )" % (FLX, I)
        assert tinst(QT(k0), {"X": FLX}) == QTX
        fa = flx_at(ck, chk, I, iO)
        CND = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s )" % (I, fO, fO, I, RPEO)
        TGk = TGK("D", "J", k0)
        EXV = "E. v e. %s ( %s = %s /\\ %s = %s )" % (COt, RF("v"), TGk, KTW("v"), QTX)
        ANT = "( -. %s e. N /\\ %s e. %s )" % (TGk, QTX, KIC(TGk))
        assert PRX(k0) == "( %s -> %s )" % (ANT, EXV)
        # an own-former field: the child
        cs = Ctx(p, (ck.t, "%s e. %s" % (k0, SELFJ)))
        chs = chk + [cs.H]
        kE = cs.st("eleqtrd", [cs.get("%s e. %s" % (k0, SELFJ)), up(p, sre, SRE, chs)], "%s e. %s" % (k0, RPEO))
        _kR, tgo, _ax, _kF = self_facts(cs, chs, k0, kE)
        cf, ob, gc, _kO = child_at(cs, chs, k0, kE)
        GK = "( G ` <. %s , (/) >. )" % k0
        kbs = up(p, kb, "( KSb ` <. %s , suc %s >. ) = %s" % (fO, I, k0), [ck.H, cs.H])
        cnd = cs.st("jca", [up(p, iFo, "%s e. %s" % (I, fO), [ck.H, cs.H]), cs.st("eqeltrd", [kbs, kE], "( KSb ` <. %s , suc %s >. ) e. %s" % (fO, I, RPEO))], CND)
        v1 = cs.st("eqtrd", [up(p, fa, "%s = %s" % (QTX, IFX(I)), [ck.H, cs.H]), cs.st("iftrued", [cnd], "%s = ( %s ` ( KSb ` <. %s , suc %s >. ) )" % (IFX(I), CF, fO, I))],
                   "%s = ( %s ` ( KSb ` <. %s , suc %s >. ) )" % (QTX, CF, fO, I))
        v2 = cs.st("eqtrd", [cs.st("eqtrd", [v1, cs.st("fveq2d", [kbs], "( %s ` ( KSb ` <. %s , suc %s >. ) ) = ( %s ` %s )" % (CF, fO, I, CF, k0))], "%s = ( %s ` %s )" % (QTX, CF, k0)), cf], "%s = %s" % (QTX, GK))
        PGb = lambda b: "E. v e. %s ( %s = %s /\\ %s = ( G ` %s ) )" % (COt, RF("v"), OJ, KTW("v"), b)
        e0 = rsp_at(p, cs, "b", "<. %s , (/) >." % k0, BRA, PGb, up(p, prg, PRG, chs), ob)
        e1, E1 = rw(p, cs, e0, PGb("<. %s , (/) >." % k0), cs.st("eqcomd", [tgo], "%s = %s" % (OJ, TGk)), OJ, TGk)
        e2, E2 = rw(p, cs, e1, E1, cs.st("eqcomd", [v2], "%s = %s" % (GK, QTX)), GK, QTX)
        assert E2 == EXV
        rs = cs.st("a1d", [e2], PRX(k0))
        # another recursive field: a value of the label, of smaller rank
        cn = Ctx(p, (ck.t, "-. %s e. %s" % (k0, SELFJ)))
        chn = chk + [cn.H]
        nE = cn.st("mtbid", [cn.get("-. %s e. %s" % (k0, SELFJ)), cn.st("eleq2d", [up(p, sre, SRE, chn)], "( %s e. %s <-> %s e. %s )" % (k0, SELFJ, k0, RPEO))], "-. %s e. %s" % (k0, RPEO))
        kbn = up(p, kb, "( KSb ` <. %s , suc %s >. ) = %s" % (fO, I, k0), [ck.H, cn.H])
        nc2 = cn.st("mtbird", [nE, cn.st("eleq1d", [kbn], "( ( KSb ` <. %s , suc %s >. ) e. %s <-> %s e. %s )" % (fO, I, RPEO, k0, RPEO))], "-. ( KSb ` <. %s , suc %s >. ) e. %s" % (fO, I, RPEO))
        ncnd = cn.st("intnand", [nc2], "-. %s" % CND)
        w1 = cn.st("eqtrd", [up(p, fa, "%s = %s" % (QTX, IFX(I)), [ck.H, cn.H]), cn.st("iffalsed", [ncnd], "%s = ( %s ` %s )" % (IFX(I), VQP, I))], "%s = ( %s ` %s )" % (QTX, VQP, I))
        RKT = "( rank ` ( %s ` %s ) ) e. ( rank ` ( %s KTu %s ) )" % (VQP, I, VQP, fO)
        rk1 = cn.st("syl21anc", [cn.st("a1i", [p.st("fvex", [], "%s e. _V" % VQP)], "%s e. _V" % VQP), up(p, fOo, "%s e. _om" % fO, chn), up(p, iFo, "%s e. %s" % (I, fO), [ck.H, cn.H]),
                                 p.st("ktuelrk", [], "( ( ( %s e. _V /\\ %s e. _om ) /\\ %s e. %s ) -> %s )" % (VQP, fO, I, fO, RKT))], RKT)
        rk2 = cn.st("eleqtrrd", [rk1, cn.st("fveq2d", [up(p, v2P, V2P, chn)], "( rank ` ( 2nd ` P ) ) = ( rank ` ( %s KTu %s ) )" % (VQP, fO))], "( rank ` ( %s ` %s ) ) e. ( rank ` ( 2nd ` P ) )" % (VQP, I))
        rk3 = cn.st("sylc", [cn.st("a1i", [ordp], "Ord ( rank ` P )"), cn.st("jca", [rk2, up(p, r2p, "( rank ` ( 2nd ` P ) ) e. ( rank ` P )", chn)],
                                                                                "( ( rank ` ( %s ` %s ) ) e. ( rank ` ( 2nd ` P ) ) /\\ ( rank ` ( 2nd ` P ) ) e. ( rank ` P ) )" % (VQP, I)),
                                p.st("ordtr1", [], "( Ord ( rank ` P ) -> ( ( ( rank ` ( %s ` %s ) ) e. ( rank ` ( 2nd ` P ) ) /\\ ( rank ` ( 2nd ` P ) ) e. ( rank ` P ) ) -> ( rank ` ( %s ` %s ) ) e. ( rank ` P ) ) )" % (VQP, I, VQP, I))],
                     "( rank ` ( %s ` %s ) ) e. ( rank ` P )" % (VQP, I))
        rk4 = cn.st("eqeltrd", [cn.st("fveq2d", [w1], "( rank ` %s ) = ( rank ` ( %s ` %s ) )" % (QTX, VQP, I)), rk3], "( rank ` %s ) e. ( rank ` P )" % QTX)
        IHB = lambda y: "( ( rank ` %s ) e. ( rank ` P ) -> %s )" % (y, PRE(y))
        ih = cn.st("mpd", [rk4, cn.st("syl", [up(p, iha, IHA, chn), p.st("spcv", [p.st("fvex", [], "%s e. _V" % QTX), p.st("!cong", [], "( y = %s -> ( %s <-> %s ) )" % (QTX, IHB("y"), IHB(QTX)))],
                                                                        "( %s -> %s )" % (IHA, IHB(QTX)))], IHB(QTX))], PRE(QTX))
        PB = lambda x: "( ( -. %s e. N /\\ %s e. %s ) -> E. v e. %s ( %s = %s /\\ %s = %s ) )" % (x, QTX, KIC(x), COt, RF("v"), x, KTW("v"), QTX)
        assert PRE(QTX) == "A. x e. dom ( 1st ` D ) %s" % PB("x") and PB(TGk) == PRX(k0)
        tgD = rsp_at(p, cn, "k", k0, RPJ, lambda k: "%s e. dom ( 1st ` D )" % TGK("D", "J", k), up(p, pj[TGF], TGF, chn), up(p, kR, "%s e. %s" % (k0, RPJ), [ck.H, cn.H]))
        rn = rsp_at(p, cn, "x", TGk, "dom ( 1st ` D )", PB, ih, tgD)
        return p.st("pm2.61dan", [rs, rn], "( %s -> %s )" % (ck.H, PRX(k0)))
    PRQX = tinst(PRQ, {"X": FLX})
    prq = ral_intro(p, c, "k", k0, RPJ, PRX, pk)
    assert PRQX == "A. k e. %s %s" % (RPJ, PRX("k"))
    # kontob1 at the filled valuation
    mX = {"X": FLX}
    kb1 = kasm.apply(p, c, "kontob1", tinst(KONTOB1_H, mX), tinst(KONTOB1_C, mX), {XQ: xq, PRQX: prq})
    YBX = tinst(YB, mX)
    assert tinst(KONTOB1_C, mX) == "E. t e. %s ( %s = %s /\\ %s = %s )" % (COt, RF("t"), OJ, KTW("t"), YBX)
    # its image is the tree
    LBX = "<. O , ( %s KTu %s ) >." % (ZRE(FLX), fO)
    CHX = "LamL y e. %s ( %s ` ( KSb ` <. %s , suc ( 1st ` y ) >. ) )" % (SXE, FLX, fO)
    assert YBX == "( %s LWm %s )" % (LBX, CHX)
    l1, L1 = eq_sub(p, c, zrx, ZRE(FLX), VQP, LBX)
    l2 = c.st("opeq2d", [c.st("eqcomd", [v2P], "( %s KTu %s ) = ( 2nd ` P )" % (VQP, fO))], "%s = <. O , ( 2nd ` P ) >." % L1)
    l3 = c.st("opeq1d", [c.st("eqcomd", [p1], "O = ( 1st ` P )")], "<. O , ( 2nd ` P ) >. = %s" % PR2)
    lab = c.st("eqtr4d", [c.st("eqtrd", [c.st("eqtrd", [l1, l2], "%s = <. O , ( 2nd ` P ) >." % LBX), l3], "%s = %s" % (LBX, PR2)), pp], "%s = P" % LBX)
    y0 = "y0"
    assert y0 not in _HT
    PT = lambda y: "( %s ` ( KSb ` <. %s , suc ( 1st ` %s ) >. ) ) = ( G ` %s )" % (FLX, fO, y, y)

    def py(cy):
        chy = [c.H, cy.H]
        yS = cy.get("%s e. %s" % (y0, SXE))
        K1 = "( 1st ` %s )" % y0
        kE = cy.st("syl", [yS, p.st("xp1st", [], "( %s e. %s -> %s e. %s )" % (y0, SXE, K1, RPEO))], "%s e. %s" % (K1, RPEO))
        k2 = cy.st("syl", [cy.st("syl", [yS, p.st("xp2nd", [], "( %s e. %s -> ( 2nd ` %s ) e. { (/) } )" % (y0, SXE, y0))], "( 2nd ` %s ) e. { (/) }" % y0),
                           p.st("elsni", [], "( ( 2nd ` %s ) e. { (/) } -> ( 2nd ` %s ) = (/) )" % (y0, y0))], "( 2nd ` %s ) = (/)" % y0)
        yk = cy.st("eqtrd", [cy.st("syl", [yS, p.st("1st2nd2", [], "( %s e. %s -> %s = <. %s , ( 2nd ` %s ) >. )" % (y0, SXE, y0, K1, y0))], "%s = <. %s , ( 2nd ` %s ) >." % (y0, K1, y0)),
                             cy.st("opeq2d", [k2], "<. %s , ( 2nd ` %s ) >. = <. %s , (/) >." % (K1, y0, K1))], "%s = <. %s , (/) >." % (y0, K1))
        _kR, _tgo, _ax, kF = self_facts(cy, chy, K1, kE)
        cf, _ob, _gc, _kO = child_at(cy, chy, K1, kE)
        # the index of field K1 in fO
        kFo, _ = rw(p, cy, kF, "%s e. %s" % (K1, fJ), cy.st("eqcomd", [up(p, foj, "%s = %s" % (fO, fJ), chy)], "%s = %s" % (fJ, fO)), fJ, fO)
        I = "( KSb ` <. %s , suc %s >. )" % (fO, K1)
        kr = cy.st("syl2anc", [up(p, fOo, "%s e. _om" % fO, chy), kFo, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fO, K1, fO, I, fO, fO, I, K1))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (I, fO, fO, I, K1))
        iFo = cy.st("simpld", [kr], "%s e. %s" % (I, fO))
        kb = cy.st("simprd", [kr], "( KSb ` <. %s , suc %s >. ) = %s" % (fO, I, K1))
        iO = cy.st("syl2anc", [iFo, up(p, fOo, "%s e. _om" % fO, chy), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (I, fO, fO, I))], "%s e. _om" % I)
        fa = flx_at(cy, chy, I, iO)
        CND = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s )" % (I, fO, fO, I, RPEO)
        cnd = cy.st("jca", [iFo, cy.st("eqeltrd", [kb, kE], "( KSb ` <. %s , suc %s >. ) e. %s" % (fO, I, RPEO))], CND)
        v1 = cy.st("eqtrd", [fa, cy.st("iftrued", [cnd], "%s = ( %s ` ( KSb ` <. %s , suc %s >. ) )" % (IFX(I), CF, fO, I))], "( %s ` %s ) = ( %s ` ( KSb ` <. %s , suc %s >. ) )" % (FLX, I, CF, fO, I))
        v2 = cy.st("eqtrd", [v1, cy.st("fveq2d", [kb], "( %s ` ( KSb ` <. %s , suc %s >. ) ) = ( %s ` %s )" % (CF, fO, I, CF, K1))], "( %s ` %s ) = ( %s ` %s )" % (FLX, I, CF, K1))
        v3 = cy.st("eqtrd", [v2, cf], "( %s ` %s ) = ( G ` <. %s , (/) >. )" % (FLX, I, K1))
        return cy.st("eqtr4d", [v3, cy.st("fveq2d", [yk], "( G ` %s ) = ( G ` <. %s , (/) >. )" % (y0, K1))], PT(y0))
    aly = ral_intro(p, c, "y", y0, SXE, PT, py)
    CHG = "LamL y e. %s ( G ` y )" % SXE
    lq = c.st("syl", [aly, p.st("lamleq", [], "( A. y e. %s %s -> %s = %s )" % (SXE, PT("y"), CHX, CHG))], "%s = %s" % (CHX, CHG))
    lb2, CHB = eq_sub(p, c, c.st("eqcomd", [brae], "%s = %s" % (SXE, BRA)), SXE, BRA, CHG)
    assert CHB == "LamL y e. %s ( G ` y )" % BRA
    tr = c.st("oveq12d", [lab, c.st("eqtrd", [lq, lb2], "%s = %s" % (CHX, CHB))], "%s = %s" % (YBX, TREE))
    KB1 = lambda t: "( %s = %s /\\ %s = %s )" % (RF(t), OJ, KTW(t), YBX)
    bi = c.st("syl", [tr, p.st("!cong", [], "( %s = %s -> ( E. t e. %s %s <-> E. t e. %s %s ) )" % (YBX, TREE, COt, KB1("t"), COt, KONTOB2B("t")))],
              "( E. t e. %s %s <-> E. t e. %s %s )" % (COt, KB1("t"), COt, KONTOB2B("t")))
    k2 = c.st("mpbid", [kb1, bi], "E. t e. %s %s" % (COt, KONTOB2B("t")))
    c.st("sylib", [k2, p.st("cbvrexvw", [p.st("!cong", [], "( t = v -> ( %s <-> %s ) )" % (KONTOB2B("t"), KONTOB2B("v")))], "( E. t e. %s %s <-> %s )" % (COt, KONTOB2B("t"), KONTOB2_C))], KONTOB2_C)
    p.done()


if __name__ == "__main__":
    gen_kontob2()
    open("k93i.msrc", "w").write("\n".join(kh.L) + "\n")
