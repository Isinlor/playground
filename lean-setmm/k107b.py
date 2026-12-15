#!/usr/bin/env python3
"""v3 copy of k96w: krrhswp, the right side of rule ` J ` at a rule valuation
` w0 ` at the constant values ` V ` has the value of the right side at the
auxiliary model ` U ` on the converted valuation ` CNV ( w0 ) ` ( k96j's
` krhstrw ` , whose statement does not involve the parameters, with the
minor premise's telescope ` ( W ` J ) ` , the converted prefix
` CVSr ( w0 , ( NF +o J ) ) ` , the prefix ` PFr ( w0 , ( NF +o J ) ) ` and the
induction hypotheses' values at ` V ` ; ` NCVH ` by ` kncvwp ` , ` FLD ` by
` kfldktwp ` , the induction hypotheses' agreement by ` krihallwp ` , and
` REACH ` by ` kreachp ` , whose bases agree past the lifts: both are the
parameters' valuation ` Z ` there (kcvsshwp: a converted prefix of a rule
valuation is ` Z ` past its binders).  As in k96w, the converted valuation,
the two prefixes and the values enter ` kreachp ` and ` krhstrw ` as set
variables equal to them, eliminated at the end by ` vtocleg ` .
Writes k107b.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from karith import Arith
from k13b import KPS, up, rw, eq_sub, trep
from k13c import rsp_at, ral_intro
from k16a import DM, BD, LIFT
from k24a import KXT
from k63a import D1, D2, D3
from k72a import NFM
from k41h import NF, Mm, Pp, Fs, Cp, MOFF
from k44i import XRm, IHT
from k105c import B1
from k105e import B0
from k105f import YT
from k106d import WPQ
from k106b import CpP
from k106g import KRCNV_H, NLr, CNV, CVSr, CVr, FRq, GRL, GRq, Gr, PFr, ZFE
from k106h import Kit, KCNVVAL_H, KCNVVAL_C, nl_nl
from k78d import TRA, TRR, IHK
from k96j import KRHSTR_H, KRHSTR_C
from k106r import KIHALL_H, KIHALL_C, FAM, DMAGF, PFH, PFb, TGKe, IAe
from k106v import KIHTYA_H, KIHTYA_C
from k107a import KREACH_H, KREACH_C
from k106w import KMOTEQ_H, KMOTEQ_C
from k106x import KNCV_H, KNCV_C
from k106y import KFLDCV_H, KFLDCV_C
from k64b import RB
del kh.L[:]

KTW = k92b.KTW

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
CN = CNV("w0")
NJ = "( %s +o J )" % NF
QJ = CVSr("w0", NJ)
BJ = PFr("w0", NJ)
FR = "( %s +o G )" % fJ
WJ = "( W ` J )"
CPJ = CpP
TB = BD("E", NFM)
LFr = LIFT(CPJ, NFM, "(/)")
XTU = KXT("E", NLr, "s", B0, "U")
XTw = KXT("E", NLr, "s", B0, "V")
RSk = "( w e. _om |-> ( k1 ` ( %s +o w ) ) )" % fJ
RSv = "( v e. _om |-> ( k1 ` ( %s +o v ) ) )" % fJ
KIw = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
IHr = lambda r: IHT(IAe(r))
HVb = lambda r: KIw(IHr(r), "w0", "V")
HV = "( y1 e. _om |-> %s )" % HVb("y1")
PJ, WJp, QJp = "( P' ` J )", "( W' ` J )", "( Q' ` J )"
PRb = lambda r: "( %s ` ( %s +o %s ) )" % (PJ, fJ, r)
PR = "( y1 e. _om |-> %s )" % PRb("y1")
FD = "( %s \\ %s )" % (FR, fJ)
MH = {"C": "w0", "K1": "k1", "Q": "q1", "B": "g1", "E": WJ, "H": "h1"}
KM = {"E": WJ, "K": "k1", "T": TB, "R": RSv, "Q": "q1", "C": CPJ, "Y": NFM, "L": NJ, "P": PR, "H": "h1"}
HR, CR = tinst(KRHSTR_H, MH), tinst(KRHSTR_C, MH)
HK, CK = tinst(KREACH_H, KM), tinst(KREACH_C, KM)
LR, LK = leaves(HR), leaves(HK)
HIVs, HIUs, FLDs, NCVs, REACHs = LR[13], LR[14], LR[19], LR[20], LR[21]
assert HIVs == "A. r e. G ( h1 ` r ) = %s" % HVb("r")
assert HIUs == "A. r e. G ( h1 ` r ) = %s" % KIw(IHr("r"), "k1", "U")
FLDk = trep(KFLDCV_C, CN, "k1")
NCVk = trep(trep(trep(KNCV_C, CN, "k1"), QJ, "q1"), BJ, "g1")
assert FLDs == FLDk and NCVs == NCVk and REACHs == CK
DMAs, DMEs, RQAs, POMs, IHDs, IHTs = LK[8], LK[11], LK[14], LK[21], LK[22], LK[23]
assert RQAs == "A. w e. _om ( %s ` ( %s +o w ) ) = ( q1 ` ( %s +o w ) )" % (RSv, NFM, NJ), RQAs[:300]
B1J = tinst(B1, {"E": WJ, "H": FR, "F": fJ, "W": WJp, "P": PJ})
WPQJ = tinst(WPQ, {"R": "G", "W": WJp, "Q": QJp, "P": PJ})
PRE = "A. c e. %s " % FD
assert B1J.startswith(PRE) and WPQJ.startswith(PRE)
B1b = lambda x: tinst(B1J[len(PRE):], {"c": x})
WPb = lambda x: tinst(WPQJ[len(PRE):], {"c": x})
KRRHS_H = (tinst(KRCNV_H, {"R": "G"}),
           (("%s e. KEx" % TB, FAM), (DMAGF, PFH)),
           ((("J e. %s" % Mm, "Y' = %s" % YT, "%s e. %s" % (CN, XTU)), ("( H' ` J ) = %s" % FR, "( X' ` J ) = X"), ("%s e. KEx" % WJ, KPS(WJ, FR), DMEs)),
            ((B1J, WPQJ), ("%s e. KEx" % XRm, (TRA, TRR, IHK)))))
KRRHS_C = "%s = %s" % (KIw(XRm, "w0", "V"), KIw(XRm, CN, "U"))
assert trep(CR, "k1", CN) == KRRHS_C
EQS = ["k1 = %s" % CN, "q1 = %s" % QJ, "g1 = %s" % BJ, "h1 = %s" % HV]
_TK = set(tstr(KRRHS_H).split())
for _v in ["h0", "g0", "y1", "k1", "q1", "g1", "h1"]:
    assert _v not in _TK, _v
    assert not any(_v in _t.split() for _t in (CN, QJ, BJ)), _v
assert tstr(KIHTYA_H).split().count("K1") == 1
assert ZFE in leaves(KRRHS_H)
KCVSSH_H = (KCNVVAL_H, "K1 e. suc %s" % NLr)
KCVSSH_C = "A. w e. _om ( %s ` ( K1 +o w ) ) = ( %s ` w )" % (CVSr("w0", "K1"), B0)


def gen_kcvsshwp():
    p = P("kcvsshwp", "v3: a converted prefix of a rule valuation is the base ` Z ` past its binders.")
    c = Ctx(p, KCVSSH_H)
    g = c.get
    nl = nl_nl(p, c)
    kit = Kit(p, c, "w0", g("w0 e. %s" % D2), NLr, nl, FRq("w0"), lambda b, a, y: GRL("w0", b, a, y), lambda b, a, y: GRq("w0", b, a, y), lambda k: CVSr("w0", k), Gr("w0"),
              lambda K, z: CVr("w0", K, z), g("%s e. %s" % (B0, D2)))
    kS = g("K1 e. suc %s" % NLr)
    kO = c.st("syl2anc", [kS, c.st("syl", [nl, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (NLr, NLr))], "suc %s e. _om" % NLr),
                          p.st("elnn", [], "( ( K1 e. suc %s /\\ suc %s e. _om ) -> K1 e. _om )" % (NLr, NLr))], "K1 e. _om")
    ks = kit.ksat(c, [c.H], "K1", kS)
    WR = kit.WR("K1")
    CVk = CVr("w0", "K1", kit.PFk("K1"))
    cvD = c.st("simp2d", [ks], "%s e. %s" % (CVk, D2))
    SHW = lambda r: "A. w e. _om ( %s ` ( K1 +o w ) ) = ( %s ` w )" % (r, B0)
    WSk = "( %s e. %s /\\ %s /\\ A. x e. K1 ( %s ` x ) = ( %s ` x ) )" % (WR, D2, SHW(WR), WR, CVk)
    wrk = c.st("syl3anc", [cvD, g("%s e. %s" % (B0, D2)), kO, p.st("krbsh", [], "( ( %s e. %s /\\ %s e. %s /\\ K1 e. _om ) -> %s )" % (CVk, D2, B0, D2, WSk))], WSk)
    assert WR == RB(CVk, "K1", B0)
    rw(p, c, c.st("simp2d", [wrk], SHW(WR)), SHW(WR), c.st("simp1d", [ks], "%s = %s" % (WR, CVSr("w0", "K1"))), WR, CVSr("w0", "K1"))
    p.done()


def gen_krrhsw():
    p = P("krrhswp", "v3: the right side of rule ` J ` has the same value at the constant values on a rule valuation as at the auxiliary model on its converted valuation.")
    c0 = Ctx(p, KRRHS_H)
    c = Ctx(p, ((((c0.t, EQS[0]), EQS[1]), EQS[2]), EQS[3]))
    g = c.get
    sS, uD, vD = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3)
    nfO, mmO, fO = g(om(NF)), g(om(Mm)), g(om(fJ))
    eK, kpE, tbK, wX = g("E e. KEx"), g(KPS("E", NLr)), g("%s e. KEx" % TB), g("w0 e. %s" % XTw)
    gO = g("G e. _om")
    jM, kpW = g("J e. %s" % Mm), g(KPS(WJ, FR))
    ck = c.st("eqcomd", [g(EQS[0])], "%s = k1" % CN)
    qk = c.st("eqcomd", [g(EQS[1])], "%s = q1" % QJ)
    bk = c.st("eqcomd", [g(EQS[2])], "%s = g1" % BJ)
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO, "G": gO})
    nlO, nfmO = A.mem(NLr), A.mem(NFM)
    jO = c.st("syl2anc", [jM, mmO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    njO = Arith(p, c, {NF: nfO, "J": jO}).mem(NJ)
    b0D = g("%s e. %s" % (B0, D2))
    # w0 is a valuation
    CTXV = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, B0, D2, D3)
    EK3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPS("E", NLr))
    WSHv = "A. v e. _om ( w0 ` ( %s +o v ) ) = ( %s ` v )" % (NLr, B0)
    WSHw = "A. w e. _om ( w0 ` ( %s +o w ) ) = ( %s ` w )" % (NLr, B0)
    SHR = "( w0 e. %s /\\ %s )" % (D2, WSHv)
    ek3 = c.st("3jca", [eK, nlO, kpE], EK3)
    shr = c.st("syl21anc", [c.st("3jca", [sS, b0D, vD], CTXV), ek3, wX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ w0 e. %s ) -> %s )" % (CTXV, EK3, XTw, SHR))], SHR)
    w0D = c.st("simpld", [shr], "w0 e. %s" % D2)
    wsw = c.st("sylib", [c.st("simprd", [shr], WSHv), p.st("cbvralvw", [p.st("!cong", [], "( v = w -> ( ( w0 ` ( %s +o v ) ) = ( %s ` v ) <-> ( w0 ` ( %s +o w ) ) = ( %s ` w ) ) )" % (NLr, B0, NLr, B0))],
                                                               "( %s <-> %s )" % (WSHv, WSHw))], WSHw)
    # the converted prefix and the prefix are valuations
    nfmS = c.st("syl2anc", [nfmO, fO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NFM, fJ, NFM, NLr))], "%s C_ %s" % (NFM, NLr))
    njM = c.st("mpbid", [jM, c.st("syl3anc", [jO, mmO, nfO, p.st("nnaord", [], "( ( J e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( J e. %s <-> %s e. %s ) )" % (Mm, NF, Mm, NJ, NFM))],
                                  "( J e. %s <-> %s e. %s )" % (Mm, NJ, NFM))], "%s e. %s" % (NJ, NFM))
    njN = c.st("sseldd", [nfmS, njM], "%s e. %s" % (NJ, NLr))
    njS = c.st("syl", [njN, p.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (NJ, NLr, NJ, NLr))], "%s e. suc %s" % (NJ, NLr))
    cnv = kasm.apply(p, c, "kcnvvalwp", KCNVVAL_H, KCNVVAL_C, {"w0 e. %s" % D2: w0D})
    CSD = "A. k e. suc %s %s e. %s" % (NLr, CVSr("w0", "k"), D2)
    qjD = rsp_at(p, c, "k", NJ, "suc %s" % NLr, lambda k: "%s e. %s" % (CVSr("w0", k), D2), c.st("simp2d", [cnv], CSD), njS)
    q1D, _ = rw(p, c, qjD, "%s e. %s" % (QJ, D2), qk, QJ, "q1")
    PFS = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w ) )" % (BJ, D2, BJ, NJ, B0)
    pfs = c.st("syl22anc", [w0D, nlO, njN, wsw, p.st("kpfsh", [], "( ( ( w0 e. %s /\\ %s e. _om ) /\\ ( %s e. %s /\\ %s ) ) -> %s )" % (D2, NLr, NJ, NLr, WSHw, PFS))], PFS)
    b1D, _ = rw(p, c, c.st("simpld", [pfs], "%s e. %s" % (BJ, D2)), "%s e. %s" % (BJ, D2), bk, BJ, "g1")
    # the converted valuation reached through the fields after the first NFM binders
    k1X, _ = rw(p, c, g("%s e. %s" % (CN, XTU)), "%s e. %s" % (CN, XTU), ck, CN, "k1")
    kpN = c.st("mpd", [kpE, c.st("syl", [nfmS, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (NFM, NLr, KPS("E", NLr), KPS("E", NFM)))], "( %s -> %s )" % (KPS("E", NLr), KPS("E", NFM)))], KPS("E", NFM))
    CTXU = "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, B0, D2, D3)
    ctxu = c.st("3jca", [sS, b0D, uD], CTXU)
    RSX = KXT("E", NFM, "s", B0, "U")
    KT = KXT(TB, fJ, "s", RSk, "U")
    SPL = "( %s e. %s /\\ k1 e. %s )" % (RSk, RSX, KT)
    SPM = "( ( E e. KEx /\\ %s e. KEx ) /\\ ( %s e. _om /\\ %s e. _om ) /\\ %s )" % (TB, NFM, fJ, KPS("E", NLr))
    spm = c.st("3jca", [c.st("jca", [eK, tbK], "( E e. KEx /\\ %s e. KEx )" % TB), c.st("jca", [nfmO, fO], "( %s e. _om /\\ %s e. _om )" % (NFM, fJ)), kpE], SPM)
    sp = c.st("syl3anc", [ctxu, spm, k1X, p.st("kxtsplit", [], "( ( %s /\\ %s /\\ k1 e. %s ) -> %s )" % (CTXU, SPM, XTU, SPL))], SPL)
    rsX, k1T = c.st("simpld", [sp], "%s e. %s" % (RSk, RSX)), c.st("simprd", [sp], "k1 e. %s" % KT)
    EKN = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NFM, KPS("E", NFM))
    SHS = "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (RSk, D2, RSk, NFM, B0)
    rsh = c.st("syl21anc", [ctxu, c.st("3jca", [eK, nfmO, kpN], EKN), rsX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ %s e. %s ) -> %s )" % (CTXU, EKN, RSk, RSX, SHS))], SHS)
    rsD = c.st("simpld", [rsh], "%s e. %s" % (RSk, D2))
    kpT = c.st("syl2anc", [c.st("jca", [eK, kpE], "( E e. KEx /\\ %s )" % KPS("E", NLr)), c.st("jca", [nfmO, fO], "( %s e. _om /\\ %s e. _om )" % (NFM, fJ)),
                           p.st("kpsbd", [], "( ( ( E e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (KPS("E", NLr), NFM, fJ, KPS(TB, fJ)))], KPS(TB, fJ))
    CTXR = "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, RSk, D2, D3)
    EKT = "( %s e. KEx /\\ %s e. _om /\\ %s )" % (TB, fJ, KPS(TB, fJ))
    SHC = "( k1 e. %s /\\ A. v e. _om ( k1 ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, fJ, RSk)
    shc = c.st("syl21anc", [c.st("3jca", [sS, rsD, uD], CTXR), c.st("3jca", [tbK, fO, kpT], EKT), k1T, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ k1 e. %s ) -> %s )" % (CTXR, EKT, KT, SHC))], SHC)
    k1D = c.st("simpld", [shc], "k1 e. %s" % D2)
    # the field telescope's domains are the constructor's lifted domains
    DMAb = lambda k: "%s = %s" % (DM(TB, k), DM(LFr, k))

    def pdma(c3):
        hF = c3.get("h0 e. %s" % fJ)
        hO = c3.st("syl2anc", [hF, c3.get(om(fJ)), p.st("elnn", [], "( ( h0 e. %s /\\ %s e. _om ) -> h0 e. _om )" % (fJ, fJ))], "h0 e. _om")
        bc = c3.st("syl2anc", [c3.st("jca", [c3.get("E e. KEx"), up(p, kpN, KPS("E", NFM), [c.H, c3.H])], "( E e. KEx /\\ %s )" % KPS("E", NFM)),
                               c3.st("jca", [up(p, nfmO, om(NFM), [c.H, c3.H]), hO], "( %s e. _om /\\ h0 e. _om )" % NFM),
                               p.st("kbdcmp", [], "( ( ( E e. KEx /\\ %s ) /\\ ( %s e. _om /\\ h0 e. _om ) ) -> ( ( KBd ` %s ) ` h0 ) = %s )" % (KPS("E", NFM), NFM, TB, BD("E", "( %s +o h0 )" % NFM)))],
                   "( ( KBd ` %s ) ` h0 ) = %s" % (TB, BD("E", "( %s +o h0 )" % NFM)))
        dm = c3.st("fveq2d", [c3.st("fveq2d", [bc], "( 2nd ` ( ( KBd ` %s ) ` h0 ) ) = ( 2nd ` %s )" % (TB, BD("E", "( %s +o h0 )" % NFM)))], "%s = %s" % (DM(TB, "h0"), DM("E", "( %s +o h0 )" % NFM)))
        z = rsp_at(p, c3, "t", "h0", fJ, lambda t: "%s = %s" % (DM("E", "( %s +o %s )" % (NFM, t)), DM(LFr, t)), c3.get(ZFE), hF)
        return c3.st("eqtrd", [dm, z], DMAb("h0"))
    dma = ral_intro(p, c, "k", "h0", fJ, DMAb, pdma)
    assert "A. k e. %s %s" % (fJ, DMAb("k")) == DMAs
    fsub = c.st("syl2anc", [fO, gO, p.st("nnaword1", [], "( ( %s e. _om /\\ G e. _om ) -> %s C_ %s )" % (fJ, fJ, FR))], "%s C_ %s" % (fJ, FR))
    kpWf = c.st("mpd", [kpW, c.st("syl", [fsub, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (fJ, FR, KPS(WJ, FR), KPS(WJ, fJ)))], "( %s -> %s )" % (KPS(WJ, FR), KPS(WJ, fJ)))], KPS(WJ, fJ))
    # the induction hypotheses agree, and their values at U are typed
    kia = kasm.apply(p, c, "krihallwp", KIHALL_H, KIHALL_C, {})
    HTY = tinst(KIHTYA_H, {"K1": "k1"})
    CTY = tinst(KIHTYA_C, {"K1": "k1"})
    kty = kasm.apply(p, c, "kihtyallwp", HTY, CTY, {"k1 e. %s" % XTU: k1X})
    IHb = lambda r: "%s = %s" % (HVb(r), KIw(IHr(r), CN, "U"))
    assert KIHALL_C == "A. r e. G %s" % IHb("r")
    CC = "( %s +o h0 )" % fJ
    KSE = lambda t: "( KSb ` <. %s , suc %s >. )" % (NF, t)
    TGh = TGKe("h0")
    OR = "( %s +o ( %s +o %s ) )" % (fJ, Mm, KSE(TGh))
    TYb = lambda r: "%s e. ( ( k1 ` ( %s +o ( %s +o %s ) ) ) \" { ( k1 ` ( KSb ` <. %s , suc %s >. ) ) } )" % (KIw(IHr(r), "k1", "U"), fJ, Mm, KSE(TGKe(r)), fJ, IAe(r))
    assert CTY == "A. r e. G %s" % TYb("r")
    assert MOFF(TGh) == KSE(TGh)

    def rf(c2):
        """per induction hypothesis h0 e. G: the facts the hypotheses of kreach and krhstr need"""
        ch = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch)
        d = {"L2": L2}
        hG = c2.get("h0 e. G")
        gO2, fO2, aO2 = c2.get("G e. _om"), c2.get(om(fJ)), c2.get("A e. _om")
        hO = c2.st("syl2anc", [hG, gO2, p.st("elnn", [], "( ( h0 e. G /\\ G e. _om ) -> h0 e. _om )")], "h0 e. _om")
        d["hO"], d["hG"] = hO, hG
        A3 = Arith(p, c2, {fJ: fO2, "h0": hO, "A": aO2})
        cFR = c2.st("mpbid", [hG, c2.st("syl3anc", [hO, gO2, fO2, p.st("nnaord", [], "( ( h0 e. _om /\\ G e. _om /\\ %s e. _om ) -> ( h0 e. G <-> %s e. %s ) )" % (fJ, CC, FR))],
                                        "( h0 e. G <-> %s e. %s )" % (CC, FR))], "%s e. %s" % (CC, FR))
        nF = c2.st("mpi", [p.st("elirr", [], "-. %s e. %s" % (CC, CC)), c2.st("ssneld", [A3.le(fJ, CC)], "( -. %s e. %s -> -. %s e. %s )" % (CC, CC, CC, fJ))], "-. %s e. %s" % (CC, fJ))
        cD = c2.st("eldifd", [cFR, nF], "%s e. %s" % (CC, FD))
        b1 = rsp_at(p, c2, "c", CC, FD, B1b, c2.get(B1J), cD)
        BP = B1b(CC)
        BP1 = "( %s ` %s ) e. %s" % (WJp, CC, fJ)
        BP2 = "( %s ` %s ) e. _om" % (PJ, CC)
        assert BP.startswith("( %s /\\ %s /\\ A. a e. %s " % (BP1, BP2, D2)) and BP.endswith(" )")
        BP3 = BP[len("( %s /\\ %s /\\ " % (BP1, BP2)):-2]
        d["pc"] = c2.st("simp2d", [b1], BP2)
        d["b1a"], d["BP3"] = c2.st("simp3d", [b1], BP3), BP3
        prV = c2.st("a1i", [p.st("fvex", [], "%s e. _V" % PRb("h0"))], "%s e. _V" % PRb("h0"))
        d["pr"] = c2.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (PR, PR)), p.st("!cong", [], "( y1 = h0 -> %s = %s )" % (PRb("y1"), PRb("h0"))), hO, prV], "( %s ` h0 ) = %s" % (PR, PRb("h0")))
        hvV = c2.st("a1i", [p.st("fvex", [], "%s e. _V" % HVb("h0"))], "%s e. _V" % HVb("h0"))
        hv0 = c2.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (HV, HV)), p.st("!cong", [], "( y1 = h0 -> %s = %s )" % (HVb("y1"), HVb("h0"))), hO, hvV], "( %s ` h0 ) = %s" % (HV, HVb("h0")))
        h1v = c2.st("fveq1d", [c2.get(EQS[3])], "( h1 ` h0 ) = ( %s ` h0 )" % HV)
        d["hv"] = c2.st("eqtrd", [h1v, hv0], "( h1 ` h0 ) = %s" % HVb("h0"))
        # the target and the motive position
        wp = rsp_at(p, c2, "c", CC, FD, WPb, c2.get(WPQJ), cD)
        KSC = "( KSb ` <. %s , %s >. )" % (CC, fJ)
        WP1 = "( %s ` %s ) = ( A +o %s )" % (WJp, CC, KSC)
        WP2 = "( %s ` %s ) = %s" % (QJp, CC, TGKe(KSC))
        WP3 = "( %s ` %s ) = ( J +o %s )" % (PJ, CC, MOFF("( %s ` %s )" % (QJp, CC)))
        assert WPb(CC) == "( %s /\\ %s /\\ %s )" % (WP1, WP2, WP3)
        ks = c2.st("syl2anc", [fO2, hO, p.st("ksbadd", [], "( ( %s e. _om /\\ h0 e. _om ) -> %s = h0 )" % (fJ, KSC))], "%s = h0" % KSC)
        d["wa"] = c2.st("eqtrd", [c2.st("simp1d", [wp], WP1), c2.st("oveq2d", [ks], "( A +o %s ) = ( A +o h0 )" % KSC)], "( %s ` %s ) = ( A +o h0 )" % (WJp, CC))
        q1_, Q1 = eq_sub(p, c2, ks, KSC, "h0", TGKe(KSC))
        assert Q1 == TGh
        qa = c2.st("eqtrd", [c2.st("simp2d", [wp], WP2), q1_], "( %s ` %s ) = %s" % (QJp, CC, TGh))
        p1, P1 = eq_sub(p, c2, qa, "( %s ` %s )" % (QJp, CC), TGh, "( J +o %s )" % MOFF("( %s ` %s )" % (QJp, CC)))
        assert P1 == "( J +o %s )" % KSE(TGh)
        pa = c2.st("eqtrd", [c2.st("simp3d", [wp], WP3), p1], "( %s ` %s ) = %s" % (PJ, CC, P1))
        d["prv"] = c2.st("eqtrd", [d["pr"], pa], "( %s ` h0 ) = %s" % (PR, P1))
        ia = rsp_at(p, c2, "r", "h0", "G", IHb, L2(kia, KIHALL_C), hG)
        d["ia"], _ = rw(p, c2, ia, IHb("h0"), L2(ck, "%s = k1" % CN), CN, "k1")
        return d

    # krhstr's induction hypotheses' values
    hiv = ral_intro(p, c, "r", "h0", "G", lambda r: "( h1 ` %s ) = %s" % (r, HVb(r)), lambda c2: rf(c2)["hv"])

    def phiu(c2):
        d = rf(c2)
        return c2.st("eqtrd", [d["hv"], d["ia"]], "( h1 ` h0 ) = %s" % KIw(IHr("h0"), "k1", "U"))
    hiu = ral_intro(p, c, "r", "h0", "G", lambda r: "( h1 ` %s ) = %s" % (r, KIw(IHr(r), "k1", "U")), phiu)

    # kreach's motive positions, domains and typing
    def ppom(c2):
        d = rf(c2)
        return c2.st("eqeltrd", [d["pr"], d["pc"]], "( %s ` h0 ) e. _om" % PR)
    pom = ral_intro(p, c, "r", "h0", "G", lambda r: "( %s ` %s ) e. _om" % (PR, r), ppom)
    assert "A. r e. G ( %s ` r ) e. _om" % PR == POMs
    APPr = lambda a, r: "( ( %s ` ( ( %s +o %s ) +o ( %s ` %s ) ) ) \" { ( %s ` ( KSb ` <. ( %s +o %s ) , suc ( A +o %s ) >. ) ) } )" % (a, fJ, r, PR, r, a, fJ, r, r)
    IHDa = lambda r: lambda a: "%s = %s" % (KIw(DM(WJ, "( %s +o %s )" % (fJ, r)), a, "U"), APPr(a, r))
    IHDr = lambda r: "A. a e. %s %s" % (D2, IHDa(r)("a"))
    assert "A. r e. G %s" % IHDr("r") == IHDs

    def pihd(c2):
        d = rf(c2)

        def pa(c3):
            ch3 = [c2.H, c3.H]
            gD = c3.get("g0 e. %s" % D2)
            INb = lambda a: tinst(d["BP3"][len("A. a e. %s " % D2):], {"a": a})
            assert d["BP3"] == "A. a e. %s %s" % (D2, INb("a"))
            ig = rsp_at(p, c3, "a", "g0", D2, INb, up(p, d["b1a"], d["BP3"], ch3), gD)
            APP0 = "( ( g0 ` ( %s +o ( %s ` %s ) ) ) \" { ( g0 ` ( KSb ` <. %s , suc ( %s ` %s ) >. ) ) } )" % (CC, PJ, CC, CC, WJp, CC)
            KU = KIw(DM(WJ, CC), "g0", "U")
            assert INb("g0") == "( %s = %s /\\ %s = %s )" % (KU, APP0, KIw(DM(WJ, CC), "g0", "V"), APP0)
            i1 = c3.st("simpld", [ig], "%s = %s" % (KU, APP0))
            pq = c3.st("eqcomd", [up(p, d["pr"], "( %s ` h0 ) = %s" % (PR, PRb("h0")), ch3)], "%s = ( %s ` h0 )" % (PRb("h0"), PR))
            e1, T1 = eq_sub(p, c3, pq, PRb("h0"), "( %s ` h0 )" % PR, APP0)
            e2, T2 = eq_sub(p, c3, up(p, d["wa"], "( %s ` %s ) = ( A +o h0 )" % (WJp, CC), ch3), "( %s ` %s )" % (WJp, CC), "( A +o h0 )", T1)
            assert T2 == APPr("g0", "h0")
            return c3.st("eqtrd", [c3.st("eqtrd", [i1, e1], "%s = %s" % (KU, T1)), e2], IHDa("h0")("g0"))
        return ral_intro(p, c2, "a", "g0", D2, IHDa("h0"), pa)
    ihd = ral_intro(p, c, "r", "h0", "G", IHDr, pihd)
    IMG = lambda q, x, r: "( ( %s ` %s ) \" { ( k1 ` ( KSb ` <. %s , suc ( A +o %s ) >. ) ) } )" % (q, x, fJ, r)
    IHTb = lambda r: "( h1 ` %s ) e. ( %s i^i LW )" % (r, IMG("q1", "( %s ` %s )" % (PR, r), r))
    assert "A. r e. G %s" % IHTb("r") == IHTs

    def piht(c2):
        d = rf(c2)
        L2, hG = d["L2"], d["hG"]
        pf = rsp_at(p, c2, "e", "h0", "G", PFb, c2.get(PFH), hG)
        PF = PFb("h0")
        PF3 = PF[PF.rindex("( ( B ` h0 ) = "):-2]
        TDh = "%s e. dom ( 1st ` D )" % TGh
        assert PF.endswith(" /\\ %s ) )" % TDh) and PF3.endswith(" /\\ %s )" % TDh)
        td = c2.st("simprd", [c2.st("simp3d", [pf], PF3)], TDh)
        mI = {"I": TGh}
        km0 = kasm.apply(p, c2, "kmoteqwp", tinst(KMOTEQ_H, mI), tinst(KMOTEQ_C, mI), {"w0 e. %s" % D2: L2(w0D, "w0 e. %s" % D2), "%s e. %s" % (TGh, NF): td})
        KMs = "( %s ` ( J +o %s ) ) = ( %s ` %s )" % (QJ, KSE(TGh), CN, OR)
        assert tinst(KMOTEQ_C, mI) == KMs
        km1, KM1 = rw(p, c2, km0, KMs, L2(ck, "%s = k1" % CN), CN, "k1")
        km, KM2 = rw(p, c2, km1, KM1, L2(qk, "%s = q1" % QJ), QJ, "q1")
        assert KM2 == "( q1 ` ( J +o %s ) ) = ( k1 ` %s )" % (KSE(TGh), OR)
        mq = c2.st("eqtrd", [c2.st("fveq2d", [d["prv"]], "( q1 ` ( %s ` h0 ) ) = ( q1 ` ( J +o %s ) )" % (PR, KSE(TGh))), km], "( q1 ` ( %s ` h0 ) ) = ( k1 ` %s )" % (PR, OR))
        IQ, IC = IMG("q1", "( %s ` h0 )" % PR, "h0"), IMG("k1", OR, "h0")
        im = c2.st("imaeq1d", [mq], "%s = %s" % (IQ, IC))
        ty = rsp_at(p, c2, "r", "h0", "G", TYb, L2(kty, CTY), hG)
        assert TYb("h0") == "%s e. %s" % (KIw(IHr("h0"), "k1", "U"), IC)
        hu = c2.st("eqtrd", [d["hv"], d["ia"]], "( h1 ` h0 ) = %s" % KIw(IHr("h0"), "k1", "U"))
        m1 = c2.st("eqeltrd", [hu, ty], "( h1 ` h0 ) e. %s" % IC)
        m2 = c2.st("eleqtrrd", [m1, im], "( h1 ` h0 ) e. %s" % IQ)
        ik = rsp_at(p, c2, "r", "h0", "G", lambda r: "%s e. KEx" % IHr(r), c2.get(IHK), hG)
        SCV = "( s e. %s /\\ w0 e. %s /\\ V e. %s )" % (D1, D2, D3)
        il = c2.st("syl2anc", [ik, c2.st("3jca", [c2.get("s e. %s" % D1), L2(w0D, "w0 e. %s" % D2), c2.get("V e. %s" % D3)], SCV),
                               p.st("kilw", [], "( ( %s e. KEx /\\ %s ) -> %s e. LW )" % (IHr("h0"), SCV, HVb("h0")))], "%s e. LW" % HVb("h0"))
        hl = c2.st("eqeltrd", [d["hv"], il], "( h1 ` h0 ) e. LW")
        return c2.st("elind", [m2, hl], IHTb("h0"))
    iht = ral_intro(p, c, "r", "h0", "G", IHTb, piht)
    # REACH, NCVH, FLD, then krhstr
    # the bases past the lifts: RSv past NFM and q1 past NJ are Z
    cbr = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( k1 ` ( %s +o w ) ) = ( k1 ` ( %s +o v ) ) )" % (fJ, fJ))], "%s = %s" % (RSk, RSv))], "%s = %s" % (RSk, RSv))
    rsvD = c.st("eqeltrrd", [cbr, rsD], "%s e. %s" % (RSv, D2))
    KTv = KXT(TB, fJ, "s", RSv, "U")
    k1Tv, _ = rw(p, c, k1T, "k1 e. %s" % KT, cbr, RSk, RSv)
    css = kasm.apply(p, c, "kcvsshwp", tinst(KCVSSH_H, {"K1": NJ}), tinst(KCVSSH_C, {"K1": NJ}), {"w0 e. %s" % D2: w0D, "%s e. suc %s" % (NJ, NLr): njS})
    CSS = tinst(KCVSSH_C, {"K1": NJ})
    RSS = "A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v )" % (RSk, NFM, B0)

    def prqa(cv):
        Lv = lambda lab, st: up(p, lab, st, [c.H, cv.H])
        vO = cv.get("v1 e. _om")
        e1 = cv.st("fveq1d", [Lv(c.st("eqcomd", [cbr], "%s = %s" % (RSv, RSk)), "%s = %s" % (RSv, RSk))], "( %s ` ( %s +o v1 ) ) = ( %s ` ( %s +o v1 ) )" % (RSv, NFM, RSk, NFM))
        e2 = rsp_at(p, cv, "v", "v1", "_om", lambda v: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (RSk, NFM, v, B0, v), Lv(c.st("simprd", [rsh], RSS), RSS), vO)
        e3 = cv.st("fveq1d", [Lv(qk, "%s = q1" % QJ)], "( %s ` ( %s +o v1 ) ) = ( q1 ` ( %s +o v1 ) )" % (QJ, NJ, NJ))
        e4 = rsp_at(p, cv, "w", "v1", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (QJ, NJ, w, B0, w), Lv(css, CSS), vO)
        r = cv.st("eqtr3d", [e4, e3], "( %s ` v1 ) = ( q1 ` ( %s +o v1 ) )" % (B0, NJ))
        return cv.st("3eqtrd", [e1, e2, r], "( %s ` ( %s +o v1 ) ) = ( q1 ` ( %s +o v1 ) )" % (RSv, NFM, NJ))
    rqa = ral_intro(p, c, "w", "v1", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( q1 ` ( %s +o %s ) )" % (RSv, NFM, w, NJ, w), prqa)
    rch = kasm.apply(p, c, "kreachp", HK, CK, {"%s e. %s" % (RSv, D2): rsvD, "q1 e. %s" % D2: q1D, "k1 e. %s" % KTv: k1Tv, KPS(TB, fJ): kpT, DMAs: dma,
                                              KPS(WJ, fJ): kpWf, om(NFM): nfmO, om(NJ): njO, POMs: pom, IHDs: ihd, IHTs: iht, RQAs: rqa})
    ncv0 = kasm.apply(p, c, "kncvwp", KNCV_H, KNCV_C, {"w0 e. %s" % D2: w0D})
    ncv1, N1 = rw(p, c, ncv0, KNCV_C, ck, CN, "k1")
    ncv2, N2 = rw(p, c, ncv1, N1, qk, QJ, "q1")
    ncv, N3 = rw(p, c, ncv2, N2, bk, BJ, "g1")
    assert N3 == NCVs
    fld0 = kasm.apply(p, c, "kfldktwp", KFLDCV_H, KFLDCV_C, {})
    fld, F1 = rw(p, c, fld0, KFLDCV_C, ck, CN, "k1")
    assert F1 == FLDs
    rh = kasm.apply(p, c, "krhstrw", HR, CR, {"w0 e. %s" % D2: w0D, "k1 e. %s" % D2: k1D, "q1 e. %s" % D2: q1D, "g1 e. %s" % D2: b1D,
                                            HIVs: hiv, HIUs: hiu, FLDs: fld, NCVs: ncv, REACHs: rch})
    fin, FC = rw(p, c, rh, CR, g(EQS[0]), "k1", CN)
    assert FC == KRRHS_C
    # eliminate the set variables
    om_ = p.st("omex", [], "_om e. _V")
    SETS = [p.st("mptex", [om_], "%s e. _V" % CN), p.st("fvex", [], "%s e. _V" % QJ), p.st("mptex", [om_], "%s e. _V" % BJ), p.st("mptex", [om_], "%s e. _V" % HV)]
    H4 = [c0.H]
    for e in EQS:
        H4.append("( %s /\\ %s )" % (H4[-1], e))
    assert H4[-1] == c.H
    cur = fin
    for i in (3, 2, 1, 0):
        term = EQS[i].split(" = ", 1)[1]
        ST = "( %s -> %s )" % (H4[i], KRRHS_C)
        ex = p.st("expcom", [cur], "( %s -> %s )" % (EQS[i], ST))
        vt = p.st("vtocleg", [ex], "( %s e. _V -> %s )" % (term, ST))
        cur = p.st("ax-mp", [SETS[i], vt], ST)
    p.done()


if __name__ == "__main__":
    gen_kcvsshwp()
    gen_krrhsw()
    open("k107b.msrc", "w").write("\n".join(kh.L) + "\n")
