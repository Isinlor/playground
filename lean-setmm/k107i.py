#!/usr/bin/env python3
"""v3 copy of k97d: khmqwp, the major premise facts ` HMAJ ` and ` HJQ ` of
` krlhswp ` (the ` HMQ ` of ` krmiotrwp ` at one rule valuation), with
k80a's ` kmajv ` replaced by kmajvp: the value of a rule's major premise
is the constructor's value applied to the parameters' values and then to
the fields' values ( ` kiba ` twice, ` kict ` ).  As in k97d: the minor
premise's ` HC ` (k105d, at the converted prefix, which is ` Z ` past the
minor premise's position, ` kcvsshwp ` ) at the valuation ` YS2 ` reached at
the auxiliary model relates the auxiliary constructor's value at the
converted fields to the constructor's value at the fields of the rule
valuation ( ` kcjysw ` , ` kyspos ` , ` krbsh ` , ` kawext ` , kmajvp with the
parameters' part of both valuations ` Z ` ); at an original owner they are
equal, at an auxiliary one ` KTw ` sends the former to the latter, which
` HM1 ` types and ` L' ` sends back.  The set-up before the minor premise's
` HC ` is ` krrhswp ` 's (k107b).  Writes k107i.msrc."""
import kh
import k92b
from k107b import *
from k13c import AW
from k64b import RB
from k105b import AX, HM1, HM2
from k105d import HC, HCe, TU, TV, SHZ
from k105e import HMb, HMT
from k105f import REN
from k78d import STEP
from k78e import KYSPOS_H, KYSPOS_C
from k96j import CJr
from k97c import KCJYS_C
from k41h import Ie
from k44b import OJ, USp
from k106s import HMAJ, HJQ
from k79g import SGs
import k43b
import k44t
del kh.L[:]

KTW = k92b.KTW

# ------------------------------------------------------------------ kmajvp
MAJm, CJm = k44t.MAJt, k44t.CJm
KJ = k43b.Ks("J")
K2 = "( ( %s +o %s ) +o %s )" % (fJ, Mm, NF)
B1M = "( ( KBa ` <. %s , %s >. ) ` %s )" % (CJm, Pp, K2)
assert MAJm == "( ( KBa ` <. %s , %s >. ) ` (/) )" % (B1M, fJ)
KIg = lambda e, r, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, r, X)
RW = lambda i: "( w e. _om |-> ( A ` ( %s +o w ) ) )" % i
KMAJVP_H = (("s e. %s" % D1, "S = %s" % SGs, "X e. %s" % D3), ("A e. %s" % D2, om(Pp)), (om(fJ), om(Mm), om(NF)))
KMAJVP_C = "%s = %s" % (KIg(MAJm, "A", "X"), AW(AW("( ( X ` %s ) ` S )" % KJ, Pp, RW(K2)), fJ, RW("(/)")))


def gen_kmajvp():
    p = P("kmajvp", "The value of a rule's major premise is the constructor's value applied to the parameters' values and then to the fields' values.")
    c = Ctx(p, KMAJVP_H)
    g = c.get
    sS, xD, aD, pO, fO, mO, nO = g("s e. %s" % D1), g("X e. %s" % D3), g("A e. %s" % D2), g(om(Pp)), g(om(fJ)), g(om(Mm)), g(om(NF))
    k2O = Arith(p, c, {fJ: fO, Mm: mO, NF: nO}).mem(K2)
    SX = "( s e. %s /\\ X e. %s )" % (D1, D3)
    sx = c.st("jca", [sS, xD], SX)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")

    def kiba(IC, icV, F, Fl, i, il):
        KB = lambda ii, r: "%s = %s" % (KIg("( ( KBa ` <. %s , %s >. ) ` %s )" % (IC, F, ii), r, "X"), AW(KIg(IC, r, "X"), F, "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (r, ii)))
        KA = lambda ii: "A. r e. %s %s" % (D2, KB(ii, "r"))
        k0 = c.st("sylc", [Fl, sx, p.st("kiba", [icV], "( %s e. _om -> ( %s -> A. i e. _om %s ) )" % (F, SX, KA("i")))], "A. i e. _om %s" % KA("i"))
        k1 = rsp_at(p, c, "i", i, "_om", KA, k0, il)
        return rsp_at(p, c, "r", "A", D2, lambda r: KB(i, r), k1, aD)
    outer = kiba(B1M, p.st("fvex", [], "%s e. _V" % B1M), fJ, fO, "(/)", z0)
    inner = kiba(CJm, p.st("opex", [], "%s e. _V" % CJm), Pp, pO, K2, k2O)
    KC = KIg(CJm, "A", "X")
    usV = p.st("ifex", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , i' >. ) e. _V"), p.st("mptex", [p.st("omex", [], "_om e. _V")], "( i' e. _om |-> <. 4o , suc i' >. ) e. _V")], "%s e. _V" % USp)
    V3 = "( s e. %s /\\ A e. %s /\\ X e. %s )" % (D1, D2, D3)
    R2 = "( ( X ` %s ) ` %s )" % (KJ, SGs)
    kc = c.st("syl", [c.st("3jca", [sS, aD, xD], V3), p.st("kict", [p.st("fvex", [], "%s e. _V" % KJ), usV], "( %s -> %s = %s )" % (V3, KC, R2))], "%s = %s" % (KC, R2))
    sg = c.st("fveq2d", [c.st("eqcomd", [g("S = %s" % SGs)], "%s = S" % SGs)], "%s = ( ( X ` %s ) ` S )" % (R2, KJ))
    i1, I1 = eq_sub(p, c, c.st("eqtrd", [kc, sg], "%s = ( ( X ` %s ) ` S )" % (KC, KJ)), KC, "( ( X ` %s ) ` S )" % KJ, AW(KC, Pp, RW(K2)))
    ib = c.st("eqtrd", [inner, i1], "%s = %s" % (KIg(B1M, "A", "X"), I1))
    o1, O1 = eq_sub(p, c, ib, KIg(B1M, "A", "X"), I1, AW(KIg(B1M, "A", "X"), fJ, RW("(/)")))
    assert "%s = %s" % (KIg(MAJm, "A", "X"), O1) == KMAJVP_C
    c.st("eqtrd", [outer, o1], KMAJVP_C)
    p.done()


# ------------------------------------------------------------------ khmqwp
OJD = "%s e. dom ( 1st ` D )" % OJ
MAPJ = dict(REN, E=WJ, H=FR, F=fJ, C=KJ, O=OJ)
HCJ = tinst(HC, MAPJ)
HCeJ = lambda e, b: tinst(tinst(HCe("E@", "B@"), MAPJ), {"E@": e, "B@": b})
TUJ = lambda e: tinst(tinst(TU("E@"), MAPJ), {"E@": e})
TVJ = lambda e, b: tinst(tinst(TV("E@", "B@"), MAPJ), {"E@": e, "B@": b})
SHZJ = lambda a: tinst(SHZ(a), MAPJ)
JN = "( J +o %s )" % NF
HJI = "( -. %s e. N -> A. h' e. %s ( ( L' ` %s ) ` %s ) = h' )" % (OJ, AX("U", OJ), OJ, KTW("h'"))
KHMQ_H = (KRRHS_H, (OJD, HCJ, HJI))
KHMQ_C = "( %s /\\ %s )" % (HMAJ, HJQ)
Y2k = RB("k1", fJ, "q1")
STEPh = tinst(STEP, {"H": "h1"})
YSk = "( seqom ( %s , %s ) ` G )" % (STEPh, Y2k)
YS1k = "( seqom ( %s , w0 ) ` G )" % STEPh
VPk = RB(YS1k, FR, "g1")
CJk = tinst(CJr, MH)
assert CK == "%s e. %s" % (YSk, KXT(WJ, FR, "s", "q1", "U"))
assert "( %s ` %s )" % (CJk, YSk) in TVJ(YSk, "g1")
assert SHZJ("a") == "A. w e. _om ( a ` ( %s +o w ) ) = ( %s ` w )" % (JN, B0)
for _v in ("E@", "B@"):
    assert _v not in HCJ.split()


def gen_khmqwp():
    p = P("khmqwp", "v3: at a rule valuation the major premise's value at the restored constant values lies in the owner's value applied to the parameters' values and converts to its value at the auxiliary model on the converted valuation.")
    c0 = Ctx(p, KHMQ_H)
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
    # the minor premise's HC at the reached valuation
    HC1 = lambda b: "A. a e. %s ( %s -> A. e e. %s %s )" % (D2, SHZJ("a"), KXT(WJ, FR, "s", "a", "U"), HCeJ("e", b))
    HC2 = lambda a: "( %s -> A. e e. %s %s )" % (SHZJ(a), KXT(WJ, FR, "s", a, "U"), HCeJ("e", "g1"))
    assert HCJ == "A. b e. %s %s" % (D2, HC1("b"))
    h1_ = rsp_at(p, c, "b", "g1", D2, HC1, g(HCJ), b1D)
    # the converted prefix is Z past the minor premise's position ( kcvsshwp )
    szq0, SZ0 = rw(p, c, css, CSS, qk, QJ, "q1")
    szq, SZ1 = rw(p, c, szq0, SZ0, Arith(p, c, {NF: nfO, "J": jO}).eq(NJ, JN), NJ, JN)
    assert SZ1 == SHZJ("q1")
    h2_ = c.st("mpd", [szq, rsp_at(p, c, "a", "q1", D2, HC2, h1_, q1D)], "A. e e. %s %s" % (KXT(WJ, FR, "s", "q1", "U"), HCeJ("e", "g1")))
    h3_ = rsp_at(p, c, "e", YSk, KXT(WJ, FR, "s", "q1", "U"), lambda e: HCeJ(e, "g1"), h2_, rch)
    TU1, TV1 = TUJ(YSk), TVJ(YSk, "g1")
    HA0, HN0, HY0 = "%s e. %s" % (TU1, AX("U", OJ)), "( -. %s e. N -> %s = %s )" % (OJ, KTW(TU1), TV1), "( %s e. N -> %s = %s )" % (OJ, TU1, TV1)
    assert HCeJ(YSk, "g1") == "( %s /\\ %s /\\ %s )" % (HA0, HN0, HY0)
    hA0, hN0, hY0 = c.st("simp1d", [h3_], HA0), c.st("simp2d", [h3_], HN0), c.st("simp3d", [h3_], HY0)
    # the converted valuation at V rebased onto the prefix ( kcjys )
    CJY = tinst(KCJYS_C, MH)
    assert CJY == "( %s ` %s ) = %s" % (CJk, YSk, VPk)
    cjy = kasm.apply(p, c, "kcjysw", HR, CJY, {"w0 e. %s" % D2: w0D, "k1 e. %s" % D2: k1D, "q1 e. %s" % D2: q1D, "g1 e. %s" % D2: b1D,
                                             HIVs: hiv, HIUs: hiu, FLDs: fld, NCVs: ncv, REACHs: rch})
    KSF = "( KSb ` <. %s , %s >. )" % (FR, fJ)
    ks = c.st("syl2anc", [fO, gO, p.st("ksbadd", [], "( ( %s e. _om /\\ G e. _om ) -> %s = G )" % (fJ, KSF))], "%s = G" % KSF)
    u1, U1 = eq_sub(p, c, ks, KSF, "G", TU1)
    v0, V0 = eq_sub(p, c, cjy, "( %s ` %s )" % (CJk, YSk), VPk, TV1)
    v1, V1 = eq_sub(p, c, ks, KSF, "G", V0)
    SHG = lambda y: "( w e. _om |-> ( %s ` ( G +o w ) ) )" % y
    SH0 = lambda y: "( w e. _om |-> ( %s ` ( (/) +o w ) ) )" % y
    KU, KV = "( ( U ` %s ) ` S )" % KJ, "( ( V ` %s ) ` S )" % KJ
    KUZ, KVZ = AW(KU, Pp, B0), AW(KV, Pp, B0)
    assert U1 == AW(KUZ, fJ, SHG(YSk)) and V1 == AW(KVZ, fJ, SHG(VPk))
    # the positions of the reached valuations
    def phl(c2):
        d = rf(c2)
        SCV = "( s e. %s /\\ w0 e. %s /\\ V e. %s )" % (D1, D2, D3)
        ik = rsp_at(p, c2, "r", "h0", "G", lambda r: "%s e. KEx" % IHr(r), c2.get(IHK), d["hG"])
        il = c2.st("syl2anc", [ik, c2.st("3jca", [c2.get("s e. %s" % D1), d["L2"](w0D, "w0 e. %s" % D2), c2.get("V e. %s" % D3)], SCV),
                               p.st("kilw", [], "( ( %s e. KEx /\\ %s ) -> %s e. LW )" % (IHr("h0"), SCV, HVb("h0")))], "%s e. LW" % HVb("h0"))
        return c2.st("eqeltrd", [d["hv"], il], "( h1 ` h0 ) e. LW")
    HL = "A. r e. G ( h1 ` r ) e. LW"
    hl = ral_intro(p, c, "r", "h0", "G", lambda r: "( h1 ` %s ) e. LW" % r, phl)
    KB2 = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( q1 ` w ) /\\ A. x e. %s ( %s ` x ) = ( k1 ` x ) )" % (Y2k, D2, Y2k, fJ, fJ, Y2k)
    kb2 = c.st("syl3anc", [k1D, q1D, fO, p.st("krbsh", [], "( ( k1 e. %s /\\ q1 e. %s /\\ %s e. _om ) -> %s )" % (D2, D2, fJ, KB2))], KB2)
    y2D = c.st("simp1d", [kb2], "%s e. %s" % (Y2k, D2))
    y2k = c.st("simp3d", [kb2], "A. x e. %s ( %s ` x ) = ( k1 ` x )" % (fJ, Y2k))
    PC = lambda y: tinst(KYSPOS_C, {"Y": y, "R": "G", "H": "h1"})
    ysk = kasm.apply(p, c, "kyspos", tinst(KYSPOS_H, {"Y": Y2k, "R": "G", "H": "h1"}), PC(Y2k), {HL: hl, "%s e. %s" % (Y2k, D2): y2D})
    ys1 = kasm.apply(p, c, "kyspos", tinst(KYSPOS_H, {"Y": "w0", "R": "G", "H": "h1"}), PC("w0"), {HL: hl, "w0 e. %s" % D2: w0D})
    SHF = lambda q, y: "A. w e. _om ( %s ` ( G +o w ) ) = ( %s ` w )" % (q, y)
    assert PC(Y2k).startswith("( %s e. %s /\\ %s /\\ " % (YSk, D2, SHF(YSk, Y2k)))
    yskD, yks = c.st("simp1d", [ysk], "%s e. %s" % (YSk, D2)), c.st("simp2d", [ysk], SHF(YSk, Y2k))
    ys1D, y1s = c.st("simp1d", [ys1], "%s e. %s" % (YS1k, D2)), c.st("simp2d", [ys1], SHF(YS1k, "w0"))
    KBV = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( g1 ` w ) /\\ A. x e. %s ( %s ` x ) = ( %s ` x ) )" % (VPk, D2, VPk, FR, FR, VPk, YS1k)
    frO = Arith(p, c, {fJ: fO, "G": gO}).mem(FR)
    kbv = c.st("syl3anc", [ys1D, b1D, frO, p.st("krbsh", [], "( ( %s e. %s /\\ g1 e. %s /\\ %s e. _om ) -> %s )" % (YS1k, D2, D2, FR, KBV))], KBV)
    vpD = c.st("simp1d", [kbv], "%s e. %s" % (VPk, D2))
    vag = c.st("simp3d", [kbv], "A. x e. %s ( %s ` x ) = ( %s ` x )" % (FR, VPk, YS1k))
    # the fields' values agree: kawext at both models
    def agree(Yb, Ybl, Z, Zl, entry):
        """( c.H -> AW ( a , F , SHG ( Yb ) ) = AW ( a , F , SH0 ( Z ) ) ) as a closed-over-a statement; entry(c2) proves ( Yb ` ( G +o h0 ) ) = ( Z ` h0 )"""
        GB = lambda o: "( %s ` %s ) = ( %s ` %s )" % (SHG(Yb), o, SH0(Z), o)

        def pa(c2):
            ch = [c.H, c2.H]
            hF = c2.get("h0 e. %s" % fJ)
            hO = c2.st("syl2anc", [hF, c2.get(om(fJ)), p.st("elnn", [], "( ( h0 e. %s /\\ %s e. _om ) -> h0 e. _om )" % (fJ, fJ))], "h0 e. _om")
            e1 = c2.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (SHG(Yb), SHG(Yb))), p.st("!cong", [], "( w = h0 -> ( %s ` ( G +o w ) ) = ( %s ` ( G +o h0 ) ) )" % (Yb, Yb)), hO,
                                   c2.st("a1i", [p.st("fvex", [], "( %s ` ( G +o h0 ) ) e. _V" % Yb)], "( %s ` ( G +o h0 ) ) e. _V" % Yb)], "( %s ` h0 ) = ( %s ` ( G +o h0 ) )" % (SHG(Yb), Yb))
            e2 = c2.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (SH0(Z), SH0(Z))), p.st("!cong", [], "( w = h0 -> ( %s ` ( (/) +o w ) ) = ( %s ` ( (/) +o h0 ) ) )" % (Z, Z)), hO,
                                   c2.st("a1i", [p.st("fvex", [], "( %s ` ( (/) +o h0 ) ) e. _V" % Z)], "( %s ` ( (/) +o h0 ) ) e. _V" % Z)], "( %s ` h0 ) = ( %s ` ( (/) +o h0 ) )" % (SH0(Z), Z))
            z0 = c2.st("fveq2d", [c2.st("syl", [hO, p.st("nna0r", [], "( h0 e. _om -> ( (/) +o h0 ) = h0 )")], "( (/) +o h0 ) = h0")], "( %s ` ( (/) +o h0 ) ) = ( %s ` h0 )" % (Z, Z))
            en = entry(c2, ch, hF, hO)
            return c2.st("eqtr4d", [c2.st("eqtrd", [e1, en], "( %s ` h0 ) = ( %s ` h0 )" % (SHG(Yb), Z)), c2.st("eqtrd", [e2, z0], "( %s ` h0 ) = ( %s ` h0 )" % (SH0(Z), Z))], GB("h0"))
        ag = ral_intro(p, c, "o", "h0", fJ, GB, pa)
        sgD = c.st("syl2anc", [Ybl, gO, p.st("kshncl", [], "( ( %s e. %s /\\ G e. _om ) -> %s e. %s )" % (Yb, D2, SHG(Yb), D2))], "%s e. %s" % (SHG(Yb), D2))
        z0O = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
        s0D = c.st("syl2anc", [Zl, z0O, p.st("kshncl", [], "( ( %s e. %s /\\ (/) e. _om ) -> %s e. %s )" % (Z, D2, SH0(Z), D2))], "%s e. %s" % (SH0(Z), D2))
        KXB = lambda a, b: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> %s = %s )" % (fJ, b, SH0(Z), AW(a, fJ, b), AW(a, fJ, SH0(Z)))
        KXA = lambda a: "A. b e. %s %s" % (D2, KXB(a, "b"))
        k0 = c.st("sylc", [fO, s0D, p.st("kawext", [], "( %s e. _om -> ( %s e. %s -> A. a e. _V %s ) )" % (fJ, SH0(Z), D2, KXA("a")))], "A. a e. _V %s" % KXA("a"))
        return lambda a, al: c.st("mpd", [ag, rsp_at(p, c, "b", SHG(Yb), D2, lambda b: KXB(a, b), rsp_at(p, c, "a", a, "_V", KXA, k0, al), sgD)], "%s = %s" % (AW(a, fJ, SHG(Yb)), AW(a, fJ, SH0(Z))))

    def ent_u(c2, ch, hF, hO):
        L2 = lambda lab, st: up(p, lab, st, ch)
        a1 = rsp_at(p, c2, "w", "h0", "_om", lambda w: "( %s ` ( G +o %s ) ) = ( %s ` %s )" % (YSk, w, Y2k, w), L2(yks, SHF(YSk, Y2k)), hO)
        a2 = rsp_at(p, c2, "x", "h0", fJ, lambda x: "( %s ` %s ) = ( k1 ` %s )" % (Y2k, x, x), L2(y2k, "A. x e. %s ( %s ` x ) = ( k1 ` x )" % (fJ, Y2k)), hF)
        return c2.st("eqtrd", [a1, a2], "( %s ` ( G +o h0 ) ) = ( k1 ` h0 )" % YSk)

    def ent_v(c2, ch, hF, hO):
        L2 = lambda lab, st: up(p, lab, st, ch)
        A2 = Arith(p, c2, {fJ: L2(fO, om(fJ)), "G": L2(gO, "G e. _om"), "h0": hO})
        gh = c2.st("mpbid", [hF, c2.st("syl3anc", [hO, L2(fO, om(fJ)), L2(gO, "G e. _om"), p.st("nnaord", [], "( ( h0 e. _om /\\ %s e. _om /\\ G e. _om ) -> ( h0 e. %s <-> ( G +o h0 ) e. ( G +o %s ) ) )" % (fJ, fJ, fJ))],
                                       "( h0 e. %s <-> ( G +o h0 ) e. ( G +o %s ) )" % (fJ, fJ))], "( G +o h0 ) e. ( G +o %s )" % fJ)
        ghF = c2.st("eleqtrd", [gh, A2.eq("( G +o %s )" % fJ, FR)], "( G +o h0 ) e. %s" % FR)
        a1 = rsp_at(p, c2, "x", "( G +o h0 )", FR, lambda x: "( %s ` %s ) = ( %s ` %s )" % (VPk, x, YS1k, x), L2(vag, "A. x e. %s ( %s ` x ) = ( %s ` x )" % (FR, VPk, YS1k)), ghF)
        a2 = rsp_at(p, c2, "w", "h0", "_om", lambda w: "( %s ` ( G +o %s ) ) = ( w0 ` %s )" % (YS1k, w, w), L2(y1s, SHF(YS1k, "w0")), hO)
        return c2.st("eqtrd", [a1, a2], "( %s ` ( G +o h0 ) ) = ( w0 ` h0 )" % VPk)
    au = agree(YSk, yskD, "k1", k1D, ent_u)
    av = agree(VPk, vpD, "w0", w0D, ent_v)
    kuV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % KUZ)], "%s e. _V" % KUZ)
    kvV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % KVZ)], "%s e. _V" % KVZ)
    QUk, PV = KIw(MAJm, "k1", "U"), KIw(MAJm, "w0", "V")
    # the major premise's value: the constructor's value applied to Z and the fields ( kmajvp )
    k2n = A.eq(K2, NLr)
    zfn = c.st("ffnd", [c.st("syl", [b0D, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (B0, D2, B0))], "%s : _om --> LW" % B0)], "%s Fn _om" % B0)
    UV = [x for x in ("v1", "u1", "t1", "s0") if x not in c.H.split()][0]
    ZM = "( %s e. _om |-> ( %s ` %s ) )" % (UV, B0, UV)
    zmp = c.st("sylib", [zfn, p.st("dffn5", [], "( %s Fn _om <-> %s = %s )" % (B0, B0, ZM))], "%s = %s" % (B0, ZM))

    def rwz(Y, shl):
        """( c.H -> RW ( Y ) = Z ) from shl : ( c.H -> A. v e. _om ( Y ` ( NLr +o v ) ) = ( Z ` v ) )"""
        RWY = "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (Y, K2)
        RWU = "( %s e. _om |-> ( %s ` ( %s +o %s ) ) )" % (UV, Y, K2, UV)
        cb = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = %s -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o %s ) ) )" % (UV, Y, K2, Y, K2, UV))], "%s = %s" % (RWY, RWU))], "%s = %s" % (RWY, RWU))
        cw = Ctx(p, (c.t, "%s e. _om" % UV))
        Lw = lambda lab, st: up(p, lab, st, [c.H, cw.H])
        e1 = cw.st("fveq2d", [cw.st("oveq1d", [Lw(k2n, "%s = %s" % (K2, NLr))], "( %s +o %s ) = ( %s +o %s )" % (K2, UV, NLr, UV))], "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (Y, K2, UV, Y, NLr, UV))
        SV = "A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v )" % (Y, NLr, B0)
        e2 = rsp_at(p, cw, "v", UV, "_om", lambda v: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (Y, NLr, v, B0, v), Lw(shl, SV), cw.get("%s e. _om" % UV))
        mp = p.st("mpteq2dva", [cw.st("eqtrd", [e1, e2], "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (Y, K2, UV, B0, UV))], "( %s -> %s = %s )" % (c.H, RWU, ZM))
        return c.st("eqtr4d", [c.st("eqtrd", [cb, mp], "%s = %s" % (RWY, ZM)), zmp], "%s = %s" % (RWY, B0)), RWY
    SHK = "( k1 e. %s /\\ A. v e. _om ( k1 ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NLr, B0)
    shk = c.st("syl21anc", [ctxu, ek3, k1X, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ k1 e. %s ) -> %s )" % (CTXU, EK3, XTU, SHK))], SHK)
    zk, RWk = rwz("k1", c.st("simprd", [shk], "A. v e. _om ( k1 ` ( %s +o v ) ) = ( %s ` v )" % (NLr, B0)))
    zw, RWw = rwz("w0", c.st("simprd", [shr], WSHv))
    MJU, MJV = {"A": "k1", "X": "U"}, {"A": "w0", "X": "V"}
    mU0 = kasm.apply(p, c, "kmajvp", tinst(KMAJVP_H, MJU), tinst(KMAJVP_C, MJU), {"k1 e. %s" % D2: k1D})
    mV0 = kasm.apply(p, c, "kmajvp", tinst(KMAJVP_H, MJV), tinst(KMAJVP_C, MJV), {"w0 e. %s" % D2: w0D})
    assert tinst(KMAJVP_C, MJU) == "%s = %s" % (QUk, AW(AW(KU, Pp, RWk), fJ, SH0("k1")))
    mU1, MU1 = eq_sub(p, c, zk, RWk, B0, AW(AW(KU, Pp, RWk), fJ, SH0("k1")))
    mV1, MV1 = eq_sub(p, c, zw, RWw, B0, AW(AW(KV, Pp, RWw), fJ, SH0("w0")))
    assert MU1 == AW(KUZ, fJ, SH0("k1")) and MV1 == AW(KVZ, fJ, SH0("w0"))
    mU = c.st("eqtrd", [mU0, mU1], "%s = %s" % (QUk, MU1))
    mV = c.st("eqtrd", [mV0, mV1], "%s = %s" % (PV, MV1))
    eu = c.st("eqtr4d", [c.st("eqtrd", [u1, au(KUZ, kuV)], "%s = %s" % (TU1, MU1)), mU], "%s = %s" % (TU1, QUk))
    ev = c.st("eqtr4d", [c.st("eqtrd", [c.st("eqtrd", [v0, v1], "%s = %s" % (TV1, V1)), av(KVZ, kvV)], "%s = %s" % (TV1, MV1)), mV], "%s = %s" % (TV1, PV))
    hA, HA = rw(p, c, hA0, HA0, eu, TU1, QUk)
    hN1, HN1 = rw(p, c, hN0, HN0, eu, TU1, QUk)
    hN, HN = rw(p, c, hN1, HN1, ev, TV1, PV)
    hY1, HY1 = rw(p, c, hY0, HY0, eu, TU1, QUk)
    hY, HY = rw(p, c, hY1, HY1, ev, TV1, PV)
    # the owner's model facts
    oj = g(OJD)
    hm = rsp_at(p, c, "t", OJ, NF, HMb, g(HMT), oj)
    hm1, hm2 = c.st("simpld", [hm], HM1(OJ)), c.st("simprd", [hm], HM2(OJ))
    AU_, AV_ = AX("U", OJ), AX("V", OJ)
    LP = "( ( L' ` %s ) ` %s )" % (OJ, PV)
    HJQk = "if ( %s e. N , %s , %s ) = %s" % (OJ, PV, LP, QUk)
    GO = "( %s e. %s /\\ %s )" % (PV, AV_, HJQk)
    # an original owner
    cY = Ctx(p, (c.t, "%s e. N" % OJ))
    LY = lambda lab, st: up(p, lab, st, [c.H, cY.H])
    yN = cY.get("%s e. N" % OJ)
    qp = cY.st("mpd", [yN, LY(hY, HY)], "%s = %s" % (QUk, PV))
    vu = cY.st("mpd", [yN, LY(hm2, HM2(OJ))], "( V ` %s ) = ( U ` %s )" % (Ie(OJ), Ie(OJ)))
    ax1, AX1 = eq_sub(p, cY, vu, "( V ` %s )" % Ie(OJ), "( U ` %s )" % Ie(OJ), AV_)
    assert AX1 == AU_
    yA = cY.st("eleqtrrd", [cY.st("eqeltrrd", [qp, LY(hA, HA)], "%s e. %s" % (PV, AU_)), ax1], "%s e. %s" % (PV, AV_))
    yQ = cY.st("eqtr4d", [cY.st("iftrued", [yN], "if ( %s e. N , %s , %s ) = %s" % (OJ, PV, LP, PV)), qp], HJQk)
    gY = cY.st("jca", [yA, yQ], GO)
    # an auxiliary owner
    cN = Ctx(p, (c.t, "-. %s e. N" % OJ))
    LN = lambda lab, st: up(p, lab, st, [c.H, cN.H])
    nN = cN.get("-. %s e. N" % OJ)
    kp = cN.st("mpd", [nN, LN(hN, HN)], "%s = %s" % (KTW(QUk), PV))
    H1b = lambda h: "%s e. %s" % (KTW(h), AV_)
    m1 = rsp_at(p, cN, "h'", QUk, AU_, H1b, cN.st("mpd", [nN, LN(hm1, HM1(OJ))], "A. h' e. %s %s" % (AU_, H1b("h'"))), LN(hA, HA))
    nA = cN.st("eqeltrrd", [kp, m1], "%s e. %s" % (PV, AV_))
    JIb = lambda h: "( ( L' ` %s ) ` %s ) = %s" % (OJ, KTW(h), h)
    assert HJI == "( -. %s e. N -> A. h' e. %s %s )" % (OJ, AU_, JIb("h'"))
    j1 = rsp_at(p, cN, "h'", QUk, AU_, JIb, cN.st("mpd", [nN, cN.get(HJI)], "A. h' e. %s %s" % (AU_, JIb("h'"))), LN(hA, HA))
    lq = cN.st("eqtr3d", [cN.st("fveq2d", [kp], "( ( L' ` %s ) ` %s ) = %s" % (OJ, KTW(QUk), LP)), j1], "%s = %s" % (LP, QUk))
    nQ = cN.st("eqtrd", [cN.st("iffalsed", [nN], "if ( %s e. N , %s , %s ) = %s" % (OJ, PV, LP, LP)), lq], HJQk)
    gN = cN.st("jca", [nA, nQ], GO)
    go = p.st("pm2.61dan", [gY, gN], "( %s -> %s )" % (c.H, GO))
    fin, FC = rw(p, c, go, GO, g(EQS[0]), "k1", CN)
    assert FC == KHMQ_C
    om_ = p.st("omex", [], "_om e. _V")
    SETS = [p.st("mptex", [om_], "%s e. _V" % CN), p.st("fvex", [], "%s e. _V" % QJ), p.st("mptex", [om_], "%s e. _V" % BJ), p.st("mptex", [om_], "%s e. _V" % HV)]
    H4 = [c0.H]
    for e in EQS:
        H4.append("( %s /\\ %s )" % (H4[-1], e))
    assert H4[-1] == c.H
    cur = fin
    for i in (3, 2, 1, 0):
        term = EQS[i].split(" = ", 1)[1]
        ST = "( %s -> %s )" % (H4[i], KHMQ_C)
        ex = p.st("expcom", [cur], "( %s -> %s )" % (EQS[i], ST))
        vt = p.st("vtocleg", [ex], "( %s e. _V -> %s )" % (term, ST))
        cur = p.st("ax-mp", [SETS[i], vt], ST)
    p.done()


if __name__ == "__main__":
    gen_kmajvp()
    gen_khmqwp()
    open("k107i.msrc", "w").write("\n".join(kh.L) + "\n")
