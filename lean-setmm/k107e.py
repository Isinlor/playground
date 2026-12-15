#!/usr/bin/env python3
"""v3 (k107, fifth part): krmiotrwp, k96z's ` krmiotrw ` with parameters: the
restored iota rule ` J ` holds at the restored constant values ` V ` at the
tail ` R0 ` ( ` kmiogen ` at ` V ` ).  A valuation of the rule's
` NL = Pp +o NLr ` binders reached at ` V ` splits ( ` kxtsplit ` ) into the
parameters' valuation ` ZS ` (its entries past the first ` NLr ` binders),
reached through the rule telescope's first ` Pp ` binders, and a valuation
of the rest ( ` E ` , the telescope's body after the parameters) reached
from ` ZS ` , where ` kriowp ` applies with ` Z ` replaced by ` ZS ` .  The
facts of ` kriowp ` that mention ` Z ` are hypotheses for every parameters'
valuation; its ` UALL ` comes from the rule at every valuation at the
auxiliary model ( ` kmiouall ` 's ` PVALL ` ) by ` kxtjoin ` , the
parameters' valuations at ` V ` being ones at ` U ` ; its major premise
facts hold at every rule valuation ( ` HMQ ` ).  Writes k107e.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from karith import Arith
from k13b import KPS, rw, up
from k13c import rsp_at, ral_intro
from k16a import BD
from k16c import XTl
from k15b import R0
from k41h import NF, Mm, Pp
from k44b import NL, SPM
from k44f import T0R as T0
from k72a import NFM
from k63a import D1, D2, D3
from k106g import NLr
import k44x
from k44x import tel_atm
from k106s import HMAJ, HJQ
from k107d import KRIO_H, KRIO_C, UALL, UVb, XTw
from k79v import KMIOG_H, KMIOG_C, PVALL, KIOVb, XT0, PB, _KT, grp
del kh.L[:]

KTW = k92b.KTW

om = lambda x: "%s e. _om" % x
RO, XRm = k44x.RO, k44x.XRm
FJ = NLr[len("( %s +o " % NFM):-2]
assert NL == "( %s +o %s )" % (SPM, FJ) and NLr == "( %s +o %s )" % (NFM, FJ)
PNL = "( %s +o %s )" % (Pp, NLr)
ZS = lambda w: "( m0 e. _om |-> ( %s ` ( %s +o m0 ) ) )" % (w, NLr)
XTZ = lambda X: XTl(T0, Pp, R0, "s", X)
B1T = BD(T0, Pp)
ET = "E = %s" % B1T
LK = leaves(KRIO_H)
ZD = "Z e. %s" % D2
WX = "w0 e. %s" % XTw
assert ZD in LK and WX in LK and HMAJ in LK and HJQ in LK and UALL in LK
ZL = [l for l in LK if "Z" in l.split() and "w0" not in l.split() and l not in (UALL, ZD)]
OL = [l for l in LK if "Z" not in l.split() and "w0" not in l.split()]
assert not any(set(l.split()) & {"Y'", "L'"} for l in OL)
assert set(LK) == set(ZL) | set(OL) | {ZD, WX, HMAJ, HJQ, UALL}
for _v in ("f1", "m0"):
    assert _v not in tstr(KRIO_H).split() and _v not in tstr(KMIOG_H).split() and _v not in KRIO_C.split()
# the minor premises' conversion Y' and the preimage map L' depend on the parameters' valuation: families indexed by it
ZM = lambda z: {"Z": z, "Y'": "( Y' ` %s )" % z, "L'": "( L' ` %s )" % z}
ZALL = lambda l: "A. f1 e. %s %s" % (XTZ("V"), tinst(l, ZM("f1")))
XZUV = "A. f1 e. %s f1 e. %s" % (XTZ("V"), XTZ("U"))
HMQb = lambda w: "( %s /\\ %s )" % (tinst(HMAJ, dict(ZM(ZS(w)), w0=w)), tinst(HJQ, dict(ZM(ZS(w)), w0=w)))
XT0V = tinst(XT0, {"U": "V"})
HMQ = "A. w0 e. %s %s" % (XT0V, HMQb("w0"))
KMIOT4P_H = (grp(OL), grp([ZALL(l) for l in ZL] + [XZUV, HMQ]), grp(_KT + [om(RO), "R e. _V", ET, PVALL]))
KMIOT4P_C = tinst(KMIOG_C, {"U": "V"})
KIOVbV = lambda x: tinst(KIOVb(x), {"U": "V"})
PVALLV = tinst(PVALL, {"U": "V"})
assert PVALLV == "A. %s e. %s %s" % (PB, XT0V, KIOVbV(PB))
assert "U" not in " ".join(_KT).split()
_TK = set(tstr(KMIOT4P_H).split())
_KRW = set(tstr(KRIO_H).split())
FR_ = [x for x in ["m1", "j0", "k0", "e1", "g1", "h1", "k1", "q1", "r1"] if x not in _TK and x not in _KRW][0]
RV_ = [x for x in ["s0", "w1", "v1", "t1", "u1"] if x not in _TK and x not in _KRW and x != FR_][0]


def gen_krmiotrwp():
    p = P("krmiotrwp", "v3: the restored iota rule ` J ` holds at the restored constant values at the tail ` R0 ` : both sides have the same value, which lies in the value of the rule's type.")
    c = Ctx(p, KMIOT4P_H)
    g = c.get
    sS, vD, uD = g("s e. %s" % D1), g("V e. %s" % D3), g("U e. %s" % D3)
    pO, nfO, mmO, fO = g(om(Pp)), g(om(NF)), g(om(Mm)), g(om(FJ))
    A = Arith(p, c, {Pp: pO, NF: nfO, Mm: mmO, FJ: fO})
    nlO = A.mem(NLr)
    nle = A.eq(NL, PNL)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % k44x.B0)], "%s e. KEx" % k44x.B0)], "%s e. KEx" % k44x.B0)
    t0 = tel_atm(p, c, k44x.B0, b0K)
    assert k44x.TELm(k44x.B0) == T0
    tK, tkp = t0["tK"], t0["tkp"]
    tkp2, _ = rw(p, c, tkp, KPS(T0, NL), nle, NL, PNL)
    eK = g("E e. KEx")
    btK = c.st("eqeltrrd", [g(ET), eK], "%s e. KEx" % B1T)
    te = c.st("eqcomd", [g(ET)], "%s = E" % B1T)
    kpN = c.st("mpd", [tkp, c.st("syl", [A.le(Pp, NL), p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NL, KPS(T0, NL), KPS(T0, Pp)))], "( %s -> %s )" % (KPS(T0, NL), KPS(T0, Pp)))], KPS(T0, Pp))
    # the rule at every valuation at U , from kmiouall's PVALL

    def uall_at(cc, ch, zs, zsl, zsU):
        """( cc.H -> UALL [ Z := zs ] ) from zsU : ( cc.H -> zs e. XTZ ( U ) )"""
        UA = tinst(UALL, {"Z": zs})
        XU = tinst(XTl("E", NLr, "Z", "s", "U"), {"Z": zs})
        assert UA == "A. r e. %s %s" % (XU, UVb("r"))

        def pu(c3):
            ch3 = ch + [c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            rX = c3.get("%s e. %s" % (RV_, XU))
            rX1, _ = rw(p, c3, rX, "%s e. %s" % (RV_, XU), L3(g(ET), ET), "E", B1T)
            HJ_ = "( ( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ ( %s e. %s /\\ %s e. %s ) )" % (
                D1, R0, D2, D3, T0, KPS(T0, Pp), Pp, NLr, zs, XTZ("U"), RV_, tinst(XTl(B1T, NLr, "Z", "s", "U"), {"Z": zs}))
            hj = c3.st("jca", [c3.st("jca", [c3.st("3jca", [L3(sS, "s e. %s" % D1), L3(r0, "%s e. %s" % (R0, D2)), L3(uD, "U e. %s" % D3)], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)),
                                             c3.st("3jca", [L3(tK, "%s e. KEx" % T0), L3(kpN, KPS(T0, Pp)), c3.st("jca", [L3(pO, om(Pp)), L3(nlO, om(NLr))], "( %s e. _om /\\ %s e. _om )" % (Pp, NLr))],
                                                   "( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) )" % (T0, KPS(T0, Pp), Pp, NLr))],
                                      "( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (D1, R0, D2, D3, T0, KPS(T0, Pp), Pp, NLr)),
                               c3.st("jca", [up(p, zsU, "%s e. %s" % (zs, XTZ("U")), [cc.H, c3.H]), rX1], "( %s e. %s /\\ %s e. %s )" % (zs, XTZ("U"), RV_, tinst(XTl(B1T, NLr, "Z", "s", "U"), {"Z": zs})))], HJ_)
            XJ = XTl(T0, PNL, R0, "s", "U")
            jn = c3.st("syl", [hj, p.st("kxtjoin", [], "( %s -> %s e. %s )" % (HJ_, RV_, XJ))], "%s e. %s" % (RV_, XJ))
            jn2, _ = rw(p, c3, jn, "%s e. %s" % (RV_, XJ), L3(c.st("eqcomd", [nle], "%s = %s" % (PNL, NL)), "%s = %s" % (PNL, NL)), PNL, NL)
            pv = rsp_at(p, c3, PB, RV_, XT0, KIOVb, L3(g(PVALL), PVALL), jn2)
            assert KIOVb(RV_) == UVb(RV_)
            return pv
        return ral_intro(p, cc, "r", RV_, XU, UVb, pu)

    # the rule at every valuation at V ( kriowp )
    def prove(c2):
        ch = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch)
        W = FR_
        fx = c2.get("%s e. %s" % (W, XT0V))
        fx2, _ = rw(p, c2, fx, "%s e. %s" % (W, XT0V), L2(nle, "%s = %s" % (NL, PNL)), NL, PNL)
        CTX = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, R0, D2, D3)
        SPH = "( %s /\\ ( ( %s e. KEx /\\ %s e. KEx ) /\\ ( %s e. _om /\\ %s e. _om ) /\\ %s ) /\\ %s e. %s )" % (CTX, T0, B1T, Pp, NLr, KPS(T0, PNL), W, XTl(T0, PNL, R0, "s", "V"))
        RS = "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (W, NLr)
        SPC = "( %s e. %s /\\ %s e. %s )" % (RS, XTZ("V"), W, XTl(B1T, NLr, RS, "s", "V"))
        sp = c2.st("syl", [c2.st("3jca", [c2.st("3jca", [L2(sS, "s e. %s" % D1), L2(r0, "%s e. %s" % (R0, D2)), L2(vD, "V e. %s" % D3)], CTX),
                                          c2.st("3jca", [c2.st("jca", [L2(tK, "%s e. KEx" % T0), L2(btK, "%s e. KEx" % B1T)], "( %s e. KEx /\\ %s e. KEx )" % (T0, B1T)),
                                                         c2.st("jca", [L2(pO, om(Pp)), L2(nlO, om(NLr))], "( %s e. _om /\\ %s e. _om )" % (Pp, NLr)), L2(tkp2, KPS(T0, PNL))],
                                                "( ( %s e. KEx /\\ %s e. KEx ) /\\ ( %s e. _om /\\ %s e. _om ) /\\ %s )" % (T0, B1T, Pp, NLr, KPS(T0, PNL))), fx2], SPH),
                                 p.st("kxtsplit", [], "( %s -> %s )" % (SPH, SPC))], SPC)
        Z_ = ZS(W)
        cb = c2.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = m0 -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o m0 ) ) )" % (W, NLr, W, NLr))], "%s = %s" % (RS, Z_))], "%s = %s" % (RS, Z_))
        zsV, _ = rw(p, c2, c2.st("simpld", [sp], "%s e. %s" % (RS, XTZ("V"))), "%s e. %s" % (RS, XTZ("V")), cb, RS, Z_)
        wb, _ = rw(p, c2, c2.st("simprd", [sp], "%s e. %s" % (W, XTl(B1T, NLr, RS, "s", "V"))), "%s e. %s" % (W, XTl(B1T, NLr, RS, "s", "V")), cb, RS, Z_)
        wE, WE = rw(p, c2, wb, "%s e. %s" % (W, XTl(B1T, NLr, Z_, "s", "V")), L2(te, "%s = E" % B1T), B1T, "E")
        WXi = tinst(WX, {"w0": W, "Z": Z_})
        assert WE == WXi, (WE[:300], WXi[:300])
        # the parameters' valuation is a valuation
        CTXP = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, R0, D2, D3)
        EKP = "( %s e. KEx /\\ %s e. _om /\\ %s )" % (T0, Pp, KPS(T0, Pp))
        SHP = "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (Z_, D2, Z_, Pp, R0)
        zsh = c2.st("syl21anc", [c2.st("3jca", [L2(sS, "s e. %s" % D1), L2(r0, "%s e. %s" % (R0, D2)), L2(vD, "V e. %s" % D3)], CTXP),
                                 c2.st("3jca", [L2(tK, "%s e. KEx" % T0), L2(pO, om(Pp)), L2(kpN, KPS(T0, Pp))], EKP), zsV,
                                 p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ %s e. %s ) -> %s )" % (CTXP, EKP, Z_, XTZ("V"), SHP))], SHP)
        zD = c2.st("simpld", [zsh], "%s e. %s" % (Z_, D2))
        # the facts at the parameters' valuation
        facts = {tinst(ZD, {"Z": Z_}): zD, WXi: wE}
        for l in ZL:
            facts[tinst(l, ZM(Z_))] = rsp_at(p, c2, "f1", Z_, XTZ("V"), lambda z, l=l: tinst(l, ZM(z)), c2.get(ZALL(l)), zsV)
        hq = rsp_at(p, c2, "w0", W, XT0V, HMQb, c2.get(HMQ), fx)
        HA, HQ = tinst(HMAJ, dict(ZM(Z_), w0=W)), tinst(HJQ, dict(ZM(Z_), w0=W))
        facts[HA], facts[HQ] = c2.st("simpld", [hq], HA), c2.st("simprd", [hq], HQ)
        zsU = rsp_at(p, c2, "f1", Z_, XTZ("V"), lambda z: "%s e. %s" % (z, XTZ("U")), c2.get(XZUV), zsV)
        facts[tinst(UALL, {"Z": Z_})] = uall_at(c2, ch, Z_, zD, zsU)
        KH, KC = tinst(KRIO_H, dict(ZM(Z_), w0=W)), tinst(KRIO_C, dict(ZM(Z_), w0=W))
        assert KC == KIOVbV(W)
        return kasm.apply(p, c2, "kriowp", KH, KC, facts)
    pv = ral_intro(p, c, PB, FR_, XT0V, KIOVbV, prove)
    kasm.apply(p, c, "kmiogen", tinst(KMIOG_H, {"U": "V"}), KMIOT4P_C, {PVALLV: pv})
    p.done()


if __name__ == "__main__":
    gen_krmiotrwp()
    open("k107e.msrc", "w").write("\n".join(kh.L) + "\n")
