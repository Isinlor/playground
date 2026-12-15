#!/usr/bin/env python3
"""v3 copies of k97e and k97f.  khmqallwp: ` krmiotrwp ` 's ` HMQ ` , the
major premise facts at every valuation of the rule's binders reached at the
restored constant values: such a valuation splits ( ` kxtsplit ` ) into the
parameters' valuation ` ZS ` and a valuation of the rest reached from it,
where ` krcnvwp ` and ` khmqwp ` apply with ` Z ` replaced by ` ZS ` (as in
krmiotrwp, the facts that mention ` Z ` are hypotheses for every
parameters' valuation, now also the minor premise's ` HC ` and the inverse
conversion ` HJI ` ).  krmiorsthwp: ` krmiorstwp ` with ` HMQ ` discharged
by khmqallwp.  Writes k107j.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from karith import Arith
from k13b import KPS, rw, up
from k13c import rsp_at, ral_intro
from k15b import R0
from k41h import NF, Mm, Pp
from k63a import D1, D2, D3
from k106g import KRCNV_H, KRCNV_C, NLr
import k44x
from k44x import tel_atm
from k96z import repl
from k107e import (KMIOT4P_H, ZM, ZS, XTZ, B1T, ET, ZD, WX, ZL, ZALL, XT0V, HMQ, HMQb, KRIO_H, FJ, NL, PNL, T0, om)
from k107h import KRMIORSTP_H, KRMIORSTP_C
from k107i import KHMQ_H, KHMQ_C, HCJ, HJI
from k16c import XTl
del kh.L[:]

KTW = k92b.KTW

HCA, HJA = ZALL(HCJ), ZALL(HJI)
assert HMQ in leaves(KMIOT4P_H)
KHMA_H = repl(KMIOT4P_H, HMQ, (HCA, HJA))
KHMA_C = HMQ
CNX = KRCNV_C
LK = set(leaves(KRIO_H))
for _l in leaves(KHMQ_H) + leaves(tinst(KRCNV_H, {"R": "G"})):
    assert _l in LK or _l in (CNX, HCJ, HJI), _l[:200]
for _l in (HCJ, HJI):
    assert "f1" not in _l.split() and "w0" not in _l.split()
_TK = set(tstr(KHMA_H).split())
FR_ = [x for x in ["m1", "j0", "k0", "e1", "g1", "h1", "k1", "q1", "r1"] if x not in _TK][0]
KRMH_H = repl(KRMIORSTP_H, HMQ, (HCA, HJA))
KRMH_C = KRMIORSTP_C


def gen_khmqallwp():
    p = P("khmqallwp", "v3: at every valuation of a rule's binders reached at the restored constant values the major premise's value lies in the owner's value applied to the parameters' values and converts to its value at the auxiliary model.")
    c = Ctx(p, KHMA_H)
    g = c.get
    sS, vD = g("s e. %s" % D1), g("V e. %s" % D3)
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
        ctx = c2.st("3jca", [L2(sS, "s e. %s" % D1), L2(r0, "%s e. %s" % (R0, D2)), L2(vD, "V e. %s" % D3)], CTX)
        sp = c2.st("syl", [c2.st("3jca", [ctx, c2.st("3jca", [c2.st("jca", [L2(tK, "%s e. KEx" % T0), L2(btK, "%s e. KEx" % B1T)], "( %s e. KEx /\\ %s e. KEx )" % (T0, B1T)),
                                                          c2.st("jca", [L2(pO, om(Pp)), L2(nlO, om(NLr))], "( %s e. _om /\\ %s e. _om )" % (Pp, NLr)), L2(tkp2, KPS(T0, PNL))],
                                                 "( ( %s e. KEx /\\ %s e. KEx ) /\\ ( %s e. _om /\\ %s e. _om ) /\\ %s )" % (T0, B1T, Pp, NLr, KPS(T0, PNL))), fx2], SPH),
                           p.st("kxtsplit", [], "( %s -> %s )" % (SPH, SPC))], SPC)
        Z_ = ZS(W)
        cb = c2.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = m0 -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o m0 ) ) )" % (W, NLr, W, NLr))], "%s = %s" % (RS, Z_))], "%s = %s" % (RS, Z_))
        zsV, _ = rw(p, c2, c2.st("simpld", [sp], "%s e. %s" % (RS, XTZ("V"))), "%s e. %s" % (RS, XTZ("V")), cb, RS, Z_)
        wb, _ = rw(p, c2, c2.st("simprd", [sp], "%s e. %s" % (W, XTl(B1T, NLr, RS, "s", "V"))), "%s e. %s" % (W, XTl(B1T, NLr, RS, "s", "V")), cb, RS, Z_)
        wE, WE = rw(p, c2, wb, "%s e. %s" % (W, XTl(B1T, NLr, Z_, "s", "V")), L2(te, "%s = E" % B1T), B1T, "E")
        mW = dict(ZM(Z_), w0=W)
        WXi = tinst(WX, mW)
        assert WE == WXi
        # the parameters' valuation is a valuation
        EKP = "( %s e. KEx /\\ %s e. _om /\\ %s )" % (T0, Pp, KPS(T0, Pp))
        SHP = "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (Z_, D2, Z_, Pp, R0)
        zsh = c2.st("syl21anc", [ctx, c2.st("3jca", [L2(tK, "%s e. KEx" % T0), L2(pO, om(Pp)), L2(kpN, KPS(T0, Pp))], EKP), zsV,
                                 p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ %s e. %s ) -> %s )" % (CTX, EKP, Z_, XTZ("V"), SHP))], SHP)
        zD = c2.st("simpld", [zsh], "%s e. %s" % (Z_, D2))
        facts = {tinst(ZD, {"Z": Z_}): zD, WXi: wE}
        for l in ZL + [HCJ, HJI]:
            facts[tinst(l, ZM(Z_))] = rsp_at(p, c2, "f1", Z_, XTZ("V"), lambda z, l=l: tinst(l, ZM(z)), c2.get(ZALL(l)), zsV)
        HCN, CCN = tinst(tinst(KRCNV_H, {"R": "G"}), mW), tinst(CNX, mW)
        facts[CCN] = kasm.apply(p, c2, "krcnvwp", HCN, CCN, facts)
        KH, KC = tinst(KHMQ_H, mW), tinst(KHMQ_C, mW)
        assert KC == HMQb(W)
        return kasm.apply(p, c2, "khmqwp", KH, KC, facts)
    ral_intro(p, c, "w0", FR_, XT0V, HMQb, prove)
    p.done()


def gen_krmiorsthwp():
    p = P("krmiorsthwp", "v3: the restored iota rule ` J ` of a nested block with one parameter holds at the new constant values at every tail, from the minor premise's ` HC ` at every parameters' valuation.")
    c = Ctx(p, KRMH_H)
    hmq = kasm.apply(p, c, "khmqallwp", KHMA_H, KHMA_C, {})
    kasm.apply(p, c, "krmiorstwp", KRMIORSTP_H, KRMIORSTP_C, {HMQ: hmq})
    p.done()


if __name__ == "__main__":
    gen_khmqallwp()
    gen_krmiorsthwp()
    open("k107j.msrc", "w").write("\n".join(kh.L) + "\n")
