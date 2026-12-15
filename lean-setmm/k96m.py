#!/usr/bin/env python3
"""v2 copy of Step 4d (k79, fourth part): klhstrw, a recursor constant ` R ` of former
` E ` applied as in a rule (k44e's ` APPt ` with the fields' count ` F ` as
the shift and major premise ` O ` ) takes at the restored constant values
` V ` and a rule valuation ` w0 ` the value it takes at the auxiliary model
` U ` and the converted valuation ` CNV ( w0 ) ` : ` kapptr ` , its
hypotheses from ` krecapw ` (the valuation of the arguments is reached),
` kargagw ` (the major premise converts by ` JCV ` ), ` kctd2w ` and
` kcnvd2w ` .  Used for the left side of a restored rule and for each
induction hypothesis.  Writes k96m.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import up, eq_sub
from k13c import AW, rsp_at
from k63a import D1, D2, D3
from k72a import NS
from k41h import Pp, NF, Mm
from k41e import Qq
from k96a import KRECTY_H, KCUR, CT, B0, XTr, JCV
from k96e import KRECAP_H, KRECAP_C, AWR, AWG
from k96f import F, CNV
from k77c import KAPPTR_H, KAPPTR_C
from k96g import KCTVAL_H, KCNVVAL_H
from k96k import KARGAG_H, KARGAG_C, PFg, ZVg
from k96l import KCTD2_C, KCNVD2_C
del kh.L[:]

KTW = k92b.KTW

WGv = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
CN = CNV("w0")
PV, QU = WGv("O", "w0", "V"), WGv("O", CN, "U")
ZV = ZVg("w0", PV)
XTB = XTr(B0, "V")
E1 = ("R e. _om", "( ( U ` R ) ` s ) = G", "( ( V ` R ) ` s ) = %s" % KCUR)
E2 = ("%s e. _om" % F, "%s = (/)" % Pp, "%s = (/)" % Qq)
E3 = ("%s e. _om" % Pp, "C e. KEx", "O e. KEx")
E4 = ("w0 e. %s" % D2, "%s e. %s" % (ZV, XTB), "%s = %s" % (JCV(PV), QU))
KLHSTR_H = (KRECTY_H, (E1, E2, E3), E4)
MK = {"M": "O", "K": F, "W": "w0", "W'": CN, "Y": "( %s ` %s )" % (CT, ZV), "F": KCUR}
KLHSTR_C = tinst(KAPPTR_C, MK)


def gen_klhstrw():
    p = P("klhstrw", "A recursor constant applied as in a rule takes at the restored constant values and a rule valuation the value it takes at the auxiliary model and the converted valuation.")
    c = Ctx(p, KLHSTR_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    sS, uD, vD, w0D, oK = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3), g("w0 e. %s" % D2), g("O e. KEx")
    eO = c.st("syl2anc", [g("E e. dom ( 1st ` D )"), g("dom ( 1st ` D ) e. _om"), p.st("elnn", [], "( ( E e. dom ( 1st ` D ) /\\ dom ( 1st ` D ) e. _om ) -> E e. _om )")], "E e. _om")
    S3 = lambda W, X: "( s e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, W, D2, X, D3)
    pL = c.st("syl2anc", [oK, c.st("3jca", [sS, w0D, vD], S3("w0", "V")), p.st("kilw", [], "( ( O e. KEx /\\ %s ) -> %s e. LW )" % (S3("w0", "V"), PV))], "%s e. LW" % PV)
    cnD = kasm.apply(p, c, "kcnvd2w", KCNVVAL_H, KCNVD2_C, {})
    qL = c.st("syl2anc", [oK, c.st("3jca", [sS, cnD, uD], S3(CN, "U")), p.st("kilw", [], "( ( O e. KEx /\\ %s ) -> %s e. LW )" % (S3(CN, "U"), QU))], "%s e. LW" % QU)
    mq = {"P": PV, "Q": QU}
    hct = kasm.apply(p, c, "kargagw", tinst(KARGAG_H, mq), tinst(KARGAG_C, mq), {"%s e. LW" % PV: pL, "%s e. LW" % QU: qL})
    # the argument valuation is a valuation, and so is its conversion
    PF0 = PFg("w0")
    pfD = c.st("syl2anc", [w0D, g("%s e. _om" % F), p.st("kshncl", [], "( ( w0 e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, F, PF0, D2))], "%s e. %s" % (PF0, D2))
    zD = c.st("syl2anc", [pfD, pL, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (PF0, D2, PV, ZV, D2))], "%s e. %s" % (ZV, D2))
    mz = {"q0": ZV}
    HT, CTt = tinst(KCTVAL_H, mz), tinst(KCTD2_C, mz)
    vt = p.st("vtoclg", [p.st("!cong", [], "( q0 = %s -> ( ( %s -> %s ) <-> ( %s -> %s ) ) )" % (ZV, tstr(KCTVAL_H), KCTD2_C, tstr(HT), CTt)), p.st("kctd2w", [], "( %s -> %s )" % (tstr(KCTVAL_H), KCTD2_C))],
               "( %s e. _V -> ( %s -> %s ) )" % (ZV, tstr(HT), CTt))
    yD = c.st("mpd", [kasm.build(p, c, HT, {"%s e. %s" % (ZV, D2): zD}), c.st("syl", [c.st("elexd", [zD], "%s e. _V" % ZV), vt], "( %s -> %s )" % (tstr(HT), CTt))], CTt)
    # krecap at the argument valuation
    ra = kasm.apply(p, c, "krecapw", KRECAP_H, KRECAP_C, {})
    r1 = rsp_at(p, c, "q", ZV, XTB, lambda q: "%s = %s" % (AWR(q), AWG(q)), ra, g("%s e. %s" % (ZV, XTB)))
    r2, R2 = eq_sub(p, c, c.st("eqcomd", [g("( ( U ` R ) ` s ) = G")], "G = ( ( U ` R ) ` s )"), "G", "( ( U ` R ) ` s )", AWG(ZV))
    hrc = c.st("eqtrd", [r1, r2], "%s = %s" % (AWR(ZV), R2))
    HCT = tinst(KAPPTR_H[1][2][1], MK)
    HRC = tinst(KAPPTR_H[2][1], MK)
    assert HRC == "%s = %s" % (AWR(ZV), R2)
    assert HCT == tinst(KARGAG_C, mq)
    kasm.apply(p, c, "kapptr", tinst(KAPPTR_H, MK), KLHSTR_C, {"E e. _om": eO, "%s e. %s" % (CN, D2): cnD, "%s e. %s" % (MK["Y"], D2): yD, HCT: hct, HRC: hrc})
    p.done()


if __name__ == "__main__":
    gen_klhstrw()
    open("k96m.msrc", "w").write("\n".join(kh.L) + "\n")
