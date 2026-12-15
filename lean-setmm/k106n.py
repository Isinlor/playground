#!/usr/bin/env python3
"""v3 copy of k96m: klhstrwp, a recursor constant ` R ` of former ` E `
applied as in a rule (k44e's ` APPt ` , the fields' count ` F ` as the shift,
major premise ` O ` ) takes at the restored constant values ` V ` and a
rule valuation ` w0 ` the value it takes at the auxiliary model ` U ` and
the converted valuation ` CNV ( w0 ) ` : ` kapptrp ` , with the constant's
values applied to the parameters' valuation ` Z ` given ( the restored
recursor's value ` KCUR ` at ` V ` , the auxiliary recursor's value ` G `
at ` U ` ), ` krecapwp ` , ` kargagwp ` , ` kctd2wp ` , ` kcnvd2wp ` , and
past the rule's binders both valuations are ` Z ` ( ` kcnvshwp ` ).
Writes k106n.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import up, eq_sub
from k13c import AW, rsp_at, ral_intro
from karith import Arith
from k63a import D1, D2, D3
from k72a import NS, NFM
from k41h import Pp, NF, Mm
from k41e import Qq
from k105e import KRECTY_H, KCUR, CT, B0, XTr, JCV
from k106f import KRECAP_H, KRECAP_C, AWR, AWG
from k106g import F, CNV, NLr
from k106m import KAPPTRP_H as KAPPTR_H, KAPPTRP_C as KAPPTR_C
from k106h import KCTVAL_H, KCNVVAL_H
from k106k import KARGAG_H, KARGAG_C, PFg, ZVg
from k106l import KCTD2_C, KCNVD2_C, KCNVSH_C
del kh.L[:]

KTW = k92b.KTW

WGv = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
CN = CNV("w0")
PV, QU = WGv("O", "w0", "V"), WGv("O", CN, "U")
ZV = ZVg("w0", PV)
XTB = XTr(B0, "V")
RU, RV = "( ( U ` R ) ` s )", "( ( V ` R ) ` s )"
GZ = AW(RU, Pp, "Z")
E1 = ("R e. _om", "%s = G" % GZ, "%s = %s" % (AW(RV, Pp, "Z"), KCUR))
E2 = ("%s e. _om" % F, "%s = (/)" % Qq)
E3 = ("C e. KEx", "O e. KEx")
WSH = "A. w e. _om ( w0 ` ( %s +o w ) ) = ( Z ` w )" % NLr
E4 = (("w0 e. %s" % D2, WSH), "%s e. %s" % (ZV, XTB), "%s = %s" % (JCV(PV), QU))
KLHSTR_H = (KRECTY_H, (E1, E2, E3), E4)
MK = {"M": "O", "K": F, "W": "w0", "W'": CN, "Y": "( %s ` %s )" % (CT, ZV), "F": KCUR}
KLHSTR_C = tinst(KAPPTR_C, MK)


def gen_klhstrw():
    p = P("klhstrwp", "v3: a recursor constant applied as in a rule takes at the restored constant values and a rule valuation the value it takes at the auxiliary model and the converted valuation.")
    c = Ctx(p, KLHSTR_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    sS, uD, vD, w0D, oK = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3), g("w0 e. %s" % D2), g("O e. KEx")
    eO = c.st("syl2anc", [g("E e. dom ( 1st ` D )"), g("dom ( 1st ` D ) e. _om"), p.st("elnn", [], "( ( E e. dom ( 1st ` D ) /\\ dom ( 1st ` D ) e. _om ) -> E e. _om )")], "E e. _om")
    S3 = lambda W, X: "( s e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, W, D2, X, D3)
    pL = c.st("syl2anc", [oK, c.st("3jca", [sS, w0D, vD], S3("w0", "V")), p.st("kilw", [], "( ( O e. KEx /\\ %s ) -> %s e. LW )" % (S3("w0", "V"), PV))], "%s e. LW" % PV)
    cnD = kasm.apply(p, c, "kcnvd2wp", KCNVVAL_H, KCNVD2_C, {})
    qL = c.st("syl2anc", [oK, c.st("3jca", [sS, cnD, uD], S3(CN, "U")), p.st("kilw", [], "( ( O e. KEx /\\ %s ) -> %s e. LW )" % (S3(CN, "U"), QU))], "%s e. LW" % QU)
    mq = {"P": PV, "Q": QU}
    hct = kasm.apply(p, c, "kargagwp", tinst(KARGAG_H, mq), tinst(KARGAG_C, mq), {"%s e. LW" % PV: pL, "%s e. LW" % QU: qL})
    # the argument valuation is a valuation, and so is its conversion
    PF0 = PFg("w0")
    pfD = c.st("syl2anc", [w0D, g("%s e. _om" % F), p.st("kshncl", [], "( ( w0 e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, F, PF0, D2))], "%s e. %s" % (PF0, D2))
    zD = c.st("syl2anc", [pfD, pL, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (PF0, D2, PV, ZV, D2))], "%s e. %s" % (ZV, D2))
    mz = {"q0": ZV}
    HT, CTt = tinst(KCTVAL_H, mz), tinst(KCTD2_C, mz)
    vt = p.st("vtoclg", [p.st("!cong", [], "( q0 = %s -> ( ( %s -> %s ) <-> ( %s -> %s ) ) )" % (ZV, tstr(KCTVAL_H), KCTD2_C, tstr(HT), CTt)), p.st("kctd2wp", [], "( %s -> %s )" % (tstr(KCTVAL_H), KCTD2_C))],
               "( %s e. _V -> ( %s -> %s ) )" % (ZV, tstr(HT), CTt))
    yD = c.st("mpd", [kasm.build(p, c, HT, {"%s e. %s" % (ZV, D2): zD}), c.st("syl", [c.st("elexd", [zD], "%s e. _V" % ZV), vt], "( %s -> %s )" % (tstr(HT), CTt))], CTt)
    # krecap at the argument valuation
    ra = kasm.apply(p, c, "krecapwp", KRECAP_H, KRECAP_C, {})
    r1 = rsp_at(p, c, "q", ZV, XTB, lambda q: "%s = %s" % (AWR(q), AWG(q)), ra, g("%s e. %s" % (ZV, XTB)))
    r2, R2 = eq_sub(p, c, c.st("eqcomd", [g("%s = G" % GZ)], "G = %s" % GZ), "G", GZ, AWG(ZV))
    hrc = c.st("eqtrd", [r1, r2], "%s = %s" % (AWR(ZV), R2))
    HCT = tinst(KAPPTR_H[1][2][1], MK)
    HRC = tinst(KAPPTR_H[2][1], MK)
    assert HRC == "%s = %s" % (AWR(ZV), R2)
    assert HCT == tinst(KARGAG_C, mq)
    # past the motives and minor premises both valuations are Z
    nfO, mO, fO = g("%s e. _om" % NF), g("%s e. _om" % Mm), g("%s e. _om" % F)
    FN = "( %s +o %s )" % (F, NFM)
    fnq = Arith(p, c, {NF: nfO, Mm: mO, F: fO}).eq(NLr, FN)
    SHW = lambda W: "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (W, FN)

    def shmove(r, sl):
        """( c.H -> SHW ( r ) ) from ( c.H -> A. w e. _om ( r ` ( NLr +o w ) ) = ( Z ` w ) )"""
        assert "v1" not in r.split() and "v1" not in c.H.split()

        def pv(cv):
            Lv = lambda lab, st: up(p, lab, st, [c.H, cv.H])
            vO = cv.get("v1 e. _om")
            e1 = cv.st("fveq2d", [cv.st("oveq1d", [Lv(fnq, "%s = %s" % (NLr, FN))], "( %s +o v1 ) = ( %s +o v1 )" % (NLr, FN))], "( %s ` ( %s +o v1 ) ) = ( %s ` ( %s +o v1 ) )" % (r, NLr, r, FN))
            e2 = rsp_at(p, cv, "w", "v1", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (r, NLr, w, w), Lv(sl, "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (r, NLr)), vO)
            return cv.st("eqtr3d", [e1, e2], "( %s ` ( %s +o v1 ) ) = ( Z ` v1 )" % (r, FN))
        return ral_intro(p, c, "w", "v1", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (r, FN, w, w), pv)
    shw = shmove("w0", g(WSH))
    shc = shmove(CN, kasm.apply(p, c, "kcnvshwp", KCNVVAL_H, KCNVSH_C, {}))
    assert tinst(KAPPTR_H[1][1][0][1], MK) == SHW("w0") and tinst(KAPPTR_H[1][1][1][1], MK) == SHW(CN)
    kasm.apply(p, c, "kapptrp", tinst(KAPPTR_H, MK), KLHSTR_C, {"E e. _om": eO, "%s e. %s" % (CN, D2): cnD, "%s e. %s" % (MK["Y"], D2): yD, HCT: hct, HRC: hrc,
                                                               SHW("w0"): shw, SHW(CN): shc})
    p.done()


if __name__ == "__main__":
    gen_klhstrw()
    open("k106n.msrc", "w").write("\n".join(kh.L) + "\n")
