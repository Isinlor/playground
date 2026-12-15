#!/usr/bin/env python3
"""v2 (k92, eleventh part): ` KTw ` 's into direction at one tree of an
auxiliary constructor whose former has no Step 4b container (v1's case).
kcvwq: when no field of ` J ` targets ` J ` 's own former, the families
` GW ` and ` GQ ` are equal.  ktwin1a: ` KTw ` of a tree of an auxiliary
constructor ` J ` copying the constructor ` O ` of a recorded Step 4a block
` E ` , whose former is not in ` K ` and has no field targeting it, is the
pair of ` O ` and the converted fields, and lies in the template's value
(k65c's ` ktoin1 ` with ` ktweq ` , ` kzlcw ` and ` kcvwq ` ; ` kxtcnvr ` with
k92f's per-field facts; ` kfsin ` ).  Writes k92k.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from k13b import D1, D2, D3
from k40a import TGK
from k42d import RPJ, fJ, PRs
import k60a
import k65c
from k65c import SPdE, fO, PRd, KISP, KITP
from k92a import SELF
import k92b
from k92c import KZLCV_H, ZLK, CVG as CVW, SC, IFC, GGb as GWb, GG as GW
from k92f import NF, QQ, ZN, GQ, GQb, CVQ
from k92j import ktw_val, rbq_xt, kitp_isp, QTW, RBQ, XTO, OJ
del kh.L[:]

SELFJ = SELF("D", "J")
KCVWQ_H = "%s = (/)" % SELFJ
KCVWQ = "%s = %s" % (GW, GQ)
assert k65c.PFX == "F e. PiL y e. ( %s \" { X } ) %s" % (k92b.BRX, k92b.TREES)
NGA = (k65c.NG, (("-. %s e. K" % OJ, KCVWQ_H), (QTW, ("N e. _V", "M e. _V", "K e. _V"))))
KTWIN1A_H = (KZLCV_H, NF, NGA)
PV = "<. O , ( %s KTu %s ) >." % (CVQ(fJ, ZN), fJ)
XF = "( X LWm F )"
KTWIN1A = "( %s = %s /\\ %s e. %s )" % (k92b.KTW(XF), PV, k92b.KTW(XF), KITP)


def gen_kcvwq():
    p = P("kcvwq", "v2: when no field of an auxiliary constructor targets its own former, the conversion family that sends such fields to ` (/) ` is the one that converts every auxiliary child.")
    c = Ctx(p, KCVWQ_H)
    c2 = Ctx(p, (c.t, "k' e. _om"))
    s0 = c2.st("adantr", [c.get(KCVWQ_H)], KCVWQ_H)
    SCb = lambda k: "%s = %s" % (TGK("D", "J", k), OJ)
    assert SELFJ == "{ k e. %s | %s }" % (RPJ, SCb("k")) and SC("k'") == "( k' e. %s /\\ %s )" % (RPJ, SCb("k'"))
    el = p.st("elrab", [p.st("!cong", [], "( k = k' -> ( %s <-> %s ) )" % (SCb("k"), SCb("k'")))], "( k' e. %s <-> %s )" % (SELFJ, SC("k'")))
    ns = c2.st("mtbird", [c2.st("a1i", [p.st("noel", [], "-. k' e. (/)")], "-. k' e. (/)"), c2.st("eleq2d", [s0], "( k' e. %s <-> k' e. (/) )" % SELFJ)], "-. k' e. %s" % SELFJ)
    nsc = c2.st("mtbid", [ns, c2.st("a1i", [el], "( k' e. %s <-> %s )" % (SELFJ, SC("k'")))], "-. %s" % SC("k'"))
    e = c2.st("iffalsed", [nsc], "%s = %s" % (GWb("k'"), IFC("k'")))
    assert GQb("k'") == IFC("k'") and GW == "( k' e. _om |-> %s )" % GWb("k'") and GQ == "( k' e. _om |-> %s )" % GQb("k'")
    p.st("mpteq2dva", [e], "( %s -> %s )" % (c.H, KCVWQ))
    p.done()


def gen_ktwin1a():
    p = P("ktwin1a", "v2: ` KTw ` of a tree of an auxiliary constructor copying a constructor of a recorded Step 4a block, whose former has no Step 4b container and no field targeting it, and whose auxiliary children convert into the templates' values, is the pair of the recorded constructor and the converted fields, and lies in the template's value of its former.")
    c = Ctx(p, KTWIN1A_H)
    g = c.get
    sv = {"S": c.st("elexd", [g("S e. %s" % D1)], "S e. _V"), "T": c.st("elexd", [g("T e. %s" % D3)], "T e. _V"), "Z": c.st("elexd", [g("Z e. %s" % D2)], "Z e. _V")}
    k1, V = ktw_val(p, c, sv)
    rbq, qd, zD, fOJ = rbq_xt(p, c)
    # kfsin at the converted, rebased valuation
    mE = {"S": "L", "T": "U", "U": "U", "D": "E", "Q": QQ, "J": "O", "Z": RBQ}
    KFS = tinst(k60a.KFSIN_H, mE)
    ZHYP = KFS[2][2][1]
    zh = c.st("syl", [g("%s = %s" % (fO, fJ)), p.st("!cong", [], "( %s = %s -> ( %s <-> %s e. %s ) )" % (fO, fJ, ZHYP, RBQ, XTO(fJ, "U")))], "( %s <-> %s e. %s )" % (ZHYP, RBQ, XTO(fJ, "U")))
    zH = c.st("mpbird", [rbq, zh], ZHYP)
    KFSC = "if ( %s , (/) , <. O , ( %s KTu %s ) >. ) e. %s" % (PRd, RBQ, fO, KISP)
    kf = kasm.apply(p, c, "kfsin", KFS, KFSC, {ZHYP: zH})
    PO = "<. O , ( %s KTu %s ) >." % (RBQ, fO)
    kf2 = c.st("eqeltrrd", [c.st("iffalsed", [g("-. %s" % PRd)], "if ( %s , (/) , %s ) = %s" % (PRd, PO, PO)), kf], "%s e. %s" % (PO, KISP))
    CVF = CVQ(fJ, ZN)
    tu = c.st("syl3anc", [c.st("a1i", [kh.mptex(p, CVF)], "%s e. _V" % CVF), c.st("elexd", [qd], "%s e. _V" % QQ), fOJ,
                          p.st("ktueqrb", [], "( ( %s e. _V /\\ %s e. _V /\\ %s e. _om ) -> ( %s KTu %s ) = ( %s KTu %s ) )" % (CVF, QQ, fJ, RBQ, fJ, CVF, fJ))],
              "( %s KTu %s ) = ( %s KTu %s )" % (RBQ, fJ, CVF, fJ))
    PO1 = "<. O , ( %s KTu %s ) >." % (RBQ, fJ)
    po = c.st("eqtrd", [c.st("syl", [g("%s = %s" % (fO, fJ)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (fO, fJ, PO, PO1))], "%s = %s" % (PO, PO1)),
                        c.st("syl", [tu, p.st("!cong", [], "( ( %s KTu %s ) = ( %s KTu %s ) -> %s = %s )" % (RBQ, fJ, CVF, fJ, PO1, PV))], "%s = %s" % (PO1, PV))], "%s = %s" % (PO, PV))
    pvk = c.st("eqeltrrd", [po, kf2], "%s e. %s" % (PV, KISP))
    kk = kitp_isp(p, c, qd)
    kil = c.st("syl2anc", [g("%s e. KEx" % SPdE), c.st("3jca", [g("L e. %s" % D1), qd, g("U e. %s" % D3)], "( L e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, QQ, D2, D3)),
                           p.st("kilw", [], "( ( %s e. KEx /\\ ( L e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s e. LW )" % (SPdE, D1, QQ, D2, D3, KISP))], "%s e. LW" % KISP)
    pvl = c.st("syl2anc", [kil, pvk, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (KISP, PV, KISP, PV))], "%s e. LW" % PV)
    # the label: ( M ` J ) = O , the fields' valuation converted by GW = GQ
    zc = kasm.apply(p, c, "kzlcw", KZLCV_H, "%s = %s" % (ZLK(fJ), CVW(fJ, ZN)), {})
    wq = kasm.apply(p, c, "kcvwq", KCVWQ_H, KCVWQ, {})
    cwq = c.st("syl", [wq, p.st("!cong", [], "( %s -> %s = %s )" % (KCVWQ, CVW(fJ, ZN), CVF))], "%s = %s" % (CVW(fJ, ZN), CVF))
    zq = c.st("eqtrd", [zc, cwq], "%s = %s" % (ZLK(fJ), CVF))
    TUz = "( %s KTu %s )" % (ZLK(fJ), fJ)
    lj = c.st("opeq12d", [g("( M ` J ) = O"), c.st("oveq1d", [zq], "%s = ( %s KTu %s )" % (TUz, CVF, fJ))], "%s = %s" % (V["LBLJ"], PV))
    i2 = c.st("iffalsed", [g("-. %s e. K" % OJ)], "%s = %s" % (V["IF2J"], V["LBLJ"]))
    i1 = c.st("iffalsed", [g("-. %s" % PRs)], "%s = %s" % (V["V0J"], V["IF2J"]))
    v0 = c.st("eqtrd", [c.st("eqtrd", [i1, i2], "%s = %s" % (V["V0J"], V["LBLJ"])), lj], "%s = %s" % (V["V0J"], PV))
    vg = c.st("iftrued", [c.st("eqeltrd", [v0, pvl], "%s e. LW" % V["V0J"])], "%s = %s" % (V["VGJ"], V["V0J"]))
    kv = c.st("eqtrd", [c.st("eqtrd", [k1, vg], "%s = %s" % (k92b.KTW(XF), V["V0J"])), v0], "%s = %s" % (k92b.KTW(XF), PV))
    c.st("jca", [kv, c.st("eqeltrd", [kv, c.st("eleqtrrd", [pvk, kk], "%s e. %s" % (PV, KITP))], "%s e. %s" % (k92b.KTW(XF), KITP))], KTWIN1A)
    p.done()


if __name__ == "__main__":
    gen_kcvwq()
    gen_ktwin1a()
    open("k92k.msrc", "w").write("\n".join(kh.L) + "\n")
