#!/usr/bin/env python3
"""v2 (k95, first part): the conversion of a motive through ` KTw ` (k72c's
` krcvm ` , ` krcvmb ` through ` KTw ` ).  A motive ` Y ` at
the constant values ` V ` is converted to ` LamL x' e. AU ( Y " { KTw ( x' ) } ) `
over the trees of the auxiliary model ` U ` when ` t ` is auxiliary, and
left alone when ` t ` is an original former; the converted motive lies in
the motive type at ` U ` and applied to a tree gives ` Y ` at the tree's
conversion.  Writes k95a.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
from k13b import up
from k13c import rsp_at
from k63a import D1, D2, D3
from k41h import USp, Ie
from k72a import VLs, MOTz
del kh.L[:]

KTW = k92b.KTW

SGs = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` s ) )" % USp
SRT = "( LSort ` ( ( KEv ` %s ) ` s ) )" % VLs
KIv = lambda e, r, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, r, X)
AX = lambda X, t: "( ( ( %s ` %s ) ` S ) i^i LW )" % (X, Ie(t))
MCV = lambda t, Y: "if ( %s e. N , %s , LamL x' e. %s ( %s \" { %s } ) )" % (t, Y, AX("U", t), Y, KTW("x'"))
HM1 = lambda t: "( -. %s e. N -> A. h' e. %s %s e. %s )" % (t, AX("U", t), KTW("h'"), AX("V", t))
HM2 = lambda t: "( %s e. N -> ( V ` %s ) = ( U ` %s ) )" % (t, Ie(t), Ie(t))
KMOTV_Hf = lambda X, r: (("s e. %s" % D1, "S = %s" % SGs, "%s e. _om" % Ie("C")), ("%s e. %s" % (X, D3), "%s e. %s" % (r, D2)))
KMOTV_H = KMOTV_Hf("X", "R")
KMOTV_C = lambda X, r, z: "( %s = PiL %s e. %s %s /\\ %s e. LW )" % (KIv(MOTz("C"), r, X), z, AX(X, "C"), SRT, KIv(MOTz("C"), r, X))
KRCVM_H = (("s e. %s" % D1, "S = %s" % SGs, "%s e. _om" % Ie("C")), ("U e. %s" % D3, "V e. %s" % D3, ("R e. %s" % D2, "Q e. %s" % D2)), (HM1("C"), HM2("C"), "Y e. %s" % KIv(MOTz("C"), "R", "V")))
KRCVM_C = "%s e. ( %s i^i LW )" % (MCV("C", "Y"), KIv(MOTz("C"), "Q", "U"))
KRCVMB_H = ("-. C e. N", "A e. %s" % AX("U", "C"))
KRCVMB_C = "( %s \" { A } ) = ( Y \" { %s } )" % (MCV("C", "Y"), KTW("A"))


def gen_krcvmw():
    p = P("krcvmw", "A motive at constant values ` V ` , converted to the trees of the auxiliary model ` U ` through ` KTw ` when its former is auxiliary, lies in the motive type at ` U ` .")
    c = Ctx(p, KRCVM_H)
    g = c.get
    base = [g("s e. %s" % D1), g("S = %s" % SGs), g("%s e. _om" % Ie("C"))]

    def motv(cc, ch, X, r, z):
        L = lambda lab, st: up(p, lab, st, ch)
        HX = KMOTV_Hf(X, r)
        ls = [L(b_, st) for b_, st in zip(base, HX[0])] + [L(g(st), st) for st in HX[1]]
        conj = cc.st("jca", [cc.st("3jca", ls[:3], tstr(HX[0])), cc.st("jca", ls[3:], tstr(HX[1]))], tstr(HX))
        return cc.st("syl", [conj, p.st("kmotv", [], "( %s -> %s )" % (tstr(HX), KMOTV_C(X, r, z)))], KMOTV_C(X, r, z))
    mv = motv(c, [c.H], "V", "R", "z'")
    yP = c.st("eleqtrd", [g("Y e. %s" % KIv(MOTz("C"), "R", "V")), c.st("simpld", [mv], "%s = PiL z' e. %s %s" % (KIv(MOTz("C"), "R", "V"), AX("V", "C"), SRT))], "Y e. PiL z' e. %s %s" % (AX("V", "C"), SRT))
    MU = KIv(MOTz("C"), "Q", "U")
    # an original former: the motive is kept
    c1 = Ctx(p, (c.t, "C e. N"))
    ch1 = [c.H, c1.H]
    vu = c1.st("mpd", [c1.get("C e. N"), c1.get(HM2("C"))], "( V ` %s ) = ( U ` %s )" % (Ie("C"), Ie("C")))
    ax = c1.st("ineq1d", [c1.st("fveq1d", [vu], "( ( V ` %s ) ` S ) = ( ( U ` %s ) ` S )" % (Ie("C"), Ie("C")))], "%s = %s" % (AX("V", "C"), AX("U", "C")))
    pe = c1.st("pileq12d", [ax, c1.st("eqidd", [], "%s = %s" % (SRT, SRT))], "PiL z' e. %s %s = PiL z' e. %s %s" % (AX("V", "C"), SRT, AX("U", "C"), SRT))
    mu1 = motv(c1, ch1, "U", "Q", "z'")
    yU = c1.st("eleqtrrd", [c1.st("eleqtrd", [up(p, yP, "Y e. PiL z' e. %s %s" % (AX("V", "C"), SRT), ch1), pe], "Y e. PiL z' e. %s %s" % (AX("U", "C"), SRT)),
                            c1.st("simpld", [mu1], "%s = PiL z' e. %s %s" % (MU, AX("U", "C"), SRT))], "Y e. %s" % MU)
    yL = c1.st("syl2anc", [c1.st("simprd", [mu1], "%s e. LW" % MU), yU, p.st("lwel", [], "( ( %s e. LW /\\ Y e. %s ) -> Y e. LW )" % (MU, MU))], "Y e. LW")
    i1 = c1.st("elind", [yU, yL], "Y e. ( %s i^i LW )" % MU)
    # an auxiliary former: the motive is composed with KTo
    LAM = "LamL x' e. %s ( Y \" { %s } )" % (AX("U", "C"), KTW("x'"))
    c2 = Ctx(p, (c.t, "-. C e. N"))
    ch2 = [c.H, c2.H]
    HMc = "A. h' e. %s %s e. %s" % (AX("U", "C"), KTW("h'"), AX("V", "C"))
    hm = c2.st("mpd", [c2.get("-. C e. N"), c2.get(HM1("C"))], HMc)
    cx = Ctx(p, (c2.t, "x' e. %s" % AX("U", "C")))
    kx = rsp_at(p, cx, "h'", "x'", AX("U", "C"), lambda h: "%s e. %s" % (KTW(h), AX("V", "C")), up(p, hm, HMc, [c2.H, cx.H]), cx.get("x' e. %s" % AX("U", "C")))
    YK = "( Y \" { %s } )" % KTW("x'")
    pa = p.st("pilapp", [p.st("a1i", [p.st("eqid", [], "%s = %s" % (SRT, SRT))], "( z' = %s -> %s = %s )" % (KTW("x'"), SRT, SRT))],
              "( ( Y e. PiL z' e. %s %s /\\ %s e. %s ) -> %s e. %s )" % (AX("V", "C"), SRT, KTW("x'"), AX("V", "C"), YK, SRT))
    ap = cx.st("syl2anc", [up(p, yP, "Y e. PiL z' e. %s %s" % (AX("V", "C"), SRT), [c.H, cx.H]), kx, pa], "%s e. %s" % (YK, SRT))
    al = p.st("ralrimiva", [ap], "( %s -> A. x' e. %s %s e. %s )" % (c2.H, AX("U", "C"), YK, SRT))
    auV = p.st("inex2", [p.st("lwex", [], "LW e. _V")], "%s e. _V" % AX("U", "C"))
    lp = c2.st("syl2anc", [c2.st("a1i", [auV], "%s e. _V" % AX("U", "C")), al,
                           p.st("lamlpi", [], "( ( %s e. _V /\\ A. x' e. %s %s e. %s ) -> %s e. PiL x' e. %s %s )" % (AX("U", "C"), AX("U", "C"), YK, SRT, LAM, AX("U", "C"), SRT))],
               "%s e. PiL x' e. %s %s" % (LAM, AX("U", "C"), SRT))
    mu2 = motv(c2, ch2, "U", "Q", "x'")
    lU = c2.st("eleqtrrd", [lp, c2.st("simpld", [mu2], "%s = PiL x' e. %s %s" % (MU, AX("U", "C"), SRT))], "%s e. %s" % (LAM, MU))
    lL = c2.st("syl2anc", [c2.st("simprd", [mu2], "%s e. LW" % MU), lU, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (MU, LAM, MU, LAM))], "%s e. LW" % LAM)
    i2 = c2.st("elind", [lU, lL], "%s e. ( %s i^i LW )" % (LAM, MU))
    p.st("ifclda", [i1, i2], "( %s -> %s )" % (c.H, KRCVM_C))
    p.done()


def gen_krcvmbw():
    p = P("krcvmbw", "A converted motive of an auxiliary former applied to a tree is the motive at the tree's conversion.")
    c = Ctx(p, KRCVMB_H)
    LAM = "LamL x' e. %s ( Y \" { %s } )" % (AX("U", "C"), KTW("x'"))
    e1 = c.st("iffalsed", [c.get("-. C e. N")], "%s = %s" % (MCV("C", "Y"), LAM))
    e2 = c.st("imaeq1d", [e1], "( %s \" { A } ) = ( %s \" { A } )" % (MCV("C", "Y"), LAM))
    e3 = c.st("syl", [c.get("A e. %s" % AX("U", "C")), p.st("lamlbeta", [p.st("!cong", [], "( x' = A -> ( Y \" { %s } ) = ( Y \" { %s } ) )" % (KTW("x'"), KTW("A")))],
                                                           "( A e. %s -> ( %s \" { A } ) = ( Y \" { %s } ) )" % (AX("U", "C"), LAM, KTW("A")))], "( %s \" { A } ) = ( Y \" { %s } )" % (LAM, KTW("A")))
    c.st("eqtrd", [e2, e3], KRCVMB_C)
    p.done()


if __name__ == "__main__":
    gen_krcvmw()
    gen_krcvmbw()
    open("k95a.msrc", "w").write("\n".join(kh.L) + "\n")
