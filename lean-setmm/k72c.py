#!/usr/bin/env python3
"""Step 4d (k72, third part): the conversion of a motive ( krcvm ,
krcvmb ).  With no indices the motive type of former ` C ` takes the value
` PiL ` over the former constant's value into a sort ( kmotv ).  A motive
` Y ` at the constant values ` V ` (where an auxiliary former's constant has
the recorded former's value) is converted to
` LamL x' e. AU ( Y " { KTo ( x' ) } ) ` over the trees of the auxiliary
model ` U ` , when ` t ` is auxiliary, and left alone when ` t ` is an
original former; the converted motive lies in the motive type at ` U ` and
applied to a tree gives ` Y ` at the tree's conversion.  Writes
k72c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from k13b import up
from k13c import rsp_at
from k63a import D1, D2, D3
from k64a import KTO
from k41h import USp, Ie
from k72a import ICz, SVL, VLs, MOTz, KLO
del kh.L[:]

SGs = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` s ) )" % USp
SRT = "( LSort ` ( ( KEv ` %s ) ` s ) )" % VLs
KIv = lambda e, r, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, r, X)
AX = lambda X, t: "( ( ( %s ` %s ) ` S ) i^i LW )" % (X, Ie(t))
MCV = lambda t, Y: "if ( %s e. N , %s , LamL x' e. %s ( %s \" { %s } ) )" % (t, Y, AX("U", t), Y, KTO("x'"))
HM1 = lambda t: "( -. %s e. N -> A. h' e. %s %s e. %s )" % (t, AX("U", t), KTO("h'"), AX("V", t))
HM2 = lambda t: "( %s e. N -> ( V ` %s ) = ( U ` %s ) )" % (t, Ie(t), Ie(t))
KMOTV_Hf = lambda X, r: (("s e. %s" % D1, "S = %s" % SGs, "%s e. _om" % Ie("C")), ("%s e. %s" % (X, D3), "%s e. %s" % (r, D2)))
KMOTV_H = KMOTV_Hf("X", "R")
KMOTV_C = lambda X, r, z: "( %s = PiL %s e. %s %s /\\ %s e. LW )" % (KIv(MOTz("C"), r, X), z, AX(X, "C"), SRT, KIv(MOTz("C"), r, X))
KRCVM_H = (("s e. %s" % D1, "S = %s" % SGs, "%s e. _om" % Ie("C")), ("U e. %s" % D3, "V e. %s" % D3, ("R e. %s" % D2, "Q e. %s" % D2)), (HM1("C"), HM2("C"), "Y e. %s" % KIv(MOTz("C"), "R", "V")))
KRCVM_C = "%s e. ( %s i^i LW )" % (MCV("C", "Y"), KIv(MOTz("C"), "Q", "U"))
KRCVMB_H = ("-. C e. N", "A e. %s" % AX("U", "C"))
KRCVMB_C = "( %s \" { A } ) = ( Y \" { %s } )" % (MCV("C", "Y"), KTO("A"))


def gen_kmotv():
    p = P("kmotv", "With no indices, the motive type of former ` C ` takes the value ` PiL ` over the former constant's value into a sort.")
    c = Ctx(p, KMOTV_H)
    g = c.get
    sD, xD, rD = g("s e. %s" % D1), g("X e. %s" % D3), g("R e. %s" % D2)
    IC = ICz("C")
    V3 = lambda rr: "( s e. %s /\\ %s e. %s /\\ X e. %s )" % (D1, rr, D2, D3)
    v3 = c.st("3jca", [sD, rD, xD], V3("R"))
    hv = lambda x: p.st("opex", [], "%s e. _V" % x)
    DK = "( %s i^i LW )" % KIv(IC, "R", "X")
    BK = KIv(SVL, "( R KCons y )", "X")
    k1 = c.st("syl", [v3, p.st("kift", [hv(IC), hv(SVL)], "( %s -> %s = PiL y e. %s %s )" % (V3("R"), KIv(MOTz("C"), "R", "X"), DK, BK))], "%s = PiL y e. %s %s" % (KIv(MOTz("C"), "R", "X"), DK, BK))
    usV = p.st("elexi", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. _V" % USp)
    k2 = c.st("syl", [v3, p.st("kict", [p.st("fvex", [], "%s e. _V" % Ie("C")), usV], "( %s -> %s = ( ( X ` %s ) ` %s ) )" % (V3("R"), KIv(IC, "R", "X"), Ie("C"), SGs))],
              "%s = ( ( X ` %s ) ` %s )" % (KIv(IC, "R", "X"), Ie("C"), SGs))
    k3 = c.st("fveq2d", [c.st("eqcomd", [g("S = %s" % SGs)], "%s = S" % SGs)], "( ( X ` %s ) ` %s ) = ( ( X ` %s ) ` S )" % (Ie("C"), SGs, Ie("C")))
    dk = c.st("ineq1d", [c.st("eqtrd", [k2, k3], "%s = ( ( X ` %s ) ` S )" % (KIv(IC, "R", "X"), Ie("C")))], "%s = %s" % (DK, AX("X", "C")))
    cy = Ctx(p, (c.t, "y e. %s" % DK))
    yL = cy.st("elin2d", [cy.get("y e. %s" % DK)], "y e. LW")
    rk = cy.st("syl2anc", [cy.get("R e. %s" % D2), yL, p.st("kconscl", [], "( ( R e. %s /\\ y e. LW ) -> ( R KCons y ) e. %s )" % (D2, D2))], "( R KCons y ) e. %s" % D2)
    vlV = p.st("ifex", [p.st("opex", [], "<. (/) , (/) >. e. _V"), p.st("opex", [], "<. 4o , (/) >. e. _V")], "%s e. _V" % VLs)
    ks = cy.st("syl", [cy.st("3jca", [cy.get("s e. %s" % D1), rk, cy.get("X e. %s" % D3)], V3("( R KCons y )")),
                       p.st("kist", [vlV], "( %s -> %s = %s )" % (V3("( R KCons y )"), BK, SRT))], "%s = %s" % (BK, SRT))
    m1 = p.st("pileq2dva", [ks], "( %s -> PiL y e. %s %s = PiL y e. %s %s )" % (c.H, DK, BK, DK, SRT))
    m2 = c.st("pileq12d", [dk, c.st("eqidd", [], "%s = %s" % (SRT, SRT))], "PiL y e. %s %s = PiL y e. %s %s" % (DK, SRT, AX("X", "C"), SRT))
    e = c.st("3eqtrd", [k1, m1, m2], "%s = PiL y e. %s %s" % (KIv(MOTz("C"), "R", "X"), AX("X", "C"), SRT))
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    icK = c.st("syl2anc", [g("%s e. _om" % Ie("C")), us, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Ie("C"), USp, KLO, IC))], "%s e. KEx" % IC)
    vz = p.st("ax-mp", [p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("pwidg", [], "( _om e. _V -> _om e. ~P _om )")], "_om e. ~P _om"),
                        p.st("kulvz", [], "( _om e. ~P _om -> <. (/) , (/) >. e. ( KLv ` _om ) )")], "<. (/) , (/) >. e. ( KLv ` _om )")
    v4 = p.st("mp2an", [p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("pwidg", [], "( _om e. _V -> _om e. ~P _om )")], "_om e. ~P _om"), p.st("peano1", [], "(/) e. _om"),
                        p.st("kulvp", [], "( ( _om e. ~P _om /\\ (/) e. _om ) -> <. 4o , (/) >. e. ( KLv ` _om ) )")], "<. 4o , (/) >. e. ( KLv ` _om )")
    svK = c.st("a1i", [p.st("ax-mp", [p.st("ifcli", [vz, v4], "%s e. ( KLv ` _om )" % VLs), p.st("kexso", [], "( %s e. ( KLv ` _om ) -> %s e. KEx )" % (VLs, SVL))], "%s e. KEx" % SVL)], "%s e. KEx" % SVL)
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (IC, SVL, IC, SVL, MOTz("C"))
    mK = c.st("simp3d", [c.st("syl2anc", [icK, svK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (IC, SVL, BIN))], BIN)], "%s e. KEx" % MOTz("C"))
    lw = c.st("syl2anc", [mK, v3, p.st("kilw", [], "( ( %s e. KEx /\\ %s ) -> %s e. LW )" % (MOTz("C"), V3("R"), KIv(MOTz("C"), "R", "X")))], "%s e. LW" % KIv(MOTz("C"), "R", "X"))
    c.st("jca", [e, lw], KMOTV_C("X", "R", "y"))
    p.done()


def gen_krcvm():
    p = P("krcvm", "A motive at constant values ` V ` , converted to the trees of the auxiliary model ` U ` through ` KTo ` when its former is auxiliary, lies in the motive type at ` U ` .")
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
    LAM = "LamL x' e. %s ( Y \" { %s } )" % (AX("U", "C"), KTO("x'"))
    c2 = Ctx(p, (c.t, "-. C e. N"))
    ch2 = [c.H, c2.H]
    HMc = "A. h' e. %s %s e. %s" % (AX("U", "C"), KTO("h'"), AX("V", "C"))
    hm = c2.st("mpd", [c2.get("-. C e. N"), c2.get(HM1("C"))], HMc)
    cx = Ctx(p, (c2.t, "x' e. %s" % AX("U", "C")))
    kx = rsp_at(p, cx, "h'", "x'", AX("U", "C"), lambda h: "%s e. %s" % (KTO(h), AX("V", "C")), up(p, hm, HMc, [c2.H, cx.H]), cx.get("x' e. %s" % AX("U", "C")))
    YK = "( Y \" { %s } )" % KTO("x'")
    pa = p.st("pilapp", [p.st("a1i", [p.st("eqid", [], "%s = %s" % (SRT, SRT))], "( z' = %s -> %s = %s )" % (KTO("x'"), SRT, SRT))],
              "( ( Y e. PiL z' e. %s %s /\\ %s e. %s ) -> %s e. %s )" % (AX("V", "C"), SRT, KTO("x'"), AX("V", "C"), YK, SRT))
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


def gen_krcvmb():
    p = P("krcvmb", "A converted motive of an auxiliary former applied to a tree is the motive at the tree's conversion.")
    c = Ctx(p, KRCVMB_H)
    LAM = "LamL x' e. %s ( Y \" { %s } )" % (AX("U", "C"), KTO("x'"))
    e1 = c.st("iffalsed", [c.get("-. C e. N")], "%s = %s" % (MCV("C", "Y"), LAM))
    e2 = c.st("imaeq1d", [e1], "( %s \" { A } ) = ( %s \" { A } )" % (MCV("C", "Y"), LAM))
    e3 = c.st("syl", [c.get("A e. %s" % AX("U", "C")), p.st("lamlbeta", [p.st("!cong", [], "( x' = A -> ( Y \" { %s } ) = ( Y \" { %s } ) )" % (KTO("x'"), KTO("A")))],
                                                           "( A e. %s -> ( %s \" { A } ) = ( Y \" { %s } ) )" % (AX("U", "C"), LAM, KTO("A")))], "( %s \" { A } ) = ( Y \" { %s } )" % (LAM, KTO("A")))
    c.st("eqtrd", [e2, e3], KRCVMB_C)
    p.done()


if __name__ == "__main__":
    gen_kmotv()
    gen_krcvm()
    gen_krcvmb()
    open("k72c.msrc", "w").write("\n".join(kh.L) + "\n")
