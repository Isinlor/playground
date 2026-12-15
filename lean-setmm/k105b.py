#!/usr/bin/env python3
"""v3 (k105, second part): the conversion of a motive with parameters
(k95a's ` krcvmw ` , ` krcvmbw ` ).  kmotvp: with no indices the motive
type of former ` C ` , ` <. 5o , <. ( ( KBa ` <. I_C , P >. ) ` C ) , Sort >. >. ` ,
takes at a valuation ` R ` whose shift by ` C ` is the parameters'
valuation ` Z ` the value ` PiL ` over the former constant's value applied
to ` Z ` (` AX ` , ` kiba ` , ` kict ` , ` kawext ` ) into a sort.
krcvmwp, krcvmbwp: k95a's lemmas with that value in place of the former
constant's value (the motives over ` Z ` ; ` KTw ` at ` Z ` ).  Writes
k105b.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
from k13b import up
from k13c import rsp_at
from k63a import D1, D2, D3
from k41h import USp, Ie, Pp
from k72a import VLs, SVL, ICz, KB, KLO
from k105a import MOTp
del kh.L[:]

KTW = k92b.KTW

SGs = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` s ) )" % USp
SRT = "( LSort ` ( ( KEv ` %s ) ` s ) )" % VLs
KIv = lambda e, r, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, r, X)
AXA = lambda X, t: "( KAw ` <. ( ( %s ` %s ) ` S ) , <. %s , Z >. >. )" % (X, Ie(t), Pp)
AX = lambda X, t: "( %s i^i LW )" % AXA(X, t)
SH = lambda r, t: "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (r, t)
MCV = lambda t, Y: "if ( %s e. N , %s , LamL x' e. %s ( %s \" { %s } ) )" % (t, Y, AX("U", t), Y, KTW("x'"))
HM1 = lambda t: "( -. %s e. N -> A. h' e. %s %s e. %s )" % (t, AX("U", t), KTW("h'"), AX("V", t))
HM2 = lambda t: "( %s e. N -> ( V ` %s ) = ( U ` %s ) )" % (t, Ie(t), Ie(t))
ZP = ("%s e. _om" % Pp, "Z e. %s" % D2)
KMOTV_Hf = lambda X, r: (("s e. %s" % D1, "S = %s" % SGs, "%s e. _om" % Ie("C")), ("%s e. %s" % (X, D3), "%s e. %s" % (r, D2)), (ZP, ("C e. _om", SH(r, "C"))))
KMOTV_H = KMOTV_Hf("X", "R")
KMOTV_C = lambda X, r, z: "( %s = PiL %s e. %s %s /\\ %s e. LW )" % (KIv(MOTp("C"), r, X), z, AX(X, "C"), SRT, KIv(MOTp("C"), r, X))
KRCVM_H = (("s e. %s" % D1, "S = %s" % SGs, "%s e. _om" % Ie("C")), ("U e. %s" % D3, "V e. %s" % D3, ("R e. %s" % D2, "Q e. %s" % D2)),
           ((HM1("C"), HM2("C"), "Y e. %s" % KIv(MOTp("C"), "R", "V")), (ZP, ("C e. _om", SH("R", "C"), SH("Q", "C")))))
KRCVM_C = "%s e. ( %s i^i LW )" % (MCV("C", "Y"), KIv(MOTp("C"), "Q", "U"))
KRCVMB_H = ("-. C e. N", "A e. %s" % AX("U", "C"))
KRCVMB_C = "( %s \" { A } ) = ( Y \" { %s } )" % (MCV("C", "Y"), KTW("A"))


def gen_kmotvp():
    p = P("kmotvp", "With parameters and no indices, the motive type of former ` C ` takes, at a valuation whose shift by ` C ` is the parameters' valuation ` Z ` , the value ` PiL ` over the former constant's value applied to ` Z ` into a sort.")
    c = Ctx(p, KMOTV_H)
    g = c.get
    sD, xD, rD = g("s e. %s" % D1), g("X e. %s" % D3), g("R e. %s" % D2)
    pO, zD, cO, sh = g(ZP[0]), g(ZP[1]), g("C e. _om"), g(SH("R", "C"))
    IC = ICz("C")
    KBC = KB(IC, Pp, "C")
    V3 = lambda rr: "( s e. %s /\\ %s e. %s /\\ X e. %s )" % (D1, rr, D2, D3)
    v3 = c.st("3jca", [sD, rD, xD], V3("R"))
    DK = "( %s i^i LW )" % KIv(KBC, "R", "X")
    BK = KIv(SVL, "( R KCons y )", "X")
    k1 = c.st("syl", [v3, p.st("kift", [p.st("fvex", [], "%s e. _V" % KBC), p.st("opex", [], "%s e. _V" % SVL)], "( %s -> %s = PiL y e. %s %s )" % (V3("R"), KIv(MOTp("C"), "R", "X"), DK, BK))],
              "%s = PiL y e. %s %s" % (KIv(MOTp("C"), "R", "X"), DK, BK))
    # the domain: the former's value applied to the parameters
    SHF = "( w e. _om |-> ( R ` ( C +o w ) ) )"
    K2 = lambda i, r: "%s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( %s ` ( %s +o w ) ) ) >. >. )" % (KIv(KB(IC, Pp, i), r, "X"), KIv(IC, r, "X"), Pp, r, i)
    SX = "( s e. %s /\\ X e. %s )" % (D1, D3)
    ALL = "A. i e. _om A. r e. %s %s" % (D2, K2("i", "r"))
    kb = c.st("mpd", [c.st("jca", [sD, xD], SX), c.st("syl", [pO, p.st("kiba", [p.st("opex", [], "%s e. _V" % IC)], "( %s e. _om -> ( %s -> %s ) )" % (Pp, SX, ALL))], "( %s -> %s )" % (SX, ALL))], ALL)
    k2a = rsp_at(p, c, "i", "C", "_om", lambda i: "A. r e. %s %s" % (D2, K2(i, "r")), kb, cO)
    k2 = rsp_at(p, c, "r", "R", D2, lambda r: K2("C", r), k2a, rD)
    usV = p.st("elexi", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. _V" % USp)
    k3 = c.st("syl", [v3, p.st("kict", [p.st("fvex", [], "%s e. _V" % Ie("C")), usV], "( %s -> %s = ( ( X ` %s ) ` %s ) )" % (V3("R"), KIv(IC, "R", "X"), Ie("C"), SGs))],
              "%s = ( ( X ` %s ) ` %s )" % (KIv(IC, "R", "X"), Ie("C"), SGs))
    k4 = c.st("fveq2d", [c.st("eqcomd", [g("S = %s" % SGs)], "%s = S" % SGs)], "( ( X ` %s ) ` %s ) = ( ( X ` %s ) ` S )" % (Ie("C"), SGs, Ie("C")))
    XS = "( ( X ` %s ) ` S )" % Ie("C")
    k34 = c.st("eqtrd", [k3, k4], "%s = %s" % (KIv(IC, "R", "X"), XS))
    k5 = c.st("fveq2d", [c.st("opeq1d", [k34], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (KIv(IC, "R", "X"), Pp, SHF, XS, Pp, SHF))],
              "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (KIv(IC, "R", "X"), Pp, SHF, XS, Pp, SHF))
    # the shift agrees with Z on the parameters
    co = Ctx(p, (c.t, "o e. %s" % Pp))
    ch = [c.H, co.H]
    oO = co.st("syl2anc", [co.get("o e. %s" % Pp), up(p, pO, ZP[0], ch), p.st("elnn", [], "( ( o e. %s /\\ %s e. _om ) -> o e. _om )" % (Pp, Pp))], "o e. _om")
    f1 = co.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( w = o -> ( R ` ( C +o w ) ) = ( R ` ( C +o o ) ) )"), p.st("eqid", [], "%s = %s" % (SHF, SHF)), p.st("fvex", [], "( R ` ( C +o o ) ) e. _V")],
                                   "( o e. _om -> ( %s ` o ) = ( R ` ( C +o o ) ) )" % SHF)], "( %s ` o ) = ( R ` ( C +o o ) )" % SHF)
    f2 = rsp_at(p, co, "w", "o", "_om", lambda w: "( R ` ( C +o %s ) ) = ( Z ` %s )" % (w, w), up(p, sh, SH("R", "C"), ch), oO)
    AGo = "A. o e. %s ( %s ` o ) = ( Z ` o )" % (Pp, SHF)
    ag = p.st("ralrimiva", [co.st("eqtrd", [f1, f2], "( %s ` o ) = ( Z ` o )" % SHF)], "( %s -> %s )" % (c.H, AGo))
    shD = c.st("syl2anc", [rD, cO, p.st("kshncl", [], "( ( R e. %s /\\ C e. _om ) -> %s e. %s )" % (D2, SHF, D2))], "%s e. %s" % (SHF, D2))
    KWb = lambda a, b: "( KAw ` <. %s , <. %s , %s >. >. )" % (a, Pp, b)
    EXT = "A. a e. _V A. b e. %s ( A. o e. %s ( b ` o ) = ( Z ` o ) -> %s = %s )" % (D2, Pp, KWb("a", "b"), KWb("a", "Z"))
    ke = c.st("mpd", [zD, c.st("syl", [pO, p.st("kawext", [], "( %s e. _om -> ( Z e. %s -> %s ) )" % (Pp, D2, EXT))], "( Z e. %s -> %s )" % (D2, EXT))], EXT)
    ke1 = rsp_at(p, c, "a", XS, "_V", lambda a: "A. b e. %s ( A. o e. %s ( b ` o ) = ( Z ` o ) -> %s = %s )" % (D2, Pp, KWb(a, "b"), KWb(a, "Z")), ke, c.st("a1i", [p.st("fvex", [], "%s e. _V" % XS)], "%s e. _V" % XS))
    ke2 = rsp_at(p, c, "b", SHF, D2, lambda b: "( A. o e. %s ( %s ` o ) = ( Z ` o ) -> %s = %s )" % (Pp, b, KWb(XS, b), KWb(XS, "Z")), ke1, shD)
    k6 = c.st("mpd", [ag, ke2], "%s = %s" % (KWb(XS, SHF), KWb(XS, "Z")))
    dv = c.st("3eqtrd", [k2, k5, k6], "%s = %s" % (KIv(KBC, "R", "X"), AXA("X", "C")))
    dk = c.st("ineq1d", [dv], "%s = %s" % (DK, AX("X", "C")))
    # the body: a sort
    cy = Ctx(p, (c.t, "y e. %s" % DK))
    yL = cy.st("elin2d", [cy.get("y e. %s" % DK)], "y e. LW")
    rk = cy.st("syl2anc", [cy.get("R e. %s" % D2), yL, p.st("kconscl", [], "( ( R e. %s /\\ y e. LW ) -> ( R KCons y ) e. %s )" % (D2, D2))], "( R KCons y ) e. %s" % D2)
    vlV = p.st("ifex", [p.st("opex", [], "<. (/) , (/) >. e. _V"), p.st("opex", [], "<. 4o , (/) >. e. _V")], "%s e. _V" % VLs)
    ks = cy.st("syl", [cy.st("3jca", [cy.get("s e. %s" % D1), rk, cy.get("X e. %s" % D3)], V3("( R KCons y )")),
                       p.st("kist", [vlV], "( %s -> %s = %s )" % (V3("( R KCons y )"), BK, SRT))], "%s = %s" % (BK, SRT))
    m1 = p.st("pileq2dva", [ks], "( %s -> PiL y e. %s %s = PiL y e. %s %s )" % (c.H, DK, BK, DK, SRT))
    m2 = c.st("pileq12d", [dk, c.st("eqidd", [], "%s = %s" % (SRT, SRT))], "PiL y e. %s %s = PiL y e. %s %s" % (DK, SRT, AX("X", "C"), SRT))
    e = c.st("3eqtrd", [k1, m1, m2], "%s = PiL y e. %s %s" % (KIv(MOTp("C"), "R", "X"), AX("X", "C"), SRT))
    # the value lies in LW
    us = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    icK = c.st("syl2anc", [g("%s e. _om" % Ie("C")), us, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Ie("C"), USp, KLO, IC))], "%s e. KEx" % IC)
    kbK = c.st("syl3anc", [icK, pO, cO, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ C e. _om ) -> %s e. KEx )" % (IC, Pp, KBC))], "%s e. KEx" % KBC)
    vz = p.st("ax-mp", [p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("pwidg", [], "( _om e. _V -> _om e. ~P _om )")], "_om e. ~P _om"),
                        p.st("kulvz", [], "( _om e. ~P _om -> <. (/) , (/) >. e. ( KLv ` _om ) )")], "<. (/) , (/) >. e. ( KLv ` _om )")
    v4 = p.st("mp2an", [p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("pwidg", [], "( _om e. _V -> _om e. ~P _om )")], "_om e. ~P _om"), p.st("peano1", [], "(/) e. _om"),
                        p.st("kulvp", [], "( ( _om e. ~P _om /\\ (/) e. _om ) -> <. 4o , (/) >. e. ( KLv ` _om ) )")], "<. 4o , (/) >. e. ( KLv ` _om )")
    svK = c.st("a1i", [p.st("ax-mp", [p.st("ifcli", [vz, v4], "%s e. ( KLv ` _om )" % VLs), p.st("kexso", [], "( %s e. ( KLv ` _om ) -> %s e. KEx )" % (VLs, SVL))], "%s e. KEx" % SVL)], "%s e. KEx" % SVL)
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (KBC, SVL, KBC, SVL, MOTp("C"))
    mK = c.st("simp3d", [c.st("syl2anc", [kbK, svK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (KBC, SVL, BIN))], BIN)], "%s e. KEx" % MOTp("C"))
    lw = c.st("syl2anc", [mK, v3, p.st("kilw", [], "( ( %s e. KEx /\\ %s ) -> %s e. LW )" % (MOTp("C"), V3("R"), KIv(MOTp("C"), "R", "X")))], "%s e. LW" % KIv(MOTp("C"), "R", "X"))
    c.st("jca", [e, lw], KMOTV_C("X", "R", "y"))
    p.done()


def gen_krcvmwp():
    p = P("krcvmwp", "With parameters, a motive at constant values ` V ` , converted to the trees of the auxiliary model ` U ` at the parameters' valuation through ` KTw ` when its former is auxiliary, lies in the motive type at ` U ` .")
    c = Ctx(p, KRCVM_H)
    g = c.get
    base = [g("s e. %s" % D1), g("S = %s" % SGs), g("%s e. _om" % Ie("C"))]

    def motv(cc, ch, X, r, z):
        L = lambda lab, st: up(p, lab, st, ch)
        HX = KMOTV_Hf(X, r)
        ls = [L(b_, st) for b_, st in zip(base, HX[0])] + [L(g(st), st) for st in HX[1]]
        lz = [L(g(st), st) for st in HX[2][0]] + [L(g(st), st) for st in HX[2][1]]
        conj = cc.st("3jca", [cc.st("3jca", ls[:3], tstr(HX[0])), cc.st("jca", ls[3:], tstr(HX[1])),
                              cc.st("jca", [cc.st("jca", lz[:2], tstr(HX[2][0])), cc.st("jca", lz[2:], tstr(HX[2][1]))], tstr(HX[2]))], tstr(HX))
        return cc.st("syl", [conj, p.st("kmotvp", [], "( %s -> %s )" % (tstr(HX), KMOTV_C(X, r, z)))], KMOTV_C(X, r, z))
    mv = motv(c, [c.H], "V", "R", "z'")
    yP = c.st("eleqtrd", [g("Y e. %s" % KIv(MOTp("C"), "R", "V")), c.st("simpld", [mv], "%s = PiL z' e. %s %s" % (KIv(MOTp("C"), "R", "V"), AX("V", "C"), SRT))], "Y e. PiL z' e. %s %s" % (AX("V", "C"), SRT))
    MU = KIv(MOTp("C"), "Q", "U")
    # an original former: the motive is kept
    c1 = Ctx(p, (c.t, "C e. N"))
    ch1 = [c.H, c1.H]
    vu = c1.st("mpd", [c1.get("C e. N"), c1.get(HM2("C"))], "( V ` %s ) = ( U ` %s )" % (Ie("C"), Ie("C")))
    VS, US = "( ( V ` %s ) ` S )" % Ie("C"), "( ( U ` %s ) ` S )" % Ie("C")
    vs = c1.st("fveq1d", [vu], "%s = %s" % (VS, US))
    aw = c1.st("fveq2d", [c1.st("opeq1d", [vs], "<. %s , <. %s , Z >. >. = <. %s , <. %s , Z >. >." % (VS, Pp, US, Pp))], "%s = %s" % (AXA("V", "C"), AXA("U", "C")))
    ax = c1.st("ineq1d", [aw], "%s = %s" % (AX("V", "C"), AX("U", "C")))
    pe = c1.st("pileq12d", [ax, c1.st("eqidd", [], "%s = %s" % (SRT, SRT))], "PiL z' e. %s %s = PiL z' e. %s %s" % (AX("V", "C"), SRT, AX("U", "C"), SRT))
    mu1 = motv(c1, ch1, "U", "Q", "z'")
    yU = c1.st("eleqtrrd", [c1.st("eleqtrd", [up(p, yP, "Y e. PiL z' e. %s %s" % (AX("V", "C"), SRT), ch1), pe], "Y e. PiL z' e. %s %s" % (AX("U", "C"), SRT)),
                            c1.st("simpld", [mu1], "%s = PiL z' e. %s %s" % (MU, AX("U", "C"), SRT))], "Y e. %s" % MU)
    yL = c1.st("syl2anc", [c1.st("simprd", [mu1], "%s e. LW" % MU), yU, p.st("lwel", [], "( ( %s e. LW /\\ Y e. %s ) -> Y e. LW )" % (MU, MU))], "Y e. LW")
    i1 = c1.st("elind", [yU, yL], "Y e. ( %s i^i LW )" % MU)
    # an auxiliary former: the motive is composed with KTw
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


def gen_krcvmbwp():
    p = P("krcvmbwp", "With parameters, a converted motive of an auxiliary former applied to a tree is the motive at the tree's conversion.")
    c = Ctx(p, KRCVMB_H)
    LAM = "LamL x' e. %s ( Y \" { %s } )" % (AX("U", "C"), KTW("x'"))
    e1 = c.st("iffalsed", [c.get("-. C e. N")], "%s = %s" % (MCV("C", "Y"), LAM))
    e2 = c.st("imaeq1d", [e1], "( %s \" { A } ) = ( %s \" { A } )" % (MCV("C", "Y"), LAM))
    e3 = c.st("syl", [c.get("A e. %s" % AX("U", "C")), p.st("lamlbeta", [p.st("!cong", [], "( x' = A -> ( Y \" { %s } ) = ( Y \" { %s } ) )" % (KTW("x'"), KTW("A")))],
                                                           "( A e. %s -> ( %s \" { A } ) = ( Y \" { %s } ) )" % (AX("U", "C"), LAM, KTW("A")))], "( %s \" { A } ) = ( Y \" { %s } )" % (LAM, KTW("A")))
    c.st("eqtrd", [e2, e3], KRCVMB_C)
    p.done()


if __name__ == "__main__":
    gen_kmotvp()
    gen_krcvmwp()
    gen_krcvmbwp()
    open("k105b.msrc", "w").write("\n".join(kh.L) + "\n")
