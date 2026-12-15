#!/usr/bin/env python3
"""v2 copy of Step 4d (k78, sixth part): krhstrw, the right side of rule ` J ` in v1
transfers from the auxiliary model ` U ` at a converted valuation ` K ` to
the constant values ` V ` at the valuation ` C ` .  Both sides are the minor
premise applied to the fields and the induction hypotheses' values
( ` kxrv1 ` at both ); the induction hypotheses' values ` H ` agree; the
minor premise at ` K ` is the converted one ( k73a's ` NCV ` with k74b's
bound variables), which ` kcuapp ` evaluates at the valuation ` YS2 ` that
is reached through its telescope; there the conversion of the fields by
` KTw ` gives back the fields of ` C ` ( ` kyspos ` , ` krbsh ` , ` krbrb ` ,
` kawext ` ).  Writes k96j.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from karith import Arith
from k13b import KPS, up, rw, eq_sub
from k13c import AW, rsp_at, ral_intro
from k15d import fd_of
from k24a import KXT
from k63a import D1, D2, D3
from k64b import RB
from k95b import NCV, BODYJ, CJ, CVJ, GJ
from k96a import B0
from k96b import REN
from k41h import Fs
from k44i import XRm, IHT, FK
from k78d import KXRV1_H, KXRV1_C, STEP, FVY, HIH, TRA, TRR, IHK
from k78e import KYSPOS_H, KYSPOS_C
del kh.L[:]

KTW = k92b.KTW

F = Fs("J")
FR = "( %s +o G )" % F
RF = "( G +o %s )" % F
FD = "( LW ^m %s )" % D2
KIg = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
YSy = lambda y: "( seqom ( %s , %s ) ` G )" % (STEP, y)
Y2 = RB("K1", F, "Q")
YS1, YS2 = YSy("C"), YSy(Y2)
G0 = YSy(B0)
YC = "( C ` %s )" % FK
M0 = dict(REN, E="E", H=FR, X="X", A="Q", B="B", Y=YC)
NCVr = tinst(NCV, M0)
BODYr = tinst(BODYJ, M0)
CJr = tinst(CJ, M0)
GJr = tinst(GJ, M0)
CVJr = lambda q: tinst(CVJ("H", "q0"), dict(M0, q0=q))
RBu0 = lambda V, n, r: "( u0 e. _om |-> if ( u0 e. %s , ( %s ` u0 ) , ( %s ` ( KSb ` <. u0 , %s >. ) ) ) )" % (n, V, r, n)
AWB = lambda v: AW(YC, FR, "( %s ` %s )" % (CJr, v))
BODYv = lambda v: "if ( %s e. LW , %s , (/) )" % (AWB(v), AWB(v))
assert NCVr == "( ( KCu ` E ) ` <. %s , <. %s , <. s , <. Q , U >. >. >. >. )" % (FR, BODYr)
assert BODYr == "( x0 e. %s |-> %s )" % (D2, BODYv("x0"))
assert CJr == "( x1 e. %s |-> %s )" % (D2, RBu0(CVJr("x1"), FR, "B"))
GJb = lambda l: "( p0 e. LW |-> if ( %s e. X , %s , p0 ) )" % (l, KTW("p0"))
assert GJr == "( l1 e. _om |-> %s )" % GJb("l1")
MS = lambda x: "( KSb ` <. %s , suc %s >. )" % (FR, x)
CVb = lambda j, q: "if ( %s e. %s , ( ( %s ` %s ) ` ( %s ` %s ) ) , ( %s ` %s ) )" % (j, FR, GJr, MS(j), q, j, q, j)
assert CVJr("Z") == "( i0 e. _om |-> %s )" % CVb("i0", "Z")
IFv = lambda l, y: "if ( %s e. X , %s , %s )" % (l, KTW(y), y)
GV = lambda x, q: IFv(MS(x), "( %s ` %s )" % (q, x))
VP = RB(YS1, FR, "B")
FLD = "A. o e. %s ( ( ( KSb ` <. %s , suc o >. ) e. X -> %s = ( C ` o ) ) /\\ ( -. ( KSb ` <. %s , suc o >. ) e. X -> ( K1 ` o ) = ( C ` o ) ) )" % (F, F, KTW("( K1 ` o )"), F)
HIV = tinst(HIH, {"W": "C", "X": "V"})
HIU = tinst(HIH, {"W": "K1", "X": "U"})
REACH = "%s e. %s" % (YS2, KXT("E", FR, "s", "Q", "U"))
NCVH = "( K1 ` %s ) = %s" % (FK, NCVr)
KRHSTR_H = (((("s e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3), ("C e. %s" % D2, "K1 e. %s" % D2), ("Q e. %s" % D2, "B e. %s" % D2)),
             (("A e. _om", "G e. _om", "( A +o G ) = %s" % F), (TRA, TRR, IHK))),
            ((HIV, HIU, "%s e. KEx" % XRm), (("E e. KEx", KPS("E", FR)), ("X C_ %s" % F, FLD), (NCVH, REACH))))
KRHSTR_C = "%s = %s" % (KIg(XRm, "C", "V"), KIg(XRm, "K1", "U"))


def gen_krhstrw():
    p = P("krhstrw", "v2: the right side of rule ` J ` has the same value at the auxiliary model on a converted valuation as at the constant values on the original valuation.")
    c = Ctx(p, KRHSTR_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    sS, uD, vD = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3)
    cD, kD, qD, bD = g("C e. %s" % D2), g("K1 e. %s" % D2), g("Q e. %s" % D2), g("B e. %s" % D2)
    aO, rO, arF = g("A e. _om"), g("G e. _om"), g("( A +o G ) = %s" % F)
    xrK, eK, kpE, xF, fld, ncv, reach = g("%s e. KEx" % XRm), g("E e. KEx"), g(KPS("E", FR)), g("X C_ %s" % F), g(FLD), g(NCVH), g(REACH)
    fO = c.st("eqeltrrd", [arF, Arith(p, c, {"A": aO, "G": rO}).mem("( A +o G )")], om(F))
    A0 = Arith(p, c, {"G": rO, F: fO})
    frO = A0.mem(FR)
    rfe = A0.eq(RF, FR)
    # the induction hypotheses' values are in LW
    IHV = lambda r: "( H ` %s ) = %s" % (r, KIg(IHT("( A +o %s )" % r), "C", "V"))

    def hlw(c2):
        ch = [c.H, c2.H]
        hR = c2.get("h0 e. G")
        hv = rsp_at(p, c2, "r", "h0", "G", IHV, up(p, g(HIV), HIV, ch), hR)
        ik = rsp_at(p, c2, "r", "h0", "G", lambda r: "%s e. KEx" % IHT("( A +o %s )" % r), up(p, g(IHK), IHK, ch), hR)
        I0 = IHT("( A +o h0 )")
        SCV = "( s e. %s /\\ C e. %s /\\ V e. %s )" % (D1, D2, D3)
        il = c2.st("syl2anc", [ik, c2.st("3jca", [c2.get("s e. %s" % D1), c2.get("C e. %s" % D2), c2.get("V e. %s" % D3)], SCV),
                               p.st("kilw", [], "( ( %s e. KEx /\\ %s ) -> %s e. LW )" % (I0, SCV, KIg(I0, "C", "V")))], "%s e. LW" % KIg(I0, "C", "V"))
        return c2.st("eqeltrd", [hv, il], "( H ` h0 ) e. LW")
    HL = "A. r e. G ( H ` r ) e. LW"
    hL = ral_intro(p, c, "r", "h0", "G", lambda r: "( H ` %s ) e. LW" % r, hlw)
    # the right side at V and at U
    mV = {"W": "C", "X": "V", "Y": "C"}
    fvyV = c.st("a1i", [p.st("rgen", [p.st("a1i", [p.st("eqid", [], "( C ` o ) = ( C ` o )")], "( o e. %s -> ( C ` o ) = ( C ` o ) )" % F)], tinst(FVY, mV))], tinst(FVY, mV))
    xv = kasm.apply(p, c, "kxrv1", tinst(KXRV1_H, mV), tinst(KXRV1_C, mV), {tinst(FVY, mV): fvyV})
    RVV = AW(YC, FR, YS1)
    assert tinst(KXRV1_C, mV) == "%s = %s" % (KIg(XRm, "C", "V"), RVV)
    KB2 = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( Q ` w ) /\\ A. x e. %s ( %s ` x ) = ( K1 ` x ) )" % (Y2, D2, Y2, F, F, Y2)
    kb2 = c.st("syl3anc", [kD, qD, fO, p.st("krbsh", [], "( ( K1 e. %s /\\ Q e. %s /\\ %s e. _om ) -> %s )" % (D2, D2, F, KB2))], KB2)
    y2D = c.st("simp1d", [kb2], "%s e. %s" % (Y2, D2))
    Y2K = "A. x e. %s ( %s ` x ) = ( K1 ` x )" % (F, Y2)
    y2a = c.st("simp3d", [kb2], Y2K)
    mU = {"W": "K1", "X": "U", "Y": Y2}
    fvyU = c.st("sylib", [y2a, p.st("cbvralvw", [p.st("!cong", [], "( x = o -> ( ( %s ` x ) = ( K1 ` x ) <-> ( %s ` o ) = ( K1 ` o ) ) )" % (Y2, Y2))], "( %s <-> %s )" % (Y2K, tinst(FVY, mU)))], tinst(FVY, mU))
    xu = kasm.apply(p, c, "kxrv1", tinst(KXRV1_H, mU), tinst(KXRV1_C, mU), {tinst(FVY, mU): fvyU, "%s e. %s" % (Y2, D2): y2D})
    FKK = "( K1 ` %s )" % FK
    assert tinst(KXRV1_C, mU) == "%s = %s" % (KIg(XRm, "K1", "U"), AW(FKK, FR, YS2))
    # positions of the two valuations
    PC = lambda y: tinst(KYSPOS_C, {"Y": y, "R": "G"})
    ysC = kasm.apply(p, c, "kyspos", tinst(KYSPOS_H, {"Y": "C", "R": "G"}), PC("C"), {HL: hL})
    ysY = kasm.apply(p, c, "kyspos", tinst(KYSPOS_H, {"Y": Y2, "R": "G"}), PC(Y2), {HL: hL, "%s e. %s" % (Y2, D2): y2D})
    SHF = lambda q, y: "A. w e. _om ( %s ` ( G +o w ) ) = ( %s ` w )" % (q, y)
    LOW = lambda q: "A. x e. G ( %s ` x ) = ( %s ` x )" % (q, G0)
    y1D, y1s, y1l = c.st("simp1d", [ysC], "%s e. %s" % (YS1, D2)), c.st("simp2d", [ysC], SHF(YS1, "C")), c.st("simp3d", [ysC], LOW(YS1))
    y2sD, y2s, y2l = c.st("simp1d", [ysY], "%s e. %s" % (YS2, D2)), c.st("simp2d", [ysY], SHF(YS2, Y2)), c.st("simp3d", [ysY], LOW(YS2))
    # the converted minor premise at YS2
    c0 = Ctx(p, "s e. %s" % D1)
    cx = Ctx(p, (c0.t, "x0 e. %s" % D2))
    cy = Ctx(p, (cx.t, "%s e. LW" % AWB("x0")))
    ifl = p.st("ifclda", [cy.get("%s e. LW" % AWB("x0")), p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. %s e. LW ) -> (/) e. LW )" % (cx.H, AWB("x0")))],
               "( %s -> %s e. LW )" % (cx.H, BODYv("x0")))
    bfd0 = fd_of(p, c0, BODYr, "x0", BODYv("x0"), ifl)
    bfd = c.st("syl", [sS, bfd0], "%s e. %s" % (BODYr, FD))
    KCUe = lambda e, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , U >. >. >. >. )" % (e, FR, BODYr, r)
    CQ = lambda e, r, q: "%s = ( %s ` %s )" % (AW(KCUe(e, r), FR, q), BODYr, q)
    CA = lambda e, r: "A. q e. %s %s" % (KXT(e, FR, "s", r, "U"), CQ(e, r, "q"))
    CR = lambda e, r: "( %s -> %s )" % (KPS(e, FR), CA(e, r))
    CE = lambda e: "A. r e. %s %s" % (D2, CR(e, "r"))
    CANT = "( ( s e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, BODYr, FD)
    cu0 = p.st("kcuapp", [], "( %s e. _om -> ( %s -> A. e e. KEx %s ) )" % (FR, CANT, CE("e")))
    cu1 = c.st("sylc", [frO, c.st("jca", [c.st("jca", [sS, uD], "( s e. %s /\\ U e. %s )" % (D1, D3)), bfd], CANT), cu0], "A. e e. KEx %s" % CE("e"))
    cu2 = rsp_at(p, c, "e", "E", "KEx", CE, cu1, eK)
    cu3 = rsp_at(p, c, "r", "Q", D2, lambda r: CR("E", r), cu2, qD)
    cu4 = c.st("mpd", [kpE, cu3], CA("E", "Q"))
    cu5 = rsp_at(p, c, "q", YS2, KXT("E", FR, "s", "Q", "U"), lambda q: CQ("E", "Q", q), cu4, reach)
    assert KCUe("E", "Q") == NCVr
    bv = c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (BODYr, BODYr)), p.st("!cong", [], "( x0 = %s -> %s = %s )" % (YS2, BODYv("x0"), BODYv(YS2))), y2sD,
                          c.st("a1i", [p.st("ifex", [p.st("fvex", [], "%s e. _V" % AWB(YS2)), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % BODYv(YS2))], "%s e. _V" % BODYv(YS2))],
              "( %s ` %s ) = %s" % (BODYr, YS2, BODYv(YS2)))
    RBC = RBu0(CVJr(YS2), FR, "B")
    cj = c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (CJr, CJr)), p.st("!cong", [], "( x1 = %s -> %s = %s )" % (YS2, RBu0(CVJr("x1"), FR, "B"), RBC)), y2sD,
                          c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % RBC)], "%s e. _V" % RBC)], "( %s ` %s ) = %s" % (CJr, YS2, RBC))
    # the valuation at V rebased onto B
    KBV = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( B ` w ) /\\ A. x e. %s ( %s ` x ) = ( %s ` x ) )" % (VP, D2, VP, FR, FR, VP, YS1)
    kbv = c.st("syl3anc", [y1D, bD, frO, p.st("krbsh", [], "( ( %s e. %s /\\ B e. %s /\\ %s e. _om ) -> %s )" % (YS1, D2, D2, FR, KBV))], KBV)
    vpD = c.st("simp1d", [kbv], "%s e. %s" % (VP, D2))
    VSH = "A. w e. _om ( %s ` ( %s +o w ) ) = ( B ` w )" % (VP, FR)
    vsh = c.st("simp2d", [kbv], VSH)
    VAG = "A. x e. %s ( %s ` x ) = ( %s ` x )" % (FR, VP, YS1)
    vag = c.st("simp3d", [kbv], VAG)
    # pointwise: the converted valuation YS2 agrees with VP on the first F +o G positions
    GOAL = lambda x: "%s = ( %s ` %s )" % (GV(x, YS2), YS1, x)

    def pt(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        aFR = c2.get("a e. %s" % FR)
        frO2 = L2(frO, om(FR))
        aO2 = c2.st("syl2anc", [aFR, frO2, p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (FR, FR))], "a e. _om")
        # the conversion at a
        e1 = c2.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (CVJr(YS2), CVJr(YS2))), p.st("!cong", [], "( i0 = a -> %s = %s )" % (CVb("i0", YS2), CVb("a", YS2))), aO2,
                               c2.st("a1i", [p.st("ifex", [p.st("fvex", [], "( ( %s ` %s ) ` ( %s ` a ) ) e. _V" % (GJr, MS("a"), YS2)), p.st("fvex", [], "( %s ` a ) e. _V" % YS2)], "%s e. _V" % CVb("a", YS2))],
                                     "%s e. _V" % CVb("a", YS2))], "( %s ` a ) = %s" % (CVJr(YS2), CVb("a", YS2)))
        GA = "( ( %s ` %s ) ` ( %s ` a ) )" % (GJr, MS("a"), YS2)
        e2 = c2.st("syl", [aFR, p.st("iftrue", [], "( a e. %s -> %s = %s )" % (FR, CVb("a", YS2), GA))], "%s = %s" % (CVb("a", YS2), GA))
        mr = c2.st("syl2anc", [frO2, aFR, p.st("ksbreg", [], "( ( %s e. _om /\\ a e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = a ) )" % (FR, FR, MS("a"), FR, FR, MS("a")))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = a )" % (MS("a"), FR, FR, MS("a")))
        mO = c2.st("syl2anc", [c2.st("simpld", [mr], "%s e. %s" % (MS("a"), FR)), frO2, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (MS("a"), FR, FR, MS("a")))], om(MS("a")))
        e3 = c2.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (GJr, GJr)), p.st("!cong", [], "( l1 = %s -> %s = %s )" % (MS("a"), GJb("l1"), GJb(MS("a")))), mO,
                               c2.st("a1i", [p.st("mptex", [p.st("lwex", [], "LW e. _V")], "%s e. _V" % GJb(MS("a")))], "%s e. _V" % GJb(MS("a")))], "( %s ` %s ) = %s" % (GJr, MS("a"), GJb(MS("a"))))
        QA = "( %s ` a )" % YS2
        qaL = c2.st("syl", [L2(y2sD, "%s e. %s" % (YS2, D2)), p.st("kfvlw", [], "( %s e. %s -> %s e. LW )" % (YS2, D2, QA))], "%s e. LW" % QA)
        e4 = c2.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (GJb(MS("a")), GJb(MS("a")))), p.st("!cong", [], "( p0 = %s -> %s = %s )" % (QA, IFv(MS("a"), "p0"), IFv(MS("a"), QA))), qaL,
                               c2.st("a1i", [p.st("ifex", [p.st("fvex", [], "%s e. _V" % KTW(QA)), p.st("fvex", [], "%s e. _V" % QA)], "%s e. _V" % IFv(MS("a"), QA))], "%s e. _V" % IFv(MS("a"), QA))],
                   "( %s ` %s ) = %s" % (GJb(MS("a")), QA, IFv(MS("a"), QA)))
        ev = c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [e1, e2], "( %s ` a ) = %s" % (CVJr(YS2), GA)), c2.st("fveq1d", [e3], "%s = ( %s ` %s )" % (GA, GJb(MS("a")), QA))],
                                            "( %s ` a ) = ( %s ` %s )" % (CVJr(YS2), GJb(MS("a")), QA)), e4], "( %s ` a ) = %s" % (CVJr(YS2), GV("a", YS2)))
        # a below G: an induction hypothesis' position, not converted
        c3 = Ctx(p, (c2.t, "a e. G"))
        ch3 = ch2 + [c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        aR = c3.get("a e. G")
        rO3, fO3 = c3.get("G e. _om"), L3(fO, om(F))
        aO3 = up(p, aO2, "a e. _om", [c2.H, c3.H])
        y2la = rsp_at(p, c3, "x", "a", "G", lambda x: "( %s ` %s ) = ( %s ` %s )" % (YS2, x, G0, x), L3(y2l, LOW(YS2)), aR)
        y1la = rsp_at(p, c3, "x", "a", "G", lambda x: "( %s ` %s ) = ( %s ` %s )" % (YS1, x, G0, x), L3(y1l, LOW(YS1)), aR)
        T = "( KSb ` <. G , suc a >. )"
        tr = c3.st("syl2anc", [rO3, aR, p.st("ksbreg", [], "( ( G e. _om /\\ a e. G ) -> ( %s e. G /\\ ( KSb ` <. G , suc %s >. ) = a ) )" % (T, T))], "( %s e. G /\\ ( KSb ` <. G , suc %s >. ) = a )" % (T, T))
        tO = c3.st("syl2anc", [c3.st("simpld", [tr], "%s e. G" % T), rO3, p.st("elnn", [], "( ( %s e. G /\\ G e. _om ) -> %s e. _om )" % (T, T))], om(T))
        inv = c3.st("syl2anc", [rO3, aR, p.st("ksbinvg", [], "( ( G e. _om /\\ a e. G ) -> ( suc a +o %s ) = G )" % T)], "( suc a +o %s ) = G" % T)
        A3 = Arith(p, c3, {F: fO3, "a": aO3, T: tO})
        FT = "( %s +o %s )" % (F, T)
        SA = "( suc a +o %s )" % FT
        f1 = c3.st("oveq2d", [c3.st("eqcomd", [inv], "G = ( suc a +o %s )" % T)], "%s = ( %s +o ( suc a +o %s ) )" % (FR, F, T))
        f2 = c3.st("eqtrd", [f1, A3.eq("( %s +o ( suc a +o %s ) )" % (F, T), SA)], "%s = %s" % (FR, SA))
        m1, M1 = eq_sub(p, c3, f2, FR, SA, MS("a"))
        assert M1 == "( KSb ` <. %s , suc a >. )" % SA
        m2 = c3.st("syl2anc", [A3.mem("suc a"), A3.mem(FT), p.st("ksbadd", [], "( ( suc a e. _om /\\ %s e. _om ) -> %s = %s )" % (FT, M1, FT))], "%s = %s" % (M1, FT))
        meq = c3.st("eqtrd", [m1, m2], "%s = %s" % (MS("a"), FT))
        nF = c3.st("mpi", [p.st("elirr", [], "-. %s e. %s" % (FT, FT)), c3.st("ssneld", [A3.le(F, FT)], "( -. %s e. %s -> -. %s e. %s )" % (FT, FT, FT, F))], "-. %s e. %s" % (FT, F))
        nX0 = c3.st("mpd", [nF, c3.st("ssneld", [c3.get("X C_ %s" % F)], "( -. %s e. %s -> -. %s e. X )" % (FT, F, FT))], "-. %s e. X" % FT)
        nX, _ = rw(p, c3, nX0, "-. %s e. X" % FT, c3.st("eqcomd", [meq], "%s = %s" % (FT, MS("a"))), FT, MS("a"))
        g3 = c3.st("syl", [nX, p.st("iffalse", [], "( -. %s e. X -> %s = %s )" % (MS("a"), GV("a", YS2), QA))], "%s = %s" % (GV("a", YS2), QA))
        low = c3.st("eqtr4d", [c3.st("eqtrd", [g3, y2la], "%s = ( %s ` a )" % (GV("a", YS2), G0)), y1la], GOAL("a"))
        # a not below G: a field's position G +o v
        c4 = Ctx(p, (c2.t, "-. a e. G"))
        ch4 = ch2 + [c4.H]
        rO4 = c4.get("G e. _om")
        aO4 = up(p, aO2, "a e. _om", [c2.H, c4.H])
        ss = c4.st("mpbird", [c4.get("-. a e. G"), c4.st("syl2anc", [c4.st("syl", [rO4, p.st("nnord", [], "( G e. _om -> Ord G )")], "Ord G"), c4.st("syl", [aO4, p.st("nnord", [], "( a e. _om -> Ord a )")], "Ord a"),
                                                                     p.st("ordtri1", [], "( ( Ord G /\\ Ord a ) -> ( G C_ a <-> -. a e. G ) )")], "( G C_ a <-> -. a e. G )")], "G C_ a")
        ex = c4.st("mpbid", [ss, c4.st("syl2anc", [rO4, aO4, p.st("nnawordex", [], "( ( G e. _om /\\ a e. _om ) -> ( G C_ a <-> E. v e. _om ( G +o v ) = a ) )")], "( G C_ a <-> E. v e. _om ( G +o v ) = a )")],
                   "E. v e. _om ( G +o v ) = a")
        C5a = (c4.t, "v e. _om")
        c5 = Ctx(p, (C5a, "( G +o v ) = a"))
        ch5 = ch4 + [tstr(C5a), c5.H]
        L5 = lambda lab, st: up(p, lab, st, ch5)
        vO, nv = c5.get("v e. _om"), c5.get("( G +o v ) = a")
        rO5, fO5 = c5.get("G e. _om"), L5(fO, om(F))
        aRF = c5.st("eleqtrrd", [c5.get("a e. %s" % FR), L5(rfe, "%s = %s" % (RF, FR))], "a e. %s" % RF)
        vaRF = c5.st("eqeltrd", [nv, aRF], "( G +o v ) e. %s" % RF)
        vF = c5.st("mpbird", [vaRF, c5.st("syl3anc", [vO, fO5, rO5, p.st("nnaord", [], "( ( v e. _om /\\ %s e. _om /\\ G e. _om ) -> ( v e. %s <-> ( G +o v ) e. %s ) )" % (F, F, RF))],
                                            "( v e. %s <-> ( G +o v ) e. %s )" % (F, RF))], "v e. %s" % F)
        PS = "( G +o v )"
        y2h = rsp_at(p, c5, "w", "v", "_om", lambda w: "( %s ` ( G +o %s ) ) = ( %s ` %s )" % (YS2, w, Y2, w), L5(y2s, SHF(YS2, Y2)), vO)
        y2k = rsp_at(p, c5, "x", "v", F, lambda x: "( %s ` %s ) = ( K1 ` %s )" % (Y2, x, x), L5(y2a, Y2K), vF)
        y1h = rsp_at(p, c5, "w", "v", "_om", lambda w: "( %s ` ( G +o %s ) ) = ( C ` %s )" % (YS1, w, w), L5(y1s, SHF(YS1, "C")), vO)
        W_ = "( KSb ` <. %s , suc v >. )" % F
        wr = c5.st("syl2anc", [fO5, vF, p.st("ksbreg", [], "( ( %s e. _om /\\ v e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = v ) )" % (F, F, W_, F, F, W_))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = v )" % (W_, F, F, W_))
        wO = c5.st("syl2anc", [c5.st("simpld", [wr], "%s e. %s" % (W_, F)), fO5, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (W_, F, F, W_))], om(W_))
        inv2 = c5.st("syl2anc", [fO5, vF, p.st("ksbinvg", [], "( ( %s e. _om /\\ v e. %s ) -> ( suc v +o %s ) = %s )" % (F, F, W_, F))], "( suc v +o %s ) = %s" % (W_, F))
        A5 = Arith(p, c5, {"v": vO, W_: wO, "G": rO5})
        SP = "( suc %s +o %s )" % (PS, W_)
        h1 = c5.st("oveq1d", [c5.st("eqcomd", [inv2], "%s = ( suc v +o %s )" % (F, W_))], "%s = ( ( suc v +o %s ) +o G )" % (FR, W_))
        h2 = c5.st("eqtrd", [h1, A5.eq("( ( suc v +o %s ) +o G )" % W_, SP)], "%s = %s" % (FR, SP))
        n1, N1 = eq_sub(p, c5, h2, FR, SP, MS(PS))
        assert N1 == "( KSb ` <. %s , suc %s >. )" % (SP, PS)
        n2 = c5.st("syl2anc", [A5.mem("suc %s" % PS), wO, p.st("ksbadd", [], "( ( suc %s e. _om /\\ %s e. _om ) -> %s = %s )" % (PS, W_, N1, W_))], "%s = %s" % (N1, W_))
        weq = c5.st("eqtrd", [n1, n2], "%s = %s" % (MS(PS), W_))
        FB = lambda o: "( ( ( KSb ` <. %s , suc %s >. ) e. X -> %s = ( C ` %s ) ) /\\ ( -. ( KSb ` <. %s , suc %s >. ) e. X -> ( K1 ` %s ) = ( C ` %s ) ) )" % (F, o, KTW("( K1 ` %s )" % o), o, F, o, o, o)
        assert FLD == "A. o e. %s %s" % (F, FB("o"))
        fl = rsp_at(p, c5, "o", "v", F, FB, L5(fld, FLD), vF)
        yk = c5.st("eqtrd", [y2h, y2k], "( %s ` %s ) = ( K1 ` v )" % (YS2, PS))
        q1, Q1 = eq_sub(p, c5, weq, MS(PS), W_, GV(PS, YS2))
        q2, Q2 = eq_sub(p, c5, yk, "( %s ` %s )" % (YS2, PS), "( K1 ` v )", Q1)
        assert Q2 == IFv(W_, "( K1 ` v )")
        c6 = Ctx(p, (c5.t, "%s e. X" % W_))
        i6 = c6.st("syl", [c6.get("%s e. X" % W_), p.st("iftrue", [], "( %s e. X -> %s = %s )" % (W_, Q2, KTW("( K1 ` v )")))], "%s = %s" % (Q2, KTW("( K1 ` v )")))
        f6 = c6.st("mpd", [c6.get("%s e. X" % W_), c6.st("simpld", [up(p, fl, FB("v"), [c5.H, c6.H])], "( %s e. X -> %s = ( C ` v ) )" % (W_, KTW("( K1 ` v )")))], "%s = ( C ` v )" % KTW("( K1 ` v )"))
        g6 = c6.st("eqtrd", [i6, f6], "%s = ( C ` v )" % Q2)
        c7 = Ctx(p, (c5.t, "-. %s e. X" % W_))
        i7 = c7.st("syl", [c7.get("-. %s e. X" % W_), p.st("iffalse", [], "( -. %s e. X -> %s = ( K1 ` v ) )" % (W_, Q2))], "%s = ( K1 ` v )" % Q2)
        f7 = c7.st("mpd", [c7.get("-. %s e. X" % W_), c7.st("simprd", [up(p, fl, FB("v"), [c5.H, c7.H])], "( -. %s e. X -> ( K1 ` v ) = ( C ` v ) )" % W_)], "( K1 ` v ) = ( C ` v )")
        g7 = c7.st("eqtrd", [i7, f7], "%s = ( C ` v )" % Q2)
        g67 = p.st("pm2.61dan", [g6, g7], "( %s -> %s = ( C ` v ) )" % (c5.H, Q2))
        hv = c5.st("eqtr4d", [c5.st("eqtrd", [c5.st("eqtrd", [q1, q2], "%s = %s" % (GV(PS, YS2), Q2)), g67], "%s = ( C ` v )" % GV(PS, YS2)), y1h], GOAL(PS))
        ha, HA = rw(p, c5, hv, GOAL(PS), nv, PS, "a")
        assert HA == GOAL("a")
        rl = p.st("rexlimdva", [p.st("ex", [ha], "( %s -> ( ( G +o v ) = a -> %s ) )" % (tstr(C5a), GOAL("a")))], "( %s -> ( E. v e. _om ( G +o v ) = a -> %s ) )" % (c4.H, GOAL("a")))
        high = c4.st("mpd", [ex, rl], GOAL("a"))
        ga = p.st("pm2.61dan", [low, high], "( %s -> %s )" % (c2.H, GOAL("a")))
        va = rsp_at(p, c2, "x", "a", FR, lambda x: "( %s ` %s ) = ( %s ` %s )" % (VP, x, YS1, x), L2(vag, VAG), aFR)
        return c2.st("eqtr4d", [c2.st("eqtrd", [ev, ga], "( %s ` a ) = ( %s ` a )" % (CVJr(YS2), YS1)), va], "( %s ` a ) = ( %s ` a )" % (CVJr(YS2), VP))
    PTB = lambda x: "( %s ` %s ) = ( %s ` %s )" % (CVJr(YS2), x, VP, x)
    ptl = ral_intro(p, c, "x", "a", FR, PTB, pt)
    RBB = "( u0 e. _om |-> if ( u0 e. %s , ( %s ` u0 ) , ( B ` ( KSb ` <. u0 , %s >. ) ) ) )" % (FR, CVJr(YS2), FR)
    assert RBB == RBC
    RBH = "( ( %s e. %s /\\ %s e. _om ) /\\ ( %s /\\ A. x e. %s %s ) )" % (VP, D2, FR, VSH, FR, PTB("x"))
    rbr = c.st("syl", [c.st("jca", [c.st("jca", [vpD, frO], "( %s e. %s /\\ %s e. _om )" % (VP, D2, FR)), c.st("jca", [vsh, ptl], "( %s /\\ A. x e. %s %s )" % (VSH, FR, PTB("x")))], RBH),
                       p.st("krbrb", [], "( %s -> %s = %s )" % (RBH, RBC, VP))], "%s = %s" % (RBC, VP))
    cjv = c.st("eqtrd", [cj, rbr], "( %s ` %s ) = %s" % (CJr, YS2, VP))
    aw1, AW1 = eq_sub(p, c, cjv, "( %s ` %s )" % (CJr, YS2), VP, AWB(YS2))
    assert AW1 == AW(YC, FR, VP)
    KXB = lambda a, b: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> %s = %s )" % (FR, b, YS1, AW(a, FR, b), AW(a, FR, YS1))
    KXA = lambda a: "A. b e. %s %s" % (D2, KXB(a, "b"))
    ke0 = p.st("kawext", [], "( %s e. _om -> ( %s e. %s -> A. a e. _V %s ) )" % (FR, YS1, D2, KXA("a")))
    ke1 = c.st("sylc", [frO, y1D, ke0], "A. a e. _V %s" % KXA("a"))
    ke2 = rsp_at(p, c, "a", YC, "_V", KXA, ke1, c.st("a1i", [p.st("fvex", [], "%s e. _V" % YC)], "%s e. _V" % YC))
    ke3 = rsp_at(p, c, "b", VP, D2, lambda b: KXB(YC, b), ke2, vpD)
    VAGo = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (FR, VP, YS1)
    vago = c.st("sylib", [vag, p.st("cbvralvw", [p.st("!cong", [], "( x = o -> ( ( %s ` x ) = ( %s ` x ) <-> ( %s ` o ) = ( %s ` o ) ) )" % (VP, YS1, VP, YS1))], "( %s <-> %s )" % (VAG, VAGo))], VAGo)
    aw2 = c.st("mpd", [vago, ke3], "%s = %s" % (AW(YC, FR, VP), RVV))
    awc = c.st("eqtr4d", [c.st("eqtrd", [aw1, aw2], "%s = %s" % (AWB(YS2), RVV)), xv], "%s = %s" % (AWB(YS2), KIg(XRm, "C", "V")))
    SCV = "( s e. %s /\\ C e. %s /\\ V e. %s )" % (D1, D2, D3)
    inL = c.st("syl2anc", [xrK, c.st("3jca", [sS, cD, vD], SCV), p.st("kilw", [], "( ( %s e. KEx /\\ %s ) -> %s e. LW )" % (XRm, SCV, KIg(XRm, "C", "V")))], "%s e. LW" % KIg(XRm, "C", "V"))
    cL = c.st("eqeltrd", [awc, inL], "%s e. LW" % AWB(YS2))
    itr = c.st("syl", [cL, p.st("iftrue", [], "( %s e. LW -> %s = %s )" % (AWB(YS2), BODYv(YS2), AWB(YS2)))], "%s = %s" % (BODYv(YS2), AWB(YS2)))
    n0, N0 = eq_sub(p, c, ncv, FKK, NCVr, AW(FKK, FR, YS2))
    assert N0 == AW(NCVr, FR, YS2)
    t1 = c.st("eqtrd", [xu, n0], "%s = %s" % (KIg(XRm, "K1", "U"), N0))
    t2 = c.st("eqtrd", [t1, cu5], "%s = ( %s ` %s )" % (KIg(XRm, "K1", "U"), BODYr, YS2))
    t3 = c.st("eqtrd", [c.st("eqtrd", [t2, bv], "%s = %s" % (KIg(XRm, "K1", "U"), BODYv(YS2))), itr], "%s = %s" % (KIg(XRm, "K1", "U"), AWB(YS2)))
    t4 = c.st("eqtrd", [t3, awc], "%s = %s" % (KIg(XRm, "K1", "U"), KIg(XRm, "C", "V")))
    c.st("eqcomd", [t4], KRHSTR_C)
    p.done()


if __name__ == "__main__":
    gen_krhstrw()
    open("k96j.msrc", "w").write("\n".join(kh.L) + "\n")
