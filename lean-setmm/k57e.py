#!/usr/bin/env python3
"""Step 4e (k57, fifth part): the bodies of the projections' values at a
valuation ` ( Q KCons X ) ` of the parameters and an element ` X ` of the
structure are the field values of the valuation ` q ` that ` X ` comes
from ( kstfp ): in Type, ` X ` is ` <. (/) , ( q KTu f ) >. ` and the
` j ` -th component of its tuple is ` ( q ` ( f - ( j + 1 ) ) ) ` ; in
Prop, ` X ` is ` (/) ` , every component is ` (/) ` , and so is every field
value of ` q ` ( kstz ).  Writes k57e.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import W, KI, KPS, up, rw, trep
from k13c import ral_intro, rsp_at
from k15b import R0
from k15c import G3
from k16a import BD, DM, SPA
from k16b import Pp, Qq, Mm, Cs, Fs, Ks, Bs, Is, As, GC, GCo
from k16c import XTl
from k20c import UIV, UNIFd
import k57a
import k57c as K7
from k57c import C0, NF, BC, SPS, EVU, CV, PQ, XQ
import k57d
from k56a import FPf, CMP, SEQ2
from kasm import apply
del kh.L[:]

NPk = k57d.NPk
UZ = k57d.UZ
STH = ((("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3), ("D e. _V", "%s e. _om" % Qq, "%s e. _om" % Mm), (UIV, "%s = 1o" % Mm, "%s = (/)" % Qq)),
       (("%s e. KEx" % As, "%s e. _om" % Pp, KPS(As, PQ)), (G3, GC, UNIFd), UZ))
QKX = "( Q KCons X )"
SPSQ = KI(SPS, W("S", "Q", "U"))
KSTFP_H = (STH, ("Q e. %s" % XTl(As, Pp, R0, "S", "T"), "X e. ( %s i^i LW )" % SPSQ))
KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
FPV = lambda j: "( %s ` %s ) = ( q ` %s )" % (FPf(j), QKX, KSB(NF, "suc %s" % j))
KSTFP = "E. q e. %s ( X = %s /\\ A. j e. %s %s )" % (XQ, CV("q"), NF, FPV("j"))
G2_0 = "( %s e. _om /\\ %s /\\ %s )" % (Ks("(/)"), KPS(C0, NPk(NF)), SPA(Bs("(/)"), Qq))
assert GCo("(/)") == "( ( %s e. KEx /\\ %s e. _om ) /\\ %s )" % (C0, NF, G2_0)


def st0(p, c):
    """facts about the constructor (/) from the structure hypotheses in c"""
    g = c.get
    f = {}
    f["m1"] = g("%s = 1o" % Mm)
    f["z1"] = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), f["m1"]], "(/) e. %s" % Mm)
    G3B = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs(o), BD(Cs(o), Pp), KPS(BD(Cs(o), Pp), Fs(o)))
    g30 = rsp_at(p, c, "o", "(/)", Mm, G3B, g(G3), f["z1"])
    f["sF"], f["bK"], f["kpB"] = c.st("simp1d", [g30], "%s e. _om" % NF), c.st("simp2d", [g30], "%s e. KEx" % BC), c.st("simp3d", [g30], KPS(BC, NF))
    gc0 = rsp_at(p, c, "j'", "(/)", Mm, GCo, g(GC), f["z1"])
    f["cK"] = c.st("simpld", [c.st("simpld", [gc0], "( %s e. KEx /\\ %s e. _om )" % (C0, NF))], "%s e. KEx" % C0)
    f["kpC"] = c.st("simp2d", [c.st("simprd", [gc0], G2_0)], KPS(C0, NPk(NF)))
    sP = g("%s e. _om" % Pp)
    f["pn"] = c.st("syl2anc", [sP, f["sF"], p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPk(NF)))], "%s e. _om" % NPk(NF))
    pss = c.st("syl2anc", [sP, f["sF"], p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, NF, Pp, NPk(NF)))], "%s C_ %s" % (Pp, NPk(NF)))
    f["kpCP"] = c.st("mpd", [f["kpC"], c.st("syl", [pss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NPk(NF), KPS(C0, NPk(NF)), KPS(C0, Pp)))], "( %s -> %s )" % (KPS(C0, NPk(NF)), KPS(C0, Pp)))], KPS(C0, Pp))
    f["kpP"] = K7.pp_kps(p, c, g("%s = (/)" % Qq), sP, g(KPS(As, PQ)))
    UN = lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k"))
    f["un0"] = rsp_at(p, c, "j", "(/)", Mm, UN, g(UNIFd), f["z1"])
    return f


def q_c0(p, c, f, Ql, S="S", T="T"):
    """( H -> Q e. XT(C0, P, R0) ) from ( H -> Q e. XT(As, P, R0) ) , at S and T"""
    g = c.get
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    SRT = "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (S, D1, R0, D2, T, D3)
    srt = c.st("3jca", [g("%s e. %s" % (S, D1)), r0, g("%s e. %s" % (T, D3))], SRT)
    HD = "( %s /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s /\\ A. k e. %s %s = %s ) )" % (SRT, C0, As, Pp, KPS(C0, Pp), KPS(As, Pp), Pp, DM(C0, "k"), DM(As, "k"))
    xd = c.st("syl3anc", [srt, c.st("3jca", [f["cK"], g("%s e. KEx" % As), g("%s e. _om" % Pp)], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (C0, As, Pp)),
                          c.st("3jca", [f["kpCP"], f["kpP"], f["un0"]], "( %s /\\ %s /\\ A. k e. %s %s = %s )" % (KPS(C0, Pp), KPS(As, Pp), Pp, DM(C0, "k"), DM(As, "k"))),
                          p.st("kxtdm", [], "( %s -> %s = %s )" % (HD, XTl(C0, Pp, R0, S, T), XTl(As, Pp, R0, S, T)))], "%s = %s" % (XTl(C0, Pp, R0, S, T), XTl(As, Pp, R0, S, T)))
    return c.st("eleqtrrd", [Ql, xd], "Q e. %s" % XTl(C0, Pp, R0, S, T)), srt


def join(p, c, f, qc0, ql, srt, S="S", T="T"):
    """( H -> q e. XT(C0, P + f, R0) ) from Q e. XT(C0, P, R0) and q e. XT(BC, f, Q)"""
    H = "( ( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ ( Q e. %s /\\ q e. %s ) )" % (
        S, D1, R0, D2, T, D3, C0, KPS(C0, Pp), Pp, NF, XTl(C0, Pp, R0, S, T), XTl(BC, NF, "Q", S, T))
    h = c.st("jca", [c.st("jca", [srt, c.st("3jca", [f["cK"], f["kpCP"], c.st("jca", [c.get("%s e. _om" % Pp), f["sF"]], "( %s e. _om /\\ %s e. _om )" % (Pp, NF))],
                                            "( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) )" % (C0, KPS(C0, Pp), Pp, NF))],
                              "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (S, D1, R0, D2, T, D3, C0, KPS(C0, Pp), Pp, NF)),
                     c.st("jca", [qc0, ql], "( Q e. %s /\\ q e. %s )" % (XTl(C0, Pp, R0, S, T), XTl(BC, NF, "Q", S, T)))], H)
    return c.st("syl", [h, p.st("kxtjoin", [], "( %s -> q e. %s )" % (H, XTl(C0, NPk(NF), R0, S, T)))], "q e. %s" % XTl(C0, NPk(NF), R0, S, T))


def gen_kstfp():
    p = P("kstfp", "At a valuation of the parameters and an element ` X ` of a structure, the bodies of the projections' values are the field values of a valuation of the constructor's fields whose constructor value is ` X ` .")
    c = Ctx(p, KSTFP_H)
    g = c.get
    f = st0(p, c)
    xin = g("X e. ( %s i^i LW )" % SPSQ)
    xS = c.st("elin1d", [xin], "X e. %s" % SPSQ)
    xL = c.st("elin2d", [xin], "X e. LW")
    el = apply(p, c, "kstel", K7.KSTEL_H, K7.KSTEL, {"X e. %s" % SPSQ: xS})
    qc0, srt = q_c0(p, c, f, g("Q e. %s" % XTl(As, Pp, R0, "S", "T")))
    qD = c.st("simpld", [c.st("syl2anc", [c.st("jca", [srt, c.st("3jca", [f["cK"], g("%s e. _om" % Pp), f["kpCP"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (C0, Pp, KPS(C0, Pp)))],
                                                    "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, C0, Pp, KPS(C0, Pp))), qc0,
                                           p.st("kxtshr", [], "( ( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) /\\ Q e. %s ) -> ( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) ) )" % (
                                               D1, R0, D2, D3, C0, Pp, KPS(C0, Pp), XTl(C0, Pp, R0, "S", "T"), D2, Pp, R0))],
                                  "( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, Pp, R0))], "Q e. %s" % D2)
    qkx = c.st("syl2anc", [qD, xL, p.st("kconscl", [], "( ( Q e. %s /\\ X e. LW ) -> %s e. %s )" % (D2, QKX, D2))], "%s e. %s" % (QKX, D2))
    k0 = c.st("syl2anc", [qD, xL, p.st("kconsv0", [], "( ( Q e. %s /\\ X e. LW ) -> ( %s ` (/) ) = X )" % (D2, QKX))], "( %s ` (/) ) = X" % QKX)
    i1 = c.st("fveq2d", [k0], "( 2nd ` ( %s ` (/) ) ) = ( 2nd ` X )" % QKX)
    # under q with X = CV(q)
    c2 = Ctx(p, (c.t, "q e. %s" % XQ))
    c3 = Ctx(p, (c2.t, "X = %s" % CV("q")))
    ch3 = [c.H, c2.H, c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    qX = up(p, c2.get("q e. %s" % XQ), "q e. %s" % XQ, [c2.H, c3.H])
    xq = c3.get("X = %s" % CV("q"))
    f3 = st0(p, c3)
    qc03, srt3 = q_c0(p, c3, f3, c3.get("Q e. %s" % XTl(As, Pp, R0, "S", "T")))
    qj = join(p, c3, f3, qc03, qX, srt3)
    qD3 = L3(qD, "Q e. %s" % D2)
    SRB = "( ( S e. %s /\\ Q e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, D2, D3, BC, NF, KPS(BC, NF))
    srb = c3.st("jca", [c3.st("3jca", [c3.get("S e. %s" % D1), qD3, c3.get("T e. %s" % D3)], "( S e. %s /\\ Q e. %s /\\ T e. %s )" % (D1, D2, D3)),
                        c3.st("3jca", [f3["bK"], f3["sF"], f3["kpB"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BC, NF, KPS(BC, NF)))], SRB)
    qd2 = c3.st("simpld", [c3.st("syl2anc", [srb, qX, p.st("kxtshr", [], "( ( %s /\\ q e. %s ) -> ( q e. %s /\\ A. v e. _om ( q ` ( %s +o v ) ) = ( Q ` v ) ) )" % (SRB, XQ, D2, NF))],
                                    "( q e. %s /\\ A. v e. _om ( q ` ( %s +o v ) ) = ( Q ` v ) )" % (D2, NF))], "q e. %s" % D2)
    qf = c3.st("syl", [qd2, p.st("elmapi", [], "( q e. %s -> q : _om --> LW )" % D2)], "q : _om --> LW")
    I0 = "( 2nd ` ( %s ` (/) ) )" % QKX
    PROP = "%s = (/)" % EVU

    def pj(c4):
        ch4 = [c3.H, c4.H]
        bN = c4.get("b e. %s" % NF)
        sF4 = up(p, f3["sF"], "%s e. _om" % NF, ch4)
        bo = c4.st("syl2anc", [bN, sF4, p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NF, NF))], "b e. _om")
        CB = CMP(QKX, "b")
        assert CB == "( 1st ` %s )" % k57a.SQ2(I0, "b")
        IFB = "if ( %s e. LW , %s , (/) )" % (CB, CB)
        IFz = lambda z: "if ( %s e. LW , %s , (/) )" % (CMP(z, "b"), CMP(z, "b"))
        fv = c4.st("syl", [up(p, qkx, "%s e. %s" % (QKX, D2), [c.H, c2.H, c3.H, c4.H]),
                           p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (QKX, IFz("z"), IFB)), p.st("eqid", [], "%s = %s" % (FPf("b"), FPf("b"))),
                                          p.st("ifex", [p.st("fvex", [], "%s e. _V" % CB), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % IFB)],
                                "( %s e. %s -> ( %s ` %s ) = %s )" % (QKX, D2, FPf("b"), QKX, IFB))], "( %s ` %s ) = %s" % (FPf("b"), QKX, IFB))
        M = KSB(NF, "suc b")
        rg = c4.st("syl2anc", [sF4, bN, p.st("ksbreg", [], "( ( %s e. _om /\\ b e. %s ) -> ( %s e. %s /\\ %s = b ) )" % (NF, NF, M, NF, KSB(NF, "suc %s" % M)))], "( %s e. %s /\\ %s = b )" % (M, NF, KSB(NF, "suc %s" % M)))
        mN = c4.st("simpld", [rg], "%s e. %s" % (M, NF))
        mo = c4.st("syl2anc", [mN, sF4, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (M, NF, NF, M))], "%s e. _om" % M)
        # Type
        c5 = Ctx(p, (c4.t, "-. %s" % PROP))
        ch5 = [c3.H, c4.H, c5.H]
        L5 = lambda lab, st: up(p, lab, st, ch5)
        TQ = "( q KTu %s )" % NF
        OPT = "<. (/) , %s >." % TQ
        x2 = c5.st("eqtrd", [L5(xq, "X = %s" % CV("q")), c5.st("iffalsed", [c5.get("-. %s" % PROP)], "%s = %s" % (CV("q"), OPT))], "X = %s" % OPT)
        s2 = c5.st("eqtrd", [c5.st("fveq2d", [x2], "( 2nd ` X ) = ( 2nd ` %s )" % OPT), c5.st("a1i", [p.st("op2nd", [p.st("0ex", [], "(/) e. _V"), p.st("ovex", [], "%s e. _V" % TQ)], "( 2nd ` %s ) = %s" % (OPT, TQ))], "( 2nd ` %s ) = %s" % (OPT, TQ))],
                   "( 2nd ` X ) = %s" % TQ)
        i2 = c5.st("eqtrd", [up(p, i1, "%s = ( 2nd ` X )" % I0, [c.H, c2.H, c3.H, c4.H, c5.H]), s2], "%s = %s" % (I0, TQ))
        sq = k57sq(p, c5, i2, I0, TQ, "b")
        HT = "( ( q e. _V /\\ %s e. _om ) /\\ ( b e. _om /\\ b e. %s ) )" % (NF, NF)
        ct = c5.st("syl", [c5.st("jca", [c5.st("jca", [c5.st("a1i", [p.st("vex", [], "q e. _V")], "q e. _V"), L5(f3["sF"], "%s e. _om" % NF)], "( q e. _V /\\ %s e. _om )" % NF),
                                         c5.st("jca", [up(p, bo, "b e. _om", [c4.H, c5.H]), up(p, bN, "b e. %s" % NF, [c4.H, c5.H])], "( b e. _om /\\ b e. %s )" % NF)], HT),
                           p.st("ktucmp", [], "( %s -> ( 1st ` %s ) = ( q ` %s ) )" % (HT, k57a.SQ2(TQ, "b"), M))], "( 1st ` %s ) = ( q ` %s )" % (k57a.SQ2(TQ, "b"), M))
        cmv = c5.st("eqtrd", [c5.st("fveq2d", [sq], "%s = ( 1st ` %s )" % (CB, k57a.SQ2(TQ, "b"))), ct], "%s = ( q ` %s )" % (CB, M))
        lw = c5.st("syl2anc", [L5(qf, "q : _om --> LW"), up(p, mo, "%s e. _om" % M, [c4.H, c5.H]), p.st("ffvelcdm", [], "( ( q : _om --> LW /\\ %s e. _om ) -> ( q ` %s ) e. LW )" % (M, M))], "( q ` %s ) e. LW" % M)
        cl = c5.st("eqeltrd", [cmv, lw], "%s e. LW" % CB)
        tres = c5.st("eqtrd", [c5.st("eqtrd", [up(p, fv, "( %s ` %s ) = %s" % (FPf("b"), QKX, IFB), [c4.H, c5.H]), c5.st("iftrued", [cl], "%s = %s" % (IFB, CB))], "( %s ` %s ) = %s" % (FPf("b"), QKX, CB)), cmv],
                     FPV("b"))
        # Prop
        c6 = Ctx(p, (c4.t, PROP))
        ch6 = [c3.H, c4.H, c6.H]
        L6 = lambda lab, st: up(p, lab, st, ch6)
        x0 = c6.st("eqtrd", [L6(xq, "X = %s" % CV("q")), c6.st("iftrued", [c6.get(PROP)], "%s = (/)" % CV("q"))], "X = (/)")
        s0 = c6.st("eqtrd", [c6.st("fveq2d", [x0], "( 2nd ` X ) = ( 2nd ` (/) )"), c6.st("a1i", [p.st("2nd0", [], "( 2nd ` (/) ) = (/)")], "( 2nd ` (/) ) = (/)")], "( 2nd ` X ) = (/)")
        i0 = c6.st("eqtrd", [up(p, i1, "%s = ( 2nd ` X )" % I0, [c.H, c2.H, c3.H, c4.H, c6.H]), s0], "%s = (/)" % I0)
        sq0 = k57sq(p, c6, i0, I0, "(/)", "b")
        c0v = c6.st("syl", [up(p, bo, "b e. _om", [c4.H, c6.H]), p.st("ktucmp0", [], "( b e. _om -> ( 1st ` %s ) = (/) )" % k57a.SQ2("(/)", "b"))], "( 1st ` %s ) = (/)" % k57a.SQ2("(/)", "b"))
        cm0 = c6.st("eqtrd", [c6.st("fveq2d", [sq0], "%s = ( 1st ` %s )" % (CB, k57a.SQ2("(/)", "b"))), c0v], "%s = (/)" % CB)
        cl0 = c6.st("eqeltrd", [cm0, c6.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "%s e. LW" % CB)
        r1 = c6.st("eqtrd", [c6.st("eqtrd", [up(p, fv, "( %s ` %s ) = %s" % (FPf("b"), QKX, IFB), [c4.H, c6.H]), c6.st("iftrued", [cl0], "%s = %s" % (IFB, CB))], "( %s ` %s ) = %s" % (FPf("b"), QKX, CB)), cm0],
                   "( %s ` %s ) = (/)" % (FPf("b"), QKX))
        HZ = tinst_(k57d.KSTZ_H, {"X": "q"})
        zz = apply(p, c6, "kstz", HZ, "A. j e. %s ( q ` j ) = (/)" % NF, {"%s e. KEx" % C0: L6(f3["cK"], "%s e. KEx" % C0), "%s e. _om" % NF: L6(f3["sF"], "%s e. _om" % NF),
                                                                        KPS(C0, NPk(NF)): L6(f3["kpC"], KPS(C0, NPk(NF))), "q e. %s" % XTl(C0, NPk(NF), R0, "S", "T"): L6(qj, "q e. %s" % XTl(C0, NPk(NF), R0, "S", "T"))})
        zm = rsp_at(p, c6, "j", M, NF, lambda j: "( q ` %s ) = (/)" % j, zz, up(p, mN, "%s e. %s" % (M, NF), [c4.H, c6.H]))
        pres = c6.st("eqtr4d", [r1, zm], FPV("b"))
        return p.st("pm2.61dan", [pres, tres], "( %s -> %s )" % (c4.H, FPV("b")))
    al = ral_intro(p, c3, "j", "b", NF, FPV, pj)
    body = c3.st("jca", [xq, al], "( X = %s /\\ A. j e. %s %s )" % (CV("q"), NF, FPV("j")))
    im = p.st("ex", [body], "( %s -> ( X = %s -> ( X = %s /\\ A. j e. %s %s ) ) )" % (c2.H, CV("q"), CV("q"), NF, FPV("j")))
    c.st("mpd", [el, p.st("reximdva", [im], "( %s -> ( E. q e. %s X = %s -> %s ) )" % (c.H, XQ, CV("q"), KSTFP))], KSTFP)
    p.done()


def k57sq(p, c, eqlab, I1, I2, K):
    """( H -> SQ2(I1, K) = SQ2(I2, K) ) from ( H -> I1 = I2 )"""
    MP = k57a.ST2
    e = c.st("syl2anc", [c.st("a1i", [p.st("eqid", [], "%s = %s" % (MP, MP))], "%s = %s" % (MP, MP)), eqlab,
                         p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> seqom ( %s , %s ) = seqom ( %s , %s ) )" % (MP, MP, I1, I2, MP, I1, MP, I2))],
             "seqom ( %s , %s ) = seqom ( %s , %s )" % (MP, I1, MP, I2))
    return c.st("fveq1d", [e], "%s = %s" % (k57a.SQ2(I1, K), k57a.SQ2(I2, K)))


def tinst_(t, m):
    from kasm import tinst
    return tinst(t, m)


if __name__ == "__main__":
    gen_kstfp()
    open("k57e.msrc", "w").write("\n".join(kh.L) + "\n")
