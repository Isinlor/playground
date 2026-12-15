#!/usr/bin/env python3
"""Step 4a (k17, the iota rules, fourth part): the rule telescope as a
replaced body of the one ending in ` <. (/) , (/) >. ` ( ktel0 ); both sides
of rule ` J ` agree at every valuation reached through the rule's binders
( kiola ); the left side, the right side and the type of rule ` J ` of the
recursor named ` R ` : at the tail ` R0 ` the two sides have equal values,
lying in the value of the type ( kiota ).  Writes k17d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up
from k13c import XT, CU, AW, ral_intro, rsp_at
from k16a import BD, DM, LIFT, INSL, RC, UL, exl, SPA, RS
from k16b import USp, Pp, Qq, Mm, Cs, Fs, Ks, Bs, Cp, B0, RTp, KLO, GCo, GC, HD_t
from k16c import XTl, KIl
from k15b import R0
import k16d as V
from k16d import nnacl_l, elnn_l, kps_le_n, fvmpt_at
import k17a as A
from k17a import TEL, NL, LFJ, CODt, MAJt, RECt, HREC, LBt, YBt, RBt, MOt, MINt, X3, SPM, J, fJ, NJc, klfsp_at, rtsh_at, TLOUT, KTEL_H, RLt, RHt, RYt
import k17c as C
from k17c import KIOTA_H, KIOG_H, KIOQ_H, KIOZ, KIOV, MAPq, ZI, WQ, RV, T0, sswrd, bdex_at, fd_e, us1_klo, ksb_om, KSJ

KT0 = "%s = %s" % (TEL("Y"), RC(T0, NL, "Y"))


def tel_at(p, c, Y, Yl):
    """( H -> TLOUT[Y] ) in a context containing HD_t and J e. M"""
    KH = trep(tstr(KTEL_H), "Y", Y)
    TL = trep(TLOUT, "Y", Y)
    h = c.st("jca", [c.get(tstr(HD_t)), c.st("jca", [c.get("J e. %s" % Mm), Yl], "( J e. %s /\\ %s e. KEx )" % (Mm, Y))], KH)
    lab = c.st("syl", [h, p.st("ktel", [], "( %s -> %s )" % (KH, TL))], TL)
    T1, T2, T3 = [trep(x, "Y", Y) for x in (A.TL1, A.TL2, A.TL3)]
    t1, t2, t3 = c.st("simp1d", [lab], T1), c.st("simp2d", [lab], T2), c.st("simp3d", [lab], T3)
    return dict(teq=c.st("simp1d", [t1], "%s = %s" % (TEL(Y), RC(RTp, SPM, X3(Y)))), x3K=c.st("simp2d", [t1], "%s e. KEx" % X3(Y)), kpX3=c.st("simp3d", [t1], KPS(X3(Y), fJ)),
                tK=c.st("simp1d", [t2], "%s e. KEx" % TEL(Y)), tkp=c.st("simp2d", [t2], KPS(TEL(Y), NL)), tbd=c.st("simp3d", [t2], "%s = %s" % (BD(TEL(Y), NL), Y)),
                tdm=c.st("simp1d", [t3], "A. k e. %s %s = %s" % (SPM, DM(TEL(Y), "k"), DM(RTp, "k"))), tbs=c.st("simp2d", [t3], "%s = %s" % (BD(TEL(Y), SPM), X3(Y))),
                dmX3=c.st("simp3d", [t3], "A. k e. %s %s = %s" % (fJ, DM(X3(Y), "k"), DM(LFJ, "k"))))


def gen_ktel0():
    p = P("ktel0", "The telescope of rule ` J ` ending in ` Y ` is the one ending in ` <. (/) , (/) >. ` with its body after all the rule's binders replaced by ` Y ` .")
    c = Ctx(p, KTEL_H)
    g = c.get
    sP, sM, sY, gc, jM = g("%s e. _om" % Pp), g("%s e. _om" % Mm), g("Y e. KEx"), g(GC), g("J e. %s" % Mm)
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    t0, ty = tel_at(p, c, B0, b0K), tel_at(p, c, "Y", sY)
    f = rtsh_at(p, c)
    gcj = rsp_at(p, c, "j'", "J", Mm, GCo, gc, jM)
    sF = c.st("simprd", [c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))], "%s e. _om" % fJ)
    sC = c.st("simpld", [c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))], "%s e. KEx" % Cs(J))
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), Qq)))
    lf = klfsp_at(p, c, Mm, sM, [sP, g("%s e. _om" % Qq), sC, sF, c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), Qq))])
    lo1 = c.st("simp1d", [lf], trep(A.LO1, "L", Mm))
    lK, kpL = c.st("simp1d", [lo1], "%s e. KEx" % LFJ), c.st("simp2d", [lo1], KPS(LFJ, fJ))
    spm = c.st("syl", [nnacl_l(p, c, Pp, sP, Mm, sM), p.st("peano2", [], "( ( %s +o %s ) e. _om -> %s e. _om )" % (Pp, Mm, SPM))], "%s e. _om" % SPM)
    kpT = kps_le_n(p, c, T0, SPM, NL, None, None, sswrd(p, c, SPM, spm, fJ, sF), t0["tkp"])
    kpB, _ = rw(p, c, t0["kpX3"], KPS(X3(B0), fJ), c.st("eqcomd", [t0["tbs"]], "%s = %s" % (X3(B0), BD(T0, SPM))), X3(B0), BD(T0, SPM))
    r1 = c.st("syl2anc", [c.st("3jca", [t0["tK"], spm, kpT], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (T0, SPM, KPS(T0, SPM))), c.st("3jca", [sF, kpB, sY], "( %s e. _om /\\ %s /\\ Y e. KEx )" % (fJ, KPS(BD(T0, SPM), fJ))),
                          p.st("krcrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. _om /\\ %s /\\ Y e. KEx ) ) -> %s = %s )" % (T0, SPM, KPS(T0, SPM), fJ, KPS(BD(T0, SPM), fJ), RC(T0, NL, "Y"), RC(T0, SPM, RC(BD(T0, SPM), fJ, "Y"))))],
               "%s = %s" % (RC(T0, NL, "Y"), RC(T0, SPM, RC(BD(T0, SPM), fJ, "Y"))))
    assert NL == "( %s +o %s )" % (SPM, fJ)
    r2 = c.st("fveq2d", [c.st("opeq2d", [c.st("fveq1d", [c.st("fveq2d", [t0["tbs"]], "( KRc ` %s ) = ( KRc ` %s )" % (BD(T0, SPM), X3(B0)))], "%s = %s" % (RC(BD(T0, SPM), fJ, "Y"), RC(X3(B0), fJ, "Y")))],
                                         "<. %s , %s >. = <. %s , %s >." % (SPM, RC(BD(T0, SPM), fJ, "Y"), SPM, RC(X3(B0), fJ, "Y")))], "%s = %s" % (RC(T0, SPM, RC(BD(T0, SPM), fJ, "Y")), RC(T0, SPM, RC(X3(B0), fJ, "Y"))))
    yL = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), sY], "Y e. LW")
    r3 = c.st("syl2anc", [c.st("3jca", [lK, sF, kpL], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LFJ, fJ, KPS(LFJ, fJ))), c.st("jca", [b0K, yL], "( %s e. KEx /\\ Y e. LW )" % B0),
                          p.st("krcidem", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. KEx /\\ Y e. LW ) ) -> %s = %s )" % (LFJ, fJ, KPS(LFJ, fJ), B0, RC(X3(B0), fJ, "Y"), X3("Y")))], "%s = %s" % (RC(X3(B0), fJ, "Y"), X3("Y")))
    r4 = c.st("fveq2d", [c.st("opeq2d", [r3], "<. %s , %s >. = <. %s , %s >." % (SPM, RC(X3(B0), fJ, "Y"), SPM, X3("Y")))], "%s = %s" % (RC(T0, SPM, RC(X3(B0), fJ, "Y")), RC(T0, SPM, X3("Y"))))
    r5 = c.st("fveq1d", [c.st("fveq2d", [t0["teq"]], "( KRc ` %s ) = ( KRc ` %s )" % (T0, RC(RTp, SPM, X3(B0))))], "%s = %s" % (RC(T0, SPM, X3("Y")), RC(RC(RTp, SPM, X3(B0)), SPM, X3("Y"))))
    kpRS = kps_le_n(p, c, RTp, SPM, V.NR, None, None, rt_spm_nr(p, c, sP, sM, g("%s e. _om" % Qq), spm), f["kpRT"])
    x3L = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), ty["x3K"]], "%s e. LW" % X3("Y"))
    r6 = c.st("syl2anc", [c.st("3jca", [f["rtK"], spm, kpRS], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (RTp, SPM, KPS(RTp, SPM))), c.st("jca", [t0["x3K"], x3L], "( %s e. KEx /\\ %s e. LW )" % (X3(B0), X3("Y"))),
                          p.st("krcidem", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. KEx /\\ %s e. LW ) ) -> %s = %s )" % (RTp, SPM, KPS(RTp, SPM), X3(B0), X3("Y"), RC(RC(RTp, SPM, X3(B0)), SPM, X3("Y")), RC(RTp, SPM, X3("Y"))))],
               "%s = %s" % (RC(RC(RTp, SPM, X3(B0)), SPM, X3("Y")), RC(RTp, SPM, X3("Y"))))
    ch = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [r1, r2], "%s = %s" % (RC(T0, NL, "Y"), RC(T0, SPM, RC(X3(B0), fJ, "Y")))), r4], "%s = %s" % (RC(T0, NL, "Y"), RC(T0, SPM, X3("Y")))), r5],
                                       "%s = %s" % (RC(T0, NL, "Y"), RC(RC(RTp, SPM, X3(B0)), SPM, X3("Y")))), r6], "%s = %s" % (RC(T0, NL, "Y"), RC(RTp, SPM, X3("Y"))))
    c.st("eqtr4d", [ty["teq"], ch], KT0)
    p.done()


def rt_spm_nr(p, c, sP, sM, sQ, spm):
    """( H -> SPM C_ NR )"""
    sm1 = c.st("syl", [sM, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)
    sQ1 = c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)
    nas = c.st("syl2anc", [sP, sM, p.st("nnasuc", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o suc %s ) = %s )" % (Pp, Mm, Pp, Mm, SPM))], "( %s +o suc %s ) = %s" % (Pp, Mm, SPM))
    MQ = "( %s +o suc %s )" % (Mm, Qq)
    sq_ = c.st("syl2anc", [sM, sQ1, p.st("nnsucadd2", [], "( ( %s e. _om /\\ suc %s e. _om ) -> ( suc %s +o suc %s ) = suc %s )" % (Mm, Qq, Mm, Qq, MQ))], "( suc %s +o suc %s ) = suc %s" % (Mm, Qq, MQ))
    as1 = c.st("syl3anc", [sP, sm1, sQ1, p.st("nnaass", [], "( ( %s e. _om /\\ suc %s e. _om /\\ suc %s e. _om ) -> ( ( %s +o suc %s ) +o suc %s ) = ( %s +o ( suc %s +o suc %s ) ) )" % (Pp, Mm, Qq, Pp, Mm, Qq, Pp, Mm, Qq))],
               "( ( %s +o suc %s ) +o suc %s ) = ( %s +o ( suc %s +o suc %s ) )" % (Pp, Mm, Qq, Pp, Mm, Qq))
    nrq = c.st("eqtrd", [c.st("eqtr3d", [c.st("oveq1d", [nas], "( ( %s +o suc %s ) +o suc %s ) = ( %s +o suc %s )" % (Pp, Mm, Qq, SPM, Qq)), as1], "( %s +o suc %s ) = ( %s +o ( suc %s +o suc %s ) )" % (SPM, Qq, Pp, Mm, Qq)),
                         c.st("oveq2d", [sq_], "( %s +o ( suc %s +o suc %s ) ) = %s" % (Pp, Mm, Qq, V.NR))], "( %s +o suc %s ) = %s" % (SPM, Qq, V.NR))
    return c.st("sseqtrd", [sswrd(p, c, SPM, spm, "suc %s" % Qq, sQ1), nrq], "%s C_ %s" % (SPM, V.NR))


def gen_kiola():
    p = P("kiola", "At a valuation reached through the binders of rule ` J ` , the left side's body takes the value of the right side's body, in the value of the type's body.")
    c = Ctx(p, KIOG_H)
    ex = p.st("kioz", [], "( %s -> %s )" % (c.H, KIOZ))
    kv = p.st("kioval", [], "( %s -> %s )" % (tstr(KIOQ_H), KIOV))
    QX = "%s e. %s" % (WQ, XTl(C.LA, Qq, C.G1, "S", "U"))
    MQ = "%s = %s" % (MAPq(WQ), ZI)
    a1 = p.st("anassrs", [kv], "( ( ( %s /\\ %s ) /\\ %s ) -> %s )" % (c.H, QX, MQ, KIOV))
    a2 = p.st("ex", [a1], "( ( %s /\\ %s ) -> ( %s -> %s ) )" % (c.H, QX, MQ, KIOV))
    r = p.st("rexlimdva", [a2], "( %s -> ( %s -> %s ) )" % (c.H, KIOZ, KIOV))
    c.st("mpd", [ex, r], KIOV)
    p.done()


RL_ = "( ( R KRl D ) ` J )"
RH_ = "( D KRh J )"
RY_ = "( D KRy J )"
W0 = lambda e: KIl(e, R0, "S", "U")
KIOTA = "( %s = %s /\\ %s e. %s )" % (W0(RL_), W0(RH_), W0(RL_), W0(RY_))
FB_ = lambda Y: "( g e. %s |-> %s )" % (D2, KIl(Y, "g", "S", "U"))


def gen_kiota():
    p = P("kiota", "Rule ` J ` of the recursor named ` R ` holds in the model at the tail ` R0 ` : the left side and the right side have the same value, which lies in the value of the rule's type.")
    c = Ctx(p, KIOTA_H)
    g = c.get
    sS, sU, sD, sP, sQ, sM, gc, jM, sR = [g(x) for x in ("S e. %s" % D1, "U e. %s" % D3, "D e. _V", "%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. _om" % Mm, GC, "J e. %s" % Mm, "R e. _om")]
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    jo = elnn_l(p, c, "J", jM, Mm, sM)
    gcj = rsp_at(p, c, "j'", "J", Mm, GCo, gc, jM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), Qq)))
    sK, kpC, spB = c.st("simp1d", [g2], "%s e. _om" % Ks(J)), c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), Qq))
    lf = klfsp_at(p, c, Mm, sM, [sP, sQ, sC, sF, kpC, spB])
    lo1, lo2 = c.st("simp1d", [lf], trep(A.LO1, "L", Mm)), c.st("simp2d", [lf], trep(A.LO2, "L", Mm))
    blK = c.st("simp3d", [lo1], "%s e. KEx" % CODt)
    IT2 = lambda o: trep(A.IT2L(o), "L", Mm)
    sp2 = c.st("simprd", [lo2], "A. o e. %s %s" % (Qq, IT2("o")))
    spaC = ral_intro(p, c, "o", "c", Qq, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (CODt, o),
                     lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", "c", Qq, IT2, up(p, sp2, "A. o e. %s %s" % (Qq, IT2("o")), [c.H, c2.H]), c2.get("c e. %s" % Qq))], "( 1st ` ( %s KSp c ) ) = 3o" % CODt))
    # the bodies are expressions
    usK = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    cjK = c.st("syl2anc", [sK, usK, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Ks(J), USp, KLO, A.CJt))], "%s e. KEx" % A.CJt)
    K2 = "suc ( %s +o %s )" % (fJ, Mm)
    k2o = c.st("syl", [nnacl_l(p, c, fJ, sF, Mm, sM), p.st("peano2", [], "( ( %s +o %s ) e. _om -> %s e. _om )" % (fJ, Mm, K2))], "%s e. _om" % K2)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KB = lambda h, cc, s_: "( ( KBa ` <. %s , %s >. ) ` %s )" % (h, cc, s_)
    kbe = lambda hl, h, cl, cc, sl, s_: c.st("syl3anc", [hl, cl, sl, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (h, cc, s_, KB(h, cc, s_)))], "%s e. KEx" % KB(h, cc, s_))
    in1 = kbe(cjK, A.CJt, sP, Pp, k2o, K2)
    majK = kbe(in1, KB(A.CJt, Pp, K2), sF, fJ, z0, "(/)")
    assert KB(KB(A.CJt, Pp, K2), fJ, "(/)") == MAJt
    recK = c.st("syl2anc", [sR, c.st("a1i", [us1_klo(p)], "%s e. %s" % (A.US1, KLO)), p.st("kexco", [], "( ( R e. _om /\\ %s e. %s ) -> %s e. KEx )" % (A.US1, KLO, RECt("R")))], "%s e. KEx" % RECt("R"))
    spm = c.st("syl", [nnacl_l(p, c, Pp, sP, Mm, sM), p.st("peano2", [], "( ( %s +o %s ) e. _om -> %s e. _om )" % (Pp, Mm, SPM))], "%s e. _om" % SPM)
    hrK = kbe(recK, RECt("R"), spm, SPM, sF, fJ)
    assert KB(RECt("R"), SPM, fJ) == HREC("R")
    SRU = "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)
    sru = c.st("3jca", [sS, r0, sU], SRU)

    ARG0 = "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (CODt, W0("( %s KAg w )" % CODt))

    def rsK(H_, Hl):
        KR = "( %s e. KEx /\\ %s = %s )" % (RS(CODt, Qq, H_), W0(RS(CODt, Qq, H_)), AW(W0(H_), Qq, ARG0))
        lab = c.st("syl2anc", [c.st("jca", [sru, Hl], "( %s /\\ %s e. KEx )" % (SRU, H_)), c.st("3jca", [blK, sQ, spaC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CODt, Qq, SPA(CODt, Qq))),
                               p.st("kirs", [], "( ( ( %s /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (SRU, H_, CODt, Qq, SPA(CODt, Qq), KR))], KR)
        return c.st("simpld", [lab], "%s e. KEx" % RS(CODt, Qq, H_))
    BIN = lambda a_, b_: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)

    def app_K(a_, al, b_, bl):
        return c.st("simp1d", [c.st("syl2anc", [al, bl, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (a_, b_, BIN(a_, b_)))], BIN(a_, b_))], "<. 3o , <. %s , %s >. >. e. KEx" % (a_, b_))
    lbK = app_K(RS(CODt, Qq, HREC("R")), rsK(HREC("R"), hrK), MAJt, majK)
    FM = "( %s +o %s )" % (fJ, Mm)
    moK = c.st("syl", [nnacl_l(p, c, fJ, sF, Mm, sM), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (FM, MOt))], "%s e. KEx" % MOt)
    ybK = app_K(RS(CODt, Qq, MOt), rsK(MOt, moK), MAJt, majK)
    ks = ksb_om(p, c, jM, sM, jo)
    FK = "( %s +o %s )" % (fJ, KSJ)
    miK = c.st("syl", [nnacl_l(p, c, fJ, sF, KSJ, c.st("simpld", [ks], "%s e. _om" % KSJ)), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (FK, MINt))], "%s e. KEx" % MINt)
    rbK = kbe(miK, MINt, sF, fJ, z0, "(/)")
    assert KB(MINt, fJ, "(/)") == RBt and LBt("R") == "<. 3o , <. %s , %s >. >." % (RS(CODt, Qq, HREC("R")), MAJt) and YBt == "<. 3o , <. %s , %s >. >." % (RS(CODt, Qq, MOt), MAJt)
    # telescopes
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    t0 = tel_at(p, c, B0, b0K)
    TL = {}
    for Y_, Yl in ((LBt("R"), lbK), (RBt, rbK), (YBt, ybK)):
        tt = tel_at(p, c, Y_, Yl)
        KH = trep(tstr(KTEL_H), "Y", Y_)
        h = c.st("jca", [g(tstr(HD_t)), c.st("jca", [jM, Yl], "( J e. %s /\\ %s e. KEx )" % (Mm, Y_))], KH)
        tt["t0"] = c.st("syl", [h, p.st("ktel0", [], "( %s -> %s )" % (KH, trep(KT0, "Y", Y_)))], trep(KT0, "Y", Y_))
        TL[Y_] = tt
    nl = nnacl_l(p, c, SPM, spm, fJ, sF)
    # the values through kipl
    PLB = lambda e, r: "( %s -> %s = %s )" % (KPS(e, NL), KIl("( ( KPl ` %s ) ` %s )" % (e, NL), r, "S", "U"), V.CUl(e, NL, "( g e. %s |-> %s )" % (D2, KIl(BD(e, NL), "g", "S", "U")), r, "S", "U"))
    PCTX = "( S e. %s /\\ U e. %s )" % (D1, D3)
    pctx = c.st("jca", [sS, sU], PCTX)

    def val(Y_, Yl):
        e = TEL(Y_)
        k1 = V.ral2_inst(p, c, "kipl", NL, nl, PCTX, pctx, "KEx", D2, PLB, e, TL[Y_]["tK"], R0, r0)
        F0 = "( g e. %s |-> %s )" % (D2, KIl(BD(e, NL), "g", "S", "U"))
        k2 = c.st("mpd", [TL[Y_]["tkp"], k1], "%s = %s" % (W0("( ( KPl ` %s ) ` %s )" % (e, NL)), V.CUl(e, NL, F0, R0, "S", "U")))
        k3, k3t = rw(p, c, k2, "%s = %s" % (W0("( ( KPl ` %s ) ` %s )" % (e, NL)), V.CUl(e, NL, F0, R0, "S", "U")), TL[Y_]["tbd"], BD(e, NL), Y_)
        cg = c.st("syl", [TL[Y_]["t0"], p.st("!cong", [], "( %s = %s -> %s = %s )" % (e, RC(T0, NL, Y_), V.CUl(e, NL, FB_(Y_), R0, "S", "U"), V.CUl(RC(T0, NL, Y_), NL, FB_(Y_), R0, "S", "U")))],
                  "%s = %s" % (V.CUl(e, NL, FB_(Y_), R0, "S", "U"), V.CUl(RC(T0, NL, Y_), NL, FB_(Y_), R0, "S", "U")))
        assert k3t == "%s = %s" % (W0("( ( KPl ` %s ) ` %s )" % (e, NL)), V.CUl(e, NL, FB_(Y_), R0, "S", "U"))
        return c.st("eqtrd", [k3, cg], "%s = %s" % (W0("( ( KPl ` %s ) ` %s )" % (e, NL)), V.CUl(RC(T0, NL, Y_), NL, FB_(Y_), R0, "S", "U"))), k3
    vL, _ = val(LBt("R"), lbK)
    vR, vR0 = val(RBt, rbK)

    def fdY(Y_, Yl):
        return fd_e(p, c, FB_(Y_), "g", KIl(Y_, "g", "S", "U"), lambda cz, ze, vv: cz.st("syl2anc", [up(p, Yl, "%s e. KEx" % Y_, [c.H, cz.H]), cz.st("3jca", [up(p, sS, "S e. %s" % D1, [c.H, cz.H]), cz.get("%s e. %s" % (ze, D2)), up(p, sU, "U e. %s" % D3, [c.H, cz.H])], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, ze, D2, D3)),
                                                                                                           p.st("kilw", [], "( ( %s e. KEx /\\ ( S e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s e. LW )" % (Y_, D1, ze, D2, D3, vv))], "%s e. LW" % vv))
    fL, fR = fdY(LBt("R"), lbK), fdY(RBt, rbK)
    XT0 = XTl(T0, NL, R0, "S", "U")
    KCU = lambda Y_, Z_, G_, H_, ag: "( ( ( ( S e. %s /\\ U e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s /\\ %s ) ) -> %s = %s )" % (
        D1, D3, G_, FD, H_, FD, Y_, Z_, T0, NL, KPS(T0, NL), R0, D2, ag, V.CUl(RC(T0, NL, Y_), NL, G_, R0, "S", "U"), V.CUl(RC(T0, NL, Z_), NL, H_, R0, "S", "U"))
    kio = p.st("kiola", [], "( %s -> %s )" % (tstr(KIOG_H), KIOV))
    KV1 = "%s = %s" % (KIl(LBt("R"), RV, "S", "U"), KIl(RBt, RV, "S", "U"))
    KV2 = "%s e. %s" % (KIl(LBt("R"), RV, "S", "U"), KIl(YBt, RV, "S", "U"))
    vex_ = lambda Y_, x: p.st("fvex", [], "%s e. _V" % KIl(Y_, x, "S", "U"))

    def rdl(c2):
        ch = [c.H, c2.H]
        sh = V.xtshr_g(p, c2, T0, up(p, t0["tK"], "%s e. KEx" % T0, ch), NL, up(p, nl, "%s e. _om" % NL, ch), up(p, t0["tkp"], KPS(T0, NL), ch), R0, up(p, r0, "%s e. %s" % (R0, D2), ch), RV, c2.get("%s e. %s" % (RV, XT0)),
                       "S", up(p, sS, "S e. %s" % D1, ch), "U", up(p, sU, "U e. %s" % D3, ch))
        return c2.st("simpld", [sh], "%s e. %s" % (RV, D2))

    def fv_at(c2, Y_, rD):
        return fvmpt_at(p, c2, "g", FB_(Y_), lambda x: KIl(Y_, x, "S", "U"), RV, rD, vex_(Y_, RV), dom=D2)

    def pag(c2):
        assert c2.H == tstr(KIOG_H)
        rD = rdl(c2)
        v1 = c2.st("simpld", [kio], KV1)
        return c2.st("eqtr4d", [c2.st("eqtrd", [fv_at(c2, LBt("R"), rD), v1], "( %s ` %s ) = %s" % (FB_(LBt("R")), RV, KIl(RBt, RV, "S", "U"))), fv_at(c2, RBt, rD)],
                       "( %s ` %s ) = ( %s ` %s )" % (FB_(LBt("R")), RV, FB_(RBt), RV))
    agLR = ral_intro(p, c, "q", RV, XT0, lambda q: "( %s ` %s ) = ( %s ` %s )" % (FB_(LBt("R")), q, FB_(RBt), q), pag)
    AG = lambda G_, H_: "A. q e. %s ( %s ` q ) = ( %s ` q )" % (XT0, G_, H_)
    hcu = lambda Y_, Yl, Z_, Zl, G_, Gl, H_, Hl, agl: c.st("jca", [c.st("3jca", [pctx, c.st("jca", [Gl, Hl], "( %s e. %s /\\ %s e. %s )" % (G_, FD, H_, FD)), c.st("jca", [Yl, Zl], "( %s e. KEx /\\ %s e. KEx )" % (Y_, Z_))],
                                                                             "( ( S e. %s /\\ U e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (D1, D3, G_, FD, H_, FD, Y_, Z_)),
                                                                      c.st("3jca", [c.st("3jca", [t0["tK"], nl, t0["tkp"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (T0, NL, KPS(T0, NL))), r0, agl], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s /\\ %s )" % (T0, NL, KPS(T0, NL), R0, D2, AG(G_, H_)))],
                                                           KCU(Y_, Z_, G_, H_, AG(G_, H_)).split(" -> ", 1)[0][2:])
    cu1 = c.st("syl", [hcu(LBt("R"), lbK, RBt, rbK, FB_(LBt("R")), fL, FB_(RBt), fR, agLR), p.st("kcurc", [], KCU(LBt("R"), RBt, FB_(LBt("R")), FB_(RBt), AG(FB_(LBt("R")), FB_(RBt))))],
               "%s = %s" % (V.CUl(RC(T0, NL, LBt("R")), NL, FB_(LBt("R")), R0, "S", "U"), V.CUl(RC(T0, NL, RBt), NL, FB_(RBt), R0, "S", "U")))
    eqLR = c.st("eqtr4d", [c.st("eqtrd", [vL, cu1], "%s = %s" % (W0(RLt("R")), V.CUl(RC(T0, NL, RBt), NL, FB_(RBt), R0, "S", "U"))), vR], "%s = %s" % (W0(RLt("R")), W0(RHt)))
    # the typing: the right side's value lies in the type's value
    FR_ = FB_(RBt)
    agRR = ral_intro(p, c, "q", RV, XT0, lambda q: "( %s ` %s ) = ( %s ` %s )" % (FR_, q, FR_, q), lambda c2: c2.st("a1i", [p.st("eqid", [], "( %s ` %s ) = ( %s ` %s )" % (FR_, RV, FR_, RV))], "( %s ` %s ) = ( %s ` %s )" % (FR_, RV, FR_, RV)))
    cu2 = c.st("syl", [hcu(RBt, rbK, YBt, ybK, FR_, fR, FR_, fR, agRR), p.st("kcurc", [], KCU(RBt, YBt, FR_, FR_, AG(FR_, FR_)))],
               "%s = %s" % (V.CUl(RC(T0, NL, RBt), NL, FR_, R0, "S", "U"), V.CUl(RC(T0, NL, YBt), NL, FR_, R0, "S", "U")))
    EY = TEL(YBt)
    cu3 = c.st("syl", [c.st("eqcomd", [TL[YBt]["t0"]], "%s = %s" % (RC(T0, NL, YBt), EY)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (RC(T0, NL, YBt), EY, V.CUl(RC(T0, NL, YBt), NL, FR_, R0, "S", "U"), V.CUl(EY, NL, FR_, R0, "S", "U")))],
               "%s = %s" % (V.CUl(RC(T0, NL, YBt), NL, FR_, R0, "S", "U"), V.CUl(EY, NL, FR_, R0, "S", "U")))

    def pin(c2):
        assert c2.H == tstr(KIOG_H)
        rD = rdl(c2)
        v1, v2 = c2.st("simpld", [kio], KV1), c2.st("simprd", [kio], KV2)
        e = c2.st("eqtr4d", [fv_at(c2, RBt, rD), v1], "( %s ` %s ) = %s" % (FR_, RV, KIl(LBt("R"), RV, "S", "U")))
        return c2.st("eqeltrd", [e, v2], "( %s ` %s ) e. %s" % (FR_, RV, KIl(YBt, RV, "S", "U")))
    INB = lambda e_: lambda q: "( %s ` %s ) e. %s" % (FR_, q, KIl(e_, q, "S", "U"))
    al0 = ral_intro(p, c, "q", RV, XT0, INB(YBt), pin)
    ALQ = lambda X_, e_: "A. q e. %s %s" % (X_, INB(e_)("q"))
    al1, _ = rw(p, c, al0, ALQ(XT0, YBt), c.st("eqcomd", [TL[YBt]["tbd"]], "%s = %s" % (YBt, BD(EY, NL))), YBt, BD(EY, NL))
    KDE = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (RC(T0, NL, YBt), KPS(RC(T0, NL, YBt), NL), NL, DM(RC(T0, NL, YBt), "k"), DM(T0, "k"), BD(RC(T0, NL, YBt), NL), YBt)
    kde = c.st("syl2anc", [c.st("3jca", [t0["tK"], nl, t0["tkp"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (T0, NL, KPS(T0, NL))), ybK,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (T0, NL, KPS(T0, NL), YBt, KDE))], KDE)
    dmR = c.st("simpld", [c.st("simp3d", [kde], "( A. k e. %s %s = %s /\\ %s = %s )" % (NL, DM(RC(T0, NL, YBt), "k"), DM(T0, "k"), BD(RC(T0, NL, YBt), NL), YBt))], "A. k e. %s %s = %s" % (NL, DM(RC(T0, NL, YBt), "k"), DM(T0, "k")))
    dmY, _ = rw(p, c, dmR, "A. k e. %s %s = %s" % (NL, DM(RC(T0, NL, YBt), "k"), DM(T0, "k")), c.st("eqcomd", [TL[YBt]["t0"]], "%s = %s" % (RC(T0, NL, YBt), EY)), RC(T0, NL, YBt), EY)
    xq = V.kxtdm_inst(p, c, EY, TL[YBt]["tK"], T0, t0["tK"], NL, nl, TL[YBt]["tkp"], t0["tkp"], dmY, R0, r0)
    al2, _ = rw(p, c, al1, ALQ(XT0, BD(EY, NL)), c.st("eqcomd", [xq], "%s = %s" % (XT0, XTl(EY, NL, R0, "S", "U"))), XT0, XTl(EY, NL, R0, "S", "U"))
    TYB = lambda e_, r_: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> %s e. %s )" % (KPS(e_, NL), XTl(e_, NL, r_, "S", "U"), FR_, KIl(BD(e_, NL), "q", "S", "U"), V.CUl(e_, NL, FR_, r_, "S", "U"), KIl(e_, r_, "S", "U"))
    TCTX = "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FR_, FD)
    ty0 = V.ral2_inst(p, c, "kcutyp", NL, nl, TCTX, c.st("jca", [pctx, fR], TCTX), "KEx", D2, TYB, EY, TL[YBt]["tK"], R0, r0)
    ty1 = c.st("mpd", [c.st("jca", [TL[YBt]["tkp"], al2], "( %s /\\ A. q e. %s ( %s ` q ) e. %s )" % (KPS(EY, NL), XTl(EY, NL, R0, "S", "U"), FR_, KIl(BD(EY, NL), "q", "S", "U"))), ty0],
               "%s e. %s" % (V.CUl(EY, NL, FR_, R0, "S", "U"), W0(EY)))
    assert RYt == EY
    vH = c.st("eqtrd", [c.st("eqtrd", [vR, cu2], "%s = %s" % (W0(RHt), V.CUl(RC(T0, NL, YBt), NL, FR_, R0, "S", "U"))), cu3], "%s = %s" % (W0(RHt), V.CUl(EY, NL, FR_, R0, "S", "U")))
    inY = c.st("eqeltrd", [c.st("eqtrd", [eqLR, vH], "%s = %s" % (W0(RLt("R")), V.CUl(EY, NL, FR_, R0, "S", "U"))), ty1], "%s e. %s" % (W0(RLt("R")), W0(RYt)))
    # the definitions
    rV = c.st("elexd", [sR], "R e. _V")
    lv = c.st("syl3anc", [rV, sD, jo, p.st("krlval", [], "( ( R e. _V /\\ D e. _V /\\ J e. _om ) -> %s = %s )" % (RL_, RLt("R")))], "%s = %s" % (RL_, RLt("R")))
    hv = c.st("syl2anc", [sD, jo, p.st("krhval", [], "( ( D e. _V /\\ J e. _om ) -> %s = %s )" % (RH_, RHt))], "%s = %s" % (RH_, RHt))
    yv = c.st("syl2anc", [sD, jo, p.st("kryval", [], "( ( D e. _V /\\ J e. _om ) -> %s = %s )" % (RY_, RYt))], "%s = %s" % (RY_, RYt))
    w = lambda lab, a_, b_: c.st("fveq1d", [c.st("fveq2d", [lab], "( KI ` %s ) = ( KI ` %s )" % (a_, b_))], "%s = %s" % (W0(a_), W0(b_)))
    wl, wh, wy = w(lv, RL_, RLt("R")), w(hv, RH_, RHt), w(yv, RY_, RYt)
    f1 = c.st("eqtr4d", [c.st("eqtrd", [wl, eqLR], "%s = %s" % (W0(RL_), W0(RHt))), wh], "%s = %s" % (W0(RL_), W0(RH_)))
    f2 = c.st("eleqtrrd", [c.st("eqeltrd", [wl, inY], "%s e. %s" % (W0(RL_), W0(RYt))), wy], "%s e. %s" % (W0(RL_), W0(RY_)))
    c.st("jca", [f1, f2], KIOTA)
    p.done()


if __name__ == "__main__":
    gen_ktel0()
    gen_kiola()
    gen_kiota()
    open("k17d.msrc", "w").write("\n".join(kh.L) + "\n")
