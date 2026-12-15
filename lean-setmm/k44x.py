#!/usr/bin/env python3
"""Step 4c, M5 (k44, twenty-fourth part): rule ` J ` of a mutual block
holds at the tail ` R0 ` (k30x's ` ktelg0 ` , ` kiotr ` for a mutual
block).  ` kmtelg0 ` : the rule telescope ending in ` Y ` is the one
ending in ` <. (/) , (/) >. ` with its body replaced by ` Y ` ( k17d's
` ktel0 ` with ` kmtel ` at the maps ` MTF ` , ` MNRF ` ); ` kmiotr ` : both
sides of rule ` J ` of the recursors named ` R ` have the same value at
` R0 ` , which lies in the value of the rule's type ( k17d's ` kiota ` with
` kmrlval ` , ` kmrhval ` , ` kmryval ` , ` kmxrex ` , and at each valuation
` r' ` of the rule's binders ` kmiov ` , whose per-former facts come from
` kmalle ` at the parameters, motives and minor premises of ` r' ` ).
Writes k44x.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, FD, KPS, rw, up
from k13c import AW, ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, RC, RS, SPA
from k16c import XTl, KIl
from k16d import kps_le_n, fvmpt_at, xtshr_g, kxtdm_inst, CUl, elnn_l
from k17c import fd_e
from k30e import us1_klo, RECt, US1
from k41h import Pp, NF, Mm, Cs, Ks, B0
from k41f import NRm, KMRTGSH_H, KMRTGSH_C, R1
import k43b
import k44a
import k44b
import k44f
import k44i
import k44s
import k44t
import k44u
import k44v
import k44w
from k43b import GC, GCo
from k44b import kmlfsp_at, LO1, NFM, SPM, NL, LFJ, OJ, QJ, NJc, J, fJ
from k44v import pick
from karith import Arith

grp = k44s.grp
TB = k44f.TB
Bs = k43b.Bs
USp, KLO = k44b.USp, k44b.KLO
RT = k44f.RTG2
NR = TB(NRm)
T0 = k44f.T0R
TELm = lambda Y: tinst(TB(k44b.TEL("Y@")), {"Y@": Y})
X3 = lambda Y: k44b.X3(Y)
assert T0 == TELm(B0)
KTELm_H = TB(k44b.KMTEL_H)
TL1m, TL2m, TL3m = [TB(x) for x in (k44b.TL1, k44b.TL2, k44b.TL3)]
TLOUTm = "( %s /\\ %s /\\ %s )" % (TL1m, TL2m, TL3m)
KT0m = "%s = %s" % (TELm("Y"), RC(T0, NL, "Y"))
assert "Y" not in tstr(TB(KMRTGSH_H)).split()


def tel_atm(p, c, Y, Yl):
    """the facts of kmtel at Y ( at the maps MTF , MNRF ) in a context containing KTELm_H's leaves but Y e. KEx"""
    lab = kasm.apply(p, c, "kmtel", tinst(KTELm_H, {"Y": Y}), tsub(TLOUTm, {"Y": Y}), {"%s e. KEx" % Y: Yl})
    T1, T2, T3 = [tsub(x, {"Y": Y}) for x in (TL1m, TL2m, TL3m)]
    t1, t2, t3 = c.st("simp1d", [lab], T1), c.st("simp2d", [lab], T2), c.st("simp3d", [lab], T3)
    return dict(teq=c.st("simp1d", [t1], "%s = %s" % (TELm(Y), RC(RT, SPM, X3(Y)))), x3K=c.st("simp2d", [t1], "%s e. KEx" % X3(Y)), kpX3=c.st("simp3d", [t1], KPS(X3(Y), fJ)),
                tK=c.st("simp1d", [t2], "%s e. KEx" % TELm(Y)), tkp=c.st("simp2d", [t2], KPS(TELm(Y), NL)), tbd=c.st("simp3d", [t2], "%s = %s" % (BD(TELm(Y), NL), Y)),
                tdm=c.st("simp1d", [t3], "A. k e. %s %s = %s" % (SPM, DM(TELm(Y), "k"), DM(RT, "k"))), tbs=c.st("simp2d", [t3], "%s = %s" % (BD(TELm(Y), SPM), X3(Y))),
                dmX3=c.st("simp3d", [t3], "A. k e. %s %s = %s" % (fJ, DM(X3(Y), "k"), DM(LFJ, "k"))))


def rtg_atm(p, c):
    kr = kasm.apply(p, c, "kmrtgsh", TB(KMRTGSH_H), TB(KMRTGSH_C), {})
    r1 = c.st("simp1d", [kr], TB(R1))
    return dict(rtK=c.st("simpld", [r1], "%s e. KEx" % RT), kpRT=c.st("simprd", [r1], KPS(RT, NR)))


def gen_kmtelg0():
    p = P("kmtelg0", "The telescope of rule ` J ` of a mutual block ending in ` Y ` is the one ending in ` <. (/) , (/) >. ` with its body after all the rule's binders replaced by ` Y ` .")
    c = Ctx(p, KTELm_H)
    g = c.get
    sP, sM, sN, sQ, sY, gc, jM = g("%s e. _om" % Pp), g("%s e. _om" % Mm), g("%s e. _om" % NF), g("%s e. _om" % QJ), g("Y e. KEx"), g(GC), g("J e. %s" % Mm)
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    t0, ty = tel_atm(p, c, B0, b0K), tel_atm(p, c, "Y", sY)
    f = rtg_atm(p, c)
    gcj = rsp_at(p, c, "j'", "J", Mm, GCo, gc, jM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), QJ)))
    A = Arith(p, c, {Pp: sP, NF: sN, Mm: sM, QJ: sQ, fJ: sF})
    lf = kmlfsp_at(p, c, NFM, A.mem(NFM), [sP, sQ, sC, sF, c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), QJ))])
    lo1 = c.st("simp1d", [lf], tinst(LO1, {"L": NFM}))
    lK, kpL = c.st("simp1d", [lo1], "%s e. KEx" % LFJ), c.st("simp2d", [lo1], KPS(LFJ, fJ))
    spm = A.mem(SPM)
    kpT = kps_le_n(p, c, T0, SPM, NL, None, None, A.le(SPM, NL), t0["tkp"])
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
    r5 = c.st("fveq1d", [c.st("fveq2d", [t0["teq"]], "( KRc ` %s ) = ( KRc ` %s )" % (T0, RC(RT, SPM, X3(B0))))], "%s = %s" % (RC(T0, SPM, X3("Y")), RC(RC(RT, SPM, X3(B0)), SPM, X3("Y"))))
    kpRS = kps_le_n(p, c, RT, SPM, NR, None, None, A.le(SPM, NR), f["kpRT"])
    x3L = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), ty["x3K"]], "%s e. LW" % X3("Y"))
    r6 = c.st("syl2anc", [c.st("3jca", [f["rtK"], spm, kpRS], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (RT, SPM, KPS(RT, SPM))), c.st("jca", [t0["x3K"], x3L], "( %s e. KEx /\\ %s e. LW )" % (X3(B0), X3("Y"))),
                          p.st("krcidem", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( %s e. KEx /\\ %s e. LW ) ) -> %s = %s )" % (RT, SPM, KPS(RT, SPM), X3(B0), X3("Y"), RC(RC(RT, SPM, X3(B0)), SPM, X3("Y")), RC(RT, SPM, X3("Y"))))],
               "%s = %s" % (RC(RC(RT, SPM, X3(B0)), SPM, X3("Y")), RC(RT, SPM, X3("Y"))))
    ch = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [r1, r2], "%s = %s" % (RC(T0, NL, "Y"), RC(T0, SPM, RC(X3(B0), fJ, "Y")))), r4], "%s = %s" % (RC(T0, NL, "Y"), RC(T0, SPM, X3("Y")))), r5],
                                       "%s = %s" % (RC(T0, NL, "Y"), RC(RC(RT, SPM, X3(B0)), SPM, X3("Y")))), r6], "%s = %s" % (RC(T0, NL, "Y"), RC(RT, SPM, X3("Y"))))
    c.st("eqtr4d", [ty["teq"], ch], KT0m)
    p.done()


# ------------------------------------------------------------------ kmiotr
RO = "( R ` %s )" % OJ
CODm = k44t.CODt
MAJm = k44t.MAJt
MOm = k44t.MOm
LBr, YBr, XRm = k44t.LBr, k44t.YBr, k44i.XRm
RL_ = "( ( R KMrl D ) ` J )"
RH_ = "( ( R KMrh D ) ` J )"
RY_ = "( D KMry J )"
W0 = lambda e: KIl(e, R0, "s", "U")
KIOTR = "( %s = %s /\\ %s e. %s )" % (W0(RL_), W0(RH_), W0(RL_), W0(RY_))
FB_ = lambda Y: "( g e. %s |-> %s )" % (D2, KIl(Y, "g", "s", "U"))
KIOTR_L = k44w.KIOT_L + ["R e. _V"]
KIOTR_H = grp(KIOTR_L)
TOKR = set(tstr(KIOTR_H).split())
RV = "r'"
G1 = k44f.G1
KIOVr = tinst(k44u.KIOV, {"W": RV})
ALLEc = k44u.ALLEc
assert ALLEc == tinst(k44s.ALLE, {"H": G1})
HRECm = "( ( KBa ` <. %s , %s >. ) ` %s )" % (RECt(RO), SPM, fJ)
assert LBr == "<. 3o , <. %s , %s >. >." % (RS(CODm, QJ, HRECm), MAJm) and YBr == "<. 3o , <. %s , %s >. >." % (RS(CODm, QJ, MOm), MAJm)
RLm, RHm, RYm = k44a.RLm, k44a.RHm, k44a.RYm
assert RLm == "( ( KPl ` %s ) ` %s )" % (TELm(LBr), NL) and RHm == "( ( KPl ` %s ) ` %s )" % (TELm(XRm), NL) and RYm == TELm(YBr)
assert RV not in TOKR
assert tinst(k44v.HXe(OJ), {"H": G1}) == "%s e. %s" % (G1, XTl(RT, SPM, R0, "s", "U"))


def ral2_inst2(p, c, lem, N, Nl, ctx, ctxl, A1, A2, body, a, al, b, bl, hyps=()):
    """k16d's ral2_inst with bound variables absent from a and b"""
    toks = set(a.split()) | set(b.split()) | set(body("e", "r").split()) | set(ctx.split())
    ev, rv = pick(toks, 2)
    k = p.st(lem, list(hyps), "( %s e. _om -> ( %s -> A. %s e. %s A. %s e. %s %s ) )" % (N, ctx, ev, A1, rv, A2, body(ev, rv)))
    k1 = c.st("sylc", [Nl, ctxl, k], "A. %s e. %s A. %s e. %s %s" % (ev, A1, rv, A2, body(ev, rv)))
    return c.st("sylc", [c.st("jca", [al, bl], "( %s e. %s /\\ %s e. %s )" % (a, A1, b, A2)), k1,
                         p.st("rspc2v", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (ev, a, body(ev, rv), body(a, rv))), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (rv, b, body(a, rv), body(a, b)))],
                              "( ( %s e. %s /\\ %s e. %s ) -> ( A. %s e. %s A. %s e. %s %s -> %s ) )" % (a, A1, b, A2, ev, A1, rv, A2, body(ev, rv), body(a, b)))], body(a, b))


def gen_kmiotr():
    p = P("kmiotr", "Rule ` J ` of a mutual block with the recursors named ` R ` holds in the model at the tail ` R0 ` : the left side and the right side have the same value, "
          "which lies in the value of the rule's type.")
    c = Ctx(p, KIOTR_H)
    g = c.get
    sS, sU, sD, sP, sQ, sM, sN, gc, jM, sR = [g(x) for x in ("s e. %s" % D1, "U e. %s" % D3, "D e. _V", "%s e. _om" % Pp, "%s e. _om" % QJ, "%s e. _om" % Mm, "%s e. _om" % NF, GC, "J e. %s" % Mm, "%s e. _om" % RO)]
    KSB = k44t.KSB
    sKS = g("%s e. _om" % KSB)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    jo = elnn_l(p, c, "J", jM, Mm, sM)
    gcj = rsp_at(p, c, "j'", "J", Mm, GCo, gc, jM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), QJ)))
    sK, kpC, spB = c.st("simp1d", [g2], "%s e. _om" % Ks(J)), c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), QJ))
    A = Arith(p, c, {Pp: sP, QJ: sQ, Mm: sM, NF: sN, fJ: sF, KSB: sKS})
    lf = kmlfsp_at(p, c, NFM, A.mem(NFM), [sP, sQ, sC, sF, kpC, spB])
    lo1, lo2 = c.st("simp1d", [lf], tinst(LO1, {"L": NFM})), c.st("simp2d", [lf], tinst(k44t.LO2m, {"L": NFM}))
    blK = c.st("simp3d", [lo1], "%s e. KEx" % CODm)
    IT2 = lambda o: tinst(k44t.IT2Lm(o), {"L": NFM})
    sp2 = c.st("simprd", [lo2], "A. o e. %s %s" % (QJ, IT2("o")))
    cv = pick(TOKR)[0]
    spaC = ral_intro(p, c, "o", cv, QJ, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (CODm, o),
                     lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", cv, QJ, IT2, up(p, sp2, "A. o e. %s %s" % (QJ, IT2("o")), [c.H, c2.H]), c2.get("%s e. %s" % (cv, QJ)))], "( 1st ` ( %s KSp %s ) ) = 3o" % (CODm, cv)))
    # the bodies are expressions
    usK = c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    CJm = k44t.CJm
    cjK = c.st("syl2anc", [sK, usK, p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (Ks(J), USp, KLO, CJm))], "%s e. KEx" % CJm)
    K2 = "( ( %s +o %s ) +o %s )" % (fJ, Mm, NF)
    k2o = A.mem(K2)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KB = lambda h, cc, s_: "( ( KBa ` <. %s , %s >. ) ` %s )" % (h, cc, s_)
    kbe = lambda hl, h, cl, cc, sl, s_: c.st("syl3anc", [hl, cl, sl, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (h, cc, s_, KB(h, cc, s_)))], "%s e. KEx" % KB(h, cc, s_))
    in1 = kbe(cjK, CJm, sP, Pp, k2o, K2)
    majK = kbe(in1, KB(CJm, Pp, K2), sF, fJ, z0, "(/)")
    assert KB(KB(CJm, Pp, K2), fJ, "(/)") == MAJm
    recK = c.st("syl2anc", [sR, c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (RO, US1, KLO, RECt(RO)))], "%s e. KEx" % RECt(RO))
    spm = A.mem(SPM)
    hrK = kbe(recK, RECt(RO), spm, SPM, sF, fJ)
    SRU = "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)
    sru = c.st("3jca", [sS, r0, sU], SRU)
    ARG0 = "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (CODm, W0("( %s KAg w )" % CODm))

    def rsK(H_, Hl):
        KR = "( %s e. KEx /\\ %s = %s )" % (RS(CODm, QJ, H_), W0(RS(CODm, QJ, H_)), AW(W0(H_), QJ, ARG0))
        lab = c.st("syl2anc", [c.st("jca", [sru, Hl], "( %s /\\ %s e. KEx )" % (SRU, H_)), c.st("3jca", [blK, sQ, spaC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CODm, QJ, SPA(CODm, QJ))),
                               p.st("kirs", [], "( ( ( %s /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (SRU, H_, CODm, QJ, SPA(CODm, QJ), KR))], KR)
        return c.st("simpld", [lab], "%s e. KEx" % RS(CODm, QJ, H_))
    BIN = lambda a_, b_: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)

    def app_K(a_, al, b_, bl):
        return c.st("simp1d", [c.st("syl2anc", [al, bl, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (a_, b_, BIN(a_, b_)))], BIN(a_, b_))], "<. 3o , <. %s , %s >. >. e. KEx" % (a_, b_))
    lbK = app_K(RS(CODm, QJ, HRECm), rsK(HRECm, hrK), MAJm, majK)
    FM = k44t.FMm
    moK = c.st("syl", [A.mem(FM), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (FM, MOm))], "%s e. KEx" % MOm)
    ybK = app_K(RS(CODm, QJ, MOm), rsK(MOm, moK), MAJm, majK)
    rbK = kasm.apply(p, c, "kmxrex", k44w.KIOT_H, k44w.KXREX_C, {})
    # telescopes
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    t0 = tel_atm(p, c, B0, b0K)
    TL = {}
    for Y_, Yl in ((LBr, lbK), (XRm, rbK), (YBr, ybK)):
        tt = tel_atm(p, c, Y_, Yl)
        tt["t0"] = kasm.apply(p, c, "kmtelg0", tinst(KTELm_H, {"Y": Y_}), tsub(KT0m, {"Y": Y_}), {"%s e. KEx" % Y_: Yl})
        TL[Y_] = tt
    nl = A.mem(NL)
    # the values through kipl
    PLB = lambda e, r: "( %s -> %s = %s )" % (KPS(e, NL), KIl("( ( KPl ` %s ) ` %s )" % (e, NL), r, "s", "U"), CUl(e, NL, "( g e. %s |-> %s )" % (D2, KIl(BD(e, NL), "g", "s", "U")), r, "s", "U"))
    PCTX = "( s e. %s /\\ U e. %s )" % (D1, D3)
    pctx = c.st("jca", [sS, sU], PCTX)

    def val(Y_, Yl):
        e = TELm(Y_)
        k1 = ral2_inst2(p, c, "kipl", NL, nl, PCTX, pctx, "KEx", D2, PLB, e, TL[Y_]["tK"], R0, r0)
        F0 = "( g e. %s |-> %s )" % (D2, KIl(BD(e, NL), "g", "s", "U"))
        k2 = c.st("mpd", [TL[Y_]["tkp"], k1], "%s = %s" % (W0("( ( KPl ` %s ) ` %s )" % (e, NL)), CUl(e, NL, F0, R0, "s", "U")))
        k3, k3t = rw(p, c, k2, "%s = %s" % (W0("( ( KPl ` %s ) ` %s )" % (e, NL)), CUl(e, NL, F0, R0, "s", "U")), TL[Y_]["tbd"], BD(e, NL), Y_)
        cg = c.st("syl", [TL[Y_]["t0"], p.st("!cong", [], "( %s = %s -> %s = %s )" % (e, RC(T0, NL, Y_), CUl(e, NL, FB_(Y_), R0, "s", "U"), CUl(RC(T0, NL, Y_), NL, FB_(Y_), R0, "s", "U")))],
                  "%s = %s" % (CUl(e, NL, FB_(Y_), R0, "s", "U"), CUl(RC(T0, NL, Y_), NL, FB_(Y_), R0, "s", "U")))
        assert k3t == "%s = %s" % (W0("( ( KPl ` %s ) ` %s )" % (e, NL)), CUl(e, NL, FB_(Y_), R0, "s", "U"))
        return c.st("eqtrd", [k3, cg], "%s = %s" % (W0("( ( KPl ` %s ) ` %s )" % (e, NL)), CUl(RC(T0, NL, Y_), NL, FB_(Y_), R0, "s", "U"))), k3
    vL, _ = val(LBr, lbK)
    vR, vR0 = val(XRm, rbK)
    NVF = pick(TOKR | {"g", RV})[0]

    def fdY(Y_, Yl):
        return fd_e(p, c, FB_(Y_), "g", KIl(Y_, "g", "s", "U"), lambda cz, ze, vv: cz.st("syl2anc", [up(p, Yl, "%s e. KEx" % Y_, [c.H, cz.H]), cz.st("3jca", [up(p, sS, "s e. %s" % D1, [c.H, cz.H]), cz.get("%s e. %s" % (ze, D2)), up(p, sU, "U e. %s" % D3, [c.H, cz.H])], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, ze, D2, D3)),
                                                                                                           p.st("kilw", [], "( ( %s e. KEx /\\ ( s e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s e. LW )" % (Y_, D1, ze, D2, D3, vv))], "%s e. LW" % vv), nv=NVF)
    fL, fR = fdY(LBr, lbK), fdY(XRm, rbK)
    XT0 = XTl(T0, NL, R0, "s", "U")
    QV = pick(TOKR | set(XRm.split()) | set(LBr.split()) | set(YBr.split()) | set(T0.split()) | {"g", RV, NVF})[0]
    KCU = lambda Y_, Z_, G_, H_, ag: "( ( ( ( s e. %s /\\ U e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s /\\ %s ) ) -> %s = %s )" % (
        D1, D3, G_, FD, H_, FD, Y_, Z_, T0, NL, KPS(T0, NL), R0, D2, ag, CUl(RC(T0, NL, Y_), NL, G_, R0, "s", "U"), CUl(RC(T0, NL, Z_), NL, H_, R0, "s", "U"))
    KV1 = "%s = %s" % (KIl(LBr, RV, "s", "U"), KIl(XRm, RV, "s", "U"))
    KV2 = "%s e. %s" % (KIl(LBr, RV, "s", "U"), KIl(YBr, RV, "s", "U"))
    assert KIOVr == "( %s /\\ %s )" % (KV1, KV2)
    vex_ = lambda Y_, x: p.st("fvex", [], "%s e. _V" % KIl(Y_, x, "s", "U"))

    def rdl(c2):
        ch = [c.H, c2.H]
        sh = xtshr_g(p, c2, T0, up(p, t0["tK"], "%s e. KEx" % T0, ch), NL, up(p, nl, "%s e. _om" % NL, ch), up(p, t0["tkp"], KPS(T0, NL), ch), R0, up(p, r0, "%s e. %s" % (R0, D2), ch), RV, c2.get("%s e. %s" % (RV, XT0)),
                     "s", up(p, sS, "s e. %s" % D1, ch), "U", up(p, sU, "U e. %s" % D3, ch))
        return c2.st("simpld", [sh], "%s e. %s" % (RV, D2))

    def fv_at(c2, Y_, rD):
        return fvmpt_at(p, c2, "g", FB_(Y_), lambda x: KIl(Y_, x, "s", "U"), RV, rD, vex_(Y_, RV), dom=D2)

    def kio(c2):
        """kmiov at r' , its per-former facts from kmalle at G1"""
        kz = kasm.apply(p, c2, "kmiozc", k44f.KIOZC_H, k44f.KIOZC_C, {})
        KZ1 = k44s.k30o.conj_split(k44f.KIOZC_C)[0]
        G1X = "%s e. %s" % (G1, XTl(RT, SPM, R0, "s", "U"))
        assert k44s.k30o.conj_split(KZ1)[1] == G1X
        g1X = c2.st("simp2d", [c2.st("simpld", [kz], KZ1)], G1X)
        KAH = tinst(k44v.KMALLE_H, {"H": G1})
        al = kasm.apply(p, c2, "kmalle", KAH, ALLEc, {G1X: g1X})
        return kasm.apply(p, c2, "kmiov", (k44u.k30t.KIOV_H, ALLEc), KIOVr, {ALLEc: al})

    def pag(c2):
        rD = rdl(c2)
        v1 = c2.st("simpld", [kio(c2)], KV1)
        return c2.st("eqtr4d", [c2.st("eqtrd", [fv_at(c2, LBr, rD), v1], "( %s ` %s ) = %s" % (FB_(LBr), RV, KIl(XRm, RV, "s", "U"))), fv_at(c2, XRm, rD)],
                       "( %s ` %s ) = ( %s ` %s )" % (FB_(LBr), RV, FB_(XRm), RV))
    agLR = ral_intro(p, c, QV, RV, XT0, lambda q: "( %s ` %s ) = ( %s ` %s )" % (FB_(LBr), q, FB_(XRm), q), pag)
    AG = lambda G_, H_: "A. %s e. %s ( %s ` %s ) = ( %s ` %s )" % (QV, XT0, G_, QV, H_, QV)
    hcu = lambda Y_, Yl, Z_, Zl, G_, Gl, H_, Hl, agl: c.st("jca", [c.st("3jca", [pctx, c.st("jca", [Gl, Hl], "( %s e. %s /\\ %s e. %s )" % (G_, FD, H_, FD)), c.st("jca", [Yl, Zl], "( %s e. KEx /\\ %s e. KEx )" % (Y_, Z_))],
                                                                             "( ( s e. %s /\\ U e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (D1, D3, G_, FD, H_, FD, Y_, Z_)),
                                                                      c.st("3jca", [c.st("3jca", [t0["tK"], nl, t0["tkp"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (T0, NL, KPS(T0, NL))), r0, agl], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s /\\ %s )" % (T0, NL, KPS(T0, NL), R0, D2, AG(G_, H_)))],
                                                           KCU(Y_, Z_, G_, H_, AG(G_, H_)).split(" -> ", 1)[0][2:])
    cu1 = c.st("syl", [hcu(LBr, lbK, XRm, rbK, FB_(LBr), fL, FB_(XRm), fR, agLR), p.st("kcurc", [], KCU(LBr, XRm, FB_(LBr), FB_(XRm), AG(FB_(LBr), FB_(XRm))))],
               "%s = %s" % (CUl(RC(T0, NL, LBr), NL, FB_(LBr), R0, "s", "U"), CUl(RC(T0, NL, XRm), NL, FB_(XRm), R0, "s", "U")))
    eqLR = c.st("eqtr4d", [c.st("eqtrd", [vL, cu1], "%s = %s" % (W0(RLm), CUl(RC(T0, NL, XRm), NL, FB_(XRm), R0, "s", "U"))), vR], "%s = %s" % (W0(RLm), W0(RHm)))
    # the typing: the right side's value lies in the type's value
    FR_ = FB_(XRm)
    agRR = ral_intro(p, c, QV, RV, XT0, lambda q: "( %s ` %s ) = ( %s ` %s )" % (FR_, q, FR_, q), lambda c2: c2.st("a1i", [p.st("eqid", [], "( %s ` %s ) = ( %s ` %s )" % (FR_, RV, FR_, RV))], "( %s ` %s ) = ( %s ` %s )" % (FR_, RV, FR_, RV)))
    cu2 = c.st("syl", [hcu(XRm, rbK, YBr, ybK, FR_, fR, FR_, fR, agRR), p.st("kcurc", [], KCU(XRm, YBr, FR_, FR_, AG(FR_, FR_)))],
               "%s = %s" % (CUl(RC(T0, NL, XRm), NL, FR_, R0, "s", "U"), CUl(RC(T0, NL, YBr), NL, FR_, R0, "s", "U")))
    EY = TELm(YBr)
    cu3 = c.st("syl", [c.st("eqcomd", [TL[YBr]["t0"]], "%s = %s" % (RC(T0, NL, YBr), EY)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (RC(T0, NL, YBr), EY, CUl(RC(T0, NL, YBr), NL, FR_, R0, "s", "U"), CUl(EY, NL, FR_, R0, "s", "U")))],
               "%s = %s" % (CUl(RC(T0, NL, YBr), NL, FR_, R0, "s", "U"), CUl(EY, NL, FR_, R0, "s", "U")))

    def pin(c2):
        rD = rdl(c2)
        kv = kio(c2)
        v1, v2 = c2.st("simpld", [kv], KV1), c2.st("simprd", [kv], KV2)
        e = c2.st("eqtr4d", [fv_at(c2, XRm, rD), v1], "( %s ` %s ) = %s" % (FR_, RV, KIl(LBr, RV, "s", "U")))
        return c2.st("eqeltrd", [e, v2], "( %s ` %s ) e. %s" % (FR_, RV, KIl(YBr, RV, "s", "U")))
    INB = lambda e_: lambda q: "( %s ` %s ) e. %s" % (FR_, q, KIl(e_, q, "s", "U"))
    al0 = ral_intro(p, c, QV, RV, XT0, INB(YBr), pin)
    ALQ = lambda X_, e_: "A. %s e. %s %s" % (QV, X_, INB(e_)(QV))
    al1, _ = rw(p, c, al0, ALQ(XT0, YBr), c.st("eqcomd", [TL[YBr]["tbd"]], "%s = %s" % (YBr, BD(EY, NL))), YBr, BD(EY, NL))
    KDE = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (RC(T0, NL, YBr), KPS(RC(T0, NL, YBr), NL), NL, DM(RC(T0, NL, YBr), "k"), DM(T0, "k"), BD(RC(T0, NL, YBr), NL), YBr)
    kde = c.st("syl2anc", [c.st("3jca", [t0["tK"], nl, t0["tkp"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (T0, NL, KPS(T0, NL))), ybK,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (T0, NL, KPS(T0, NL), YBr, KDE))], KDE)
    dmR = c.st("simpld", [c.st("simp3d", [kde], "( A. k e. %s %s = %s /\\ %s = %s )" % (NL, DM(RC(T0, NL, YBr), "k"), DM(T0, "k"), BD(RC(T0, NL, YBr), NL), YBr))], "A. k e. %s %s = %s" % (NL, DM(RC(T0, NL, YBr), "k"), DM(T0, "k")))
    dmY, _ = rw(p, c, dmR, "A. k e. %s %s = %s" % (NL, DM(RC(T0, NL, YBr), "k"), DM(T0, "k")), c.st("eqcomd", [TL[YBr]["t0"]], "%s = %s" % (RC(T0, NL, YBr), EY)), RC(T0, NL, YBr), EY)
    xq = kxtdm_inst(p, c, EY, TL[YBr]["tK"], T0, t0["tK"], NL, nl, TL[YBr]["tkp"], t0["tkp"], dmY, R0, r0, s="s", sl=sS)
    al2, _ = rw(p, c, al1, ALQ(XT0, BD(EY, NL)), c.st("eqcomd", [xq], "%s = %s" % (XT0, XTl(EY, NL, R0, "s", "U"))), XT0, XTl(EY, NL, R0, "s", "U"))
    TYB = lambda e_, r_: "( ( %s /\\ A. %s e. %s ( %s ` %s ) e. %s ) -> %s e. %s )" % (KPS(e_, NL), QV, XTl(e_, NL, r_, "s", "U"), FR_, QV, KIl(BD(e_, NL), QV, "s", "U"), CUl(e_, NL, FR_, r_, "s", "U"), KIl(e_, r_, "s", "U"))
    TCTX = "( ( s e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FR_, FD)
    ty0 = ral2_inst2(p, c, "kcutyp", NL, nl, TCTX, c.st("jca", [pctx, fR], TCTX), "KEx", D2, TYB, EY, TL[YBr]["tK"], R0, r0)
    ty1 = c.st("mpd", [c.st("jca", [TL[YBr]["tkp"], al2], "( %s /\\ A. %s e. %s ( %s ` %s ) e. %s )" % (KPS(EY, NL), QV, XTl(EY, NL, R0, "s", "U"), FR_, QV, KIl(BD(EY, NL), QV, "s", "U"))), ty0],
               "%s e. %s" % (CUl(EY, NL, FR_, R0, "s", "U"), W0(EY)))
    assert RYm == EY
    vH = c.st("eqtrd", [c.st("eqtrd", [vR, cu2], "%s = %s" % (W0(RHm), CUl(RC(T0, NL, YBr), NL, FR_, R0, "s", "U"))), cu3], "%s = %s" % (W0(RHm), CUl(EY, NL, FR_, R0, "s", "U")))
    inY = c.st("eqeltrd", [c.st("eqtrd", [eqLR, vH], "%s = %s" % (W0(RLm), CUl(EY, NL, FR_, R0, "s", "U"))), ty1], "%s e. %s" % (W0(RLm), W0(RYm)))
    # the definitions
    rV = g("R e. _V")
    lv = c.st("syl3anc", [rV, sD, jo, p.st("kmrlval", [], "( ( R e. _V /\\ D e. _V /\\ J e. _om ) -> %s = %s )" % (RL_, RLm))], "%s = %s" % (RL_, RLm))
    hv = c.st("syl3anc", [rV, sD, jo, p.st("kmrhval", [], "( ( R e. _V /\\ D e. _V /\\ J e. _om ) -> %s = %s )" % (RH_, RHm))], "%s = %s" % (RH_, RHm))
    yv = c.st("syl2anc", [sD, jo, p.st("kmryval", [], "( ( D e. _V /\\ J e. _om ) -> %s = %s )" % (RY_, RYm))], "%s = %s" % (RY_, RYm))
    w = lambda lab, a_, b_: c.st("fveq1d", [c.st("fveq2d", [lab], "( KI ` %s ) = ( KI ` %s )" % (a_, b_))], "%s = %s" % (W0(a_), W0(b_)))
    wl, wh, wy = w(lv, RL_, RLm), w(hv, RH_, RHm), w(yv, RY_, RYm)
    f1 = c.st("eqtr4d", [c.st("eqtrd", [wl, eqLR], "%s = %s" % (W0(RL_), W0(RHm))), wh], "%s = %s" % (W0(RL_), W0(RH_)))
    f2 = c.st("eleqtrrd", [c.st("eqeltrd", [wl, inY], "%s e. %s" % (W0(RL_), W0(RYm))), wy], "%s e. %s" % (W0(RL_), W0(RY_)))
    c.st("jca", [f1, f2], KIOTR)
    p.done()


if __name__ == "__main__":
    gen_kmtelg0()
    gen_kmiotr()
    open("k44x.msrc", "w").write("\n".join(kh.L) + "\n")
