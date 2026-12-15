#!/usr/bin/env python3
"""Step 4a (k17, the iota rules, third part): the semantics of rule ` J ` of
the recursor at the tail ` R0 ` .  From a valuation ` r' ` reached through
the rule's binders (parameters, motive, minor premises, fields): the values
of the constructor's fields over the parameters ( Zc ), the indices of its
result type over them ( ZI , typed by the hypothesis IXH ), and a valuation
of the recursor's index telescope matching them ( kioz ); the left side's
body takes the value of the recursor's body at the valuation of the
recursor's binders given by the arguments, which is the right side's body,
in the type's body ( kioval , kiola ); the rule holds in the model at
` R0 ` ( kiota ).  Writes k17c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up
from k13c import XT, CU, AW, AT, ral_intro, rsp_at
from k16a import BD, DM, LIFT, INSL, RC, UL, PARt, exl, SPA, RS
from k16b import USp, US1, Pp, Qq, Mm, Cs, Fs, Ks, Bs, Cp, SQ, B0, MTp, A1p, RTp, PIT, CH, IDXp, KLO, GCo, GC, HD_t
from k16b import NN, As, Is, LA, KBA, MAJs, PMB, NR, kidx_out
from k16c import XTl, KIl
from k15b import R0
import k16d as V
from k16d import SGp, SGj, sg_eqs, sgp_d1, kparxt2_inst, kxtdm_inst, xtshr_g, nnacl_l, elnn_l, kps_le_n, fvmpt_at, kawext_inst, kcuapp_inst
import k17a as A
from k17a import TEL, NL, LFJ, CODt, MAJt, RECt, HREC, LBt, YBt, RBt, MOt, MINt, X3, SPM, J, fJ, NJc, klfsp_at, rtsh_at, TLOUT, KTEL_H

RV = "r'"
WQ = "n'"
SEMH = V.SEMH
T0 = TEL(B0)
G1 = "( b' e. _om |-> ( %s ` ( %s +o b' ) ) )" % (RV, fJ)
ZC = "( c' e. _om |-> ( %s ` if ( c' e. %s , c' , ( suc %s +o c' ) ) ) )" % (RV, fJ, Mm)
GP = PARt(G1, "suc %s" % Mm)
ZIh = lambda h: "( a' e. _om |-> if ( a' e. %s , %s , ( %s ` ( %s +o ( KSb ` <. a' , %s >. ) ) ) ) )" % (Qq, KIl("( %s KAg a' )" % Bs(J), h, SGp, "T"), h, fJ, Qq)
ZI = ZIh(ZC)
MAPq = lambda q: "( v e. _om |-> ( %s ` if ( v e. %s , v , ( suc %s +o v ) ) ) )" % (q, Qq, Mm)
IXH = "A. h e. %s %s e. %s" % (XTl(Cs(J), NJc, R0, SGp, "T"), ZIh("h"), XTl(As, NN, R0, SGp, "T"))
UR = "( U ` R ) = ( KVr ` <. D , <. T , U >. >. )"
KIOTA_H = ((HD_t, "U e. %s" % D3), SEMH, ("J e. %s" % Mm, ("R e. _om", UR), IXH))
KIOG_H = (KIOTA_H, "%s e. %s" % (RV, XTl(T0, NL, R0, "S", "U")))
KIOZ = "E. %s e. %s %s = %s" % (WQ, XTl(LA, Qq, G1, "S", "U"), MAPq(WQ), ZI)
NMAP = lambda e, N: "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (N, DM(e, "k"))


def kxtnm_inst(p, c, E, El, N, Nl, kps, R, Rl, s, sl, nm):
    """( H -> XT(E,N,R)(s,T) = XT(E,N,R)(s,U) )"""
    H = "( ( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) )" % (s, D1, R, D2, D3, D3, E, N, KPS(E, N), V.AGR, NMAP(E, N))
    h = c.st("jca", [c.st("jca", [c.st("jca", [sl, Rl], "( %s e. %s /\\ %s e. %s )" % (s, D1, R, D2)), c.st("jca", [c.get("T e. %s" % D3), c.get("U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3))],
                                  "( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (s, D1, R, D2, D3, D3)),
                     c.st("jca", [c.st("3jca", [El, Nl, kps], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))), c.st("3jca", [c.get("Y e. ~P _om"), c.get(V.AGR), nm], "( Y e. ~P _om /\\ %s /\\ %s )" % (V.AGR, NMAP(E, N)))],
                          "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (E, N, KPS(E, N), V.AGR, NMAP(E, N)))], H)
    return c.st("syl", [h, p.st("kxtnm", [], "( %s -> %s = %s )" % (H, XTl(E, N, R, s, "T"), XTl(E, N, R, s, "U")))], "%s = %s" % (XTl(E, N, R, s, "T"), XTl(E, N, R, s, "U")))


def kxtinsl_inst(p, c, E, El, N, Nl, kps, R, Rl, t, tl):
    """( H -> XT(INSL(E,USp),N,R)(S,t) = XT(E,N,R)(SGp,t) )"""
    H = "( ( S e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s )" % (D1, R, D2, t, D3, E, N, KPS(E, N), USp, UL)
    h = c.st("3jca", [c.st("3jca", [c.get("S e. %s" % D1), Rl, tl], "( S e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, R, D2, t, D3)), c.st("3jca", [El, Nl, kps], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))),
                      c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, UL))], "%s e. %s" % (USp, UL))], H)
    a = c.st("syl", [h, p.st("kxtinsl", [], "( %s -> %s = %s )" % (H, XTl(INSL(E, USp), N, R, "S", t), XTl(E, N, R, SGj, t)))], "%s = %s" % (XTl(INSL(E, USp), N, R, "S", t), XTl(E, N, R, SGj, t)))
    ej, _, _ = sg_eqs(p)
    b, bt = rw(p, c, a, "%s = %s" % (XTl(INSL(E, USp), N, R, "S", t), XTl(E, N, R, SGj, t)), c.st("a1i", [ej], "%s = %s" % (SGj, SGp)), SGj, SGp)
    return b


def kxtjoin_inst(p, c, E, El, kps, N, Nl, K, Kl, R, Rl, G, Gl, Z, Zl, s, sl, t, tl):
    H = "( ( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ ( %s e. %s /\\ %s e. %s ) )" % (
        s, D1, R, D2, t, D3, E, KPS(E, N), N, K, G, XTl(E, N, R, s, t), Z, XTl(BD(E, N), K, G, s, t))
    h = c.st("jca", [c.st("jca", [c.st("3jca", [sl, Rl, tl], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (s, D1, R, D2, t, D3)), c.st("3jca", [El, kps, c.st("jca", [Nl, Kl], "( %s e. _om /\\ %s e. _om )" % (N, K))], "( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) )" % (E, KPS(E, N), N, K))],
                                  "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (s, D1, R, D2, t, D3, E, KPS(E, N), N, K)),
                     c.st("jca", [Gl, Zl], "( %s e. %s /\\ %s e. %s )" % (G, XTl(E, N, R, s, t), Z, XTl(BD(E, N), K, G, s, t)))], H)
    return c.st("syl", [h, p.st("kxtjoin", [], "( %s -> %s e. %s )" % (H, Z, XTl(E, "( %s +o %s )" % (N, K), R, s, t)))], "%s e. %s" % (Z, XTl(E, "( %s +o %s )" % (N, K), R, s, t)))


def kdminsl_at(p, c, E, El, N, Nl, kps):
    """( H -> ( INSL(E) e. KEx /\\ KPS(INSL E, N) /\\ ( A. k e. N DM = INSL DM /\\ BD(INSL E, N) = INSL(BD(E,N)) ) ) )"""
    IE = INSL(E, USp)
    KI1 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (IE, KPS(IE, N), N, DM(IE, "k"), INSL(DM(E, "k"), USp), BD(IE, N), INSL(BD(E, N), USp))
    lab = c.st("syl2anc", [c.st("3jca", [El, Nl, kps], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N))), c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO)),
                           p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (E, N, KPS(E, N), USp, KLO, KI1))], KI1)
    k3 = c.st("simp3d", [lab], "( A. k e. %s %s = %s /\\ %s = %s )" % (N, DM(IE, "k"), INSL(DM(E, "k"), USp), BD(IE, N), INSL(BD(E, N), USp)))
    return dict(K=c.st("simp1d", [lab], "%s e. KEx" % IE), kps=c.st("simp2d", [lab], KPS(IE, N)), dm=c.st("simpld", [k3], "A. k e. %s %s = %s" % (N, DM(IE, "k"), INSL(DM(E, "k"), USp))),
                bd=c.st("simprd", [k3], "%s = %s" % (BD(IE, N), INSL(BD(E, N), USp))))


def bdex_at(p, c, E, El, N, Nl, kps):
    return c.st("syl3anc", [El, Nl, kps, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (E, N, KPS(E, N), BD(E, N)))], "%s e. KEx" % BD(E, N))


def kpsbd_at(p, c, E, El, N, Nl, K, Kl, kpsNK):
    return c.st("syl2anc", [c.st("jca", [El, kpsNK], "( %s e. KEx /\\ %s )" % (E, KPS(E, "( %s +o %s )" % (N, K)))), c.st("jca", [Nl, Kl], "( %s e. _om /\\ %s e. _om )" % (N, K)),
                            p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (E, KPS(E, "( %s +o %s )" % (N, K)), N, K, KPS(BD(E, N), K)))], KPS(BD(E, N), K))


def sswrd(p, c, A_, Al, B_, Bl):
    """( H -> A C_ ( A +o B ) )"""
    return c.st("syl2anc", [Al, Bl, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ ( %s +o %s ) )" % (A_, B_, A_, A_, B_))], "%s C_ ( %s +o %s )" % (A_, A_, B_))


def iocom(p, c):
    """facts shared by kioz and kioval, in a context containing KIOG_H"""
    g = c.get
    d = {}
    for k_, s_ in (("sS", "S e. %s" % D1), ("sT", "T e. %s" % D3), ("sU", "U e. %s" % D3), ("sD", "D e. _V"), ("sA", "%s e. KEx" % As), ("sP", "%s e. _om" % Pp), ("sQ", "%s e. _om" % Qq),
                   ("sM", "%s e. _om" % Mm), ("kpA", KPS(As, NN)), ("sI", "%s e. _om" % Is), ("gc", GC), ("sY", "Y e. ~P _om"), ("agr", V.AGR), ("nma", V.NMA), ("nmj", V.NMJ), ("unif", V.UNIF),
                   ("jM", "J e. %s" % Mm), ("ixh", IXH), ("gX", "%s e. %s" % (RV, XTl(T0, NL, R0, "S", "U")))):
        d[k_] = g(s_)
    sP, sQ, sM, sA = d["sP"], d["sQ"], d["sM"], d["sA"]
    gcj = rsp_at(p, c, "j'", "J", Mm, GCo, d["gc"], d["jM"])
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), Qq)))
    sK, kpC, spB = c.st("simp1d", [g2], "%s e. _om" % Ks(J)), c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), Qq))
    d.update(gcj=gcj, sC=sC, sF=sF, sK=sK, kpC=kpC, spB=spB)
    d["jo"] = elnn_l(p, c, "J", d["jM"], Mm, sM)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    d["r0"] = r0
    d["sgd"] = sgp_d1(p, c, d["sS"])
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    d["b0K"] = b0K
    # the rule telescope at B0
    TL0 = trep(TLOUT, "Y", B0)
    KT0 = trep(tstr(KTEL_H), "Y", B0)
    tl = c.st("syl", [c.st("jca", [g(tstr(HD_t)), c.st("jca", [d["jM"], b0K], "( J e. %s /\\ %s e. KEx )" % (Mm, B0))], KT0), p.st("ktel", [], "( %s -> %s )" % (KT0, TL0))], TL0)
    T1, T2, T3 = [trep(x, "Y", B0) for x in (A.TL1, A.TL2, A.TL3)]
    t1, t2, t3 = c.st("simp1d", [tl], T1), c.st("simp2d", [tl], T2), c.st("simp3d", [tl], T3)
    d["teq"], d["x3K"], d["kpX3"] = c.st("simp1d", [t1], "%s = %s" % (T0, RC(RTp, SPM, X3(B0)))), c.st("simp2d", [t1], "%s e. KEx" % X3(B0)), c.st("simp3d", [t1], KPS(X3(B0), fJ))
    d["tK"], d["tkp"], d["tbd"] = c.st("simp1d", [t2], "%s e. KEx" % T0), c.st("simp2d", [t2], KPS(T0, NL)), c.st("simp3d", [t2], "%s = %s" % (BD(T0, NL), B0))
    d["tdm"], d["tbs"], d["dmX3"] = c.st("simp1d", [t3], "A. k e. %s %s = %s" % (SPM, DM(T0, "k"), DM(RTp, "k"))), c.st("simp2d", [t3], "%s = %s" % (BD(T0, SPM), X3(B0))), c.st("simp3d", [t3], "A. k e. %s %s = %s" % (fJ, DM(X3(B0), "k"), DM(LFJ, "k")))
    d.update(rtsh_at(p, c))
    lf = klfsp_at(p, c, Mm, sM, [sP, sQ, sC, sF, kpC, spB])
    LO1, LO2, LO3 = [trep(x, "L", Mm) for x in (A.LO1, A.LO2, A.LO3)]
    lo1, lo2 = c.st("simp1d", [lf], LO1), c.st("simp2d", [lf], LO2)
    d["lK"], d["kpL"], d["blK"] = c.st("simp1d", [lo1], "%s e. KEx" % LFJ), c.st("simp2d", [lo1], KPS(LFJ, fJ)), c.st("simp3d", [lo1], "%s e. KEx" % CODt)
    d["sp2"] = c.st("simprd", [lo2], "A. o e. %s %s" % (Qq, trep(A.IT2L("o"), "L", Mm)))
    O1, O2, O3, O4, O5 = kidx_out()
    ko = c.st("syl", [g(tstr(HD_t[0])), p.st("kidx", [], "( %s -> ( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) ) )" % ((tstr(HD_t[0]),) + kidx_out()))], "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % kidx_out())
    o123, o45 = c.st("simpld", [ko], "( %s /\\ %s /\\ %s )" % (O1, O2, O3)), c.st("simprd", [ko], "( %s /\\ %s )" % (O4, O5))
    o1, o2, o3 = c.st("simp1d", [o123], O1), c.st("simp2d", [o123], O2), c.st("simp3d", [o123], O3)
    o4, o5 = c.st("simpld", [o45], O4), c.st("simprd", [o45], O5)
    d["a1K"], d["kpA1"] = c.st("simp1d", [o1], "%s e. KEx" % A1p), c.st("simp2d", [o1], KPS(A1p, NN))
    d["kbK"], d["kpKB"], d["kpA1P"] = c.st("simp1d", [o2], "%s e. KEx" % KBA), c.st("simp2d", [o2], KPS(KBA, Qq)), c.st("simp3d", [o2], KPS(A1p, Pp))
    d["laK"], d["kpLA"] = c.st("simp1d", [o3], "%s e. KEx" % LA), c.st("simp2d", [o3], KPS(LA, Qq))
    d["idK"], d["kpI"] = c.st("simp1d", [o4], "%s e. KEx" % IDXp), c.st("simp2d", [o4], KPS(IDXp, Qq))
    o43 = c.st("simp3d", [o4], "( A. k e. %s %s = %s /\\ %s = %s )" % (Qq, DM(IDXp, "k"), DM(LA, "k"), BD(IDXp, Qq), PMB))
    d["dmI"], d["bdI"] = c.st("simpld", [o43], "A. k e. %s %s = %s" % (Qq, DM(IDXp, "k"), DM(LA, "k"))), c.st("simprd", [o43], "%s = %s" % (BD(IDXp, Qq), PMB))
    d["kpIs"] = c.st("simp2d", [o5], KPS(IDXp, "suc %s" % Qq))
    # numbers
    sm1 = c.st("syl", [sM, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)
    sQ1 = c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)
    spm = c.st("syl", [nnacl_l(p, c, Pp, sP, Mm, sM), p.st("peano2", [], "( ( %s +o %s ) e. _om -> %s e. _om )" % (Pp, Mm, SPM))], "%s e. _om" % SPM)
    nas = c.st("syl2anc", [sP, sM, p.st("nnasuc", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o suc %s ) = %s )" % (Pp, Mm, Pp, Mm, SPM))], "( %s +o suc %s ) = %s" % (Pp, Mm, SPM))
    nl = nnacl_l(p, c, SPM, spm, fJ, sF)
    MQ = "( %s +o suc %s )" % (Mm, Qq)
    sq_ = c.st("syl2anc", [sM, sQ1, p.st("nnsucadd2", [], "( ( %s e. _om /\\ suc %s e. _om ) -> ( suc %s +o suc %s ) = suc %s )" % (Mm, Qq, Mm, Qq, MQ))], "( suc %s +o suc %s ) = suc %s" % (Mm, Qq, MQ))
    as1 = c.st("syl3anc", [sP, sm1, sQ1, p.st("nnaass", [], "( ( %s e. _om /\\ suc %s e. _om /\\ suc %s e. _om ) -> ( ( %s +o suc %s ) +o suc %s ) = ( %s +o ( suc %s +o suc %s ) ) )" % (Pp, Mm, Qq, Pp, Mm, Qq, Pp, Mm, Qq))],
               "( ( %s +o suc %s ) +o suc %s ) = ( %s +o ( suc %s +o suc %s ) )" % (Pp, Mm, Qq, Pp, Mm, Qq))
    nrq = c.st("eqtrd", [c.st("eqtr3d", [c.st("oveq1d", [nas], "( ( %s +o suc %s ) +o suc %s ) = ( %s +o suc %s )" % (Pp, Mm, Qq, SPM, Qq)), as1], "( %s +o suc %s ) = ( %s +o ( suc %s +o suc %s ) )" % (SPM, Qq, Pp, Mm, Qq)),
                         c.st("oveq2d", [sq_], "( %s +o ( suc %s +o suc %s ) ) = %s" % (Pp, Mm, Qq, NR))], "( %s +o suc %s ) = %s" % (SPM, Qq, NR))
    d.update(sm1=sm1, sQ1=sQ1, spm=spm, nas=nas, nl=nl, nrq=nrq)
    nr = c.st("eqeltrrd", [nrq, nnacl_l(p, c, SPM, spm, "suc %s" % Qq, sQ1)], "%s e. _om" % NR)
    d["nr"] = nr
    # split the rule valuation
    g1T, gB = kparxt2_inst(p, c, T0, d["tK"], SPM, spm, fJ, sF, d["tkp"], R0, r0, RV, d["gX"])
    PG = PARt(RV, fJ)
    cbg = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = b' -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o b' ) ) )" % (RV, fJ, RV, fJ))], "%s = %s" % (PG, G1))], "%s = %s" % (PG, G1))
    g1T, _ = rw(p, c, g1T, "%s e. %s" % (PG, XTl(T0, SPM, R0, "S", "U")), cbg, PG, G1)
    gB, _ = rw(p, c, gB, "%s e. %s" % (RV, XTl(BD(T0, SPM), fJ, PG, "S", "U")), cbg, PG, G1)
    kpTS = kps_le_n(p, c, T0, SPM, NL, None, None, sswrd(p, c, SPM, spm, fJ, sF), d["tkp"])
    kpRS = kps_le_n(p, c, RTp, SPM, NR, None, None, c.st("sseqtrd", [sswrd(p, c, SPM, spm, "suc %s" % Qq, sQ1), nrq], "%s C_ %s" % (SPM, NR)), d["kpRT"])
    xq = kxtdm_inst(p, c, T0, d["tK"], RTp, d["rtK"], SPM, spm, kpTS, kpRS, d["tdm"], R0, r0)
    g1R = c.st("eleqtrd", [g1T, xq], "%s e. %s" % (G1, XTl(RTp, SPM, R0, "S", "U")))
    g1D = c.st("simpld", [xtshr_g(p, c, RTp, d["rtK"], SPM, spm, kpRS, R0, r0, G1, g1R, "S", d["sS"], "U", d["sU"])], "%s e. %s" % (G1, D2))
    d.update(g1R=g1R, g1D=g1D, kpRS=kpRS)
    gX3, _ = rw(p, c, gB, "%s e. %s" % (RV, XTl(BD(T0, SPM), fJ, G1, "S", "U")), d["tbs"], BD(T0, SPM), X3(B0))
    xq2 = kxtdm_inst(p, c, X3(B0), d["x3K"], LFJ, d["lK"], fJ, sF, d["kpX3"], d["kpL"], d["dmX3"], G1, g1D)
    gL = c.st("eleqtrd", [gX3, xq2], "%s e. %s" % (RV, XTl(LFJ, fJ, G1, "S", "U")))
    d["gL"] = gL
    # Cp J facts
    ci = kdminsl_at(p, c, Cs(J), sC, NJc, nnacl_l(p, c, Pp, sP, fJ, sF), kpC)
    kpCP = kps_le_n(p, c, Cs(J), Pp, NJc, None, None, sswrd(p, c, Pp, sP, fJ, sF), kpC)
    ciP = kdminsl_at(p, c, Cs(J), sC, Pp, sP, kpCP)
    kpCpP = kps_le_n(p, c, Cp(J), Pp, NJc, None, None, sswrd(p, c, Pp, sP, fJ, sF), ci["kps"])
    bcK = bdex_at(p, c, Cp(J), ci["K"], Pp, sP, kpCpP)
    kpbc = kpsbd_at(p, c, Cp(J), ci["K"], Pp, sP, fJ, sF, ci["kps"])
    bsK = bdex_at(p, c, Cs(J), sC, Pp, sP, kpCP)
    kpbs = kpsbd_at(p, c, Cs(J), sC, Pp, sP, fJ, sF, kpC)
    d.update(kpCP=kpCP, bsK=bsK, kpbs=kpbs, ciP=ciP)
    # Zc through the lift
    KLH = "( ( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc %s e. _om ) /\\ ( %s e. _om /\\ %s ) ) /\\ %s e. %s )" % (D1, G1, D2, D3, BD(Cp(J), Pp), Mm, fJ, KPS(BD(Cp(J), Pp), fJ), RV, XTl(LFJ, fJ, G1, "S", "U"))
    ZCv = "( v e. _om |-> ( %s ` if ( v e. %s , v , ( suc %s +o v ) ) ) )" % (RV, fJ, Mm)
    klh = c.st("jca", [c.st("jca", [c.st("3jca", [c.st("3jca", [d["sS"], g1D, d["sU"]], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, G1, D2, D3)), bcK, sm1], "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc %s e. _om )" % (D1, G1, D2, D3, BD(Cp(J), Pp), Mm)),
                                    c.st("jca", [sF, kpbc], "( %s e. _om /\\ %s )" % (fJ, KPS(BD(Cp(J), Pp), fJ)))], "( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc %s e. _om ) /\\ ( %s e. _om /\\ %s ) )" % (D1, G1, D2, D3, BD(Cp(J), Pp), Mm, fJ, KPS(BD(Cp(J), Pp), fJ))), gL], KLH)
    zc0 = c.st("syl", [klh, p.st("kxtliftf", [], "( %s -> %s e. %s )" % (KLH, ZCv, XTl(BD(Cp(J), Pp), fJ, GP, "S", "U")))], "%s e. %s" % (ZCv, XTl(BD(Cp(J), Pp), fJ, GP, "S", "U")))
    cbz = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = c' -> ( %s ` if ( v e. %s , v , ( suc %s +o v ) ) ) = ( %s ` if ( c' e. %s , c' , ( suc %s +o c' ) ) ) )" % (RV, fJ, Mm, RV, fJ, Mm))], "%s = %s" % (ZCv, ZC))], "%s = %s" % (ZCv, ZC))
    zc1, _ = rw(p, c, zc0, "%s e. %s" % (ZCv, XTl(BD(Cp(J), Pp), fJ, GP, "S", "U")), cbz, ZCv, ZC)
    # GP through the parameters
    g1R2, _ = rw(p, c, g1R, "%s e. %s" % (G1, XTl(RTp, SPM, R0, "S", "U")), c.st("eqcomd", [nas], "%s = ( %s +o suc %s )" % (SPM, Pp, Mm)), SPM, "( %s +o suc %s )" % (Pp, Mm))
    kpRS2, _ = rw(p, c, kpRS, KPS(RTp, SPM), c.st("eqcomd", [nas], "%s = ( %s +o suc %s )" % (SPM, Pp, Mm)), SPM, "( %s +o suc %s )" % (Pp, Mm))
    gpR, _ = kparxt2_inst(p, c, RTp, d["rtK"], Pp, sP, "suc %s" % Mm, sm1, kpRS2, R0, r0, G1, g1R2)
    kpRP = kps_le_n(p, c, RTp, Pp, "( %s +o suc %s )" % (Pp, Mm), None, None, sswrd(p, c, Pp, sP, "suc %s" % Mm, sm1), kpRS2)
    xa = kxtdm_inst(p, c, RTp, d["rtK"], A1p, d["a1K"], Pp, sP, kpRP, d["kpA1P"], d["dmA"], R0, r0)
    gpA1 = c.st("eleqtrd", [gpR, xa], "%s e. %s" % (GP, XTl(A1p, Pp, R0, "S", "U")))
    kpAP = kps_le_n(p, c, As, Pp, NN, None, None, sswrd(p, c, Pp, sP, Qq, sQ), d["kpA"])
    assert A1p == INSL(As, USp)
    xi = kxtinsl_inst(p, c, As, sA, Pp, sP, kpAP, R0, r0, "U", d["sU"])
    gpA = c.st("eleqtrd", [gpA1, xi], "%s e. %s" % (GP, XTl(As, Pp, R0, SGp, "U")))
    unj = rsp_at(p, c, "j", "J", Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), d["unif"], d["jM"])
    dmAC = ral_intro(p, c, "k", "c", Pp, lambda k: "%s = %s" % (DM(As, k), DM(Cs(J), k)),
                     lambda c2: c2.st("eqcomd", [rsp_at(p, c2, "k", "c", Pp, lambda k: "%s = %s" % (DM(Cs(J), k), DM(As, k)), up(p, unj, "A. k e. %s %s = %s" % (Pp, DM(Cs(J), "k"), DM(As, "k")), [c.H, c2.H]), c2.get("c e. %s" % Pp))],
                                      "%s = %s" % (DM(As, "c"), DM(Cs(J), "c"))))
    xac = kxtdm_inst(p, c, As, sA, Cs(J), sC, Pp, sP, kpAP, kpCP, dmAC, R0, r0, s=SGp, sl=d["sgd"], t="U")
    gpC = c.st("eleqtrd", [gpA, xac], "%s e. %s" % (GP, XTl(Cs(J), Pp, R0, SGp, "U")))
    gpD = c.st("simpld", [xtshr_g(p, c, Cs(J), sC, Pp, sP, kpCP, R0, r0, GP, gpC, SGp, d["sgd"], "U", d["sU"])], "%s e. %s" % (GP, D2))
    nmCP = ral_intro(p, c, "k", "c", Pp, lambda k: "( ( KNm ` %s ) ` Y ) = 1o" % DM(Cs(J), k), lambda c2: nm_cp(p, c, c2, d, unj))
    xnC = kxtnm_inst(p, c, Cs(J), sC, Pp, sP, kpCP, R0, r0, SGp, d["sgd"], nmCP)
    gpCT = c.st("eleqtrrd", [gpC, xnC], "%s e. %s" % (GP, XTl(Cs(J), Pp, R0, SGp, "T")))
    d.update(gpC=gpC, gpCT=gpCT, gpD=gpD)
    # Zc at SGp
    zc2, _ = rw(p, c, zc1, "%s e. %s" % (ZC, XTl(BD(Cp(J), Pp), fJ, GP, "S", "U")), ciP["bd"], BD(Cp(J), Pp), INSL(BD(Cs(J), Pp), USp))
    xib = kxtinsl_inst(p, c, BD(Cs(J), Pp), bsK, fJ, sF, kpbs, GP, gpD, "U", d["sU"])
    zcB = c.st("eleqtrd", [zc2, xib], "%s e. %s" % (ZC, XTl(BD(Cs(J), Pp), fJ, GP, SGp, "U")))
    nmj = rsp_at(p, c, "j", "J", Mm, lambda j: "( %s /\\ %s )" % (V.NMFj(j), V.NMIj(j)), d["nmj"], d["jM"])
    nmf, nmi = c.st("simpld", [nmj], V.NMFj(J)), c.st("simprd", [nmj], V.NMIj(J))
    assert V.NMFj(J) == NMAP(BD(Cs(J), Pp), fJ)
    xnB = kxtnm_inst(p, c, BD(Cs(J), Pp), bsK, fJ, sF, kpbs, GP, gpD, SGp, d["sgd"], nmf)
    zcBT = c.st("eleqtrrd", [zcB, xnB], "%s e. %s" % (ZC, XTl(BD(Cs(J), Pp), fJ, GP, SGp, "T")))
    zcT = kxtjoin_inst(p, c, Cs(J), sC, kpCP, Pp, sP, fJ, sF, R0, r0, GP, gpCT, ZC, zcBT, SGp, d["sgd"], "T", d["sT"])
    zcU = kxtjoin_inst(p, c, Cs(J), sC, kpCP, Pp, sP, fJ, sF, R0, r0, GP, gpC, ZC, zcB, SGp, d["sgd"], "U", d["sU"])
    d.update(zcB=zcB, zcBT=zcBT, zcT=zcT, zcU=zcU, nmf=nmf, nmi=nmi)
    # the indices
    ziT = rsp_at(p, c, "h", ZC, XTl(Cs(J), NJc, R0, SGp, "T"), lambda h: "%s e. %s" % (ZIh(h), XTl(As, NN, R0, SGp, "T")), d["ixh"], zcT)
    xnA = kxtnm_inst(p, c, As, sA, NN, nnacl_l(p, c, Pp, sP, Qq, sQ), d["kpA"], R0, r0, SGp, d["sgd"], d["nma"])
    ziU = c.st("eleqtrd", [ziT, xnA], "%s e. %s" % (ZI, XTl(As, NN, R0, SGp, "U")))
    _, ziB = kparxt2_inst(p, c, As, sA, Pp, sP, Qq, sQ, d["kpA"], R0, r0, ZI, ziU, SGp, d["sgd"], "U", d["sU"])
    d.update(ziT=ziT, ziU=ziU)
    # PARt ( ZI , Q ) = GP
    pzi = p.st("mpteq2dva", [ziq_w(p, c, d)], "( %s -> %s = %s )" % (c.H, PARt(ZI, Qq), GP))
    ziB2, _ = rw(p, c, ziB, "%s e. %s" % (ZI, XTl(BD(As, Pp), Qq, PARt(ZI, Qq), SGp, "U")), pzi, PARt(ZI, Qq), GP)
    d.update(pzi=pzi, ziB2=ziB2)
    return d


def arith_sm(p, c, a, al, b, bl, w, wl):
    """( H -> ( a +o ( b +o w ) ) = ( b +o ( a +o w ) ) )"""
    t1 = c.st("syl3anc", [al, bl, wl, p.st("nnaass", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) ) )" % (a, b, w, a, b, w, a, b, w))], "( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) )" % (a, b, w, a, b, w))
    t2 = c.st("oveq1d", [c.st("syl2anc", [al, bl, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = ( %s +o %s ) )" % (a, b, a, b, b, a))], "( %s +o %s ) = ( %s +o %s )" % (a, b, b, a))], "( ( %s +o %s ) +o %s ) = ( ( %s +o %s ) +o %s )" % (a, b, w, b, a, w))
    t3 = c.st("syl3anc", [bl, al, wl, p.st("nnaass", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) ) )" % (b, a, w, b, a, w, b, a, w))], "( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) )" % (b, a, w, b, a, w))
    return c.st("eqtr3d", [t1, c.st("eqtrd", [t2, t3], "( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) )" % (a, b, w, b, a, w))], "( %s +o ( %s +o %s ) ) = ( %s +o ( %s +o %s ) )" % (a, b, w, b, a, w))


def notin_add(p, c, A_, Al, B_, Bl):
    """( H -> -. ( A +o B ) e. A )"""
    ab = nnacl_l(p, c, A_, Al, B_, Bl)
    ss = sswrd(p, c, A_, Al, B_, Bl)
    return c.st("mpbid", [ss, c.st("syl2anc", [c.st("syl", [Al, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (A_, A_))], "%s e. On" % A_), c.st("syl", [ab, p.st("nnon", [], "( ( %s +o %s ) e. _om -> ( %s +o %s ) e. On )" % (A_, B_, A_, B_))], "( %s +o %s ) e. On" % (A_, B_)),
                                               p.st("ontri1", [], "( ( %s e. On /\\ ( %s +o %s ) e. On ) -> ( %s C_ ( %s +o %s ) <-> -. ( %s +o %s ) e. %s ) )" % (A_, A_, B_, A_, A_, B_, A_, B_, A_))],
                                     "( %s C_ ( %s +o %s ) <-> -. ( %s +o %s ) e. %s )" % (A_, A_, B_, A_, B_, A_))], "-. ( %s +o %s ) e. %s" % (A_, B_, A_))


ZIB = lambda x: "if ( %s e. %s , %s , ( %s ` ( %s +o ( KSb ` <. %s , %s >. ) ) ) )" % (x, Qq, KIl("( %s KAg %s )" % (Bs(J), x), ZC, SGp, "T"), ZC, fJ, x, Qq)
ZCB = lambda x: "( %s ` if ( %s e. %s , %s , ( suc %s +o %s ) ) )" % (RV, x, fJ, x, Mm, x)
G1B = lambda x: "( %s ` ( %s +o %s ) )" % (RV, fJ, x)


def zi_at(p, c, x, xl):
    """( H -> ( ZI ` x ) = ZIB(x) )"""
    return fvmpt_at(p, c, "a'", ZI, ZIB, x, xl, p.st("ifex", [p.st("fvex", [], "%s e. _V" % KIl("( %s KAg %s )" % (Bs(J), x), ZC, SGp, "T")), p.st("fvex", [], "( %s ` ( %s +o ( KSb ` <. %s , %s >. ) ) ) e. _V" % (ZC, fJ, x, Qq))], "%s e. _V" % ZIB(x)))


def zc_at(p, c, x, xl):
    return fvmpt_at(p, c, "c'", ZC, ZCB, x, xl, p.st("fvex", [], "%s e. _V" % ZCB(x)))


def g1_at(p, c, x, xl):
    return fvmpt_at(p, c, "b'", G1, G1B, x, xl, p.st("fvex", [], "%s e. _V" % G1B(x)))


def ziq_w(p, c, d):
    """( ( H /\\ w e. _om ) -> ( ZI ` ( Q +o w ) ) = ( G1 ` ( suc M +o w ) ) )"""
    c2 = Ctx(p, (c.t, "w e. _om"))
    ch = [c.H, c2.H]
    L = lambda k_, st: up(p, d[k_], st, ch)
    wo = c2.get("w e. _om")
    sQ, sF, sm1 = L("sQ", "%s e. _om" % Qq), L("sF", "%s e. _om" % fJ), L("sm1", "suc %s e. _om" % Mm)
    qw = nnacl_l(p, c2, Qq, sQ, "w", wo)
    z1 = zi_at(p, c2, "( %s +o w )" % Qq, qw)
    z2 = c2.st("iffalsed", [notin_add(p, c2, Qq, sQ, "w", wo)], "%s = ( %s ` ( %s +o ( KSb ` <. ( %s +o w ) , %s >. ) ) )" % (ZIB("( %s +o w )" % Qq), ZC, fJ, Qq, Qq))
    kb = c2.st("syl2anc", [sQ, wo, p.st("ksbadd", [], "( ( %s e. _om /\\ w e. _om ) -> ( KSb ` <. ( %s +o w ) , %s >. ) = w )" % (Qq, Qq, Qq))], "( KSb ` <. ( %s +o w ) , %s >. ) = w" % (Qq, Qq))
    z3 = c2.st("fveq2d", [c2.st("oveq2d", [kb], "( %s +o ( KSb ` <. ( %s +o w ) , %s >. ) ) = ( %s +o w )" % (fJ, Qq, Qq, fJ))], "( %s ` ( %s +o ( KSb ` <. ( %s +o w ) , %s >. ) ) ) = ( %s ` ( %s +o w ) )" % (ZC, fJ, Qq, Qq, ZC, fJ))
    fw = nnacl_l(p, c2, fJ, sF, "w", wo)
    z4 = zc_at(p, c2, "( %s +o w )" % fJ, fw)
    z5 = c2.st("fveq2d", [c2.st("iffalsed", [notin_add(p, c2, fJ, sF, "w", wo)], "if ( ( %s +o w ) e. %s , ( %s +o w ) , ( suc %s +o ( %s +o w ) ) ) = ( suc %s +o ( %s +o w ) )" % (fJ, fJ, fJ, Mm, fJ, Mm, fJ))],
               "%s = ( %s ` ( suc %s +o ( %s +o w ) ) )" % (ZCB("( %s +o w )" % fJ), RV, Mm, fJ))
    ar = arith_sm(p, c2, "suc %s" % Mm, sm1, fJ, sF, "w", wo)
    z6 = c2.st("fveq2d", [ar], "( %s ` ( suc %s +o ( %s +o w ) ) ) = ( %s ` ( %s +o ( suc %s +o w ) ) )" % (RV, Mm, fJ, RV, fJ, Mm))
    mw = nnacl_l(p, c2, "suc %s" % Mm, sm1, "w", wo)
    g1 = g1_at(p, c2, "( suc %s +o w )" % Mm, mw)
    lhs = c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [z1, z2], "( %s ` ( %s +o w ) ) = ( %s ` ( %s +o ( KSb ` <. ( %s +o w ) , %s >. ) ) )" % (ZI, Qq, ZC, fJ, Qq, Qq)), z3],
                                                                           "( %s ` ( %s +o w ) ) = ( %s ` ( %s +o w ) )" % (ZI, Qq, ZC, fJ)), z4], "( %s ` ( %s +o w ) ) = %s" % (ZI, Qq, ZCB("( %s +o w )" % fJ))), z5],
                                            "( %s ` ( %s +o w ) ) = ( %s ` ( suc %s +o ( %s +o w ) ) )" % (ZI, Qq, RV, Mm, fJ)), z6], "( %s ` ( %s +o w ) ) = ( %s ` ( %s +o ( suc %s +o w ) ) )" % (ZI, Qq, RV, fJ, Mm))
    return c2.st("eqtr4d", [lhs, g1], "( %s ` ( %s +o w ) ) = ( %s ` ( suc %s +o w ) )" % (ZI, Qq, G1, Mm))


def nm_cp(p, c, c2, d, unj):
    ch = [c.H, c2.H]
    kP = c2.get("c e. %s" % Pp)
    e = rsp_at(p, c2, "k", "c", Pp, lambda k: "%s = %s" % (DM(Cs(J), k), DM(As, k)), up(p, unj, "A. k e. %s %s = %s" % (Pp, DM(Cs(J), "k"), DM(As, "k")), ch), kP)
    kN = c2.st("sseldd", [sswrd(p, c2, Pp, c2.get("%s e. _om" % Pp), Qq, c2.get("%s e. _om" % Qq)), kP], "c e. %s" % NN)
    nm = rsp_at(p, c2, "k", "c", NN, lambda k: "( ( KNm ` %s ) ` Y ) = 1o" % DM(As, k), up(p, d["nma"], V.NMA, ch), kN)
    return c2.st("eqtrd", [c2.st("fveq1d", [c2.st("fveq2d", [e], "( KNm ` %s ) = ( KNm ` %s )" % (DM(Cs(J), "c"), DM(As, "c")))], "( ( KNm ` %s ) ` Y ) = ( ( KNm ` %s ) ` Y )" % (DM(Cs(J), "c"), DM(As, "c"))), nm],
                   "( ( KNm ` %s ) ` Y ) = 1o" % DM(Cs(J), "c"))


def gen_kioz():
    p = P("kioz", "From a valuation reached through the binders of rule ` J ` : a valuation of the recursor's index telescope whose indices are those of constructor ` J ` 's result type at the fields.")
    c = Ctx(p, KIOG_H)
    d = iocom(p, c)
    sQ, sP, sA = d["sQ"], d["sP"], d["sA"]
    kpAP = kps_le_n(p, c, As, Pp, NN, None, None, sswrd(p, c, Pp, sP, Qq, sQ), d["kpA"])
    ai = kdminsl_at(p, c, As, sA, Pp, sP, kpAP)
    bAK = bdex_at(p, c, As, sA, Pp, sP, kpAP)
    kpbA = kpsbd_at(p, c, As, sA, Pp, sP, Qq, sQ, d["kpA"])
    xi = kxtinsl_inst(p, c, BD(As, Pp), bAK, Qq, sQ, kpbA, GP, d["gpD"], "U", d["sU"])
    zk0 = c.st("eleqtrrd", [d["ziB2"], xi], "%s e. %s" % (ZI, XTl(INSL(BD(As, Pp), USp), Qq, GP, "S", "U")))
    assert KBA == BD(INSL(As, USp), Pp)
    zk, _ = rw(p, c, zk0, "%s e. %s" % (ZI, XTl(INSL(BD(As, Pp), USp), Qq, GP, "S", "U")), c.st("eqcomd", [ai["bd"]], "%s = %s" % (INSL(BD(As, Pp), USp), KBA)), INSL(BD(As, Pp), USp), KBA)
    KLB = "( ( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc %s e. _om ) /\\ ( %s e. _om /\\ %s ) ) /\\ %s e. %s )" % (D1, G1, D2, D3, KBA, Mm, Qq, KPS(KBA, Qq), ZI, XTl(KBA, Qq, GP, "S", "U"))
    klb = c.st("jca", [c.st("jca", [c.st("3jca", [c.st("3jca", [d["sS"], d["g1D"], d["sU"]], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, G1, D2, D3)), d["kbK"], d["sm1"]], "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc %s e. _om )" % (D1, G1, D2, D3, KBA, Mm)),
                                    c.st("jca", [sQ, d["kpKB"]], "( %s e. _om /\\ %s )" % (Qq, KPS(KBA, Qq)))], "( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc %s e. _om ) /\\ ( %s e. _om /\\ %s ) )" % (D1, G1, D2, D3, KBA, Mm, Qq, KPS(KBA, Qq))), zk], KLB)
    assert LA == LIFT(KBA, "suc %s" % Mm, "(/)")
    EXQ = "E. q e. %s %s = %s" % (XTl(LA, Qq, G1, "S", "U"), MAPq("q"), ZI)
    ex = c.st("syl", [klb, p.st("kxtliftb", [], "( %s -> %s )" % (KLB, EXQ))], EXQ)
    c.st("sylib", [ex, p.st("cbvrexvw", [p.st("!cong", [], "( q = %s -> ( %s = %s <-> %s = %s ) )" % (WQ, MAPq("q"), ZI, MAPq(WQ), ZI))], "( %s <-> %s )" % (EXQ, KIOZ))], KIOZ)
    p.done()


# ------------------------------------------------------------------ kioval
from k17b import BODJ, KVRIOF_H, KVRIOF, IOB, ATJ, JX
from k16d import FRx, IMG, X0, VT, VTd, MINa, PRP, FSz, ZZ, MO, PGw, X1 as X1z, HH as HHz
from k15b import FCfun, VC, VCbody, FSbody, FIfun, VI
from k15d import fd_of
from k13c import xt0

KIOQ_H = (KIOG_H, ("%s e. %s" % (WQ, XTl(LA, Qq, G1, "S", "U")), "%s = %s" % (MAPq(WQ), ZI)))
WG = lambda e: KIl(e, RV, "S", "U")
MV = WG(MAJt)
ZQ = "( %s KCons %s )" % (WQ, MV)
XJ = "( %s KTu %s )" % (ZC, fJ)
ZQs = lambda t: trep(t, "z'", ZQ)
FCs = FCfun("D", J, SGp)
IVt = "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (CODt, WG("( %s KAg w )" % CODt))
GJI = "( h e. %s |-> if ( A. i e. %s ( ( KI ` ( %s KAg i ) ) ` <. %s , <. h , T >. >. ) = ( %s ` i ) , 1o , (/) ) )" % (D2, Qq, Bs(J), SGp, ZI)
BODI = V.CUl(BD(Cs(J), Pp), fJ, GJI, PARt(ZI, Qq), SGp, "T")
KSJ = "( KSb ` <. %s , suc %s >. )" % (Mm, J)
CUR = V.CUl(RTp, NR, FRx, R0, "S", "U")
KIOV = "( %s = %s /\\ %s e. %s )" % (WG(LBt("R")), WG(RBt), WG(LBt("R")), WG(YBt))


def us1_klo(p):
    omp2 = p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("pwidg", [], "( _om e. _V -> _om e. ~P _om )")], "_om e. ~P _om")
    c = Ctx(p, "i' e. _om")
    v = c.st("syl2anc", [c.st("a1i", [omp2], "_om e. ~P _om"), c.get("i' e. _om"), p.st("kulvp", [], "( ( _om e. ~P _om /\\ i' e. _om ) -> <. 4o , i' >. e. ( KLv ` _om ) )")], "<. 4o , i' >. e. ( KLv ` _om )")
    f = p.st("fmpti", [p.st("eqid", [], "%s = %s" % (US1, US1)), v], "%s : _om --> ( KLv ` _om )" % US1)
    m = p.st("mp2an", [p.st("fvex", [], "( KLv ` _om ) e. _V"), p.st("omex", [], "_om e. _V"), p.st("elmapg", [], "( ( ( KLv ` _om ) e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> ( KLv ` _om ) ) )" % (US1, KLO, US1))],
             "( %s e. %s <-> %s : _om --> ( KLv ` _om ) )" % (US1, KLO, US1))
    return p.st("mpbir", [f, m], "%s e. %s" % (US1, KLO))


def ksb_om(p, c, jM, sM, jo):
    """( H -> ( KSb ` <. M , suc J >. ) e. _om /\\ ( suc J +o KSb ) = M )"""
    sj = c.st("syl", [jo, p.st("peano2", [], "( J e. _om -> suc J e. _om )")], "suc J e. _om")
    ss = c.st("mpd", [jM, c.st("syl", [c.st("syl", [sM, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (Mm, Mm))], "Ord %s" % Mm), p.st("ordsucss", [], "( Ord %s -> ( J e. %s -> suc J C_ %s ) )" % (Mm, Mm, Mm))], "( J e. %s -> suc J C_ %s )" % (Mm, Mm))], "suc J C_ %s" % Mm)
    ex = c.st("mpbid", [ss, c.st("syl2anc", [sj, sM, p.st("nnawordex", [], "( ( suc J e. _om /\\ %s e. _om ) -> ( suc J C_ %s <-> E. y e. _om ( suc J +o y ) = %s ) )" % (Mm, Mm, Mm))], "( suc J C_ %s <-> E. y e. _om ( suc J +o y ) = %s )" % (Mm, Mm))],
               "E. y e. _om ( suc J +o y ) = %s" % Mm)
    G = "( %s e. _om /\\ ( suc J +o %s ) = %s )" % (KSJ, KSJ, Mm)
    c2 = Ctx(p, ((c.t, "y e. _om"), "( suc J +o y ) = %s" % Mm))
    ch = [c.H, tstr((c.t, "y e. _om")), c2.H]
    yo, ey = c2.get("y e. _om"), c2.get("( suc J +o y ) = %s" % Mm)
    k1 = c2.st("syl", [c2.st("eqcomd", [ey], "%s = ( suc J +o y )" % Mm), p.st("!cong", [], "( %s = ( suc J +o y ) -> %s = ( KSb ` <. ( suc J +o y ) , suc J >. ) )" % (Mm, KSJ))], "%s = ( KSb ` <. ( suc J +o y ) , suc J >. )" % KSJ)
    oy = c2.st("eqtrd", [k1, c2.st("syl2anc", [up(p, sj, "suc J e. _om", ch), yo, p.st("ksbadd", [], "( ( suc J e. _om /\\ y e. _om ) -> ( KSb ` <. ( suc J +o y ) , suc J >. ) = y )")], "( KSb ` <. ( suc J +o y ) , suc J >. ) = y")], "%s = y" % KSJ)
    g = c2.st("jca", [c2.st("eqeltrd", [oy, yo], "%s e. _om" % KSJ), c2.st("eqtrd", [c2.st("oveq2d", [oy], "( suc J +o %s ) = ( suc J +o y )" % KSJ), ey], "( suc J +o %s ) = %s" % (KSJ, Mm))], G)
    r = p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( ( suc J +o y ) = %s -> %s ) )" % (tstr((c.t, "y e. _om")), Mm, G))], "( %s -> ( E. y e. _om ( suc J +o y ) = %s -> %s ) )" % (c.H, Mm, G))
    return c.st("mpd", [ex, r], G)


def fd_e(p, c, F, var, val, build, nv="e'"):
    """( H -> F e. FD ) for F = ( var e. D2 |-> val ), through the bound variable nv (the context may bind var);
    build(cz, nv, val_nv) proves ( cz.H -> val_nv e. LW ) in cz = H /\\ nv e. D2"""
    vn = trep(val, var, nv)
    Fn = "( %s e. %s |-> %s )" % (nv, D2, vn)
    cz = Ctx(p, (c.t, "%s e. %s" % (nv, D2)))
    fl = fd_of(p, c, Fn, nv, vn, build(cz, nv, vn))
    cb = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( %s = %s -> %s = %s )" % (nv, var, vn, val))], "%s = %s" % (Fn, F))], "%s = %s" % (Fn, F))
    return c.st("eqeltrrd", [cb, fl], "%s e. %s" % (F, FD))


def gen_kioval():
    p = P("kioval", "At a valuation reached through the binders of rule ` J ` , with a matching valuation of the recursor's index telescope: the left side's body takes the value of the right side's body, in the value of the type's body.")
    c = Ctx(p, KIOQ_H)
    d = iocom(p, c)
    g = c.get
    sS, sT, sU, sD, sP, sQ, sM, sF, sC, jM = [d[k_] for k_ in ("sS", "sT", "sU", "sD", "sP", "sQ", "sM", "sF", "sC", "jM")]
    r0, sgd, jo, sm1, sQ1, spm = d["r0"], d["sgd"], d["jo"], d["sm1"], d["sQ1"], d["spm"]
    qX, mq = g("%s e. %s" % (WQ, XTl(LA, Qq, G1, "S", "U"))), g("%s = %s" % (MAPq(WQ), ZI))
    jV = c.st("elexd", [jM], "J e. _V")
    gD = c.st("simpld", [xtshr_g(p, c, T0, d["tK"], NL, d["nl"], d["tkp"], R0, r0, RV, d["gX"], "S", sS, "U", sU)], "%s e. %s" % (RV, D2))
    qsh = xtshr_g(p, c, LA, d["laK"], Qq, sQ, d["kpLA"], G1, d["g1D"], WQ, qX, "S", sS, "U", sU)
    qD = c.st("simpld", [qsh], "%s e. %s" % (WQ, D2))
    zcD = c.st("simpld", [xtshr_g(p, c, BD(Cs(J), Pp), d["bsK"], fJ, sF, d["kpbs"], GP, d["gpD"], ZC, d["zcB"], SGp, sgd, "U", sU)], "%s e. %s" % (ZC, D2))
    ziD = c.st("simpld", [xtshr_g(p, c, As, d["sA"], NN, nnacl_l(p, c, Pp, sP, Qq, sQ), d["kpA"], R0, r0, ZI, d["ziU"], SGp, sgd, "U", sU)], "%s e. %s" % (ZI, D2))

    def L(cc, chain):
        return lambda lab, st: up(p, lab, st, chain)

    def q_at(cc, chain, o, ol):
        """( cc.H -> ( n' ` o ) = ( ZI ` o ) ) for o e. Q"""
        Lc = L(cc, chain)
        e1 = cc.st("fveq1d", [Lc(mq, "%s = %s" % (MAPq(WQ), ZI))], "( %s ` %s ) = ( %s ` %s )" % (MAPq(WQ), o, ZI, o))
        oo = elnn_l(p, cc, o, ol, Qq, Lc(sQ, "%s e. _om" % Qq))
        MB = lambda x: "( %s ` if ( %s e. %s , %s , ( suc %s +o %s ) ) )" % (WQ, x, Qq, x, Mm, x)
        e2 = fvmpt_at(p, cc, "v", MAPq(WQ), MB, o, oo, p.st("fvex", [], "%s e. _V" % MB(o)))
        e3 = cc.st("fveq2d", [cc.st("iftrued", [ol], "if ( %s e. %s , %s , ( suc %s +o %s ) ) = %s" % (o, Qq, o, Mm, o, o))], "%s = ( %s ` %s )" % (MB(o), WQ, o))
        return cc.st("eqtr3d", [cc.st("eqtrd", [e2, e3], "( %s ` %s ) = ( %s ` %s )" % (MAPq(WQ), o, WQ, o)), e1], "( %s ` %s ) = ( %s ` %s )" % (WQ, o, ZI, o))

    def qs_at(cc, chain, v, vl):
        return V.sh_at(p, cc, WQ, Qq, G1, L(cc, chain)(qsh, "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (WQ, D2, WQ, Qq, G1)), v, vl)
    # ---- the major premise's value (kvapp at the constructor)
    kvj = rsp_at(p, c, "j", "J", Mm, lambda j: "( U ` %s ) = %s" % (Ks(j), VC("D", j, "U")), g(V.KVCALL), jM)
    vcb = c.st("syl3anc", [sD, jV, c.st("elexd", [sU], "U e. _V"), p.st("kvcval", [], "( ( D e. _V /\\ J e. _V /\\ U e. _V ) -> %s = %s )" % (VC("D", "J", "U"), VCbody("D", "J", "U")))], "%s = %s" % (VC("D", "J", "U"), VCbody("D", "J", "U")))
    CUC = V.CUl(Cs(J), NJc, FCs, R0, SGp, "U")
    BS = lambda s_: V.CUl(Cs(J), NJc, FCfun("D", J, s_), R0, s_, "U")
    v2 = c.st("syl", [sgd, p.st("fvmpt", [p.st("!cong", [], "( s = %s -> %s = %s )" % (SGp, BS("s"), CUC)), p.st("eqid", [], "%s = %s" % (VCbody("D", "J", "U"), VCbody("D", "J", "U"))), p.st("fvex", [], "%s e. _V" % CUC)],
                                    "( %s e. %s -> ( %s ` %s ) = %s )" % (SGp, D1, VCbody("D", "J", "U"), SGp, CUC))], "( %s ` %s ) = %s" % (VCbody("D", "J", "U"), SGp, CUC))
    VALc = c.st("eqtrd", [c.st("eqtrd", [c.st("fveq1d", [kvj], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Ks(J), SGp, VC("D", "J", "U"), SGp)), c.st("fveq1d", [vcb], "( %s ` %s ) = ( %s ` %s )" % (VC("D", "J", "U"), SGp, VCbody("D", "J", "U"), SGp))],
                                         "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Ks(J), SGp, VCbody("D", "J", "U"), SGp)), v2], "( ( U ` %s ) ` %s ) = %s" % (Ks(J), SGp, CUC))
    TUz = "<. J , ( z KTu %s ) >." % fJ
    PRz = "if ( %s , (/) , %s )" % (PRP, TUz)
    assert FCs == "( z e. %s |-> %s )" % (D2, PRz)
    jl = c.st("syl", [jo, p.st("kuomlw", [], "( J e. _om -> J e. LW )")], "J e. LW")
    fcD = fd_e(p, c, FCs, "z", PRz, lambda cz, ze, val: cz.st("ifcld", [cz.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"),
                                                                    cz.st("syl3anc", [cz.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ"), up(p, jl, "J e. LW", [c.H, cz.H]),
                                                                                      cz.st("syl2anc", [cz.get("%s e. %s" % (ze, D2)), up(p, sF, "%s e. _om" % fJ, [c.H, cz.H]), p.st("ktulw", [], "( ( %s e. %s /\\ %s e. _om ) -> ( %s KTu %s ) e. LW )" % (ze, D2, fJ, ze, fJ))], "( %s KTu %s ) e. LW" % (ze, fJ)),
                                                                                      p.st("gruop", [], "( ( LW e. Univ /\\ J e. LW /\\ ( %s KTu %s ) e. LW ) -> <. J , ( %s KTu %s ) >. e. LW )" % (ze, fJ, ze, fJ))], "<. J , ( %s KTu %s ) >. e. LW" % (ze, fJ))], "%s e. LW" % val))
    AG1 = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (fJ, RV, ZC)
    K2 = "suc ( %s +o %s )" % (fJ, Mm)
    AG2 = "A. o e. %s ( %s ` ( %s +o o ) ) = ( %s ` ( %s +o o ) )" % (Pp, RV, K2, ZC, fJ)

    def pa1(c2):
        cl = c2.get("c e. %s" % fJ)
        co = elnn_l(p, c2, "c", cl, fJ, up(p, sF, "%s e. _om" % fJ, [c.H, c2.H]))
        return c2.st("eqcomd", [c2.st("eqtrd", [zc_at(p, c2, "c", co), c2.st("fveq2d", [c2.st("iftrued", [cl], "if ( c e. %s , c , ( suc %s +o c ) ) = c" % (fJ, Mm))], "%s = ( %s ` c )" % (ZCB("c"), RV))], "( %s ` c ) = ( %s ` c )" % (ZC, RV))],
                       "( %s ` c ) = ( %s ` c )" % (RV, ZC))
    ag1 = ral_intro(p, c, "o", "c", fJ, lambda o: "( %s ` %s ) = ( %s ` %s )" % (RV, o, ZC, o), pa1)

    def pa2(c2):
        ch = [c.H, c2.H]
        cl = c2.get("c e. %s" % Pp)
        co = elnn_l(p, c2, "c", cl, Pp, up(p, sP, "%s e. _om" % Pp, ch))
        sF2, sm2 = up(p, sF, "%s e. _om" % fJ, ch), up(p, sm1, "suc %s e. _om" % Mm, ch)
        fc = nnacl_l(p, c2, fJ, sF2, "c", co)
        z1 = c2.st("eqtrd", [zc_at(p, c2, "( %s +o c )" % fJ, fc), c2.st("fveq2d", [c2.st("iffalsed", [notin_add(p, c2, fJ, sF2, "c", co)], "if ( ( %s +o c ) e. %s , ( %s +o c ) , ( suc %s +o ( %s +o c ) ) ) = ( suc %s +o ( %s +o c ) )" % (fJ, fJ, fJ, Mm, fJ, Mm, fJ))],
                                                                                  "%s = ( %s ` ( suc %s +o ( %s +o c ) ) )" % (ZCB("( %s +o c )" % fJ), RV, Mm, fJ))], "( %s ` ( %s +o c ) ) = ( %s ` ( suc %s +o ( %s +o c ) ) )" % (ZC, fJ, RV, Mm, fJ))
        n1 = c2.st("syl2anc", [sF2, up(p, sM, "%s e. _om" % Mm, ch), p.st("nnasuc", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o suc %s ) = %s )" % (fJ, Mm, fJ, Mm, K2))], "( %s +o suc %s ) = %s" % (fJ, Mm, K2))
        n2 = c2.st("syl3anc", [sF2, sm2, co, p.st("nnaass", [], "( ( %s e. _om /\\ suc %s e. _om /\\ c e. _om ) -> ( ( %s +o suc %s ) +o c ) = ( %s +o ( suc %s +o c ) ) )" % (fJ, Mm, fJ, Mm, fJ, Mm))], "( ( %s +o suc %s ) +o c ) = ( %s +o ( suc %s +o c ) )" % (fJ, Mm, fJ, Mm))
        n3 = c2.st("eqtr3d", [c2.st("oveq1d", [n1], "( ( %s +o suc %s ) +o c ) = ( %s +o c )" % (fJ, Mm, K2)), n2], "( %s +o c ) = ( %s +o ( suc %s +o c ) )" % (K2, fJ, Mm))
        n4 = c2.st("eqtr4d", [n3, arith_sm(p, c2, "suc %s" % Mm, sm2, fJ, sF2, "c", co)], "( %s +o c ) = ( suc %s +o ( %s +o c ) )" % (K2, Mm, fJ))
        return c2.st("eqtr4d", [c2.st("fveq2d", [n4], "( %s ` ( %s +o c ) ) = ( %s ` ( suc %s +o ( %s +o c ) ) )" % (RV, K2, RV, Mm, fJ)), z1], "( %s ` ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (RV, K2, ZC, fJ))
    ag2 = ral_intro(p, c, "o", "c", Pp, lambda o: "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (RV, K2, o, ZC, fJ, o), pa2)
    k2o = c.st("syl", [nnacl_l(p, c, fJ, sF, Mm, sM), p.st("peano2", [], "( ( %s +o %s ) e. _om -> %s e. _om )" % (fJ, Mm, K2))], "%s e. _om" % K2)
    HJ = "( %s ` J )" % V.CSs
    assert V.OUT(HJ, Pp, fJ, K2) == MAJt
    Htc = (("S e. %s" % D1, "U e. %s" % D3, "U e. %s" % D3), ("( ( U ` ( 1st ` %s ) ) ` %s ) = %s" % (HJ, SGp, CUC), ("%s e. _om" % Pp, "%s e. _om" % fJ, "%s e. KEx" % Cs(J)), (KPS(Cs(J), NJc), "%s e. %s" % (FCs, FD), "%s e. %s" % (ZC, XTl(Cs(J), NJc, R0, SGp, "U")))),
           (("%s e. %s" % (RV, D2), "%s e. _om" % K2), (AG1, AG2)))
    assert Ks(J) == "( 1st ` %s )" % HJ
    hc = V.conj_build_l(p, c, Htc, [sS, sU, sU, VALc, sP, sF, sC, d["kpC"], fcD, d["zcU"], gD, k2o, ag1, ag2])
    mv1 = c.st("syl", [hc, p.st("kvapp", [], "( %s -> %s = ( %s ` %s ) )" % (tstr(Htc), MV, FCs, ZC))], "%s = ( %s ` %s )" % (MV, FCs, ZC))
    JXJ = "<. J , %s >." % XJ
    PRX = "if ( %s , (/) , %s )" % (PRP, JXJ)
    fcz = fvmpt_at(p, c, "z", FCs, lambda z: "if ( %s , (/) , <. J , ( %s KTu %s ) >. )" % (PRP, z, fJ), ZC, zcD, p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "%s e. _V" % JXJ)], "%s e. _V" % PRX), dom=D2)
    mvq = c.st("eqtrd", [mv1, fcz], "%s = %s" % (MV, PRX))
    # ---- the fields lie in the constructor's part of KFs ( ZI )
    IFh = lambda h: "if ( A. i e. %s ( ( KI ` ( %s KAg i ) ) ` <. %s , <. %s , T >. >. ) = ( %s ` i ) , 1o , (/) )" % (Qq, Bs(J), SGp, h, ZI)
    assert GJI == "( h e. %s |-> %s )" % (D2, IFh("h"))
    gjD = fd_e(p, c, GJI, "h", IFh("h"), lambda cz, ze, val: cz.st("a1i", [p.st("ifcli", [V.lw1o(p), p.st("lw0", [], "(/) e. LW")], "%s e. LW" % val)], "%s e. LW" % val))
    CNDz = lambda i: "( ( KI ` ( %s KAg %s ) ) ` <. %s , <. %s , T >. >. ) = ( %s ` %s )" % (Bs(J), i, SGp, ZC, ZI, i)

    def pcnd(c2):
        cl = c2.get("c e. %s" % Qq)
        co = elnn_l(p, c2, "c", cl, Qq, up(p, sQ, "%s e. _om" % Qq, [c.H, c2.H]))
        return c2.st("eqcomd", [c2.st("eqtrd", [zi_at(p, c2, "c", co), c2.st("iftrued", [cl], "%s = %s" % (ZIB("c"), KIl("( %s KAg c )" % Bs(J), ZC, SGp, "T")))], "( %s ` c ) = %s" % (ZI, KIl("( %s KAg c )" % Bs(J), ZC, SGp, "T")))], CNDz("c"))
    cnd = ral_intro(p, c, "i", "c", Qq, CNDz, pcnd)
    gz1 = c.st("eqtrd", [fvmpt_at(p, c, "h", GJI, IFh, ZC, zcD, p.st("ifex", [p.st("1oex", [], "1o e. _V"), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % IFh(ZC)), dom=D2), c.st("iftrued", [cnd], "%s = 1o" % IFh(ZC))], "( %s ` %s ) = 1o" % (GJI, ZC))
    gz0 = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), gz1], "(/) e. ( %s ` %s )" % (GJI, ZC))
    zcP, _ = rw(p, c, d["zcBT"], "%s e. %s" % (ZC, XTl(BD(Cs(J), Pp), fJ, GP, SGp, "T")), c.st("eqcomd", [d["pzi"]], "%s = %s" % (GP, PARt(ZI, Qq))), GP, PARt(ZI, Qq))
    pziD = c.st("eqeltrd", [d["pzi"], d["gpD"]], "%s e. %s" % (PARt(ZI, Qq), D2))
    TUB = lambda e, r: "( %s -> A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s ) )" % (KPS(e, fJ), XTl(e, fJ, r, SGp, "T"), GJI, fJ, V.CUl(e, fJ, GJI, r, SGp, "T"))
    CTX = "( ( %s e. %s /\\ T e. %s ) /\\ %s e. %s )" % (SGp, D1, D3, GJI, FD)
    tu1 = V.ral2_inst(p, c, "kcutu", fJ, sF, CTX, c.st("jca", [c.st("jca", [sgd, sT], "( %s e. %s /\\ T e. %s )" % (SGp, D1, D3)), gjD], CTX), "KEx", D2, TUB, BD(Cs(J), Pp), d["bsK"], PARt(ZI, Qq), pziD)
    tu2 = c.st("mpd", [d["kpbs"], tu1], "A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s )" % (XTl(BD(Cs(J), Pp), fJ, PARt(ZI, Qq), SGp, "T"), GJI, fJ, BODI))
    tu3 = rsp_at(p, c, "q", ZC, XTl(BD(Cs(J), Pp), fJ, PARt(ZI, Qq), SGp, "T"), lambda q: "( (/) e. ( %s ` %s ) -> ( %s KTu %s ) e. %s )" % (GJI, q, q, fJ, BODI), tu2, zcP)
    xjB = c.st("mpd", [gz0, tu3], "%s e. %s" % (XJ, BODI))
    # ---- the valuation z' = n' KCons m
    xjL = c.st("syl2anc", [zcD, sF, p.st("ktulw", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. LW )" % (ZC, D2, fJ, XJ))], "%s e. LW" % XJ)
    jxL = c.st("syl3anc", [c.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ"), jl, xjL, p.st("gruop", [], "( ( LW e. Univ /\\ J e. LW /\\ %s e. LW ) -> %s e. LW )" % (XJ, JXJ))], "%s e. LW" % JXJ)
    prL = c.st("ifcld", [c.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), jxL], "%s e. LW" % PRX)
    mvL = c.st("eqeltrd", [mvq, prL], "%s e. LW" % MV)
    zqD = c.st("syl2anc", [qD, mvL, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (WQ, D2, MV, ZQ, D2))], "%s e. %s" % (ZQ, D2))
    qV, mV = p.st("vex", [], "%s e. _V" % WQ), p.st("fvex", [], "%s e. _V" % MV)
    zq0 = c.st("a1i", [p.st("mp2an", [qV, mV, p.st("kconsv0", [], "( ( %s e. _V /\\ %s e. _V ) -> ( %s ` (/) ) = %s )" % (WQ, MV, ZQ, MV))], "( %s ` (/) ) = %s" % (ZQ, MV))], "( %s ` (/) ) = %s" % (ZQ, MV))
    X1q, HHq, ZZq = ZQs(X1z), ZQs(HHz), ZQs(ZZ)

    def one_add(cc, u, ul):
        cm = cc.st("syl2anc", [cc.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), ul, p.st("nnacom", [], "( ( 1o e. _om /\\ %s e. _om ) -> ( 1o +o %s ) = ( %s +o 1o ) )" % (u, u, u))], "( 1o +o %s ) = ( %s +o 1o )" % (u, u))
        return cc.st("eqtrd", [cm, cc.st("syl", [cc.st("syl", [ul, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (u, u))], "%s e. On" % u), p.st("oa1suc", [], "( %s e. On -> ( %s +o 1o ) = suc %s )" % (u, u, u))], "( %s +o 1o ) = suc %s" % (u, u))], "( 1o +o %s ) = suc %s" % (u, u))
    cu = Ctx(p, (c.t, "u' e. _om"))
    x1a = p.st("mpteq2dva", [cu.st("fveq2d", [one_add(cu, "u'", cu.get("u' e. _om"))], "( %s ` ( 1o +o u' ) ) = ( %s ` suc u' )" % (ZQ, ZQ))], "( %s -> %s = ( u' e. _om |-> ( %s ` suc u' ) ) )" % (c.H, X1q, ZQ))
    x1b = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( u' = v -> ( %s ` suc u' ) = ( %s ` suc v ) )" % (ZQ, ZQ))], "( u' e. _om |-> ( %s ` suc u' ) ) = ( v e. _om |-> ( %s ` suc v ) )" % (ZQ, ZQ))], "( u' e. _om |-> ( %s ` suc u' ) ) = ( v e. _om |-> ( %s ` suc v ) )" % (ZQ, ZQ))
    x1c = c.st("syl2anc", [qD, mvL, p.st("kushcons", [], "( ( %s e. %s /\\ %s e. LW ) -> ( v e. _om |-> ( %s ` suc v ) ) = %s )" % (WQ, D2, MV, ZQ, WQ))], "( v e. _om |-> ( %s ` suc v ) ) = %s" % (ZQ, WQ))
    x1q = c.st("eqtrd", [c.st("eqtrd", [x1a, x1b], "%s = ( v e. _om |-> ( %s ` suc v ) )" % (X1q, ZQ)), x1c], "%s = %s" % (X1q, WQ))
    ZZn = "( q' e. _om |-> ( %s ` if ( q' e. %s , q' , ( suc %s +o q' ) ) ) )" % (WQ, Qq, Mm)
    zz1 = c.st("syl", [x1q, p.st("!cong", [], "( %s = %s -> %s = %s )" % (X1q, WQ, ZZq, ZZn))], "%s = %s" % (ZZq, ZZn))
    zz2 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( q' = v -> ( %s ` if ( q' e. %s , q' , ( suc %s +o q' ) ) ) = ( %s ` if ( v e. %s , v , ( suc %s +o v ) ) ) )" % (WQ, Qq, Mm, WQ, Qq, Mm))], "%s = %s" % (ZZn, MAPq(WQ)))], "%s = %s" % (ZZn, MAPq(WQ)))
    zzq = c.st("eqtrd", [c.st("eqtrd", [zz1, zz2], "%s = %s" % (ZZq, MAPq(WQ))), mq], "%s = %s" % (ZZq, ZI))

    def hh_at(x, xl):
        """( H -> ( HH(z') ` x ) = ( r' ` ( fJ +o x ) ) )"""
        h1 = fvmpt_at(p, c, "t'", HHq, lambda t: "( %s ` ( %s +o %s ) )" % (X1q, Qq, t), x, xl, p.st("fvex", [], "( %s ` ( %s +o %s ) ) e. _V" % (X1q, Qq, x)))
        h2 = c.st("fveq1d", [x1q], "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (X1q, Qq, x, WQ, Qq, x))
        h3 = qs_at(c, [c.H], x, xl)
        h4 = g1_at(p, c, x, xl)
        return c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [h1, h2], "( %s ` %s ) = ( %s ` ( %s +o %s ) )" % (HHq, x, WQ, Qq, x)), h3], "( %s ` %s ) = ( %s ` %s )" % (HHq, x, G1, x)), h4], "( %s ` %s ) = %s" % (HHq, x, G1B(x)))
    ks = ksb_om(p, c, jM, sM, jo)
    ksO = c.st("simpld", [ks], "%s e. _om" % KSJ)
    minq = hh_at(KSJ, ksO)
    moq = hh_at(Mm, sM)
    assert ZQs(MINa("J")) == "( %s ` %s )" % (HHq, KSJ) and ZQs(MO) == "( %s ` %s )" % (HHq, Mm)
    # z' reached through the recursor's binders
    kpRP = kps_le_n(p, c, RTp, Pp, SPM, None, None, c.st("sseqtrd", [sswrd(p, c, Pp, sP, "suc %s" % Mm, sm1), d["nas"]], "%s C_ %s" % (Pp, SPM)), d["kpRS"])
    bc = c.st("syl2anc", [c.st("jca", [d["rtK"], kpRP], "( %s e. KEx /\\ %s )" % (RTp, KPS(RTp, Pp))), c.st("jca", [sP, sm1], "( %s e. _om /\\ suc %s e. _om )" % (Pp, Mm)),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ suc %s e. _om ) ) -> %s = %s )" % (RTp, KPS(RTp, Pp), Pp, Mm, BD(BD(RTp, Pp), "suc %s" % Mm), BD(RTp, "( %s +o suc %s )" % (Pp, Mm))))],
               "%s = %s" % (BD(BD(RTp, Pp), "suc %s" % Mm), BD(RTp, "( %s +o suc %s )" % (Pp, Mm))))
    b1 = c.st("fveq1d", [c.st("fveq2d", [d["bdP"]], "( KBd ` %s ) = ( KBd ` %s )" % (BD(RTp, Pp), PIT))], "%s = %s" % (BD(BD(RTp, Pp), "suc %s" % Mm), BD(PIT, "suc %s" % Mm)))
    b2 = c.st("syl", [sM, p.st("kbdsuc", [exl(p, MTp), exl(p, CH)], "( %s e. _om -> %s = %s )" % (Mm, BD(PIT, "suc %s" % Mm), BD(CH, Mm)))], "%s = %s" % (BD(PIT, "suc %s" % Mm), BD(CH, Mm)))
    bR = c.st("eqtrd", [c.st("eqtr3d", [bc, c.st("eqtrd", [c.st("eqtrd", [b1, b2], "%s = %s" % (BD(BD(RTp, Pp), "suc %s" % Mm), BD(CH, Mm))), d["bdC"]], "%s = %s" % (BD(BD(RTp, Pp), "suc %s" % Mm), IDXp))],
                                    "%s = %s" % (BD(RTp, "( %s +o suc %s )" % (Pp, Mm)), IDXp)), c.st("a1i", [p.st("eqid", [], "%s = %s" % (IDXp, IDXp))], "%s = %s" % (IDXp, IDXp))], "%s = %s" % (BD(RTp, "( %s +o suc %s )" % (Pp, Mm)), IDXp))
    bRS, _ = rw(p, c, bR, "%s = %s" % (BD(RTp, "( %s +o suc %s )" % (Pp, Mm)), IDXp), d["nas"], "( %s +o suc %s )" % (Pp, Mm), SPM)
    dmLI = ral_intro(p, c, "k", "c", Qq, lambda k: "%s = %s" % (DM(LA, k), DM(IDXp, k)),
                     lambda c2: c2.st("eqcomd", [rsp_at(p, c2, "k", "c", Qq, lambda k: "%s = %s" % (DM(IDXp, k), DM(LA, k)), up(p, d["dmI"], "A. k e. %s %s = %s" % (Qq, DM(IDXp, "k"), DM(LA, "k")), [c.H, c2.H]), c2.get("c e. %s" % Qq))], "%s = %s" % (DM(LA, "c"), DM(IDXp, "c"))))
    xLI = kxtdm_inst(p, c, LA, d["laK"], IDXp, d["idK"], Qq, sQ, d["kpLA"], d["kpI"], dmLI, G1, d["g1D"])
    qI = c.st("eleqtrd", [qX, xLI], "%s e. %s" % (WQ, XTl(IDXp, Qq, G1, "S", "U")))
    from k16b import BODYs
    o1p, o23 = V.pi_parts(p, c, PMB, MAJs, BODYs)
    dmIQ = c.st("eqtrd", [c.st("fveq2d", [c.st("fveq2d", [d["bdI"]], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(IDXp, Qq), PMB))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(IDXp, Qq), PMB)), c.st("a1i", [o23], "( 1st ` ( 2nd ` %s ) ) = %s" % (PMB, MAJs))], "%s = %s" % (DM(IDXp, Qq), MAJs))
    # the value of MAJs at n' ( kvapp at the type former )
    kv = kvi_val(p, c, d)
    QM = "suc ( %s +o %s )" % (Qq, Mm)
    qmo = c.st("syl", [nnacl_l(p, c, Qq, sQ, Mm, sM), p.st("peano2", [], "( ( %s +o %s ) e. _om -> %s e. _om )" % (Qq, Mm, QM))], "%s e. _om" % QM)
    AQ1 = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (Qq, WQ, ZI)
    AQ2 = "A. o e. %s ( %s ` ( %s +o o ) ) = ( %s ` ( %s +o o ) )" % (Pp, WQ, QM, ZI, Qq)
    aq1 = ral_intro(p, c, "o", "c", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (WQ, o, ZI, o), lambda c2: q_at(c2, [c.H, c2.H], "c", c2.get("c e. %s" % Qq)))

    def paq2(c2):
        ch = [c.H, c2.H]
        cl = c2.get("c e. %s" % Pp)
        co = elnn_l(p, c2, "c", cl, Pp, up(p, sP, "%s e. _om" % Pp, ch))
        sQ2, sM2, sm2 = up(p, sQ, "%s e. _om" % Qq, ch), up(p, sM, "%s e. _om" % Mm, ch), up(p, sm1, "suc %s e. _om" % Mm, ch)
        n1 = c2.st("syl2anc", [sQ2, sM2, p.st("nnasuc", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o suc %s ) = %s )" % (Qq, Mm, Qq, Mm, QM))], "( %s +o suc %s ) = %s" % (Qq, Mm, QM))
        n2 = c2.st("syl3anc", [sQ2, sm2, co, p.st("nnaass", [], "( ( %s e. _om /\\ suc %s e. _om /\\ c e. _om ) -> ( ( %s +o suc %s ) +o c ) = ( %s +o ( suc %s +o c ) ) )" % (Qq, Mm, Qq, Mm, Qq, Mm))], "( ( %s +o suc %s ) +o c ) = ( %s +o ( suc %s +o c ) )" % (Qq, Mm, Qq, Mm))
        n3 = c2.st("eqtr3d", [c2.st("oveq1d", [n1], "( ( %s +o suc %s ) +o c ) = ( %s +o c )" % (Qq, Mm, QM)), n2], "( %s +o c ) = ( %s +o ( suc %s +o c ) )" % (QM, Qq, Mm))
        mc = nnacl_l(p, c2, "suc %s" % Mm, sm2, "c", co)
        e1 = c2.st("fveq2d", [n3], "( %s ` ( %s +o c ) ) = ( %s ` ( %s +o ( suc %s +o c ) ) )" % (WQ, QM, WQ, Qq, Mm))
        e2 = qs_at(c2, ch, "( suc %s +o c )" % Mm, mc)
        e3 = fvmpt_at(p, c2, "w", GP, lambda w: "( %s ` ( suc %s +o %s ) )" % (G1, Mm, w), "c", co, p.st("fvex", [], "( %s ` ( suc %s +o c ) ) e. _V" % (G1, Mm)))
        e4 = c2.st("fveq1d", [up(p, d["pzi"], "%s = %s" % (PARt(ZI, Qq), GP), ch)], "( %s ` c ) = ( %s ` c )" % (PARt(ZI, Qq), GP))
        e5 = fvmpt_at(p, c2, "w", PARt(ZI, Qq), lambda w: "( %s ` ( %s +o %s ) )" % (ZI, Qq, w), "c", co, p.st("fvex", [], "( %s ` ( %s +o c ) ) e. _V" % (ZI, Qq)))
        t = c2.st("eqtrd", [c2.st("eqtrd", [e1, e2], "( %s ` ( %s +o c ) ) = ( %s ` ( suc %s +o c ) )" % (WQ, QM, G1, Mm)), c2.st("eqcomd", [e3], "( %s ` ( suc %s +o c ) ) = ( %s ` c )" % (G1, Mm, GP))], "( %s ` ( %s +o c ) ) = ( %s ` c )" % (WQ, QM, GP))
        return c2.st("eqtrd", [c2.st("eqtr4d", [t, e4], "( %s ` ( %s +o c ) ) = ( %s ` c )" % (WQ, QM, PARt(ZI, Qq))), e5], "( %s ` ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (WQ, QM, ZI, Qq))
    aq2 = ral_intro(p, c, "o", "c", Pp, lambda o: "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (WQ, QM, o, ZI, Qq, o), paq2)
    FIp = V.FIp
    Ht = (("S e. %s" % D1, "U e. %s" % D3, "T e. %s" % D3), ("( ( U ` ( 1st ` ( 1st ` D ) ) ) ` %s ) = %s" % (SGp, kv["CUSp"]), ("%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. KEx" % As), (KPS(As, NN), "%s e. %s" % (FIp, FD), "%s e. %s" % (ZI, XTl(As, NN, R0, SGp, "T")))),
          (("%s e. %s" % (WQ, D2), "%s e. _om" % QM), (AQ1, AQ2)))
    hm = V.conj_build_l(p, c, Ht, [sS, sU, sT, kv["VALm"], sP, sQ, d["sA"], d["kpA"], kv["fiD"], d["ziT"], qD, qmo, aq1, aq2])
    assert V.MAJs == V.OUT("( 1st ` D )", Pp, Qq, QM)
    mjv = c.st("syl", [hm, p.st("kvapp", [], "( %s -> %s = ( %s ` %s ) )" % (tstr(Ht), KIl(MAJs, WQ, "S", "U"), FIp, ZI))], "%s = ( %s ` %s )" % (KIl(MAJs, WQ, "S", "U"), FIp, ZI))
    FSI = FSz(ZI)
    IFI = "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRP, FSI, FSI)
    fiz = fvmpt_at(p, c, "z", FIp, lambda z: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRP, FSz(z), FSz(z)), ZI, ziD,
                   p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % FSI), p.st("fvex", [], "%s e. _V" % FSI)], "%s e. _V" % IFI), dom=D2)
    # < J , XJ > e. KFs ( ZI )
    FBI = FSbody("D", SGp, "T", ZI)
    BODo = FBI[len("LamL o e. %s " % Mm):]
    Bmo = lambda m_: trep(BODo, "o", m_)
    assert Bmo("J") == BODI, (Bmo("J"), BODI)
    UUI = "U_ o e. %s ( { o } X. %s )" % (Mm, BODo)
    jsn = c.st("syl", [jV, p.st("snidg", [], "( J e. _V -> J e. { J } )")], "J e. { J }")
    j1 = c.st("opelxpd", [jsn, xjB], "%s e. ( { J } X. %s )" % (JXJ, BODI))
    j2 = c.st("syl2anc", [jM, j1, p.st("rspcev", [p.st("!cong", [], "( o = J -> ( %s e. ( { o } X. %s ) <-> %s e. ( { J } X. %s ) ) )" % (JXJ, BODo, JXJ, BODI))],
                                         "( ( J e. %s /\\ %s e. ( { J } X. %s ) ) -> E. o e. %s %s e. ( { o } X. %s ) )" % (Mm, JXJ, BODI, Mm, JXJ, BODo))], "E. o e. %s %s e. ( { o } X. %s )" % (Mm, JXJ, BODo))
    j3 = c.st("sylibr", [j2, p.st("eliun", [], "( %s e. %s <-> E. o e. %s %s e. ( { o } X. %s ) )" % (JXJ, UUI, Mm, JXJ, BODo))], "%s e. %s" % (JXJ, UUI))
    fsv = c.st("syl2anc", [c.st("jca", [sD, c.st("elexd", [sgd], "%s e. _V" % SGp)], "( D e. _V /\\ %s e. _V )" % SGp), c.st("jca", [c.st("elexd", [sT], "T e. _V"), c.st("elexd", [ziD], "%s e. _V" % ZI)], "( T e. _V /\\ %s e. _V )" % ZI),
                           p.st("kfsval", [], "( ( ( D e. _V /\\ %s e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (SGp, ZI, FSI, FBI))], "%s = %s" % (FSI, FBI))
    jxF = c.st("eleqtrrd", [c.st("eleqtrrd", [j3, c.st("a1i", [p.st("df-laml", [], "%s = %s" % (FBI, UUI))], "%s = %s" % (FBI, UUI))], "%s e. %s" % (JXJ, FBI)), fsv], "%s e. %s" % (JXJ, FSI))
    # m e. FIp ` ZI
    cp_ = Ctx(p, (c.t, PRP))
    chp = [c.H, cp_.H]
    m0 = cp_.st("eqtrd", [up(p, mvq, "%s = %s" % (MV, PRX), chp), cp_.st("iftrued", [cp_.get(PRP)], "%s = (/)" % PRX)], "%s = (/)" % MV)
    fsn = cp_.st("neneqd", [cp_.st("ne0d", [up(p, jxF, "%s e. %s" % (JXJ, FSI), chp)], "%s =/= (/)" % FSI)], "-. %s = (/)" % FSI)
    iv = cp_.st("eqtrd", [cp_.st("iftrued", [cp_.get(PRP)], "%s = if ( %s = (/) , (/) , 1o )" % (IFI, FSI)), cp_.st("iffalsed", [fsn], "if ( %s = (/) , (/) , 1o ) = 1o" % FSI)], "%s = 1o" % IFI)
    mP = cp_.st("eleqtrrd", [cp_.st("eqeltrd", [m0, cp_.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o")], "%s e. 1o" % MV), iv], "%s e. %s" % (MV, IFI))
    cn_ = Ctx(p, (c.t, "-. %s" % PRP))
    chn = [c.H, cn_.H]
    m1 = cn_.st("eqtrd", [up(p, mvq, "%s = %s" % (MV, PRX), chn), cn_.st("iffalsed", [cn_.get("-. %s" % PRP)], "%s = %s" % (PRX, JXJ))], "%s = %s" % (MV, JXJ))
    mN = cn_.st("eleqtrrd", [cn_.st("eqeltrd", [m1, up(p, jxF, "%s e. %s" % (JXJ, FSI), chn)], "%s e. %s" % (MV, FSI)), cn_.st("iffalsed", [cn_.get("-. %s" % PRP)], "%s = %s" % (IFI, FSI))], "%s e. %s" % (MV, IFI))
    mI0 = p.st("pm2.61dan", [mP, mN], "( %s -> %s e. %s )" % (c.H, MV, IFI))
    mI1 = c.st("eleqtrrd", [mI0, c.st("eqtrd", [mjv, fiz], "%s = %s" % (KIl(MAJs, WQ, "S", "U"), IFI))], "%s e. %s" % (MV, KIl(MAJs, WQ, "S", "U")))
    DMQ = DM(IDXp, Qq)
    mI2, _ = rw(p, c, mI1, "%s e. %s" % (MV, KIl(MAJs, WQ, "S", "U")), c.st("eqcomd", [dmIQ], "%s = %s" % (MAJs, DMQ)), MAJs, DMQ)
    mI = c.st("elind", [mI2, mvL], "%s e. ( %s i^i LW )" % (MV, KIl(DMQ, WQ, "S", "U")))
    # snoc through the index telescope
    SNH = "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, G1, D2, D3, IDXp, Qq, KPS(IDXp, "suc %s" % Qq))
    AY = lambda gg: "( %s i^i LW )" % KIl(DMQ, gg, "S", "U")
    UY = lambda gg: "U_ y e. %s { ( %s KCons y ) }" % (AY(gg), gg)
    UG = "U_ g e. %s %s" % (XTl(IDXp, Qq, G1, "S", "U"), UY("g"))
    sn = c.st("syl", [c.st("jca", [c.st("3jca", [sS, d["g1D"], sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, G1, D2, D3)), c.st("3jca", [d["idK"], sQ, d["kpIs"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (IDXp, Qq, KPS(IDXp, "suc %s" % Qq)))], SNH),
                      p.st("kxtsnoc", [], "( %s -> %s = %s )" % (SNH, XTl(IDXp, "suc %s" % Qq, G1, "S", "U"), UG))], "%s = %s" % (XTl(IDXp, "suc %s" % Qq, G1, "S", "U"), UG))
    s1 = c.st("syl", [mI, p.st("ssiun2s", [p.st("!cong", [], "( y = %s -> { ( %s KCons y ) } = { %s } )" % (MV, WQ, ZQ))], "( %s e. %s -> { %s } C_ %s )" % (MV, AY(WQ), ZQ, UY(WQ)))], "{ %s } C_ %s" % (ZQ, UY(WQ)))
    s2 = c.st("syl", [qI, p.st("ssiun2s", [p.st("!cong", [], "( g = %s -> %s = %s )" % (WQ, UY("g"), UY(WQ)))], "( %s e. %s -> %s C_ %s )" % (WQ, XTl(IDXp, Qq, G1, "S", "U"), UY(WQ), UG))], "%s C_ %s" % (UY(WQ), UG))
    zin = c.st("sseldd", [c.st("sstrd", [s1, s2], "{ %s } C_ %s" % (ZQ, UG)), c.st("a1i", [p.st("snid", [p.st("ovex", [], "%s e. _V" % ZQ)], "%s e. { %s }" % (ZQ, ZQ))], "%s e. { %s }" % (ZQ, ZQ))], "%s e. %s" % (ZQ, UG))
    zqB0 = c.st("eleqtrrd", [zin, sn], "%s e. %s" % (ZQ, XTl(IDXp, "suc %s" % Qq, G1, "S", "U")))
    zqB, _ = rw(p, c, zqB0, "%s e. %s" % (ZQ, XTl(IDXp, "suc %s" % Qq, G1, "S", "U")), c.st("eqcomd", [bRS], "%s = %s" % (IDXp, BD(RTp, SPM))), IDXp, BD(RTp, SPM))
    zqJ = kxtjoin_inst(p, c, RTp, d["rtK"], d["kpRS"], SPM, spm, "suc %s" % Qq, sQ1, R0, r0, G1, d["g1R"], ZQ, zqB, "S", sS, "U", sU)
    zqX, _ = rw(p, c, zqJ, "%s e. %s" % (ZQ, XTl(RTp, "( %s +o suc %s )" % (SPM, Qq), R0, "S", "U")), d["nrq"], "( %s +o suc %s )" % (SPM, Qq), NR)
    # ---- the recursor's body at z' ( kvriof )
    KFX = trep(KVRIOF, "X", XJ)
    hf = c.st("3jca", [g(tstr((HD_t, "U e. %s" % D3))), g(tstr(SEMH)), jM], tstr(KVRIOF_H))
    kf = c.st("syl", [hf, p.st("kvriof", [], "( %s -> %s )" % (tstr(KVRIOF_H), KFX))], KFX)
    IOX = lambda z: trep(IOB(z), "X", XJ)
    assert KFX == "A. z' e. %s %s" % (V.XTl(RTp, NR, R0, "S", "U"), IOX("z'"))
    io = rsp_at(p, c, "z'", ZQ, V.XTl(RTp, NR, R0, "S", "U"), IOX, kf, zqX)
    BJQ = ZQs(BODJ)
    assert BJQ.replace(ZZq, ZI) == BODI
    bq = c.st("syl", [zzq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (ZZq, ZI, BJQ, BODI))], "%s = %s" % (BJQ, BODI))
    xq = c.st("eleqtrrd", [xjB, bq], "%s e. %s" % (XJ, BJQ))
    z0q = c.st("eqtrd", [zq0, mvq], "( %s ` (/) ) = %s" % (ZQ, PRX))
    ATQ = trep(ZQs(ATJ), "X", XJ)
    IMQ = ZQs(IMG(X0))
    FRQ = "( %s ` %s )" % (FRx, ZQ)
    ioc = c.st("mpd", [c.st("jca", [xq, z0q], "( %s e. %s /\\ ( %s ` (/) ) = %s )" % (XJ, BJQ, ZQ, PRX)), io], "( %s = %s /\\ %s e. %s )" % (FRQ, ATQ, FRQ, IMQ))
    frA, frI = c.st("simpld", [ioc], "%s = %s" % (FRQ, ATQ)), c.st("simprd", [ioc], "%s e. %s" % (FRQ, IMQ))
    # ---- the left side's body
    sR = g("R e. _om")
    recK = c.st("syl2anc", [sR, c.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( R e. _om /\\ %s e. %s ) -> %s e. KEx )" % (US1, KLO, RECt("R")))], "%s e. KEx" % RECt("R"))
    hrK = c.st("syl3anc", [recK, spm, sF, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (RECt("R"), SPM, fJ, HREC("R")))], "%s e. KEx" % HREC("R"))
    IT2 = lambda o: trep(A.IT2L(o), "L", Mm)
    spaC = ral_intro(p, c, "o", "c", Qq, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (CODt, o),
                     lambda c2: c2.st("simpld", [rsp_at(p, c2, "o", "c", Qq, IT2, up(p, d["sp2"], "A. o e. %s %s" % (Qq, IT2("o")), [c.H, c2.H]), c2.get("c e. %s" % Qq))], "( 1st ` ( %s KSp c ) ) = 3o" % CODt))
    SRU = "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, RV, D2, D3)
    sru = c.st("3jca", [sS, gD, sU], SRU)

    def kirs_at(H_, Hl):
        KR = "( %s e. KEx /\\ %s = %s )" % (RS(CODt, Qq, H_), WG(RS(CODt, Qq, H_)), AW(WG(H_), Qq, IVt))
        lab = c.st("syl2anc", [c.st("jca", [sru, Hl], "( %s /\\ %s e. KEx )" % (SRU, H_)), c.st("3jca", [d["blK"], sQ, spaC], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CODt, Qq, SPA(CODt, Qq))),
                               p.st("kirs", [], "( ( ( %s /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (SRU, H_, CODt, Qq, SPA(CODt, Qq), KR))], KR)
        return c.st("simpld", [lab], "%s e. KEx" % RS(CODt, Qq, H_)), c.st("simprd", [lab], "%s = %s" % (WG(RS(CODt, Qq, H_)), AW(WG(H_), Qq, IVt)))

    def kiat_at(A_, B_):
        return c.st("syl", [sru, p.st("kiat", [exl(p, A_), exl(p, B_)], "( %s -> %s = ( %s \" { %s } ) )" % (SRU, WG("<. 3o , <. %s , %s >. >." % (A_, B_)), WG(A_), WG(B_)))], "%s = ( %s \" { %s } )" % (WG("<. 3o , <. %s , %s >. >." % (A_, B_)), WG(A_), MV))
    rsK, rsv = kirs_at(HREC("R"), hrK)
    la1 = kiat_at(RS(CODt, Qq, HREC("R")), MAJt)
    assert LBt("R") == "<. 3o , <. %s , %s >. >." % (RS(CODt, Qq, HREC("R")), MAJt)
    GW = "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (RV, fJ)
    kb = V.kiba_inst(p, c, RECt("R"), p.st("opex", [], "%s e. _V" % RECt("R")), SPM, spm, fJ, sF, RV, gD, t="U")
    cbG = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = b' -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o b' ) ) )" % (RV, fJ, RV, fJ))], "%s = %s" % (GW, G1))], "%s = %s" % (GW, G1))
    kb2 = c.st("eqtrd", [kb, c.st("fveq2d", [c.st("opeq2d", [c.st("opeq2d", [cbG], "<. %s , %s >. = <. %s , %s >." % (SPM, GW, SPM, G1))], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (WG(RECt("R")), SPM, GW, WG(RECt("R")), SPM, G1))],
                                          "%s = %s" % (AW(WG(RECt("R")), SPM, GW), AW(WG(RECt("R")), SPM, G1)))], "%s = %s" % (WG(HREC("R")), AW(WG(RECt("R")), SPM, G1)))
    # the recursor constant's value
    IFR = "if ( R e. _V , R , (/) )"
    LVn = lambda U_: "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) )" % U_
    us1V = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % US1)
    ki0 = c.st("syl", [sru, p.st("kict", [p.st("elimel", [p.st("0ex", [], "(/) e. _V")], "%s e. _V" % IFR), us1V],
                                 "( %s -> ( ( KI ` <. 2o , <. %s , %s >. >. ) ` <. S , <. %s , U >. >. ) = ( ( U ` %s ) ` %s ) )" % (SRU, IFR, US1, RV, IFR, LVn(US1)))],
               "( ( KI ` <. 2o , <. %s , %s >. >. ) ` <. S , <. %s , U >. >. ) = ( ( U ` %s ) ` %s )" % (IFR, US1, RV, IFR, LVn(US1)))
    rif = c.st("iftrued", [c.st("elexd", [sR], "R e. _V")], "%s = R" % IFR)
    ki1, _ = rw(p, c, ki0, "( ( KI ` <. 2o , <. %s , %s >. >. ) ` <. S , <. %s , U >. >. ) = ( ( U ` %s ) ` %s )" % (IFR, US1, RV, IFR, LVn(US1)), rif, IFR, "R")
    e1 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , i >. = <. 4o , i' >. )")], "%s = %s" % (A.U1o, US1))
    lv0 = c.st("syl", [sS, p.st("klvid", [], "( S e. %s -> %s = S )" % (D1, LVn(A.U1o)))], "%s = S" % LVn(A.U1o))
    lv, _ = rw(p, c, lv0, "%s = S" % LVn(A.U1o), c.st("a1i", [e1], "%s = %s" % (A.U1o, US1)), A.U1o, US1)
    ki2 = c.st("eqtrd", [ki1, c.st("fveq2d", [lv], "( ( U ` R ) ` %s ) = ( ( U ` R ) ` S )" % LVn(US1))], "%s = ( ( U ` R ) ` S )" % WG(RECt("R")))
    VRS = "( %s ` S )" % V.VR("D", "T", "U")
    ur1 = c.st("fveq1d", [g(UR)], "( ( U ` R ) ` S ) = %s" % VRS)
    vrb = c.st("syl3anc", [sD, c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sU], "U e. _V"), p.st("kvrval", [], "( ( D e. _V /\\ T e. _V /\\ U e. _V ) -> %s = %s )" % (V.VR("D", "T", "U"), V.VRbody("D", "T", "U")))],
               "%s = %s" % (V.VR("D", "T", "U"), V.VRbody("D", "T", "U")))
    BSv = lambda s_: "( ( KCu ` ( KRt ` D ) ) ` <. %s , <. %s , <. %s , <. %s , U >. >. >. >. )" % (NR, V.vr_terms("D", s_, "T", "U")["FR"], s_, R0)
    assert V.VRbody("D", "T", "U") == "( s e. %s |-> %s )" % (D1, BSv("s"))
    vr2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (BSv("s"), BSv("S"))), p.st("eqid", [], "%s = %s" % (V.VRbody("D", "T", "U"), V.VRbody("D", "T", "U"))), p.st("fvex", [], "%s e. _V" % BSv("S"))],
                                    "( S e. %s -> ( %s ` S ) = %s )" % (D1, V.VRbody("D", "T", "U"), BSv("S")))], "( %s ` S ) = %s" % (V.VRbody("D", "T", "U"), BSv("S")))
    krt = c.st("syl", [sD, p.st("krtp", [], "( D e. _V -> ( KRt ` D ) = %s )" % RTp)], "( KRt ` D ) = %s" % RTp)
    assert BSv("S").replace("( KRt ` D )", RTp) == CUR
    vr3 = c.st("syl", [krt, p.st("!cong", [], "( ( KRt ` D ) = %s -> %s = %s )" % (RTp, BSv("S"), CUR))], "%s = %s" % (BSv("S"), CUR))
    recv = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [ki2, ur1], "%s = %s" % (WG(RECt("R")), VRS)), c.st("fveq1d", [vrb], "%s = ( %s ` S )" % (VRS, V.VRbody("D", "T", "U")))],
                                                         "%s = ( %s ` S )" % (WG(RECt("R")), V.VRbody("D", "T", "U"))), vr2], "%s = %s" % (WG(RECt("R")), BSv("S"))), vr3], "%s = %s" % (WG(RECt("R")), CUR))
    hrec = c.st("eqtrd", [kb2, c.st("fveq2d", [c.st("opeq1d", [recv], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (WG(RECt("R")), SPM, G1, CUR, SPM, G1))], "%s = %s" % (AW(WG(RECt("R")), SPM, G1), AW(CUR, SPM, G1)))],
                "%s = %s" % (WG(HREC("R")), AW(CUR, SPM, G1)))
    # a. shifting the parameters, motive and minor premises onto z'
    YS = "( w e. _om |-> ( %s ` ( suc %s +o w ) ) )" % (ZQ, Qq)
    ysD = c.st("syl2anc", [zqD, sQ1, p.st("kshncl", [], "( ( %s e. %s /\\ suc %s e. _om ) -> %s e. %s )" % (ZQ, D2, Qq, YS, D2))], "%s e. %s" % (YS, D2))

    def pys(c2):
        ch = [c.H, c2.H]
        cl = c2.get("c e. %s" % SPM)
        co = elnn_l(p, c2, "c", cl, SPM, up(p, spm, "%s e. _om" % SPM, ch))
        sQ2 = up(p, sQ, "%s e. _om" % Qq, ch)
        y1 = fvmpt_at(p, c2, "w", YS, lambda w: "( %s ` ( suc %s +o %s ) )" % (ZQ, Qq, w), "c", co, p.st("fvex", [], "( %s ` ( suc %s +o c ) ) e. _V" % (ZQ, Qq)))
        sa = c2.st("syl2anc", [sQ2, co, p.st("nnsucadd2", [], "( ( %s e. _om /\\ c e. _om ) -> ( suc %s +o c ) = suc ( %s +o c ) )" % (Qq, Qq, Qq))], "( suc %s +o c ) = suc ( %s +o c )" % (Qq, Qq))
        y2 = c2.st("fveq2d", [sa], "( %s ` ( suc %s +o c ) ) = ( %s ` suc ( %s +o c ) )" % (ZQ, Qq, ZQ, Qq))
        qc = nnacl_l(p, c2, Qq, sQ2, "c", co)
        y3 = c2.st("syl", [qc, p.st("mp3an12", [qV, mV, p.st("kconsvs", [], "( ( %s e. _V /\\ %s e. _V /\\ ( %s +o c ) e. _om ) -> ( %s ` suc ( %s +o c ) ) = ( %s ` ( %s +o c ) ) )" % (WQ, MV, Qq, ZQ, Qq, WQ, Qq))],
                                        "( ( %s +o c ) e. _om -> ( %s ` suc ( %s +o c ) ) = ( %s ` ( %s +o c ) ) )" % (Qq, ZQ, Qq, WQ, Qq))], "( %s ` suc ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (ZQ, Qq, WQ, Qq))
        y4 = qs_at(c2, ch, "c", co)
        return c2.st("eqcomd", [c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [y1, y2], "( %s ` c ) = ( %s ` suc ( %s +o c ) )" % (YS, ZQ, Qq)), y3], "( %s ` c ) = ( %s ` ( %s +o c ) )" % (YS, WQ, Qq)), y4], "( %s ` c ) = ( %s ` c )" % (YS, G1))],
                       "( %s ` c ) = ( %s ` c )" % (G1, YS))
    pya = ral_intro(p, c, "o", "c", SPM, lambda o: "( %s ` %s ) = ( %s ` %s )" % (G1, o, YS, o), pys)
    curV = p.st("fvex", [], "%s e. _V" % CUR)
    aeq = kawext_inst(p, c, SPM, spm, YS, ysD, CUR, c.st("a1i", [curV], "%s e. _V" % CUR), G1, d["g1D"], pya)
    AWX = AW(CUR, SPM, YS)
    awxV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % AWX)], "%s e. _V" % AWX)
    # b. the index arguments are the indices of z'
    ivD = c.st("syl2anc", [sru, c.st("a1i", [p.st("fvex", [], "%s e. _V" % CODt)], "%s e. _V" % CODt), p.st("kargsd2", [], "( ( %s /\\ %s e. _V ) -> %s e. %s )" % (SRU, CODt, IVt, D2))], "%s e. %s" % (IVt, D2))
    spxC = c.st("simprd", [c.st("syl3anc", [d["blK"], sQ, spaC, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (CODt, Qq, SPA(CODt, Qq), CODt, Qq, Qq, CODt))],
                                   "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (CODt, Qq, Qq, CODt))], "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, CODt))
    bjK = bdex_at(p, c, Cs(J), sC, NJc, nnacl_l(p, c, Pp, sP, fJ, sF), d["kpC"])
    spxB = c.st("simprd", [c.st("syl3anc", [bjK, sQ, d["spB"], p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (Bs(J), Qq, SPA(Bs(J), Qq), Bs(J), Qq, Qq, Bs(J)))],
                                   "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (Bs(J), Qq, Qq, Bs(J)))], "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, Bs(J)))
    ZCv = "( v e. _om |-> ( %s ` if ( v e. %s , v , ( suc %s +o v ) ) ) )" % (RV, fJ, Mm)
    cbz = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = c' -> ( %s ` if ( v e. %s , v , ( suc %s +o v ) ) ) = ( %s ` if ( c' e. %s , c' , ( suc %s +o c' ) ) ) )" % (RV, fJ, Mm, RV, fJ, Mm))], "%s = %s" % (ZCv, ZC))], "%s = %s" % (ZCv, ZC))
    ej_, _, _ = sg_eqs(p)

    def piv(c2):
        ch = [c.H, c2.H]
        cl = c2.get("c e. %s" % Qq)
        co = elnn_l(p, c2, "c", cl, Qq, up(p, sQ, "%s e. _om" % Qq, ch))
        AGc = "( %s KAg c )" % CODt
        i1 = fvmpt_at(p, c2, "w", IVt, lambda w: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (CODt, w, WG("( %s KAg %s )" % (CODt, w))), "c", co,
                      p.st("ifex", [p.st("fvex", [], "%s e. _V" % WG(AGc)), p.st("0ex", [], "(/) e. _V")], "if ( %s e. KEx , %s , (/) ) e. _V" % (AGc, WG(AGc))))
        agK = rsp_at(p, c2, "o", "c", Qq, lambda o: "( %s KAg %s ) e. KEx" % (CODt, o), up(p, spxC, "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, CODt), ch), cl)
        i2 = c2.st("iftrued", [agK], "if ( %s e. KEx , %s , (/) ) = %s" % (AGc, WG(AGc), WG(AGc)))
        it = rsp_at(p, c2, "o", "c", Qq, IT2, up(p, d["sp2"], "A. o e. %s %s" % (Qq, IT2("o")), ch), cl)
        Bc = "( %s KAg c )" % Bs(J)
        LIc = LIFT(INSL(Bc, USp), "suc %s" % Mm, fJ)
        i3 = c2.st("fveq1d", [c2.st("fveq2d", [c2.st("simprd", [it], "%s = %s" % (AGc, LIc))], "( KI ` %s ) = ( KI ` %s )" % (AGc, LIc))], "%s = %s" % (WG(AGc), WG(LIc)))
        bK2 = rsp_at(p, c2, "o", "c", Qq, lambda o: "( %s KAg %s ) e. KEx" % (Bs(J), o), up(p, spxB, "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, Bs(J)), ch), cl)
        ibK = c2.st("syl2anc", [bK2, c2.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO)), p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (Bc, USp, KLO, INSL(Bc, USp)))], "%s e. KEx" % INSL(Bc, USp))
        i4 = c2.st("syl3anc", [ibK, c2.st("jca", [up(p, sm1, "suc %s e. _om" % Mm, ch), up(p, sF, "%s e. _om" % fJ, ch)], "( suc %s e. _om /\\ %s e. _om )" % (Mm, fJ)), up(p, sru, SRU, ch),
                                  p.st("kilift", [], "( ( %s e. KEx /\\ ( suc %s e. _om /\\ %s e. _om ) /\\ %s ) -> %s = %s )" % (INSL(Bc, USp), Mm, fJ, SRU, WG(LIc), KIl(INSL(Bc, USp), ZCv, "S", "U")))],
                   "%s = %s" % (WG(LIc), KIl(INSL(Bc, USp), ZCv, "S", "U")))
        i5, _ = rw(p, c2, i4, "%s = %s" % (WG(LIc), KIl(INSL(Bc, USp), ZCv, "S", "U")), up(p, cbz, "%s = %s" % (ZCv, ZC), ch), ZCv, ZC)
        zcD2 = up(p, zcD, "%s e. %s" % (ZC, D2), ch)
        i6 = c2.st("syl3anc", [bK2, c2.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, UL))], "%s e. %s" % (USp, UL)), c2.st("3jca", [up(p, sS, "S e. %s" % D1, ch), zcD2, up(p, sU, "U e. %s" % D3, ch)], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, ZC, D2, D3)),
                                  p.st("kiinsl", [], "( ( %s e. KEx /\\ %s e. %s /\\ ( S e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s = %s )" % (Bc, USp, UL, D1, ZC, D2, D3, KIl(INSL(Bc, USp), ZC, "S", "U"), KIl(Bc, ZC, SGj, "U")))],
                   "%s = %s" % (KIl(INSL(Bc, USp), ZC, "S", "U"), KIl(Bc, ZC, SGj, "U")))
        i7, _ = rw(p, c2, i6, "%s = %s" % (KIl(INSL(Bc, USp), ZC, "S", "U"), KIl(Bc, ZC, SGj, "U")), c2.st("a1i", [ej_], "%s = %s" % (SGj, SGp)), SGj, SGp)
        nmc = rsp_at(p, c2, "o", "c", Qq, lambda o: "( ( KNm ` ( %s KAg %s ) ) ` Y ) = 1o" % (Bs(J), o), up(p, d["nmi"], V.NMIj(J), ch), cl)
        KH = "( ( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) )" % (Bc, Bc, SGp, D1, ZC, D2, D3, D3, V.AGR)
        kh_ = c2.st("3jca", [c2.st("3jca", [bK2, up(p, d["sY"], "Y e. ~P _om", ch), nmc], "( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o )" % (Bc, Bc)),
                             c2.st("jca", [up(p, sgd, "%s e. %s" % (SGp, D1), ch), zcD2], "( %s e. %s /\\ %s e. %s )" % (SGp, D1, ZC, D2)),
                             c2.st("jca", [c2.st("jca", [up(p, sT, "T e. %s" % D3, ch), up(p, sU, "U e. %s" % D3, ch)], "( T e. %s /\\ U e. %s )" % (D3, D3)), up(p, d["agr"], V.AGR, ch)], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, V.AGR))], KH)
        i8 = c2.st("syl", [kh_, p.st("kinmo", [], "( %s -> %s = %s )" % (KH, KIl(Bc, ZC, SGp, "T"), KIl(Bc, ZC, SGp, "U")))], "%s = %s" % (KIl(Bc, ZC, SGp, "T"), KIl(Bc, ZC, SGp, "U")))
        z1 = c2.st("eqtrd", [zi_at(p, c2, "c", co), c2.st("iftrued", [cl], "%s = %s" % (ZIB("c"), KIl(Bc, ZC, SGp, "T")))], "( %s ` c ) = %s" % (ZI, KIl(Bc, ZC, SGp, "T")))
        qz = q_at(c2, ch, "c", cl)
        ch_ = c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [c2.st("eqtrd", [i1, i2], "( %s ` c ) = %s" % (IVt, WG(AGc))), i3], "( %s ` c ) = %s" % (IVt, WG(LIc))), i5], "( %s ` c ) = %s" % (IVt, KIl(INSL(Bc, USp), ZC, "S", "U"))), i7],
                      "( %s ` c ) = %s" % (IVt, KIl(Bc, ZC, SGp, "U")))
        return c2.st("eqtr4d", [c2.st("eqtr4d", [ch_, i8], "( %s ` c ) = %s" % (IVt, KIl(Bc, ZC, SGp, "T"))), c2.st("eqtrd", [qz, z1], "( %s ` c ) = %s" % (WQ, KIl(Bc, ZC, SGp, "T")))], "( %s ` c ) = ( %s ` c )" % (IVt, WQ))
    pivt = ral_intro(p, c, "o", "c", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (IVt, o, WQ, o), piv)
    beq = kawext_inst(p, c, Qq, sQ, WQ, qD, AWX, awxV, IVt, ivD, pivt)
    # c. d. e. f. the value of the left side's body
    YQ = "( v e. _om |-> ( %s ` suc v ) )" % ZQ
    ksn = c.st("syl3anc", [awxV, sQ, zqD, p.st("kawsnoc", [], "( ( %s e. _V /\\ %s e. _om /\\ %s e. %s ) -> %s = ( %s \" { ( %s ` (/) ) } ) )" % (AWX, Qq, ZQ, D2, AW(AWX, "suc %s" % Qq, ZQ), AW(AWX, Qq, YQ), ZQ))],
               "%s = ( %s \" { ( %s ` (/) ) } )" % (AW(AWX, "suc %s" % Qq, ZQ), AW(AWX, Qq, YQ), ZQ))
    ksn2, k2t = rw(p, c, ksn, "%s = ( %s \" { ( %s ` (/) ) } )" % (AW(AWX, "suc %s" % Qq, ZQ), AW(AWX, Qq, YQ), ZQ), x1c, YQ, WQ)
    ksn3, k3t = rw(p, c, ksn2, k2t, zq0, "( %s ` (/) )" % ZQ, MV)
    kcm = c.st("syl2anc", [c.st("3jca", [c.st("a1i", [curV], "%s e. _V" % CUR), spm, sQ1], "( %s e. _V /\\ %s e. _om /\\ suc %s e. _om )" % (CUR, SPM, Qq)), zqD,
                           p.st("kawcmp", [], "( ( ( %s e. _V /\\ %s e. _om /\\ suc %s e. _om ) /\\ %s e. %s ) -> %s = %s )" % (CUR, SPM, Qq, ZQ, D2, AW(AWX, "suc %s" % Qq, ZQ), AW(CUR, "( %s +o suc %s )" % (SPM, Qq), ZQ)))],
               "%s = %s" % (AW(AWX, "suc %s" % Qq, ZQ), AW(CUR, "( %s +o suc %s )" % (SPM, Qq), ZQ)))
    kcm2, _ = rw(p, c, kcm, "%s = %s" % (AW(AWX, "suc %s" % Qq, ZQ), AW(CUR, "( %s +o suc %s )" % (SPM, Qq), ZQ)), d["nrq"], "( %s +o suc %s )" % (SPM, Qq), NR)
    GGd = VTd["GG"]
    IFGd = "if ( %s e. LW , %s , (/) )" % (GGd, GGd)
    assert FRx == "( x' e. %s |-> %s )" % (D2, IFGd)
    cx = Ctx(p, (c.t, "x' e. %s" % D2))
    ca = Ctx(p, (cx.t, "%s e. LW" % GGd))
    cb_ = Ctx(p, (cx.t, "-. %s e. LW" % GGd))
    ifl = p.st("ifclda", [ca.get("%s e. LW" % GGd), cb_.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( %s -> %s e. LW )" % (cx.H, IFGd))
    frD = fd_of(p, c, FRx, "x'", IFGd, ifl)
    kca = kcuapp_inst(p, c, RTp, d["rtK"], NR, d["nr"], FRx, frD, R0, r0, d["kpRT"], ZQ, zqX, "S", sS, "U", sU)
    rsv2 = c.st("eqtrd", [c.st("eqtrd", [rsv, c.st("fveq2d", [c.st("opeq1d", [c.st("eqtrd", [hrec, aeq], "%s = %s" % (WG(HREC("R")), AWX))], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (WG(HREC("R")), Qq, IVt, AWX, Qq, IVt))],
                                                               "%s = %s" % (AW(WG(HREC("R")), Qq, IVt), AW(AWX, Qq, IVt)))], "%s = %s" % (WG(RS(CODt, Qq, HREC("R"))), AW(AWX, Qq, IVt))), beq], "%s = %s" % (WG(RS(CODt, Qq, HREC("R"))), AW(AWX, Qq, WQ)))
    lb1 = c.st("eqtrd", [la1, c.st("imaeq1d", [rsv2], "( %s \" { %s } ) = ( %s \" { %s } )" % (WG(RS(CODt, Qq, HREC("R"))), MV, AW(AWX, Qq, WQ), MV))], "%s = ( %s \" { %s } )" % (WG(LBt("R")), AW(AWX, Qq, WQ), MV))
    assert k3t == "%s = ( %s \" { %s } )" % (AW(AWX, "suc %s" % Qq, ZQ), AW(AWX, Qq, WQ), MV)
    lb2 = c.st("eqtr4d", [lb1, ksn3], "%s = %s" % (WG(LBt("R")), AW(AWX, "suc %s" % Qq, ZQ)))
    lbF = c.st("eqtrd", [c.st("eqtrd", [lb2, kcm2], "%s = %s" % (WG(LBt("R")), AW(CUR, NR, ZQ))), kca], "%s = %s" % (WG(LBt("R")), FRQ))
    # ---- the right side's body
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    Y0 = "( w e. _om |-> ( %s ` ( (/) +o w ) ) )" % RV
    krb = V.kiba_inst(p, c, MINt, p.st("opex", [], "%s e. _V" % MINt), fJ, sF, "(/)", z0, RV, gD, t="U")
    FK = "( %s +o %s )" % (fJ, KSJ)
    kbt = c.st("syl", [sru, p.st("kibt", [p.st("ovex", [], "%s e. _V" % FK)], "( %s -> %s = ( %s ` %s ) )" % (SRU, WG(MINt), RV, FK))], "%s = ( %s ` %s )" % (WG(MINt), RV, FK))
    assert MINt == "<. (/) , %s >." % FK
    rb1 = c.st("eqtrd", [krb, c.st("fveq2d", [c.st("opeq1d", [kbt], "<. %s , <. %s , %s >. >. = <. ( %s ` %s ) , <. %s , %s >. >." % (WG(MINt), fJ, Y0, RV, FK, fJ, Y0))], "%s = %s" % (AW(WG(MINt), fJ, Y0), AW("( %s ` %s )" % (RV, FK), fJ, Y0)))],
               "%s = %s" % (WG(RBt), AW("( %s ` %s )" % (RV, FK), fJ, Y0)))
    MINq = ZQs(MINa("J"))
    KTB = lambda a_, b_: "( KAt ` <. %s , <. %s , ( %s KTu %s ) >. >. ) = %s" % (a_, fJ, b_, fJ, AW(a_, fJ, b_))
    kt0 = c.st("syl", [sF, p.st("kattu", [], "( %s e. _om -> A. a e. _V A. b e. %s %s )" % (fJ, D2, KTB("a", "b")))], "A. a e. _V A. b e. %s %s" % (D2, KTB("a", "b")))
    kt1 = c.st("sylc", [c.st("jca", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % MINq)], "%s e. _V" % MINq), zcD], "( %s e. _V /\\ %s e. %s )" % (MINq, ZC, D2)), kt0,
                        p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (MINq, KTB("a", "b"), KTB(MINq, "b"))), p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (ZC, KTB(MINq, "b"), KTB(MINq, ZC)))],
                             "( ( %s e. _V /\\ %s e. %s ) -> ( A. a e. _V A. b e. %s %s -> %s ) )" % (MINq, ZC, D2, D2, KTB("a", "b"), KTB(MINq, ZC)))], KTB(MINq, ZC))
    assert ATQ == "( KAt ` <. %s , <. %s , %s >. >. )" % (MINq, fJ, XJ)
    kt2 = c.st("eqtrd", [kt1, c.st("fveq2d", [c.st("opeq1d", [minq], "<. %s , <. %s , %s >. >. = <. ( %s ` %s ) , <. %s , %s >. >." % (MINq, fJ, ZC, RV, FK, fJ, ZC))], "%s = %s" % (AW(MINq, fJ, ZC), AW("( %s ` %s )" % (RV, FK), fJ, ZC)))],
               "%s = %s" % (ATQ, AW("( %s ` %s )" % (RV, FK), fJ, ZC)))
    y0D = c.st("syl2anc", [gD, z0, p.st("kshncl", [], "( ( %s e. %s /\\ (/) e. _om ) -> %s e. %s )" % (RV, D2, Y0, D2))], "%s e. %s" % (Y0, D2))

    def py0(c2):
        ch = [c.H, c2.H]
        cl = c2.get("c e. %s" % fJ)
        co = elnn_l(p, c2, "c", cl, fJ, up(p, sF, "%s e. _om" % fJ, ch))
        a1 = c2.st("eqtrd", [zc_at(p, c2, "c", co), c2.st("fveq2d", [c2.st("iftrued", [cl], "if ( c e. %s , c , ( suc %s +o c ) ) = c" % (fJ, Mm))], "%s = ( %s ` c )" % (ZCB("c"), RV))], "( %s ` c ) = ( %s ` c )" % (ZC, RV))
        a2 = c2.st("eqtrd", [fvmpt_at(p, c2, "w", Y0, lambda w: "( %s ` ( (/) +o %s ) )" % (RV, w), "c", co, p.st("fvex", [], "( %s ` ( (/) +o c ) ) e. _V" % RV)),
                             c2.st("fveq2d", [c2.st("syl", [co, p.st("nna0r", [], "( c e. _om -> ( (/) +o c ) = c )")], "( (/) +o c ) = c")], "( %s ` ( (/) +o c ) ) = ( %s ` c )" % (RV, RV))], "( %s ` c ) = ( %s ` c )" % (Y0, RV))
        return c2.st("eqtr4d", [a1, a2], "( %s ` c ) = ( %s ` c )" % (ZC, Y0))
    py = ral_intro(p, c, "o", "c", fJ, lambda o: "( %s ` %s ) = ( %s ` %s )" % (ZC, o, Y0, o), py0)
    ky = kawext_inst(p, c, fJ, sF, Y0, y0D, "( %s ` %s )" % (RV, FK), c.st("a1i", [p.st("fvex", [], "( %s ` %s ) e. _V" % (RV, FK))], "( %s ` %s ) e. _V" % (RV, FK)), ZC, zcD, py)
    rbF = c.st("eqtr4d", [c.st("eqtrd", [c.st("eqtrd", [frA, kt2], "%s = %s" % (FRQ, AW("( %s ` %s )" % (RV, FK), fJ, ZC))), ky], "%s = %s" % (FRQ, AW("( %s ` %s )" % (RV, FK), fJ, Y0))), rb1], "%s = %s" % (FRQ, WG(RBt)))
    eqLR = c.st("eqtrd", [lbF, rbF], "%s = %s" % (WG(LBt("R")), WG(RBt)))
    # ---- the type's body
    FM = "( %s +o %s )" % (fJ, Mm)
    moK = c.st("syl", [nnacl_l(p, c, fJ, sF, Mm, sM), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (FM, MOt))], "%s e. KEx" % MOt)
    _, rsvY = kirs_at(MOt, moK)
    laY = kiat_at(RS(CODt, Qq, MOt), MAJt)
    assert YBt == "<. 3o , <. %s , %s >. >." % (RS(CODt, Qq, MOt), MAJt)
    kbm = c.st("syl", [sru, p.st("kibt", [p.st("ovex", [], "%s e. _V" % FM)], "( %s -> %s = ( %s ` %s ) )" % (SRU, WG(MOt), RV, FM))], "%s = ( %s ` %s )" % (WG(MOt), RV, FM))
    RM = "( %s ` %s )" % (RV, FM)
    rmV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % RM)], "%s e. _V" % RM)
    ym1 = c.st("eqtrd", [rsvY, c.st("fveq2d", [c.st("opeq1d", [kbm], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (WG(MOt), Qq, IVt, RM, Qq, IVt))], "%s = %s" % (AW(WG(MOt), Qq, IVt), AW(RM, Qq, IVt)))],
               "%s = %s" % (WG(RS(CODt, Qq, MOt)), AW(RM, Qq, IVt)))
    ym2 = c.st("eqtrd", [ym1, kawext_inst(p, c, Qq, sQ, WQ, qD, RM, rmV, IVt, ivD, pivt)], "%s = %s" % (WG(RS(CODt, Qq, MOt)), AW(RM, Qq, WQ)))
    ybv = c.st("eqtrd", [laY, c.st("imaeq1d", [ym2], "( %s \" { %s } ) = ( %s \" { %s } )" % (WG(RS(CODt, Qq, MOt)), MV, AW(RM, Qq, WQ), MV))], "%s = ( %s \" { %s } )" % (WG(YBt), AW(RM, Qq, WQ), MV))
    MOq = ZQs(MO)
    assert IMQ == "( %s \" { ( %s ` (/) ) } )" % (AW(MOq, Qq, ZZq), ZQ)
    i1_, i1t = rw(p, c, frI, "%s e. %s" % (FRQ, IMQ), moq, MOq, RM)
    i2_, i2t = rw(p, c, i1_, i1t, zzq, ZZq, ZI)
    i3_, i3t = rw(p, c, i2_, i2t, zq0, "( %s ` (/) )" % ZQ, MV)
    pzq = ral_intro(p, c, "o", "c", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (ZI, o, WQ, o), lambda c2: c2.st("eqcomd", [q_at(c2, [c.H, c2.H], "c", c2.get("c e. %s" % Qq))], "( %s ` c ) = ( %s ` c )" % (ZI, WQ)))
    kz = kawext_inst(p, c, Qq, sQ, WQ, qD, RM, rmV, ZI, ziD, pzq)
    i4_, i4t = rw(p, c, i3_, i3t, kz, AW(RM, Qq, ZI), AW(RM, Qq, WQ))
    inY = c.st("eleqtrrd", [c.st("eqeltrd", [lbF, i4_], "%s e. ( %s \" { %s } )" % (WG(LBt("R")), AW(RM, Qq, WQ), MV)), ybv], "%s e. %s" % (WG(LBt("R")), WG(YBt)))
    c.st("jca", [eqLR, inY], KIOV)
    p.done()


def kvi_val(p, c, d):
    """the value of the type former at SGp ( VALm ) and FIp e. FD ( fiD ), as in kvrpt"""
    from k16d import G3, FIp, CUS15
    from k16a import SPA as SPA_
    sP, sQ, sM, sD, sT, sgd, gc, uI = d["sP"], d["sQ"], d["sM"], d["sD"], d["sT"], d["sgd"], d["gc"], c.get(V.UIV)

    def pg3(c2):
        ch = [c.H, c2.H]
        aM = c2.get("c e. %s" % Mm)
        gca = rsp_at(p, c2, "j'", "c", Mm, GCo, up(p, gc, GC, ch), aM)
        g1 = c2.st("simpld", [gca], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))
        cK, fo_ = c2.st("simpld", [g1], "%s e. KEx" % Cs("c")), c2.st("simprd", [g1], "%s e. _om" % Fs("c"))
        NA = "( %s +o %s )" % (Pp, Fs("c"))
        kpc = c2.st("simp2d", [c2.st("simprd", [gca], "( %s e. _om /\\ %s /\\ %s )" % (Ks("c"), KPS(Cs("c"), NA), SPA_(Bs("c"), Qq)))], KPS(Cs("c"), NA))
        sP2 = c2.get("%s e. _om" % Pp)
        kpcP = kps_le_n(p, c2, Cs("c"), Pp, NA, None, None, c2.st("syl2anc", [sP2, fo_, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs("c"), Pp, NA))], "%s C_ %s" % (Pp, NA)), kpc)
        bK = c2.st("syl3anc", [cK, sP2, kpcP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs("c"), Pp, KPS(Cs("c"), Pp), BD(Cs("c"), Pp)))], "%s e. KEx" % BD(Cs("c"), Pp))
        kb = c2.st("syl2anc", [c2.st("jca", [cK, kpc], "( %s e. KEx /\\ %s )" % (Cs("c"), KPS(Cs("c"), NA))), c2.st("jca", [sP2, fo_], "( %s e. _om /\\ %s e. _om )" % (Pp, Fs("c"))),
                               p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (Cs("c"), KPS(Cs("c"), NA), Pp, Fs("c"), KPS(BD(Cs("c"), Pp), Fs("c"))))], KPS(BD(Cs("c"), Pp), Fs("c")))
        return c2.st("3jca", [fo_, bK, kb], "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs("c"), BD(Cs("c"), Pp), KPS(BD(Cs("c"), Pp), Fs("c"))))
    g3 = ral_intro(p, c, "o", "c", Mm, lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs(o), BD(Cs(o), Pp), KPS(BD(Cs(o), Pp), Fs(o))), pg3)
    FDH = "( ( %s e. %s /\\ T e. %s ) /\\ ( ( D e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s ) )" % (SGp, D1, D3, Qq, Mm, G3)
    fiD = c.st("syl", [c.st("jca", [c.st("jca", [sgd, sT], "( %s e. %s /\\ T e. %s )" % (SGp, D1, D3)), c.st("jca", [c.st("3jca", [sD, sQ, sM], "( D e. _V /\\ %s e. _om /\\ %s e. _om )" % (Qq, Mm)), g3], "( ( D e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s )" % (Qq, Mm, G3))], FDH),
                       p.st("kfifd", [], "( %s -> %s e. %s )" % (FDH, FIp, FD))], "%s e. %s" % (FIp, FD))
    CUSp = trep(CUS15, "S", SGp)
    vi1 = c.st("fveq1d", [uI], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Is, SGp, VI("D", "T"), SGp))
    vi2 = c.st("syl3anc", [sgd, sD, c.st("elexd", [sT], "T e. _V"), p.st("kvis", [], "( ( %s e. %s /\\ D e. _V /\\ T e. _V ) -> ( %s ` %s ) = %s )" % (SGp, D1, VI("D", "T"), SGp, CUSp))], "( %s ` %s ) = %s" % (VI("D", "T"), SGp, CUSp))
    VALm = c.st("eqtrd", [vi1, vi2], "( ( U ` %s ) ` %s ) = %s" % (Is, SGp, CUSp))
    return dict(fiD=fiD, VALm=VALm, CUSp=CUSp)


if __name__ == "__main__":
    gen_kioz()
    gen_kioval()
    open("k17c.msrc", "w").write("\n".join(kh.L) + "\n")
