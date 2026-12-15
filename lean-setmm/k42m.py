#!/usr/bin/env python3
"""Step 4c, M4 (k42, twelfth part), ported from k28m: ` kmvrbmin ` , the
step of the recursor's value at a coherent tree of a mutual block: the
minor premise of the label's constructor ` J ` applied to the fields' and
the induction hypotheses' valuation lies in the motive of the tree's
root former at the tree.  The constructor's codomain is headed by its
owner ` OJ = O ( J ) ` (spine hypothesis ` SPJ ` at ` OJ ` 's index count,
the owner a former of the block, ` OWN ` ); the minor premise's result
applies the motive of ` OJ ` , at ` ( ( f +o J ) +o KSb ` <. n , suc OJ >. ) `
in the minor premise's context (value ` MOm ( OJ ) ` by ` W2 ` ), and the
tree's root is ` <. OJ , idx >. ` ( ` kmrxval ` ).  Writes k42m.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, KI, up, trep, rw
from k13c import ral_intro, rsp_at
from k15d import KIg, LL as LLs
from k15b import R0
from k16a import BD, DM, LIFT, INSL, RS, RC, SPA
from k16b import KLO
from k24a import KXT, SH, KSB, ROOT, BDy
from k40a import mpr, MRX as RX, MRXbody as RXbody, MVC as VCB, MVCbody as VCBbody, MFC as FCb, MZR as ZR, MLB as LB24
from k40b import FORM
from k40c import G3, g3_at, KVQXT_H
from k24n import xtsh2
from k41h import USp, Ks, Lj, Pp, Mm, NF, Os, Qe, MOFF
from k41a import kmmn_hyp, kmmn_out, LB as LBJ, Bs
import k42c as k28c
from k42c import BL, RPJ, UTt, CJ, fJ, BJ, PF, VQX, X1, VQXT1, KVQXT_CX, cg
from k42d import KZL_CTX, ZLn, XTh, PRs, CLn
import k41h as H
from k41b import MK, XK
from k41d import KMNR_H, KMNR_C, RC1
from k42a import RRd, SQd
import k42f as k28i
from k42g import W1, W1b
from k42j import fd2, xtshr, SGEQ, SGGs, HG, W2, W2b, MOTVg, MOm, TAGw, RXw
from k42k import KIHA_H, KIHA_C, KIHA_C2, mSX
from k42l import HBRp, FETA, KZT_H, KZT_C, kawext
from karith import Arith

Dq = mpr("D")
OJ = Os("J")
Qq, Aa, I_ = Qe(OJ), Dq["A"](OJ), Dq["I"](OJ)
NN = "( %s +o %s )" % (Pp, Qq)
IC = "<. 2o , <. %s , %s >. >." % (I_, LLs)
MO = MOFF(OJ)
NFJ = "( %s +o J )" % NF
Bj = BDy(CJ, PF)
XTC = KXT(CJ, PF, "S", R0, "U")
SPJ = ("( ( A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KSp %s ) = %s ) /\\ ( A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( %s +o w ) >. /\\ A. o e. %s ( ( KNm ` ( %s KAg o ) ) ` Y ) = 1o ) )"
       % (NN, Bj, Bj, NN, IC, Pp, Bj, Qq, fJ, NN, Bj))
SRXb = lambda x: "A. i e. %s %s = %s" % (Qq, KIg("( %s KAg i )" % Bj, x, "T"), KIg("( %s KAg i )" % Bj, ZR("D", "J", x), "T"))
SRXa = "A. x e. %s %s" % (XTC, SRXb("x"))
OWNb = lambda o: "%s e. %s" % (Os(o), NF)
OWN = "A. o e. %s %s" % (Mm, OWNb("o"))
assert Bs("J") == Bj, (Bs("J"), Bj)
LJ = Lj("J")


MNR = H.MNRk("J")


NRJ, CHJ, RESJ = H.NRJ("J"), H.CHJ("J"), H.RESJ("J")


IASs = tsub(k28i.IAS(fJ), mSX)


NRV = RRd("D", "J", fJ)


VALg = "( KAw ` <. M , <. ( %s +o %s ) , %s >. >. )" % (fJ, NRV, IASs)


UK = "( U ` %s ) = %s" % (Ks("J"), VCB("D", "J", "T", "U"))


KVM_H = (KZL_CTX, (("s e. %s" % D1, SGEQ, HG), ("W e. %s" % D2, W1, W2), (HBRp, FETA, "G e. LW")),
         (("V e. %s" % D2, "W e. %s" % KXT(LJ, fJ, "s", "V", "U"), "M e. %s" % KI(MNR, "<. s , <. V , U >. >.")), ("%s e. _om" % Ks("J"), UK), (SPJ, SRXa, ("%s e. _om" % NF, OWN))))


XF = "( X LWm F )"


KVM_C = "%s e. %s" % (VALg, MOTVg(XF))


I3 = "<. s , <. %s , U >. >." % IASs


DDs = "( %s X. ( %s X. %s ) )" % (D1, D2, D3)


def kawext2(p, cc, N, Nl, Y, Yl, a, al, b, bl, agl, va="d", vb="m"):
    """kawext with its bound variables named va , vb (the terms may contain a , b )"""
    BODY = lambda a_, b_: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (N, b_, Y, a_, N, b_, a_, N, Y)
    k = cc.st("sylc", [Nl, Yl, p.st("kawext", [], "( %s e. _om -> ( %s e. %s -> A. %s e. _V A. %s e. %s %s ) )" % (N, Y, D2, va, vb, D2, BODY(va, vb)))], "A. %s e. _V A. %s e. %s %s" % (va, vb, D2, BODY(va, vb)))
    k1 = rsp_at(p, cc, va, a, "_V", lambda a_: "A. %s e. %s %s" % (vb, D2, BODY(a_, vb)), k, al)
    k2 = rsp_at(p, cc, vb, b, D2, lambda b_: BODY(a, b_), k1, bl)
    return cc.st("mpd", [agl, k2], "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (a, N, b, a, N, Y))


def gen_kmvrbmin():
    p = P("kmvrbmin", "The minor premise of the label's constructor applied to the fields' and the "
          "induction hypotheses' valuation lies in the motive at the tree with that label and "
          "those children.")
    c = Ctx(p, KVM_H)
    g = c.get
    sS, sT, sU, sD, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm)
    g3, mO, sP, sZ, cK, kpc, x1 = g(G3), g("%s e. _om" % Mm), g("%s e. _om" % Pp), g("Z e. %s" % D2), g("%s e. KEx" % CJ), g(KPS(CJ, PF)), g("( 1st ` X ) = J")
    ss, sgeq, sW, w1, w2 = g("s e. %s" % D1), g(SGEQ), g("W e. %s" % D2), g(W1), g(W2)
    sN = g("%s e. _om" % NF)
    # the owner of J is a former: its index count and its motive offset
    oJ = rsp_at(p, c, "o", "J", Mm, OWNb, g(OWN), jM)
    BDf = lambda v: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (Dq["A"](v), Dq["Q"](v), KPS(Dq["A"](v), "( %s +o %s )" % (Pp, Dq["Q"](v))))
    sQ = c.st("simp2d", [rsp_at(p, c, "e", OJ, NF, BDf, g(FORM), oJ)], "%s e. _om" % Qq)
    smo = c.st("syl2anc", [sN, oJ, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (NF, OJ, NF, MO, NF, NF, MO, OJ))],
               "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (MO, NF, NF, MO, OJ))
    moO = c.st("syl2anc", [c.st("simpld", [smo], "%s e. %s" % (MO, NF)), sN, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (MO, NF, NF, MO))], "%s e. _om" % MO)
    sV, wX, mM = g("V e. %s" % D2), g("W e. %s" % KXT(LJ, fJ, "s", "V", "U")), g("M e. %s" % KI(MNR, "<. s , <. V , U >. >."))
    sKs, uk, spj, srx = g("%s e. _om" % Ks("J")), g(UK), g(SPJ), g(SRXa)
    yP, agr, ut = g("Y e. ~P _om"), g("A. o e. Y ( T ` o ) = ( U ` o )"), g(k28c.UTD3)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    sJ = c.st("syl2anc", [jM, mO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    SPH = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, Bj)
    sph = c.st("simplld", [spj], SPH)
    NMB = "A. o e. %s ( ( KNm ` ( %s KAg o ) ) ` Y ) = 1o" % (NN, Bj)
    nmb = c.st("simprrd", [spj], NMB)
    qN = c.st("syl2anc", [sQ, sP, p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Qq, Pp, Qq, NN))], "%s C_ %s" % (Qq, NN))
    spq = c.st("mpd", [sph, c.st("syl", [qN, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Qq, NN, SPH, SPA(Bj, Qq)))], "( %s -> %s )" % (SPH, SPA(Bj, Qq)))], SPA(Bj, Qq))
    # the minor premise's shape (kmn, kmnr)
    km = kasm.apply(p, c, "kmmn", kmmn_hyp("J"), kmmn_out("J"), {"J e. _om": sJ, "%s e. _om" % fJ: fO, SPA(Bj, Qq): spq, "%s e. _om" % Qq: sQ})
    ia = kasm.apply(p, c, "kmihall", KIHA_H, KIHA_C2, {})
    mkf, iaX = c.st("simpld", [ia], MK(fJ)), c.st("simprd", [ia], KIHA_C)
    kr = kasm.apply(p, c, "kmmnr", KMNR_H, KMNR_C, {"J e. _om": sJ, "%s e. _om" % fJ: fO, SPA(Bj, Qq): spq, MK(fJ): mkf, "%s e. _om" % Qq: sQ, "%s e. _om" % MO: moO})
    kr1 = c.st("simp1d", [kr], "( %s e. _om /\\ %s e. KEx /\\ %s )" % (NRJ, CHJ, KPS(CHJ, NRJ)))
    kr2 = c.st("simp2d", [kr], "( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx )" % (RESJ, RC1, MNR))
    nrO, chK, kpch = c.st("simp1d", [kr1], "%s e. _om" % NRJ), c.st("simp2d", [kr1], "%s e. KEx" % CHJ), c.st("simp3d", [kr1], KPS(CHJ, NRJ))
    resK, rc1K = c.st("simp1d", [kr2], "%s e. KEx" % RESJ), c.st("simp2d", [kr2], "%s e. KEx" % RC1)
    o1 = c.st("simp1d", [km], "( %s e. KEx /\\ %s )" % (LJ, KPS(LJ, fJ)))
    lK, kpL = c.st("simpld", [o1], "%s e. KEx" % LJ), c.st("simprd", [o1], KPS(LJ, fJ))
    BLJ = BD(LJ, fJ)
    LIo = lambda o: LIFT(INSL("( %s KAg %s )" % (Bj, o), USp), "( dom ( 1st ` D ) +o J )", fJ)
    IT2 = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (BLJ, o, BLJ, o, LIo(o))
    o2 = c.st("simp2d", [km], "( %s = %s /\\ A. o e. %s %s )" % (BLJ, LBJ("J"), Qq, IT2("o")))
    it2 = c.st("simprd", [o2], "A. o e. %s %s" % (Qq, IT2("o")))
    it2s = c.st("sylib", [it2, p.st("r19.26", [], "( A. o e. %s %s <-> ( %s /\\ A. o e. %s ( %s KAg o ) = %s ) )" % (Qq, IT2("o"), SPA(BLJ, Qq), Qq, BLJ, LIo("o")))],
                "( %s /\\ A. o e. %s ( %s KAg o ) = %s )" % (SPA(BLJ, Qq), Qq, BLJ, LIo("o")))
    spL, agL = c.st("simpld", [it2s], SPA(BLJ, Qq)), c.st("simprd", [it2s], "A. o e. %s ( %s KAg o ) = %s" % (Qq, BLJ, LIo("o")))
    # IAS and W
    iash = xtshr(p, c, "s", ss, "W", sW, "U", sU, CHJ, chK, NRJ, nrO, kpch, IASs, iaX, bv="r")
    iaD = c.st("simpld", [iash], "%s e. %s" % (IASs, D2))
    IASH = "A. r e. _om ( %s ` ( %s +o r ) ) = ( W ` r )" % (IASs, NRJ)
    ias_sh = c.st("simprd", [iash], IASH)
    zx = kasm.apply(p, c, "kmzlxt", KZL_CTX, CLn(fJ), {})
    ZLF = ZLn(fJ)
    zlX, zlB = c.st("simpld", [zx], "%s e. %s" % (ZLF, XTh(fJ, "U"))), c.st("simprd", [zx], "%s = %s" % (BL(ZLF, fJ), k28c.SHQ(fJ)))
    zsh = xtsh2(p, c, BJ, bK, "Z", sZ, fJ, fO, kpb, "U", sU, ZLF, zlX)
    zD = c.st("simpld", [zsh], "%s e. %s" % (ZLF, D2))
    A = Arith(p, c, {fJ: fO, "J": sJ, NRJ: nrO, Pp: sP, NF: sN, MO: moO})

    def fn_eq(var, Af, Bf, prove):
        cn = Ctx(p, (c.t, "n e. _om"))
        e = prove(cn, [c.H, cn.H], cn.get("n e. _om"))
        m = p.st("mpteq2dva", [e], "( %s -> ( n e. _om |-> %s ) = ( n e. _om |-> %s ) )" % (c.H, Af("n"), Bf("n")))
        ca_ = p.st("cbvmptv", [p.st("!cong", [], "( n = %s -> %s = %s )" % (var, Af("n"), Af(var)))], "( n e. _om |-> %s ) = ( %s e. _om |-> %s )" % (Af("n"), var, Af(var)))
        cb_ = p.st("cbvmptv", [p.st("!cong", [], "( n = %s -> %s = %s )" % (var, Bf("n"), Bf(var)))], "( n e. _om |-> %s ) = ( %s e. _om |-> %s )" % (Bf("n"), var, Bf(var)))
        return c.st("eqtr3d", [c.st("a1i", [ca_], "( n e. _om |-> %s ) = ( %s e. _om |-> %s )" % (Af("n"), var, Af(var))),
                               c.st("eqtrd", [m, c.st("a1i", [cb_], "( n e. _om |-> %s ) = ( %s e. _om |-> %s )" % (Bf("n"), var, Bf(var)))], "( n e. _om |-> %s ) = ( %s e. _om |-> %s )" % (Af("n"), var, Bf(var)))],
                    "( %s e. _om |-> %s ) = ( %s e. _om |-> %s )" % (var, Af(var), var, Bf(var)))

    def fn_eqn(var, Af, Bf, prove):
        """( c.H -> ( var e. _om |-> A ( var ) ) = ( n e. _om |-> B ( n ) ) )"""
        cn = Ctx(p, (c.t, "n e. _om"))
        e = prove(cn, [c.H, cn.H], cn.get("n e. _om"))
        m = p.st("mpteq2dva", [e], "( %s -> ( n e. _om |-> %s ) = ( n e. _om |-> %s ) )" % (c.H, Af("n"), Bf("n")))
        ca_ = p.st("cbvmptv", [p.st("!cong", [], "( n = %s -> %s = %s )" % (var, Af("n"), Af(var)))], "( n e. _om |-> %s ) = ( %s e. _om |-> %s )" % (Af("n"), var, Af(var)))
        return c.st("eqtr3d", [c.st("a1i", [ca_], "( n e. _om |-> %s ) = ( %s e. _om |-> %s )" % (Af("n"), var, Af(var))), m], "( %s e. _om |-> %s ) = ( n e. _om |-> %s )" % (var, Af(var), Bf("n")))

    def fn_self(F, Fl, var):
        """( c.H -> F = ( var e. _om |-> ( F ` var ) ) ) from F e. D2"""
        fn = c.st("syl", [c.st("syl", [Fl, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (F, D2, F))], "%s : _om --> LW" % F), p.st("ffn", [], "( %s : _om --> LW -> %s Fn _om )" % (F, F))], "%s Fn _om" % F)
        return c.st("sylib", [fn, p.st("dffn5", [], "( %s Fn _om <-> %s = ( %s e. _om |-> ( %s ` %s ) ) )" % (F, F, var, F, var))], "%s = ( %s e. _om |-> ( %s ` %s ) )" % (F, var, F, var))

    def sh_at(cc, ch, x, xl):
        """( cc.H -> ( IASs ` ( NRJ +o x ) ) = ( W ` x ) )"""
        return rsp_at(p, cc, "r", x, "_om", lambda v: "( %s ` ( %s +o %s ) ) = ( W ` %s )" % (IASs, NRJ, v, v), up(p, ias_sh, IASH, ch), xl)
    # (a) the shift of IAS past the induction hypotheses is W
    WSH = lambda v: "( %s ` ( %s +o %s ) )" % (IASs, NRJ, v)
    wa = fn_eqn("w", WSH, lambda v: "( W ` %s )" % v, lambda cn, ch, nl: sh_at(cn, ch, "n", nl))
    wself = fn_self("W", sW, "n")
    wsh = c.st("eqtr4d", [wa, wself], "( w e. _om |-> %s ) = W" % WSH("w"))
    # (b) the same through a lift with cut (/)
    IF0 = lambda v: "( %s ` if ( %s e. (/) , %s , ( %s +o %s ) ) )" % (IASs, v, v, NRJ, v)

    def pb(cn, ch, nl):
        i0 = cn.st("iffalsed", [cn.st("a1i", [p.st("noel", [], "-. n e. (/)")], "-. n e. (/)")], "if ( n e. (/) , n , ( %s +o n ) ) = ( %s +o n )" % (NRJ, NRJ))
        return cn.st("eqtrd", [cn.st("fveq2d", [i0], "%s = %s" % (IF0("n"), WSH("n"))), sh_at(cn, ch, "n", nl)], "%s = ( W ` n )" % IF0("n"))
    wb = c.st("eqtr4d", [fn_eqn("v", IF0, lambda v: "( W ` %s )" % v, pb), wself], "( v e. _om |-> %s ) = W" % IF0("v"))
    # (c) W reindexed around the minors and the motive is ZL
    IFW = lambda v: "( W ` if ( %s e. %s , %s , ( ( dom ( 1st ` D ) +o J ) +o %s ) ) )" % (v, fJ, v, v)
    cw = Ctx(p, (c.t, "n e. _om"))
    ewc = p.st("mpteq2dva", [rsp_at(p, cw, "y", "n", "_om", W1b, up(p, w1, W1, [c.H, cw.H]), cw.get("n e. _om"))], "( %s -> ( n e. _om |-> %s ) = ( n e. _om |-> ( %s ` n ) ) )" % (c.H, IFW("n"), ZLF))
    wc = c.st("eqtr4d", [ewc, fn_self(ZLF, zD, "n")], "( n e. _om |-> %s ) = %s" % (IFW("n"), ZLF))
    # (d) the parameters' values
    SJ = "( ( ( %s +o J ) +o %s ) +o %s )" % (fJ, NF, NRJ)
    PSH = lambda v: "( %s ` ( %s +o %s ) )" % (IASs, SJ, v)
    ZSH = lambda v: "( %s ` ( %s +o %s ) )" % (ZLF, fJ, v)

    def pd(cn, ch, nl):
        An = Arith(p, cn, {fJ: up(p, fO, "%s e. _om" % fJ, ch), "J": up(p, sJ, "J e. _om", ch), NRJ: up(p, nrO, "%s e. _om" % NRJ, ch), NF: up(p, sN, "%s e. _om" % NF, ch), "n": nl})
        FN = "( %s +o n )" % fJ
        JF = "( ( dom ( 1st ` D ) +o J ) +o %s )" % FN
        e1 = cn.st("fveq2d", [An.eq("( %s +o n )" % SJ, "( %s +o %s )" % (NRJ, JF))], "%s = %s" % (PSH("n"), WSH(JF)))
        e2 = sh_at(cn, ch, JF, An.mem(JF))
        fnO = An.mem(FN)
        e3 = rsp_at(p, cn, "y", FN, "_om", W1b, up(p, w1, W1, ch), fnO)
        ss_ = cn.st("syl2anc", [up(p, fO, "%s e. _om" % fJ, ch), nl, p.st("nnaword1", [], "( ( %s e. _om /\\ n e. _om ) -> %s C_ %s )" % (fJ, fJ, FN))], "%s C_ %s" % (fJ, FN))
        nir = cn.st("syl", [cn.st("syl", [fnO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (FN, FN))], "Ord %s" % FN), p.st("ordirr", [], "( Ord %s -> -. %s e. %s )" % (FN, FN, FN))], "-. %s e. %s" % (FN, FN))
        nF = cn.st("mtod", [nir, cn.st("sseld", [ss_], "( %s e. %s -> %s e. %s )" % (FN, fJ, FN, FN))], "-. %s e. %s" % (FN, fJ))
        IFn = "if ( %s e. %s , %s , ( ( dom ( 1st ` D ) +o J ) +o %s ) )" % (FN, fJ, FN, FN)
        e4 = cn.st("fveq2d", [cn.st("iffalsed", [nF], "%s = %s" % (IFn, JF))], "( W ` %s ) = ( W ` %s )" % (IFn, JF))
        e5 = cn.st("eqtr3d", [e4, e3], "( W ` %s ) = %s" % (JF, ZSH("n")))
        return cn.st("eqtrd", [cn.st("eqtrd", [e1, e2], "%s = ( W ` %s )" % (PSH("n"), JF)), e5], "%s = %s" % (PSH("n"), ZSH("n")))
    wd = fn_eq("w", PSH, ZSH, pd)
    # A, B: the minor premise applied through the field binders and the chain
    mV = c.st("elexd", [mM], "M e. _V")
    RCb = lambda e, r, N, X, qv: "( %s -> A. %s e. %s A. z e. %s ( KAw ` <. z , <. %s , %s >. >. ) e. %s )" % (KPS(e, N), qv, KXT(e, N, "s", r, "U"), KI(RC(e, N, X), "<. s , <. %s , U >. >." % r), N, qv, KI(X, "<. s , <. %s , U >. >." % qv))

    def rcapp(N, Nl, X, Xl, E, El, kpl, R, Rl, Q, Ql, Zt, Zl, qv):
        xl = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), Xl], "%s e. LW" % X)
        k = c.st("sylc", [Nl, c.st("jca", [c.st("jca", [ss, sU], "( s e. %s /\\ U e. %s )" % (D1, D3)), xl], "( ( s e. %s /\\ U e. %s ) /\\ %s e. LW )" % (D1, D3, X)),
                          p.st("krcapp", [], "( %s e. _om -> ( ( ( s e. %s /\\ U e. %s ) /\\ %s e. LW ) -> A. e e. KEx A. r e. %s %s ) )" % (N, D1, D3, X, D2, RCb("e", "r", N, X, qv)))],
                 "A. e e. KEx A. r e. %s %s" % (D2, RCb("e", "r", N, X, qv)))
        k1 = rsp_at(p, c, "e", E, "KEx", lambda e: "A. r e. %s %s" % (D2, RCb(e, "r", N, X, qv)), k, El)
        k2 = rsp_at(p, c, "r", R, D2, lambda r: RCb(E, r, N, X, qv), k1, Rl)
        k3 = c.st("mpd", [kpl, k2], "A. %s e. %s A. z e. %s ( KAw ` <. z , <. %s , %s >. >. ) e. %s" % (qv, KXT(E, N, "s", R, "U"), KI(RC(E, N, X), "<. s , <. %s , U >. >." % R), N, qv, KI(X, "<. s , <. %s , U >. >." % qv)))
        k4 = rsp_at(p, c, qv, Q, KXT(E, N, "s", R, "U"), lambda q: "A. z e. %s ( KAw ` <. z , <. %s , %s >. >. ) e. %s" % (KI(RC(E, N, X), "<. s , <. %s , U >. >." % R), N, q, KI(X, "<. s , <. %s , U >. >." % q)), k3, Ql)
        return rsp_at(p, c, "z", Zt, KI(RC(E, N, X), "<. s , <. %s , U >. >." % R), lambda z: "( KAw ` <. %s , <. %s , %s >. >. ) e. %s" % (z, N, Q, KI(X, "<. s , <. %s , U >. >." % Q)), k4, Zl)
    a1 = rcapp(fJ, fO, RC1, rc1K, LJ, lK, kpL, "V", sV, "W", wX, "M", mM, "q")
    A1 = "( KAw ` <. M , <. %s , W >. >. )" % fJ
    a2 = rcapp(NRJ, nrO, RESJ, resK, CHJ, chK, kpch, "W", sW, IASs, iaX, A1, a1, "x")
    kc = c.st("syl2anc", [c.st("3jca", [mV, fO, nrO], "( M e. _V /\\ %s e. _om /\\ %s e. _om )" % (fJ, NRJ)), iaD,
                          p.st("kawcmp", [], "( ( ( M e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s e. %s ) -> ( KAw ` <. ( KAw ` <. M , <. %s , ( w e. _om |-> %s ) >. >. ) , <. %s , %s >. >. ) = ( KAw ` <. M , <. ( %s +o %s ) , %s >. >. ) )" % (
                              fJ, NRJ, IASs, D2, fJ, WSH("w"), NRJ, IASs, fJ, NRJ, IASs))],
              "( KAw ` <. ( KAw ` <. M , <. %s , ( w e. _om |-> %s ) >. >. ) , <. %s , %s >. >. ) = ( KAw ` <. M , <. ( %s +o %s ) , %s >. >. )" % (fJ, WSH("w"), NRJ, IASs, fJ, NRJ, IASs))
    kc2, KC2 = rw(p, c, kc, "( KAw ` <. ( KAw ` <. M , <. %s , ( w e. _om |-> %s ) >. >. ) , <. %s , %s >. >. ) = ( KAw ` <. M , <. ( %s +o %s ) , %s >. >. )" % (fJ, WSH("w"), NRJ, IASs, fJ, NRJ, IASs),
                  wsh, "( w e. _om |-> %s )" % WSH("w"), "W")
    VAL1 = "( KAw ` <. M , <. ( %s +o %s ) , %s >. >. )" % (fJ, NRJ, IASs)
    vin = c.st("eqeltrrd", [kc2, a2], "%s e. %s" % (VAL1, KI(RESJ, I3)))
    # NRV is NRJ
    sq = c.st("syl3anc", [sD, c.st("elexd", [sJ], "J e. _V"), c.st("elexd", [fO], "%s e. _V" % fJ),
                          p.st("kmsqval", [], "( ( D e. _V /\\ J e. _V /\\ %s e. _V ) -> %s = %s )" % (fJ, SQd("D", "J", fJ), H.SQF("J", fJ)))],
              "%s = %s" % (SQd("D", "J", fJ), H.SQF("J", fJ)))
    nrv = c.st("fveq2d", [sq], "%s = %s" % (NRV, NRJ))
    # D: the result type's value at IAS
    hd = "<. (/) , ( ( ( %s +o J ) +o %s ) +o %s ) >." % (fJ, NRJ, MO)
    ICp = "<. 2o , <. %s , %s >. >." % (Ks("J"), USp)
    MAJ1 = H.BA(ICp, SJ, Pp)
    MAJ = H.BA(MAJ1, NRJ, fJ)
    LBL = LIFT(BLJ, NRJ, "(/)")
    RSr = RS(LBL, Qq, hd)
    assert RESJ == "<. 3o , <. %s , %s >. >." % (RSr, MAJ), RESJ[:200]
    q3 = c.st("opelxpd", [ss, c.st("opelxpd", [iaD, sU], "<. %s , U >. e. ( %s X. %s )" % (IASs, D2, D3))], "%s e. %s" % (I3, DDs))
    kiav = c.st("syl", [q3, p.st("kiav", [p.st("fvex", [], "%s e. _V" % RSr), p.st("fvex", [], "%s e. _V" % MAJ)],
                                 "( %s e. %s -> %s = ( %s \" { %s } ) )" % (I3, DDs, KI(RESJ, I3), KI(RSr, I3), KI(MAJ, I3)))],
                "%s = ( %s \" { %s } )" % (KI(RESJ, I3), KI(RSr, I3), KI(MAJ, I3)))
    sV, uV = c.st("elexd", [ss], "s e. _V"), c.st("elexd", [sU], "U e. _V")
    iaV = c.st("elexd", [iaD], "%s e. _V" % IASs)
    o2_ = c.st("syl2anc", [sV, c.st("a1i", [p.st("opex", [], "<. %s , U >. e. _V" % IASs)], "<. %s , U >. e. _V" % IASs), p.st("op2ndg", [], "( ( s e. _V /\\ <. %s , U >. e. _V ) -> ( 2nd ` %s ) = <. %s , U >. )" % (IASs, I3, IASs))],
               "( 2nd ` %s ) = <. %s , U >." % (I3, IASs))
    o1_ = c.st("syl2anc", [iaV, uV, p.st("op1stg", [], "( ( %s e. _V /\\ U e. _V ) -> ( 1st ` <. %s , U >. ) = %s )" % (IASs, IASs, IASs))], "( 1st ` <. %s , U >. ) = %s" % (IASs, IASs))
    o12 = c.st("eqtrd", [c.st("fveq2d", [o2_], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , U >. )" % (I3, IASs)), o1_], "( 1st ` ( 2nd ` %s ) ) = %s" % (I3, IASs))
    # the motive
    IDXh = "( ( ( %s +o J ) +o %s ) +o %s )" % (fJ, NRJ, MO)
    kb0 = c.st("syl", [q3, p.st("kibv", [p.st("ovex", [], "%s e. _V" % IDXh)], "( %s e. %s -> %s = ( ( 1st ` ( 2nd ` %s ) ) ` %s ) )" % (I3, DDs, KI(hd, I3), I3, IDXh))],
               "%s = ( ( 1st ` ( 2nd ` %s ) ) ` %s )" % (KI(hd, I3), I3, IDXh))
    kb1 = c.st("eqtrd", [kb0, c.st("fveq1d", [o12], "( ( 1st ` ( 2nd ` %s ) ) ` %s ) = ( %s ` %s )" % (I3, IDXh, IASs, IDXh))], "%s = ( %s ` %s )" % (KI(hd, I3), IASs, IDXh))
    FJ = "( ( %s +o J ) +o %s )" % (fJ, MO)
    w2t = rsp_at(p, c, "e1", OJ, NF, W2b, w2, oJ)
    kb2 = c.st("fveq2d", [A.eq(IDXh, "( %s +o %s )" % (NRJ, FJ))], "( %s ` %s ) = %s" % (IASs, IDXh, WSH(FJ)))
    khd = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [kb1, kb2], "%s = %s" % (KI(hd, I3), WSH(FJ))), sh_at(c, [c.H], FJ, A.mem(FJ))], "%s = ( W ` %s )" % (KI(hd, I3), FJ)), w2t],
               "%s = %s" % (KI(hd, I3), MOm(OJ)))
    # kirs
    bljK = c.st("syl3anc", [lK, fO, kpL, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (LJ, fJ, KPS(LJ, fJ), BLJ))], "%s e. KEx" % BLJ)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    BODl = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (LBL, o, LBL, o, LIFT("( %s KAg %s )" % (BLJ, o), NRJ, "(/)"))
    CONl = "( A. o e. %s %s /\\ ( %s KSp %s ) = %s )" % (Qq, BODl("o"), LBL, Qq, LIFT("( %s KSp %s )" % (BLJ, Qq), NRJ, "(/)"))
    ksl = c.st("syl2anc", [c.st("jca", [nrO, z0], "( %s e. _om /\\ (/) e. _om )" % NRJ), c.st("3jca", [bljK, sQ, spL], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BLJ, Qq, SPA(BLJ, Qq))),
                           p.st("kspls", [], "( ( ( %s e. _om /\\ (/) e. _om ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (NRJ, BLJ, Qq, SPA(BLJ, Qq), CONl))], CONl)
    ksl2 = c.st("sylib", [c.st("simpld", [ksl], "A. o e. %s %s" % (Qq, BODl("o"))),
                          p.st("r19.26", [], "( A. o e. %s %s <-> ( %s /\\ A. o e. %s ( %s KAg o ) = %s ) )" % (Qq, BODl("o"), SPA(LBL, Qq), Qq, LBL, LIFT("( %s KAg o )" % BLJ, NRJ, "(/)")))],
                 "( %s /\\ A. o e. %s ( %s KAg o ) = %s )" % (SPA(LBL, Qq), Qq, LBL, LIFT("( %s KAg o )" % BLJ, NRJ, "(/)")))
    spLB, agLB = c.st("simpld", [ksl2], SPA(LBL, Qq)), c.st("simprd", [ksl2], "A. o e. %s ( %s KAg o ) = %s" % (Qq, LBL, LIFT("( %s KAg o )" % BLJ, NRJ, "(/)")))
    lblK = c.st("syl3anc", [bljK, nrO, z0, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (BLJ, NRJ, LBL))], "%s e. KEx" % LBL)
    hdK = c.st("syl", [A.mem(IDXh), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (IDXh, hd))], "%s e. KEx" % hd)
    IDXR = "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (LBL, KI("( %s KAg w )" % LBL, I3))
    KRS = "( %s e. KEx /\\ %s = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (RSr, KI(RSr, I3), KI(hd, I3), Qq, IDXR)
    krs = c.st("syl2anc", [c.st("jca", [c.st("3jca", [ss, iaD, sU], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, IASs, D2, D3)), hdK], "( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx )" % (D1, IASs, D2, D3, hd)),
                           c.st("3jca", [lblK, sQ, spLB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (LBL, Qq, SPA(LBL, Qq))),
                           p.st("kirs", [], "( ( ( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (D1, IASs, D2, D3, hd, LBL, Qq, SPA(LBL, Qq), KRS))], KRS)
    krs2, _ = rw(p, c, c.st("simprd", [krs], "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(RSr, I3), KI(hd, I3), Qq, IDXR)), "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(RSr, I3), KI(hd, I3), Qq, IDXR), khd, KI(hd, I3), MOm(OJ))
    # D3: the index arguments' values are the tree's root index values
    pfO = A.mem(PF)
    bjK = c.st("syl3anc", [cK, pfO, kpc,
                           p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CJ, PF, KPS(CJ, PF), Bj))], "%s e. KEx" % Bj)
    exB = c.st("simprd", [c.st("syl3anc", [bjK, c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN), sph,
                                           p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (Bj, NN, SPH, Bj, NN, NN, Bj))],
                               "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (Bj, NN, NN, Bj))], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, Bj))
    exL = c.st("simprd", [c.st("syl3anc", [lblK, sQ, spLB, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (LBL, Qq, SPA(LBL, Qq), LBL, Qq, Qq, LBL))],
                               "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (LBL, Qq, Qq, LBL))], "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, LBL))
    vq = kasm.apply(p, c, "kmvqxt", KVQXT_H, KVQXT_CX, {})
    vqX = cg(p, c, c.st("simpld", [vq], VQXT1), x1, X1, "J", VQXT1)
    vqD = c.st("simpld", [xtsh2(p, c, BJ, bK, "Z", sZ, fJ, fO, kpb, UTt, ut, VQX, vqX)], "%s e. %s" % (VQX, D2))
    SB0 = KSB(fJ, fJ)
    ka = c.st("syl2anc", [fO, z0, p.st("ksbadd", [], "( ( %s e. _om /\\ (/) e. _om ) -> ( KSb ` <. ( %s +o (/) ) , %s >. ) = (/) )" % (fJ, fJ, fJ))], "( KSb ` <. ( %s +o (/) ) , %s >. ) = (/)" % (fJ, fJ))
    n0 = c.st("syl", [fO, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (fJ, fJ, fJ))], "( %s +o (/) ) = %s" % (fJ, fJ))
    sb0, _ = rw(p, c, ka, "( KSb ` <. ( %s +o (/) ) , %s >. ) = (/)" % (fJ, fJ), n0, "( %s +o (/) )" % fJ, fJ)

    def pv(cn, ch, nl):
        e1 = cn.st("fveq2d", [cn.st("oveq1d", [up(p, sb0, "%s = (/)" % SB0, ch)], "( %s +o n ) = ( (/) +o n )" % SB0)], "( %s ` ( %s +o n ) ) = ( %s ` ( (/) +o n ) )" % (VQX, SB0, VQX))
        e2 = cn.st("fveq2d", [cn.st("syl", [nl, p.st("nna0r", [], "( n e. _om -> ( (/) +o n ) = n )")], "( (/) +o n ) = n")], "( %s ` ( (/) +o n ) ) = ( %s ` n )" % (VQX, VQX))
        return cn.st("eqtrd", [e1, e2], "( %s ` ( %s +o n ) ) = ( %s ` n )" % (VQX, SB0, VQX))
    SHQf = k28c.SHQ(fJ)
    assert SHQf == "( v e. _om |-> ( %s ` ( %s +o v ) ) )" % (VQX, SB0)
    shq = c.st("eqtr4d", [fn_eq("v", lambda v: "( %s ` ( %s +o %s ) )" % (VQX, SB0, v), lambda v: "( %s ` %s )" % (VQX, v), pv), fn_self(VQX, vqD, "v")], "%s = %s" % (SHQf, VQX))
    ZRZ = ZR("D", "J", ZLF)
    assert ZRZ == BL(ZLF, fJ)
    zrv = c.st("eqtrd", [zlB, shq], "%s = %s" % (ZRZ, VQX))
    # ZL is reached through the constructor's binders
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    zT = g("Z e. %s" % KXT(CJ, Pp, "S", R0, "U"))
    kss = c.st("syl2anc", [sP, fO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, PF))], "%s C_ %s" % (Pp, PF))
    kpcP = c.st("mpd", [kpc, c.st("syl", [kss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, PF, KPS(CJ, PF), KPS(CJ, Pp)))], "( %s -> %s )" % (KPS(CJ, PF), KPS(CJ, Pp)))], KPS(CJ, Pp))
    JH = "( ( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ ( Z e. %s /\\ %s e. %s ) ) -> %s e. %s )" % (
        D1, R0, D2, D3, CJ, KPS(CJ, Pp), Pp, fJ, KXT(CJ, Pp, "S", R0, "U"), ZLF, XTh(fJ, "U"), ZLF, XTC)
    zlC = c.st("syl", [c.st("jca", [c.st("jca", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [cK, kpcP, c.st("jca", [sP, fO], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ))], "( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) )" % (CJ, KPS(CJ, Pp), Pp, fJ))],
                                                "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (D1, R0, D2, D3, CJ, KPS(CJ, Pp), Pp, fJ)),
                                       c.st("jca", [zT, zlX], "( Z e. %s /\\ %s e. %s )" % (KXT(CJ, Pp, "S", R0, "U"), ZLF, XTh(fJ, "U")))],
                              JH[2:JH.index(" ) -> ") + 2]), p.st("kxtjoin", [], JH)], "%s e. %s" % (ZLF, XTC))
    srz = rsp_at(p, c, "x", ZLF, XTC, SRXb, srx, zlC)
    # the root index values
    xV = c.st("elexd", [g("X e. %s" % LB24("D", "S", "T", "Z"))], "X e. _V")
    RXX = RX("D", "S", "T", "Z", "X")
    RXB = RXbody("D", "S", "T", "Z", "X")
    rxv = c.st("syl2anc", [c.st("jca", [sD, c.st("elexd", [sS], "S e. _V")], "( D e. _V /\\ S e. _V )"), c.st("3jca", [c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sZ], "Z e. _V"), xV], "( T e. _V /\\ Z e. _V /\\ X e. _V )"),
                           p.st("kmrxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ X e. _V ) ) -> %s = %s )" % (RXX, RXB))], "%s = %s" % (RXX, RXB))
    rxj = cg(p, c, rxv, x1, X1, "J", "%s = %s" % (RXX, RXB))
    RXBJ = RXB.replace(X1, "J")
    BBJ = BD(BD(CJ, Pp), fJ)
    assert BBJ in RXBJ
    bcm = c.st("syl2anc", [c.st("jca", [cK, kpcP], "( %s e. KEx /\\ %s )" % (CJ, KPS(CJ, Pp))), c.st("jca", [sP, fO], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ)),
                           p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s = %s )" % (CJ, KPS(CJ, Pp), Pp, fJ, BBJ, Bj))], "%s = %s" % (BBJ, Bj))
    rxm, RXM_ = rw(p, c, rxj, "%s = %s" % (RXX, RXBJ), bcm, BBJ, Bj)
    RXP = RXM_[len("%s = " % RXX):]
    RXM = "( i e. %s |-> %s )" % (Qq, KI("( %s KAg i )" % Bj, "<. S , <. %s , %s >. >." % (VQX, UTt)))
    assert RXP == "<. %s , %s >." % (OJ, RXM), RXP[:300]
    rmV = p.st("mptex", [p.st("fvex", [], "%s e. _V" % Qq)], "%s e. _V" % RXM)
    ojV = p.st("fvex", [], "%s e. _V" % OJ)
    RXXo = RXX
    tgX = c.st("eqtrd", [c.st("fveq2d", [rxm], "( 1st ` %s ) = ( 1st ` %s )" % (RXXo, RXP)), c.st("a1i", [p.st("op1st", [ojV, rmV], "( 1st ` %s ) = %s" % (RXP, OJ))], "( 1st ` %s ) = %s" % (RXP, OJ))],
               "( 1st ` %s ) = %s" % (RXXo, OJ))
    RXX = "( 2nd ` %s )" % RXXo
    rxm = c.st("eqtrd", [c.st("fveq2d", [rxm], "%s = ( 2nd ` %s )" % (RXX, RXP)), c.st("a1i", [p.st("op2nd", [ojV, rmV], "( 2nd ` %s ) = %s" % (RXP, RXM))], "( 2nd ` %s ) = %s" % (RXP, RXM))],
               "%s = %s" % (RXX, RXM))
    KIV = lambda x, t: KI("( %s KAg %s )" % (Bj, x), "<. S , <. %s , %s >. >." % (VQX, t))
    assert RXM == "( i e. %s |-> %s )" % (Qq, KIV("i", UTt)), RXM[:300]
    LRX = "( l' e. _om |-> ( %s ` l' ) )" % RXX

    def rx_lw(cv):
        ch = [c.H, cv.H]
        L = lambda lab, s_: up(p, lab, s_, ch)
        e1 = cv.st("fveq1d", [L(rxm, "%s = %s" % (RXX, RXM))], "( %s ` n ) = ( %s ` n )" % (RXX, RXM))
        c1 = Ctx(p, (cv.t, "n e. %s" % Qq))
        ch1 = ch + [c1.H]
        nQ = c1.get("n e. %s" % Qq)
        f1 = c1.st("syl", [nQ, p.st("fvmpt", [p.st("!cong", [], "( i = n -> %s = %s )" % (KIV("i", UTt), KIV("n", UTt))), p.st("eqid", [], "%s = %s" % (RXM, RXM)), p.st("fvex", [], "%s e. _V" % KIV("n", UTt))],
                                    "( n e. %s -> ( %s ` n ) = %s )" % (Qq, RXM, KIV("n", UTt)))], "( %s ` n ) = %s" % (RXM, KIV("n", UTt)))
        nN = c1.st("sseldd", [up(p, qN, "%s C_ %s" % (Qq, NN), ch1), nQ], "n e. %s" % NN)
        aK = rsp_at(p, c1, "o", "n", NN, lambda o: "( %s KAg %s ) e. KEx" % (Bj, o), up(p, exB, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, Bj), ch1), nN)
        kl = c1.st("syl2anc", [aK, c1.st("3jca", [up(p, sS, "S e. %s" % D1, ch1), up(p, vqD, "%s e. %s" % (VQX, D2), ch1), up(p, ut, k28c.UTD3, ch1)], "( S e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, VQX, D2, UTt, D3)),
                               p.st("kilw", [], "( ( ( %s KAg n ) e. KEx /\\ ( S e. %s /\\ %s e. %s /\\ %s e. %s ) ) -> %s e. LW )" % (Bj, D1, VQX, D2, UTt, D3, KIV("n", UTt)))], "%s e. LW" % KIV("n", UTt))
        g1 = c1.st("eqeltrd", [f1, kl], "( %s ` n ) e. LW" % RXM)
        c2 = Ctx(p, (cv.t, "-. n e. %s" % Qq))
        dm = c2.st("a1i", [p.st("dmmptss", [p.st("eqid", [], "%s = %s" % (RXM, RXM))], "dom %s C_ %s" % (RXM, Qq))], "dom %s C_ %s" % (RXM, Qq))
        nd = c2.st("ssneldd", [dm, c2.get("-. n e. %s" % Qq)], "-. n e. dom %s" % RXM)
        f2 = c2.st("syl", [nd, p.st("ndmfv", [], "( -. n e. dom %s -> ( %s ` n ) = (/) )" % (RXM, RXM))], "( %s ` n ) = (/)" % RXM)
        g2 = c2.st("eqeltrd", [f2, c2.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( %s ` n ) e. LW" % RXM)
        gg = p.st("pm2.61dan", [g1, g2], "( %s -> ( %s ` n ) e. LW )" % (cv.H, RXM))
        return cv.st("eqeltrd", [e1, gg], "( %s ` n ) e. LW" % RXX)
    lrxn = fd2(p, c, "n", "( %s ` n )" % RXX, rx_lw)
    cbn = p.st("cbvmptv", [p.st("!cong", [], "( n = l' -> ( %s ` n ) = ( %s ` l' ) )" % (RXX, RXX))], "( n e. _om |-> ( %s ` n ) ) = %s" % (RXX, LRX))
    lrxD = c.st("eqeltrrid", [cbn, lrxn], "%s e. %s" % (LRX, D2))
    idD = c.st("syl2anc", [c.st("3jca", [ss, iaD, sU], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, IASs, D2, D3)), c.st("elexd", [lblK], "%s e. _V" % LBL),
                           p.st("kargsd2", [], "( ( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. _V ) -> %s e. %s )" % (D1, IASs, D2, D3, LBL, IDXR, D2))], "%s e. %s" % (IDXR, D2))
    NIs = "( Y i^i %s ) = (/)" % Dq["NMS"]
    utw = c.st("syl2anc", [c.st("jca", [sD, c.st("elexd", [sT], "T e. _V")], "( D e. _V /\\ T e. _V )"), c.st("jca", [yP, g(NIs)], "( Y e. ~P _om /\\ %s )" % NIs),
                           p.st("kmutagr", [], "( ( ( D e. _V /\\ T e. _V ) /\\ ( Y e. ~P _om /\\ %s ) ) -> A. w e. Y ( T ` w ) = ( %s ` w ) )" % (NIs, UTt))], "A. w e. Y ( T ` w ) = ( %s ` w )" % UTt)
    utg = c.st("sylib", [utw, p.st("cbvralvw", [p.st("!cong", [], "( w = o -> ( ( T ` w ) = ( %s ` w ) <-> ( T ` o ) = ( %s ` o ) ) )" % (UTt, UTt))],
                                   "( A. w e. Y ( T ` w ) = ( %s ` w ) <-> A. o e. Y ( T ` o ) = ( %s ` o ) )" % (UTt, UTt))], "A. o e. Y ( T ` o ) = ( %s ` o )" % UTt)

    def idx_at(ca):
        ch = [c.H, ca.H]
        L = lambda lab, s_: up(p, lab, s_, ch)
        aQ = ca.get("a e. %s" % Qq)
        aO = ca.st("syl2anc", [aQ, L(sQ, "%s e. _om" % Qq), p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (Qq, Qq))], "a e. _om")
        IFa = lambda w: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (LBL, w, KI("( %s KAg %s )" % (LBL, w), I3))
        f1 = ca.st("syl", [aO, p.st("fvmpt", [p.st("!cong", [], "( w = a -> %s = %s )" % (IFa("w"), IFa("a"))), p.st("eqid", [], "%s = %s" % (IDXR, IDXR)),
                                              p.st("ifex", [p.st("fvex", [], "%s e. _V" % KI("( %s KAg a )" % LBL, I3)), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % IFa("a"))],
                                   "( a e. _om -> ( %s ` a ) = %s )" % (IDXR, IFa("a")))], "( %s ` a ) = %s" % (IDXR, IFa("a")))
        aKL = rsp_at(p, ca, "o", "a", Qq, lambda o: "( %s KAg %s ) e. KEx" % (LBL, o), L(exL, "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, LBL)), aQ)
        f2 = ca.st("iftrued", [aKL], "%s = %s" % (IFa("a"), KI("( %s KAg a )" % LBL, I3)))
        e1 = rsp_at(p, ca, "o", "a", Qq, lambda o: "( %s KAg %s ) = %s" % (LBL, o, LIFT("( %s KAg %s )" % (BLJ, o), NRJ, "(/)")), L(agLB, "A. o e. %s ( %s KAg o ) = %s" % (Qq, LBL, LIFT("( %s KAg o )" % BLJ, NRJ, "(/)"))), aQ)
        e2 = rsp_at(p, ca, "o", "a", Qq, lambda o: "( %s KAg %s ) = %s" % (BLJ, o, LIo(o)), L(agL, "A. o e. %s ( %s KAg o ) = %s" % (Qq, BLJ, LIo("o"))), aQ)
        A2a = LIo("a")
        EA = LIFT(A2a, NRJ, "(/)")
        eA = ca.st("eqtrd", [e1, ca.st("syl", [e2, p.st("!cong", [], "( ( %s KAg a ) = %s -> %s = %s )" % (BLJ, A2a, LIFT("( %s KAg a )" % BLJ, NRJ, "(/)"), EA))], "%s = %s" % (LIFT("( %s KAg a )" % BLJ, NRJ, "(/)"), EA))],
                   "( %s KAg a ) = %s" % (LBL, EA))
        kA = ca.st("fveq1d", [ca.st("fveq2d", [eA], "( KI ` ( %s KAg a ) ) = ( KI ` %s )" % (LBL, EA))], "%s = %s" % (KI("( %s KAg a )" % LBL, I3), KI(EA, I3)))
        aN = ca.st("sseldd", [L(qN, "%s C_ %s" % (Qq, NN)), aQ], "a e. %s" % NN)
        BA_ = "( %s KAg a )" % Bj
        bK_ = rsp_at(p, ca, "o", "a", NN, lambda o: "( %s KAg %s ) e. KEx" % (Bj, o), L(exB, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, Bj)), aN)
        A1a = INSL(BA_, USp)
        usl = L(c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO)), "%s e. %s" % (USp, KLO))
        a1K = ca.st("syl2anc", [bK_, usl, p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (BA_, USp, KLO, A1a))], "%s e. KEx" % A1a)
        sj = ca.st("syl2anc", [L(sN, "%s e. _om" % NF), L(sJ, "J e. _om"), p.st("nnacl", [], "( ( %s e. _om /\\ J e. _om ) -> %s e. _om )" % (NF, NFJ))], "%s e. _om" % NFJ)
        a2K = ca.st("syl3anc", [a1K, sj, L(fO, "%s e. _om" % fJ), p.st("kliftex", [], "( ( %s e. KEx /\\ ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om ) -> %s e. KEx )" % (A1a, fJ, A2a))], "%s e. KEx" % A2a)
        MV = "( v e. _om |-> %s )" % IF0("v")
        l2 = ca.st("syl3anc", [a2K, ca.st("jca", [L(nrO, "%s e. _om" % NRJ), L(z0, "(/) e. _om")], "( %s e. _om /\\ (/) e. _om )" % NRJ),
                               ca.st("3jca", [L(ss, "s e. %s" % D1), L(iaD, "%s e. %s" % (IASs, D2)), L(sU, "U e. %s" % D3)], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, IASs, D2, D3)),
                               p.st("kilift", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ (/) e. _om ) /\\ ( s e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s = %s )" % (A2a, NRJ, D1, IASs, D2, D3, KI(EA, I3), KI(A2a, "<. s , <. %s , U >. >." % MV)))],
                    "%s = %s" % (KI(EA, I3), KI(A2a, "<. s , <. %s , U >. >." % MV)))
        l2b, L2B = rw(p, ca, l2, "%s = %s" % (KI(EA, I3), KI(A2a, "<. s , <. %s , U >. >." % MV)), L(wb, "%s = W" % MV), MV, "W")
        MZ = "( n e. _om |-> %s )" % IFW("n")
        l1 = ca.st("syl3anc", [a1K, ca.st("jca", [sj, L(fO, "%s e. _om" % fJ)], "( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om )" % fJ),
                               ca.st("3jca", [L(ss, "s e. %s" % D1), L(sW, "W e. %s" % D2), L(sU, "U e. %s" % D3)], "( s e. %s /\\ W e. %s /\\ U e. %s )" % (D1, D2, D3)),
                               p.st("kilift", [], "( ( %s e. KEx /\\ ( ( dom ( 1st ` D ) +o J ) e. _om /\\ %s e. _om ) /\\ ( s e. %s /\\ W e. %s /\\ U e. %s ) ) -> %s = %s )" % (A1a, fJ, D1, D2, D3, KI(A2a, "<. s , <. W , U >. >."), KI(A1a, "<. s , <. %s , U >. >." % MZ)))],
                    "%s = %s" % (KI(A2a, "<. s , <. W , U >. >."), KI(A1a, "<. s , <. %s , U >. >." % MZ)))
        l1b, L1B = rw(p, ca, l1, "%s = %s" % (KI(A2a, "<. s , <. W , U >. >."), KI(A1a, "<. s , <. %s , U >. >." % MZ)), L(wc, "%s = %s" % (MZ, ZLF)), MZ, ZLF)
        KIZ = lambda lev, x, t: KI(BA_, "<. %s , <. %s , %s >. >." % (lev, x, t))
        l0 = ca.st("syl3anc", [bK_, usl, ca.st("3jca", [L(ss, "s e. %s" % D1), L(zD, "%s e. %s" % (ZLF, D2)), L(sU, "U e. %s" % D3)], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, ZLF, D2, D3)),
                               p.st("kiinsl", [], "( ( %s e. KEx /\\ %s e. %s /\\ ( s e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s = %s )" % (BA_, USp, KLO, D1, ZLF, D2, D3, KI(A1a, "<. s , <. %s , U >. >." % ZLF), KIZ(SGGs, ZLF, "U")))],
                    "%s = %s" % (KI(A1a, "<. s , <. %s , U >. >." % ZLF), KIZ(SGGs, ZLF, "U")))
        l0b, L0B = rw(p, ca, l0, "%s = %s" % (KI(A1a, "<. s , <. %s , U >. >." % ZLF), KIZ(SGGs, ZLF, "U")), L(sgeq, SGEQ), SGGs, "S")
        nm = rsp_at(p, ca, "o", "a", NN, lambda o: "( ( KNm ` ( %s KAg %s ) ) ` Y ) = 1o" % (Bj, o), L(nmb, NMB), aN)

        def kinmo(R_, Rl, T1, T1l, T2, T2l, agl):
            return ca.st("syl3anc", [ca.st("3jca", [bK_, L(yP, "Y e. ~P _om"), nm], "( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o )" % (BA_, BA_)),
                                     ca.st("jca", [L(sS, "S e. %s" % D1), Rl], "( S e. %s /\\ %s e. %s )" % (D1, R_, D2)),
                                     ca.st("jca", [ca.st("jca", [T1l, T2l], "( %s e. %s /\\ %s e. %s )" % (T1, D3, T2, D3)), agl], "( ( %s e. %s /\\ %s e. %s ) /\\ A. o e. Y ( %s ` o ) = ( %s ` o ) )" % (T1, D3, T2, D3, T1, T2)),
                                     p.st("kinmo", [], "( ( ( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o ) /\\ ( S e. %s /\\ %s e. %s ) /\\ ( ( %s e. %s /\\ %s e. %s ) /\\ A. o e. Y ( %s ` o ) = ( %s ` o ) ) ) -> %s = %s )" % (
                                         BA_, BA_, D1, R_, D2, T1, D3, T2, D3, T1, T2, KIZ("S", R_, T1), KIZ("S", R_, T2)))], "%s = %s" % (KIZ("S", R_, T1), KIZ("S", R_, T2)))
        tu = kinmo(ZLF, L(zD, "%s e. %s" % (ZLF, D2)), "T", L(sT, "T e. %s" % D3), "U", L(sU, "U e. %s" % D3), L(agr, "A. o e. Y ( T ` o ) = ( U ` o )"))
        sr = rsp_at(p, ca, "i", "a", Qq, lambda i: "%s = %s" % (KIg("( %s KAg %s )" % (Bj, i), ZLF, "T"), KIg("( %s KAg %s )" % (Bj, i), ZRZ, "T")), L(srz, SRXb(ZLF)), aQ)
        sr2, SR2 = rw(p, ca, sr, "%s = %s" % (KIZ("S", ZLF, "T"), KIZ("S", ZRZ, "T")), L(zrv, "%s = %s" % (ZRZ, VQX)), ZRZ, VQX)
        tut = kinmo(VQX, L(vqD, "%s e. %s" % (VQX, D2)), "T", L(sT, "T e. %s" % D3), UTt, L(ut, k28c.UTD3), L(utg, "A. o e. Y ( T ` o ) = ( %s ` o )" % UTt))
        chain = ca.st("eqtrd", [ca.st("eqtrd", [ca.st("eqtrd", [f1, f2], "( %s ` a ) = %s" % (IDXR, KI("( %s KAg a )" % LBL, I3))), kA], "( %s ` a ) = %s" % (IDXR, KI(EA, I3))), l2b], "( %s ` a ) = %s" % (IDXR, KI(A2a, "<. s , <. W , U >. >.")))
        chain = ca.st("eqtrd", [ca.st("eqtrd", [chain, l1b], "( %s ` a ) = %s" % (IDXR, KI(A1a, "<. s , <. %s , U >. >." % ZLF))), l0b], "( %s ` a ) = %s" % (IDXR, KIZ("S", ZLF, "U")))
        chain = ca.st("eqtr4d", [chain, tu], "( %s ` a ) = %s" % (IDXR, KIZ("S", ZLF, "T")))
        chain = ca.st("eqtrd", [ca.st("eqtrd", [chain, sr2], "( %s ` a ) = %s" % (IDXR, KIZ("S", VQX, "T"))), tut], "( %s ` a ) = %s" % (IDXR, KIZ("S", VQX, UTt)))
        g1 = ca.st("syl", [aO, p.st("fvmpt", [p.st("!cong", [], "( l' = a -> ( %s ` l' ) = ( %s ` a ) )" % (RXX, RXX)), p.st("eqid", [], "%s = %s" % (LRX, LRX)), p.st("fvex", [], "( %s ` a ) e. _V" % RXX)],
                                   "( a e. _om -> ( %s ` a ) = ( %s ` a ) )" % (LRX, RXX))], "( %s ` a ) = ( %s ` a )" % (LRX, RXX))
        g2 = ca.st("fveq1d", [L(rxm, "%s = %s" % (RXX, RXM))], "( %s ` a ) = ( %s ` a )" % (RXX, RXM))
        g3_ = ca.st("syl", [aQ, p.st("fvmpt", [p.st("!cong", [], "( i = a -> %s = %s )" % (KIV("i", UTt), KIV("a", UTt))), p.st("eqid", [], "%s = %s" % (RXM, RXM)), p.st("fvex", [], "%s e. _V" % KIV("a", UTt))],
                                     "( a e. %s -> ( %s ` a ) = %s )" % (Qq, RXM, KIV("a", UTt)))], "( %s ` a ) = %s" % (RXM, KIV("a", UTt)))
        gl = ca.st("eqtrd", [ca.st("eqtrd", [g1, g2], "( %s ` a ) = ( %s ` a )" % (LRX, RXM)), g3_], "( %s ` a ) = %s" % (LRX, KIV("a", UTt)))
        return ca.st("eqtr4d", [chain, gl], "( %s ` a ) = ( %s ` a )" % (IDXR, LRX))
    agi = ral_intro(p, c, "o", "a", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (IDXR, o, LRX, o), idx_at)
    oV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % MOm(OJ))], "%s e. _V" % MOm(OJ))
    kx = kawext2(p, c, Qq, sQ, LRX, lrxD, MOm(OJ), oV, IDXR, idD, agi)
    # D4: the constructor applied to the parameters and the fields is the tree
    KBA = lambda Hh, C, i, r: "%s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( %s ` ( %s +o w ) ) ) >. >. )" % (
        KI(H.BA(Hh, i, C), "<. s , <. %s , U >. >." % r), KI(Hh, "<. s , <. %s , U >. >." % r), C, r, i)

    def kiba(Hh, Hv, C, Cl, i, il):
        k0 = c.st("sylc", [Cl, c.st("jca", [ss, sU], "( s e. %s /\\ U e. %s )" % (D1, D3)),
                           p.st("kiba", [Hv], "( %s e. _om -> ( ( s e. %s /\\ U e. %s ) -> A. i e. _om A. r e. %s %s ) )" % (C, D1, D3, D2, KBA(Hh, C, "i", "r")))],
                  "A. i e. _om A. r e. %s %s" % (D2, KBA(Hh, C, "i", "r")))
        k1 = rsp_at(p, c, "i", i, "_om", lambda i_: "A. r e. %s %s" % (D2, KBA(Hh, C, i_, "r")), k0, il)
        return rsp_at(p, c, "r", IASs, D2, lambda r: KBA(Hh, C, i, r), k1, iaD)
    m1 = kiba(MAJ1, p.st("fvex", [], "%s e. _V" % MAJ1), fJ, fO, NRJ, nrO)
    m2 = kiba(ICp, p.st("opex", [], "%s e. _V" % ICp), Pp, sP, SJ, A.mem(SJ))
    usV = p.st("elexi", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. _V" % USp)
    SGn = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` ( 1st ` %s ) ) )" % (USp, I3)
    kc0 = c.st("syl", [q3, p.st("kicv", [p.st("fvex", [], "%s e. _V" % Ks("J")), usV], "( %s e. %s -> %s = ( ( ( 2nd ` ( 2nd ` %s ) ) ` %s ) ` %s ) )" % (I3, DDs, KI(ICp, I3), I3, Ks("J"), SGn))],
               "%s = ( ( ( 2nd ` ( 2nd ` %s ) ) ` %s ) ` %s )" % (KI(ICp, I3), I3, Ks("J"), SGn))
    o22 = c.st("eqtrd", [c.st("fveq2d", [o2_], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. %s , U >. )" % (I3, IASs)),
                         c.st("syl2anc", [iaV, uV, p.st("op2ndg", [], "( ( %s e. _V /\\ U e. _V ) -> ( 2nd ` <. %s , U >. ) = U )" % (IASs, IASs))], "( 2nd ` <. %s , U >. ) = U" % IASs)], "( 2nd ` ( 2nd ` %s ) ) = U" % I3)
    o1s = c.st("syl2anc", [sV, c.st("a1i", [p.st("opex", [], "<. %s , U >. e. _V" % IASs)], "<. %s , U >. e. _V" % IASs), p.st("op1stg", [], "( ( s e. _V /\\ <. %s , U >. e. _V ) -> ( 1st ` %s ) = s )" % (IASs, I3))], "( 1st ` %s ) = s" % I3)
    kc1, KC1 = rw(p, c, kc0, "%s = ( ( ( 2nd ` ( 2nd ` %s ) ) ` %s ) ` %s )" % (KI(ICp, I3), I3, Ks("J"), SGn), o22, "( 2nd ` ( 2nd ` %s ) )" % I3, "U")
    kc2_, KC2_ = rw(p, c, kc1, KC1, o1s, "( 1st ` %s )" % I3, "s")
    SGn2 = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` s ) )" % USp
    cbj = p.st("cbvmptv", [p.st("!cong", [], "( n = j -> ( ( KEv ` ( %s ` n ) ) ` s ) = ( ( KEv ` ( %s ` j ) ) ` s ) )" % (USp, USp))], "%s = %s" % (SGn2, SGGs))
    kc3, KC3 = rw(p, c, kc2_, KC2_, c.st("eqtrd", [c.st("a1i", [cbj], "%s = %s" % (SGn2, SGGs)), sgeq], "%s = S" % SGn2), SGn2, "S")
    kc4, KC4 = rw(p, c, kc3, KC3, uk, "( U ` %s )" % Ks("J"), VCB("D", "J", "T", "U"))
    VB0 = VCBbody("D", "J", "T", "U")
    # the bound s of the constructor's value renamed to p : S is substituted by a term with s free
    VB = trep(VB0, "s", "p")
    vcv = c.st("syl2anc", [c.st("jca", [sD, c.st("elexd", [sJ], "J e. _V")], "( D e. _V /\\ J e. _V )"), c.st("jca", [c.st("elexd", [sT], "T e. _V"), uV], "( T e. _V /\\ U e. _V )"),
                           p.st("kmvcval", [], "( ( ( D e. _V /\\ J e. _V ) /\\ ( T e. _V /\\ U e. _V ) ) -> %s = %s )" % (VCB("D", "J", "T", "U"), VB))], "%s = %s" % (VCB("D", "J", "T", "U"), VB))
    KCUv = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (CJ, PF, FCb("D", "J", "S", "T"), R0)
    KCUs = "( ( KCu ` %s ) ` <. %s , <. %s , <. p , <. %s , U >. >. >. >. )" % (CJ, PF, FCb("D", "J", "p", "T"), R0)
    assert VB == "( p e. %s |-> %s )" % (D1, KCUs)
    vfs = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( p = S -> %s = %s )" % (KCUs, KCUv)), p.st("eqid", [], "%s = %s" % (VB, VB)), p.st("fvex", [], "%s e. _V" % KCUv)],
                                "( S e. %s -> ( %s ` S ) = %s )" % (D1, VB, KCUv))], "( %s ` S ) = %s" % (VB, KCUv))
    vcs = c.st("eqtrd", [c.st("fveq1d", [vcv], "( %s ` S ) = ( %s ` S )" % (VCB("D", "J", "T", "U"), VB)), vfs], "( %s ` S ) = %s" % (VCB("D", "J", "T", "U"), KCUv))
    kic = c.st("eqtrd", [kc4, vcs], "%s = %s" % (KI(ICp, I3), KCUv))
    ZSHw = "( w e. _om |-> %s )" % ZSH("w")
    m2b, M2B = rw(p, c, m2, KBA(ICp, Pp, SJ, IASs), kic, KI(ICp, I3), KCUv)
    m2c, M2C = rw(p, c, m2b, M2B, wd, "( w e. _om |-> %s )" % PSH("w"), ZSHw)
    K1 = "( KAw ` <. %s , <. %s , %s >. >. )" % (KCUv, Pp, ZSHw)
    assert M2C == "%s = %s" % (KI(MAJ1, I3), K1), M2C[:200]
    m1b, M1B = rw(p, c, m1, KBA(MAJ1, fJ, NRJ, IASs), m2c, KI(MAJ1, I3), K1)
    m1c, M1C = rw(p, c, m1b, M1B, wsh, "( w e. _om |-> %s )" % WSH("w"), "W")
    assert M1C == "%s = ( KAw ` <. %s , <. %s , W >. >. )" % (KI(MAJ, I3), K1, fJ), M1C[:200]

    def wz_at(ca):
        ch = [c.H, ca.H]
        aF = ca.get("a e. %s" % fJ)
        aO = ca.st("syl2anc", [aF, up(p, fO, "%s e. _om" % fJ, ch), p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (fJ, fJ))], "a e. _om")
        w1a = rsp_at(p, ca, "y", "a", "_om", W1b, up(p, w1, W1, ch), aO)
        IFa = "if ( a e. %s , a , ( ( dom ( 1st ` D ) +o J ) +o a ) )" % fJ
        return ca.st("eqtr3d", [ca.st("fveq2d", [ca.st("iftrued", [aF], "%s = a" % IFa)], "( W ` %s ) = ( W ` a )" % IFa), w1a], "( W ` a ) = ( %s ` a )" % ZLF)
    agw = ral_intro(p, c, "o", "a", fJ, lambda o: "( W ` %s ) = ( %s ` %s )" % (o, ZLF, o), wz_at)
    k1V = c.st("a1i", [p.st("fvex", [], "%s e. _V" % K1)], "%s e. _V" % K1)
    kxw = kawext2(p, c, fJ, fO, ZLF, zD, K1, k1V, "W", sW, agw)
    kcm = c.st("syl2anc", [c.st("3jca", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KCUv)], "%s e. _V" % KCUv), sP, fO], "( %s e. _V /\\ %s e. _om /\\ %s e. _om )" % (KCUv, Pp, fJ)), zD,
                           p.st("kawcmp", [], "( ( ( %s e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s e. %s ) -> ( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (
                               KCUv, Pp, fJ, ZLF, D2, K1, fJ, ZLF, KCUv, PF, ZLF))], "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (K1, fJ, ZLF, KCUv, PF, ZLF))
    FCB = FCb("D", "J", "S", "T")
    from k40g import KFCB_H
    fcd = kasm.apply(p, c, "kmfcbfd", KFCB_H, "%s e. %s" % (FCB, FD), {})
    CUB = lambda e, r: "( %s -> A. q e. %s ( KAw ` <. %s , <. %s , q >. >. ) = ( %s ` q ) )" % (KPS(e, PF), KXT(e, PF, "S", r, "U"), "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (e, PF, FCB, r), PF, FCB)
    cu0 = c.st("sylc", [pfO, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), fcd], "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FCB, FD)),
                        p.st("kcuapp", [], "( %s e. _om -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (PF, D1, D3, FCB, FD, D2, CUB("e", "r")))],
                "A. e e. KEx A. r e. %s %s" % (D2, CUB("e", "r")))
    cu1 = rsp_at(p, c, "e", CJ, "KEx", lambda e: "A. r e. %s %s" % (D2, CUB(e, "r")), cu0, cK)
    cu2 = rsp_at(p, c, "r", R0, D2, lambda r: CUB(CJ, r), cu1, r0)
    cu3 = c.st("mpd", [kpc, cu2], "A. q e. %s ( KAw ` <. %s , <. %s , q >. >. ) = ( %s ` q )" % (XTC, KCUv, PF, FCB))
    cu4 = rsp_at(p, c, "q", ZLF, XTC, lambda q: "( KAw ` <. %s , <. %s , %s >. >. ) = ( %s ` %s )" % (KCUv, PF, q, FCB, q), cu3, zlC)
    kzt = kasm.apply(p, c, "kmzltree", KZT_H, KZT_C, {})
    FA = "if ( %s , (/) , %s )" % (PRs, XF)
    kmaj = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [m1c, kxw], "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(MAJ, I3), K1, fJ, ZLF)), kcm],
                                                        "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(MAJ, I3), KCUv, PF, ZLF)), cu4], "%s = ( %s ` %s )" % (KI(MAJ, I3), FCB, ZLF)), kzt], "%s = %s" % (KI(MAJ, I3), FA))
    # D5: assembly
    fV = c.st("elexd", [g("F e. LW")], "F e. _V")
    rt = c.st("syl2anc", [xV, fV, p.st("lwmroot2g", [], "( ( X e. _V /\\ F e. _V ) -> %s = X )" % ROOT(XF))], "%s = X" % ROOT(XF))
    MV0 = MOTVg(XF)
    TGo = "( 1st ` %s )" % RXXo
    MV1o = "( ( KAw ` <. %s , <. %s , %s >. >. ) \" { %s } )" % (MOm(TGo), Dq["Q"](TGo), LRX, FA)
    MV1 = "( ( KAw ` <. %s , <. %s , %s >. >. ) \" { %s } )" % (MOm(OJ), Qq, LRX, FA)
    assert MV0.replace(ROOT(XF), "X") == MV1o, MV0[:300]
    assert OJ not in LRX and OJ not in FA and MV1.replace(OJ, TGo) == MV1o
    mvr0 = c.st("syl", [rt, p.st("!cong", [], "( %s = X -> %s = %s )" % (ROOT(XF), MV0, MV1o))], "%s = %s" % (MV0, MV1o))
    mvr1 = c.st("syl", [c.st("eqcomd", [tgX], "%s = %s" % (OJ, TGo)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (OJ, TGo, MV1, MV1o))], "%s = %s" % (MV1, MV1o))
    mvr = c.st("eqtr4d", [mvr0, mvr1], "%s = %s" % (MV0, MV1))
    kres = c.st("eqtrd", [kiav, c.st("imaeq12d", [c.st("eqtrd", [krs2, kx], "%s = ( KAw ` <. %s , <. %s , %s >. >. )" % (KI(RSr, I3), MOm(OJ), Qq, LRX)), c.st("sneqd", [kmaj], "{ %s } = { %s }" % (KI(MAJ, I3), FA))],
                                    "( %s \" { %s } ) = %s" % (KI(RSr, I3), KI(MAJ, I3), MV1))], "%s = %s" % (KI(RESJ, I3), MV1))
    vin2 = c.st("eleqtrd", [vin, kres], "%s e. %s" % (VAL1, MV1))
    vin3 = c.st("eleqtrrd", [vin2, mvr], "%s e. %s" % (VAL1, MV0))
    vg = c.st("syl", [nrv, p.st("!cong", [], "( %s = %s -> %s = %s )" % (NRV, NRJ, VALg, VAL1))], "%s = %s" % (VALg, VAL1))
    c.st("eqeltrd", [vg, vin3], KVM_C)
    p.done()


if __name__ == "__main__":
    gen_kmvrbmin()
    open("k42m.msrc", "w").write("\n".join(kh.L) + "\n")
