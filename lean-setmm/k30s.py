#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), nineteenth part:
` kzlw ` : the fields' valuation ` ZL ` built from a label and its
children is the valuation ` V ` the label and the children were read off:
when the label's tuple is ` V ` 's blanked at the recursive fields, each
child at a branch is (Type) the recursive field's value in ` V ` applied
to the branch's valuation, and (Prop) the recursive fields' values are
` (/) ` .  By induction along the fields with k28f's ` kzlsuc ` : a
non-recursive field's entry is the label's ( ` kvqxt ` , ` ktuinj ` ); a
recursive field's entry in the Type case is the iterated lambda of the
children, which agree at every reached valuation with the field's value
applied to it (the branch by ` kcutu ` , ` HBR ` and ` opellaml ` ; ` kvyxt ` ,
` kawext ` ), so ` kcuext ` and ` kcueta ` give the field's value ( ` kxtfld `
for its type); the Prop case: the recursive fields' values are ` (/) ` ,
their types being propositions ( ` kchild ` , ` kiprop ` : a product over
` N ` binders of propositions is a proposition).  Writes k30s.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, rw, up, trep
from k13c import rsp_at, ral_intro
from k15c import lw1o
from k24a import KSB, VY, ONE, LB, SH, KXT, DM as DM3, NY as NY3
from k16a import BD
from k24b import Pp, Qq, Mm, G3, G3R, g3_at, KVQXT_H, INNER, KBR_H
from k24n import NYK, dmK, xtsh2
from k28c import BL, RPJ, UTt, fJ, BJ, VQX, X1, VQXT1, KVQXT_CX, cg
import k28c
import k28d
from k28d import KZL_CTX, ZLn, XTh, CHFb, PRs, BRX, CLn, KCU, SEQ
from k28f import FLD, fld_ex
from k28k import xtshr
from k28l import HBRp, HBRb, kawext
import k16d as V16
from karith import Arith


# ------------------------------------------------------------------ kiprop
from k13c import TInd, Pi, XT as XT13
from k13b import KI as KI13, W as W13
HYPP = lambda e, N, r: "A. q e. %s %s e. 2o" % (XT13(e, N, r), KI13("( ( KBd ` %s ) ` %s )" % (e, N), W13("S", "q", "T")))
KIPROP_CT = ("S e. %s" % D1, "T e. %s" % D3)
CONP = lambda e, r, N: "%s e. 2o" % KI13(e, W13("S", r, "T"))


def gen_kiprop():
    p = P("kiprop", "A product over ` N ` binders whose body is a proposition at every valuation reached is a proposition.")
    ti = TInd(p, KIPROP_CT, lambda e, r, N: (KPS(e, N), HYPP(e, N, r)), CONP)
    c = ti.base_ctx()
    sS, sT, sE, sR = c.get("S e. %s" % D1), c.get("T e. %s" % D3), c.get("e e. KEx"), c.get("r e. %s" % D2)
    x0 = c.st("syl2anc", [c.st("3jca", [sS, sR, sT], "( S e. %s /\\ r e. %s /\\ T e. %s )" % (D1, D2, D3)), sE,
                          p.st("kxt0r", [], "( ( ( S e. %s /\\ r e. %s /\\ T e. %s ) /\\ e e. KEx ) -> %s = { r } )" % (D1, D2, D3, XT13("e", "(/)", "r")))], "%s = { r }" % XT13("e", "(/)", "r"))
    rin = c.st("eleqtrrd", [c.st("a1i", [p.st("snid", [p.st("vex", [], "r e. _V")], "r e. { r }")], "r e. { r }"), x0], "r e. %s" % XT13("e", "(/)", "r"))
    B0 = lambda q: "%s e. 2o" % KI13("( ( KBd ` e ) ` (/) )", W13("S", q, "T"))
    h0 = rsp_at(p, c, "q", "r", XT13("e", "(/)", "r"), B0, c.get(HYPP("e", "(/)", "r")), rin)
    kb = c.st("syl", [sE, p.st("kbd0", [], "( e e. KEx -> ( ( KBd ` e ) ` (/) ) = e )")], "( ( KBd ` e ) ` (/) ) = e")
    h1, _ = rw(p, c, h0, B0("r"), kb, "( ( KBd ` e ) ` (/) )", "e")
    b2 = ti.base_close(h1)
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR = c.get("r e. %s" % D2)
    ke, PI = pi.kieq("r", sR)
    xe, IU = pi.xeq("r", sR)
    kbe = pi.kbe()
    DOM = pi.DOM("r")
    RK = "( r KCons y )"
    hyp = c.get(HYPP("e", "suc n", "r"))
    Bq = lambda b: "A. q e. %s %s e. 2o" % ("%s", KI13(b, W13("S", "q", "T")))

    def py(c2):
        ch = [c.H, c2.H]
        yD = c2.get("y e. %s" % DOM)
        rk, _ = pi.rkcons(c2, ch, "r", up(p, sR, "r e. %s" % D2, ch), yD)
        XB = XT13(pi.B1, "n", RK)
        ss = c2.st("syl", [yD, p.st("ssiun2", [], "( y e. %s -> %s C_ %s )" % (DOM, XB, IU))], "%s C_ %s" % (XB, IU))
        ss2 = c2.st("sseqtrrd", [ss, up(p, xe, "%s = %s" % (XT13("e", "suc n", "r"), IU), ch)], "%s C_ %s" % (XB, XT13("e", "suc n", "r")))
        BDE = "( ( KBd ` e ) ` suc n )"
        H_e = "A. q e. %s %s e. 2o" % (XT13("e", "suc n", "r"), KI13(BDE, W13("S", "q", "T")))
        H_b = "A. q e. %s %s e. 2o" % (XB, KI13(BDE, W13("S", "q", "T")))
        h1 = c2.st("mpd", [up(p, hyp, H_e, ch), c2.st("syl", [ss2, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (XB, XT13("e", "suc n", "r"), H_e, H_b))], "( %s -> %s )" % (H_e, H_b))], H_b)
        h2, H2 = rw(p, c2, h1, H_b, up(p, kbe, "%s = ( ( KBd ` %s ) ` n )" % (BDE, pi.B1), ch), BDE, "( ( KBd ` %s ) ` n )" % pi.B1)
        assert H2 == HYPP(pi.B1, "n", RK)
        return pi.ih(c2, ch, RK, rk, [h2])
    al = ral_intro(p, c, "y", "y", DOM, lambda y: "%s e. 2o" % KI13(pi.B1, W13("S", "( r KCons %s )" % y, "T")), py)
    pp = c.st("syl", [al, p.st("pilprop", [], "( A. y e. %s %s e. 2o -> %s e. 2o )" % (DOM, KI13(pi.B1, W13("S", RK, "T")), PI))], "%s e. 2o" % PI)
    st = c.st("eqeltrd", [ke, pp], CONP("e", "r", "suc n"))
    ti.finish(b2, ti.step_close(st))
    p.done()


# ------------------------------------------------------------------ kzlw
SVm = lambda m: "( v e. _om |-> ( V ` ( %s +o v ) ) )" % KSB(fJ, m)
VLAB = "X = <. J , ( %s KTu %s ) >." % (BL("V", fJ), fJ)
VYb = lambda y: VY("D", "S", "T", "Z", "<. X , %s >." % y)
CHy = lambda y: "( KAw ` <. ( V ` %s ) , <. %s , %s >. >. )" % (KSB(fJ, "suc ( 1st ` %s )" % y), NYK("( 1st ` %s )" % y), VYb(y))
VCH = "( -. %s -> A. y e. %s ( F \" { y } ) = %s )" % (PRs, BRX, CHy("y"))
KZLW_H = (KZL_CTX, ("V e. %s" % XTh(fJ, "U"), VLAB), (HBRp, VCH))
KZLW_C = "%s = V" % ZLn(fJ)


def one_fd_closed(p):
    """|- ONE e. FD"""
    f = p.st("fmpti", [p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("a1i", [lw1o(p)], "( h e. %s -> 1o e. LW )" % D2)], "%s : %s --> LW" % (ONE, D2))
    m = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                       p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, ONE, FD, ONE, D2))], "( %s e. %s <-> %s : %s --> LW )" % (ONE, FD, ONE, D2))
    return p.st("mpbir", [f, m], "%s e. %s" % (ONE, FD))


def fd_by(p, c, F_, var, body, prove):
    """( c.H -> F_ e. FD ) for F_ = ( var e. D2 |-> body ( var ) ), prove ( cv ) gives ( cv.H -> body ( var ) e. LW ) in cv = c with var e. D2"""
    cv = Ctx(p, (c.t, "%s e. %s" % (var, D2)))
    lab = prove(cv)
    f = p.st("fmptd", [lab, p.st("eqid", [], "%s = %s" % (F_, F_))], "( %s -> %s : %s --> LW )" % (c.H, F_, D2))
    m = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                       p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, F_, FD, F_, D2))], "( %s e. %s <-> %s : %s --> LW )" % (F_, FD, F_, D2))
    return c.st("mpbird", [f, c.st("a1i", [m], "( %s e. %s <-> %s : %s --> LW )" % (F_, FD, F_, D2))], "%s e. %s" % (F_, FD))


def gen_kzlw():
    from k24l import KVYXT_H, KVYXT_C
    p = P("kzlw", "The fields' valuation built from a label and its children is the valuation the label and the children were read off.")
    CTX = tstr(KZLW_H)
    EQ = lambda m: "%s = %s" % (ZLn(m), SVm(m))
    PH = lambda m: "( %s -> ( %s C_ %s -> %s ) )" % (CTX, m, fJ, EQ(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", fJ)]
    # ---- base
    c = Ctx(p, KZLW_H)
    g = c.get
    sS, sU, sZ, jM, mO = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm), g("%s e. _om" % Mm)
    fO, bK, kpb = g3_at(p, c, "J", jM, g(G3))
    vX = g("V e. %s" % XTh(fJ, "U"))
    zV = c.st("elexd", [sZ], "Z e. _V")
    z0 = c.st("syl", [zV, p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQ, SEQ))], "( Z e. _V -> %s = Z )" % ZLn("(/)"))], "%s = Z" % ZLn("(/)"))
    z0O = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    ka = c.st("syl2anc", [z0O, fO, p.st("ksbadd", [], "( ( (/) e. _om /\\ %s e. _om ) -> ( KSb ` <. ( (/) +o %s ) , (/) >. ) = %s )" % (fJ, fJ, fJ))], "( KSb ` <. ( (/) +o %s ) , (/) >. ) = %s" % (fJ, fJ))
    n0 = c.st("syl", [fO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (fJ, fJ, fJ))], "( (/) +o %s ) = %s" % (fJ, fJ))
    kf0 = c.st("eqtr3d", [c.st("syl", [n0, p.st("!cong", [], "( ( (/) +o %s ) = %s -> ( KSb ` <. ( (/) +o %s ) , (/) >. ) = ( KSb ` <. %s , (/) >. ) )" % (fJ, fJ, fJ, fJ))],
                                 "( KSb ` <. ( (/) +o %s ) , (/) >. ) = ( KSb ` <. %s , (/) >. )" % (fJ, fJ)), ka], "( KSb ` <. %s , (/) >. ) = %s" % (fJ, fJ))
    vsh = xtsh2(p, c, BJ, bK, "Z", sZ, fJ, fO, kpb, "U", sU, "V", vX)
    vD = c.st("simpld", [vsh], "V e. %s" % D2)
    VSH = "A. t e. _om ( V ` ( %s +o t ) ) = ( Z ` t )" % fJ
    vs = c.st("simprd", [vsh], VSH)
    ca = Ctx(p, (c.t, "a e. _om"))
    aO = ca.get("a e. _om")
    e1 = ca.st("fveq2d", [ca.st("oveq1d", [up(p, kf0, "( KSb ` <. %s , (/) >. ) = %s" % (fJ, fJ), [c.H, ca.H])], "( ( KSb ` <. %s , (/) >. ) +o a ) = ( %s +o a )" % (fJ, fJ))],
               "( V ` ( ( KSb ` <. %s , (/) >. ) +o a ) ) = ( V ` ( %s +o a ) )" % (fJ, fJ))
    e2 = rsp_at(p, ca, "t", "a", "_om", lambda t: "( V ` ( %s +o %s ) ) = ( Z ` %s )" % (fJ, t, t), up(p, vs, VSH, [c.H, ca.H]), aO)
    LA = "( a e. _om |-> ( V ` ( ( KSb ` <. %s , (/) >. ) +o a ) ) )" % fJ
    mp = p.st("mpteq2dva", [ca.st("eqtrd", [e1, e2], "( V ` ( ( KSb ` <. %s , (/) >. ) +o a ) ) = ( Z ` a )" % fJ)], "( %s -> %s = ( a e. _om |-> ( Z ` a ) ) )" % (c.H, LA))
    cb = p.st("cbvmptv", [p.st("!cong", [], "( v = a -> ( V ` ( ( KSb ` <. %s , (/) >. ) +o v ) ) = ( V ` ( ( KSb ` <. %s , (/) >. ) +o a ) ) )" % (fJ, fJ))], "%s = %s" % (SVm("(/)"), LA))
    zfn = c.st("syl", [c.st("syl", [sZ, p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW"), p.st("ffn", [], "( Z : _om --> LW -> Z Fn _om )")], "Z Fn _om")
    zm = c.st("sylib", [zfn, p.st("dffn5", [], "( Z Fn _om <-> Z = ( a e. _om |-> ( Z ` a ) ) )")], "Z = ( a e. _om |-> ( Z ` a ) )")
    sv0 = c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cb], "%s = %s" % (SVm("(/)"), LA)), mp], "%s = ( a e. _om |-> ( Z ` a ) )" % SVm("(/)")), zm], "%s = Z" % SVm("(/)"))
    cl0 = c.st("eqtr4d", [z0, sv0], EQ("(/)"))
    base = c.st("a1d", [cl0], "( (/) C_ %s -> %s )" % (fJ, EQ("(/)")))
    fO0, vD0 = fO, vD
    # ---- step
    cs = Ctx(p, (("n e. _om", PH("n")), (KZLW_H, "suc n C_ %s" % fJ)))
    gs = cs.get
    nO, ph, ss = gs("n e. _om"), gs(PH("n")), gs("suc n C_ %s" % fJ)
    nsf = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "n C_ suc n")], "n C_ suc n"), ss], "n C_ %s" % fJ)
    ih = cs.st("mpd", [nsf, cs.st("mpd", [gs(CTX), ph], "( n C_ %s -> %s )" % (fJ, EQ("n")))], EQ("n"))
    nF = cs.st("mpd", [ss, cs.st("syl", [nO, p.st("sucssel", [], "( n e. _om -> ( suc n C_ %s -> n e. %s ) )" % (fJ, fJ))], "( suc n C_ %s -> n e. %s )" % (fJ, fJ))], "n e. %s" % fJ)
    sS, sT, sU, sD, sZ, x1 = gs("S e. %s" % D1), gs("T e. %s" % D3), gs("U e. %s" % D3), gs("D e. _V"), gs("Z e. %s" % D2), gs("( 1st ` X ) = J")
    jM, mO, fL = gs("J e. %s" % Mm), gs("%s e. _om" % Mm), gs("F e. LW")
    fO, bK, kpb = g3_at(p, cs, "J", jM, gs(G3))
    vX, vlab = gs("V e. %s" % XTh(fJ, "U")), gs(VLAB)
    vsh = xtsh2(p, cs, BJ, bK, "Z", sZ, fJ, fO, kpb, "U", sU, "V", vX)
    vD = cs.st("simpld", [vsh], "V e. %s" % D2)
    SB1 = KSB(fJ, "suc n")
    T0 = "( V ` %s )" % SB1
    sre = cs.st("syl2anc", [fO, nF, p.st("ksbreg", [], "( ( %s e. _om /\\ n e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = n ) )" % (fJ, fJ, SB1, fJ, fJ, SB1))],
                "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = n )" % (SB1, fJ, fJ, SB1))
    sbF, sbn = cs.st("simpld", [sre], "%s e. %s" % (SB1, fJ)), cs.st("simprd", [sre], "( KSb ` <. %s , suc %s >. ) = n" % (fJ, SB1))
    sbO = cs.st("syl2anc", [sbF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (SB1, fJ, fJ, SB1))], "%s e. _om" % SB1)
    t0L = cs.st("syl", [vD, p.st("kfvlw", [], "( V e. %s -> %s e. LW )" % (D2, T0))], "%s e. LW" % T0)
    t0V = cs.st("elexd", [t0L], "%s e. _V" % T0)
    # the fields' valuation after n fields is reached ( kzlm )
    CTXs = tstr(KZL_CTX)
    zla = p.st("ralrimiva", [p.st("kzlm", [], "( ( %s /\\ t e. suc %s ) -> %s )" % (CTXs, fJ, CLn("t")))], "( %s -> A. t e. suc %s %s )" % (CTXs, fJ, CLn("t")))
    zl = rsp_at(p, cs, "t", "n", "suc %s" % fJ, CLn, cs.st("syl", [gs(CTXs), zla], "A. t e. suc %s %s" % (fJ, CLn("t"))),
                cs.st("syl", [nF, p.st("elelsuc", [], "( n e. %s -> n e. suc %s )" % (fJ, fJ))], "n e. suc %s" % fJ))
    znX, znB = cs.st("simpld", [zl], "%s e. %s" % (ZLn("n"), XTh("n", "U"))), cs.st("simprd", [zl], "%s = %s" % (BL(ZLn("n"), "n"), k28c.SHQ("n")))
    ordf = cs.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    nss = cs.st("syl2anc", [ordf, nF, p.st("ordelss", [], "( ( Ord %s /\\ n e. %s ) -> n C_ %s )" % (fJ, fJ, fJ))], "n C_ %s" % fJ)
    kpbn = cs.st("mpd", [kpb, cs.st("syl", [nss, p.st("ssralv", [], "( n C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "n")))], "( %s -> %s )" % (KPS(BJ, fJ), KPS(BJ, "n")))], KPS(BJ, "n"))
    znD = cs.st("simpld", [xtsh2(p, cs, BJ, bK, "Z", sZ, "n", nO, kpbn, "U", sU, ZLn("n"), znX)], "%s e. %s" % (ZLn("n"), D2))
    # ---- the step's entry FLD ( n ) is T0
    FK = FLD("n")
    VQXl = cg(p, cs, cs.st("simpld", [kasm.apply(p, cs, "kvqxt", KVQXT_H, KVQXT_CX, {})], VQXT1), x1, X1, "J", VQXT1)
    vqt = cg(p, cs, cs.st("simprd", [kasm.apply(p, cs, "kvqxt", KVQXT_H, KVQXT_CX, {})], "( 2nd ` X ) = ( %s KTu %s )" % (VQX, k28c.fo(X1))), x1, X1, "J",
             "( 2nd ` X ) = ( %s KTu %s )" % (VQX, k28c.fo(X1)))
    BLV = BL("V", fJ)
    BLT = "( %s KTu %s )" % (BLV, fJ)
    jV = cs.st("elexd", [elnn_(p, cs, jM, mO)], "J e. _V")
    blT = cs.st("eqtrd", [cs.st("fveq2d", [vlab], "( 2nd ` X ) = ( 2nd ` <. J , %s >. )" % BLT),
                          cs.st("syl2anc", [jV, cs.st("a1i", [p.st("ovex", [], "%s e. _V" % BLT)], "%s e. _V" % BLT),
                                            p.st("op2ndg", [], "( ( J e. _V /\\ %s e. _V ) -> ( 2nd ` <. J , %s >. ) = %s )" % (BLT, BLT, BLT))], "( 2nd ` <. J , %s >. ) = %s" % (BLT, BLT))],
                 "( 2nd ` X ) = %s" % BLT)
    tq = cs.st("eqtr3d", [vqt, blT], "( %s KTu %s ) = %s" % (VQX, fJ, BLT))
    vqV = cs.st("a1i", [p.st("fvex", [], "%s e. _V" % VQX)], "%s e. _V" % VQX)
    blV = cs.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % BLV)], "%s e. _V" % BLV)
    ti = cs.st("mpd", [tq, cs.st("syl2anc", [cs.st("jca", [vqV, blV], "( %s e. _V /\\ %s e. _V )" % (VQX, BLV)), fO,
                                             p.st("ktuinj", [], "( ( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om ) -> ( %s -> A. k e. %s ( %s ` k ) = ( %s ` k ) ) )" % (
                                                 VQX, BLV, fJ, "( %s KTu %s ) = %s" % (VQX, fJ, BLT), fJ, VQX, BLV))],
                                   "( ( %s KTu %s ) = %s -> A. k e. %s ( %s ` k ) = ( %s ` k ) )" % (VQX, fJ, BLT, fJ, VQX, BLV))], "A. k e. %s ( %s ` k ) = ( %s ` k )" % (fJ, VQX, BLV))
    vqs = rsp_at(p, cs, "k", SB1, fJ, lambda k: "( %s ` %s ) = ( %s ` %s )" % (VQX, k, BLV, k), ti, sbF)
    BLB = lambda x: "if ( ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s ) , (/) , ( V ` %s ) )" % (x, fJ, fJ, x, RPJ, x)
    blv = cs.st("syl", [sbO, p.st("fvmpt", [p.st("!cong", [], "( v = %s -> %s = %s )" % (SB1, BLB("v"), BLB(SB1))), p.st("eqid", [], "%s = %s" % (BLV, BLV)),
                                            p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("fvex", [], "%s e. _V" % T0)], "%s e. _V" % BLB(SB1))],
                                 "( %s e. _om -> ( %s ` %s ) = %s )" % (SB1, BLV, SB1, BLB(SB1)))], "( %s ` %s ) = %s" % (BLV, SB1, BLB(SB1)))
    SVn = SVm("n")
    KFX = "( ( ( S e. %s /\\ Z e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( V e. %s /\\ n e. %s ) ) -> %s e. ( ( KI ` %s ) ` <. S , <. %s , U >. >. ) )" % (
        D1, D2, D3, BJ, fJ, KPS(BJ, fJ), XTh(fJ, "U"), fJ, T0, DM3_BJ("n"), SVn)
    assert DM3_BJ("n") == dmK("n")
    kf = cs.st("syl3anc", [cs.st("3jca", [(lambda lab, st: lab)(sS, "S e. %s" % D1), (lambda lab, st: lab)(sZ, "Z e. %s" % D2), (lambda lab, st: lab)(sU, "U e. %s" % D3)], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           cs.st("3jca", [(lambda lab, st: lab)(bK, "%s e. KEx" % BJ), (lambda lab, st: lab)(fO, "%s e. _om" % fJ), (lambda lab, st: lab)(kpb, KPS(BJ, fJ))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BJ, fJ, KPS(BJ, fJ))),
                           cs.st("jca", [(lambda lab, st: lab)(vX, "V e. %s" % XTh(fJ, "U")), (lambda lab, st: lab)(nF, "n e. %s" % fJ)], "( V e. %s /\\ n e. %s )" % (XTh(fJ, "U"), fJ)),
                           p.st("kxtfld", [], KFX)], "%s e. ( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (T0, dmK("n"), SVn))
    kf2cs, _ = rw(p, cs, kf, "%s e. ( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (T0, dmK("n"), SVn), cs.st("eqcomd", [(lambda lab, st: lab)(ih, EQ("n"))], "%s = %s" % (SVn, ZLn("n"))), SVn, ZLn("n"))
    # non-recursive field
    c1 = Ctx(p, (cs.t, "-. n e. %s" % RPJ))
    L1 = lambda lab, st: up(p, lab, st, [cs.H, c1.H])
    nr = c1.get("-. n e. %s" % RPJ)
    nr2 = c1.st("mtbird", [nr, c1.st("syl", [L1(sbn, "( KSb ` <. %s , suc %s >. ) = n" % (fJ, SB1)),
                                             p.st("eleq1", [], "( ( KSb ` <. %s , suc %s >. ) = n -> ( ( KSb ` <. %s , suc %s >. ) e. %s <-> n e. %s ) )" % (fJ, SB1, fJ, SB1, RPJ, RPJ))],
                                     "( ( KSb ` <. %s , suc %s >. ) e. %s <-> n e. %s )" % (fJ, SB1, RPJ, RPJ))], "-. ( KSb ` <. %s , suc %s >. ) e. %s" % (fJ, SB1, RPJ))
    nc = c1.st("intnand", [nr2], "-. ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) e. %s )" % (SB1, fJ, fJ, SB1, RPJ))
    bl1 = c1.st("eqtrd", [L1(blv, "( %s ` %s ) = %s" % (BLV, SB1, BLB(SB1))), c1.st("iffalsed", [nc], "%s = %s" % (BLB(SB1), T0))], "( %s ` %s ) = %s" % (BLV, SB1, T0))
    FKR = FK[len("if ( n e. %s , " % RPJ):]
    IN1 = "if ( %s , (/) , %s )" % (PRs, KCU(dmK("n"), NYK("n"), CHFb("n", "q'"), "S", ZLn("n"), "U"))
    assert FK == "if ( n e. %s , %s , ( %s ` %s ) )" % (RPJ, IN1, VQX, SB1)
    f1 = c1.st("iffalsed", [nr], "%s = ( %s ` %s )" % (FK, VQX, SB1))
    g1 = c1.st("eqtrd", [c1.st("eqtrd", [f1, L1(vqs, "( %s ` %s ) = ( %s ` %s )" % (VQX, SB1, BLV, SB1))], "%s = ( %s ` %s )" % (FK, BLV, SB1)), bl1], "%s = %s" % (FK, T0))
    # recursive field
    c2 = Ctx(p, (cs.t, "n e. %s" % RPJ))
    ch2 = [cs.H, c2.H]
    L2 = lambda lab, st: up(p, lab, st, ch2)
    nR = c2.get("n e. %s" % RPJ)
    f2 = c2.st("iftrued", [nR], "%s = %s" % (FK, IN1))
    # Prop: the recursive field's type is a proposition ( kchild , kiprop ), so its value is (/)
    from k28d import HB1p, HCODp, TYKp, SPKp, XTy, RBy, KIAk
    from k24n import SPKb, TYKb, BK as BKn
    from k24a import CY as CY24
    c3 = Ctx(p, (c2.t, PRs))
    ch3 = ch2 + [c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    pr = c3.get(PRs)
    nR3 = up(p, nR, "n e. %s" % RPJ, [c2.H, c3.H])
    G3Rb3 = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, k), NY3(DM3("D", o, k)), KPS(DM3("D", o, k), NY3(DM3("D", o, k)), "j"))
    gJ3 = rsp_at(p, c3, "o", "J", Mm, lambda o: "A. k e. %s %s" % (k28c.RP("D", o), G3Rb3(o, "k")), L3(gs(G3R), G3R), L3(jM, "J e. %s" % Mm))
    gK3 = rsp_at(p, c3, "k", "n", RPJ, lambda k: G3Rb3("J", k), gJ3, nR3)
    DMn3, NY_ = dmK("n"), NYK("n")
    dK3, nY3 = c3.st("simp1d", [gK3], "%s e. KEx" % DMn3), c3.st("simp2d", [gK3], "%s e. _om" % NY_)
    kpdk3 = c3.st("sylib", [c3.st("simp3d", [gK3], KPS(DMn3, NY_, "j")), p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMn3, DMn3))],
                                                                                                       "( %s <-> %s )" % (KPS(DMn3, NY_, "j"), KPS(DMn3, NY_)))], KPS(DMn3, NY_))
    XTK3 = KXT(DMn3, NY_, "S", ZLn("n"), "U")
    B1n = BKn("n")
    assert B1n == BD(DMn3, NY_)
    ZK = ZLn("n")

    def at_n(lab, body):
        a1 = rsp_at(p, c3, "k", "n", RPJ, lambda k: "A. h e. %s %s" % (XTh(k, "U"), body(k, "h")), L3(gs(lab), lab), nR3)
        return rsp_at(p, c3, "h", ZK, XTh("n", "U"), lambda h: body("n", h), a1, L3(znX, "%s e. %s" % (ZK, XTh("n", "U"))))
    b1K = at_n(HB1p, lambda k, h: "A. y' e. %s %s e. %s" % (XTy(k, h), RBy(k, "y'", h), KXT(dmK(k), NYK(k), "S", BL(h, k), UTt)))
    cdK = at_n(HCODp, lambda k, h: "A. y' e. %s A. x e. %s %s = %s" % (XTy(k, h), Qq, KIAk(k, "x", "y'", "T"), KIAk(k, "x", RBy(k, "y'", h), UTt)))
    tyK = at_n(TYKp, lambda k, h: "A. y' e. %s %s" % (XTy(k, h), TYKb(k, "y'")))
    spK = rsp_at(p, c3, "k", "n", RPJ, lambda k: SPKb(k), L3(gs(SPKp), SPKp), nR3)
    FIt = k28c.FI
    z2o = p.st("mpbir", [p.st("0ss", [], "(/) C_ 1o"), p.st("el2oss1o", [], "( (/) e. 2o <-> (/) C_ 1o )")], "(/) e. 2o")
    o2o = p.st("mpbir", [p.st("ssid", [], "1o C_ 1o"), p.st("el2oss1o", [], "( 1o e. 2o <-> 1o C_ 1o )")], "1o e. 2o")

    from k24b import Aa as Aa3, NN as NN3
    nn3 = c3.st("syl2anc", [L3(gs("%s e. _om" % Pp), "%s e. _om" % Pp), L3(gs("%s e. _om" % Qq), "%s e. _om" % Qq), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN3))], "%s e. _om" % NN3)

    def pq3(cq):
        chq = [c3.H, cq.H]
        Lq = lambda lab, st: up(p, lab, st, chq)
        qX = cq.get("q e. %s" % XTK3)
        f_b1 = rsp_at(p, cq, "y'", "q", XTy("n", ZK), lambda y: "%s e. %s" % (RBy("n", y, ZK), KXT(DMn3, NY_, "S", BL(ZK, "n"), UTt)), Lq(b1K, "A. y' e. %s %s e. %s" % (XTy("n", ZK), RBy("n", "y'", ZK), KXT(DMn3, NY_, "S", BL(ZK, "n"), UTt))), qX)
        f_cd = rsp_at(p, cq, "y'", "q", XTy("n", ZK), lambda y: "A. x e. %s %s = %s" % (Qq, KIAk("n", "x", y, "T"), KIAk("n", "x", RBy("n", y, ZK), UTt)),
                      Lq(cdK, "A. y' e. %s A. x e. %s %s = %s" % (XTy("n", ZK), Qq, KIAk("n", "x", "y'", "T"), KIAk("n", "x", RBy("n", "y'", ZK), UTt))), qX)
        f_ty = rsp_at(p, cq, "y'", "q", XTy("n", ZK), lambda y: TYKb("n", y), Lq(tyK, "A. y' e. %s %s" % (XTy("n", ZK), TYKb("n", "y'"))), qX)
        mK = {"K": "n", "H": ZK, "V": "q"}
        KCH_H, KCH_C = tinst(k28c.KCHILD_H, mK), tsub(k28c.KCHILD_C, mK)
        facts = {"%s e. %s" % (ZK, XTh("n", "U")): up(p, znX, "%s e. %s" % (ZK, XTh("n", "U")), ch3 + [cq.H]), "%s = %s" % (BL(ZK, "n"), k28c.SHQ("n")): up(p, znB, "%s = %s" % (BL(ZK, "n"), k28c.SHQ("n")), ch3 + [cq.H]),
                 SPKb("n"): Lq(spK, SPKb("n")), "q e. %s" % XTy("n", ZK): qX, "%s e. %s" % (RBy("n", "q", ZK), KXT(DMn3, NY_, "S", BL(ZK, "n"), UTt)): f_b1,
                 "A. x e. %s %s = %s" % (Qq, KIAk("n", "x", "q", "T"), KIAk("n", "x", RBy("n", "q", ZK), UTt)): f_cd, TYKb("n", "q"): f_ty, "n e. %s" % RPJ: Lq(nR3, "n e. %s" % RPJ)}
        kc = kasm.apply(p, cq, "kchild", KCH_H, KCH_C, facts)
        Wqn = tsub(k28c.Wq, mK)
        pc = KCH_C[2:-2]
        from k30o import conj_split as csp
        parts = csp(KCH_C)
        p2 = csp(parts[1])
        kc2 = cq.st("simp2d", [kc], parts[1])
        wX = cq.st("simpld", [kc2], p2[0])
        kfi = cq.st("simprd", [kc2], p2[1])
        assert p2[1] == "%s = ( %s ` %s )" % (KI13(B1n, W13("S", "q", "U")), FIt, Wqn), p2[1][:200]
        from k24b import Aa, NN
        from k15b import R0
        wsh = xtshr(p, cq, "S", Lq(L3(sS, "S e. %s" % D1), "S e. %s" % D1), R0, cq.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), "T", Lq(L3(sT, "T e. %s" % D3), "T e. %s" % D3),
                    Aa, Lq(L3(gs("%s e. KEx" % Aa), "%s e. KEx" % Aa), "%s e. KEx" % Aa), NN, Lq(nn3, "%s e. _om" % NN), Lq(L3(gs(KPS(Aa, NN)), KPS(Aa, NN)), KPS(Aa, NN)), Wqn, wX, bv="y")
        wD = cq.st("simpld", [wsh], "%s e. %s" % (Wqn, D2))
        CYw = CY24("D", "S", "T", Wqn)
        FB_ = lambda z: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRs, CY24("D", "S", "T", z), CY24("D", "S", "T", z))
        assert FIt == "( z e. %s |-> %s )" % (D2, FB_("z"))
        fv = cq.st("syl", [wD, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (Wqn, FB_("z"), FB_(Wqn))), p.st("eqid", [], "%s = %s" % (FIt, FIt)),
                                              p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % CYw), p.st("rabex", [p.st("fvex", [], "%s e. _V" % CYw[len("{ t e. "):CYw.index(" | ")])], "%s e. _V" % CYw)], "%s e. _V" % FB_(Wqn))],
                                   "( %s e. %s -> ( %s ` %s ) = %s )" % (Wqn, D2, FIt, Wqn, FB_(Wqn)))], "( %s ` %s ) = %s" % (FIt, Wqn, FB_(Wqn)))
        it = cq.st("iftrued", [Lq(pr, PRs)], "%s = if ( %s = (/) , (/) , 1o )" % (FB_(Wqn), CYw))
        ic = cq.st("a1i", [p.st("ifcli", [z2o, o2o], "if ( %s = (/) , (/) , 1o ) e. 2o" % CYw)], "if ( %s = (/) , (/) , 1o ) e. 2o" % CYw)
        return cq.st("eqeltrd", [cq.st("eqtrd", [cq.st("eqtrd", [kfi, fv], "%s = %s" % (KI13(B1n, W13("S", "q", "U")), FB_(Wqn))), it], "%s = if ( %s = (/) , (/) , 1o )" % (KI13(B1n, W13("S", "q", "U")), CYw)), ic],
                     "%s e. 2o" % KI13(B1n, W13("S", "q", "U")))
    al3 = ral_intro(p, c3, "q", "q", XTK3, lambda q: "%s e. 2o" % KI13(B1n, W13("S", q, "U")), pq3)
    SU3 = "( S e. %s /\\ U e. %s )" % (D1, D3)
    su3 = c3.st("jca", [L3(sS, "S e. %s" % D1), L3(sU, "U e. %s" % D3)], SU3)
    PB = lambda e, r: "( ( %s /\\ A. q e. %s %s e. 2o ) -> %s e. 2o )" % (KPS(e, NY_), KXT(e, NY_, "S", r, "U"), KI13("( ( KBd ` %s ) ` %s )" % (e, NY_), W13("S", "q", "U")), KI13(e, W13("S", r, "U")))
    kp0 = V16.ral2_inst(p, c3, "kiprop", NY_, nY3, SU3, su3, "KEx", D2, PB, DMn3, dK3, ZK, L3(znD, "%s e. %s" % (ZK, D2)))
    kp = c3.st("mpd", [c3.st("jca", [kpdk3, al3], "( %s /\\ A. q e. %s %s e. 2o )" % (KPS(DMn3, NY_), XTK3, KI13(B1n, W13("S", "q", "U")))), kp0], "%s e. 2o" % KI13(DMn3, W13("S", ZK, "U")))
    ss1 = c3.st("sylib", [kp, p.st("el2oss1o", [], "( %s e. 2o <-> %s C_ 1o )" % (KI13(DMn3, W13("S", ZK, "U")), KI13(DMn3, W13("S", ZK, "U"))))], "%s C_ 1o" % KI13(DMn3, W13("S", ZK, "U")))
    t1o = c3.st("sseldd", [ss1, L3(kf2cs, "%s e. %s" % (T0, KI13(DMn3, W13("S", ZK, "U"))))], "%s e. 1o" % T0)
    t00 = c3.st("sylib", [t1o, p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (T0, T0))], "%s = (/)" % T0)
    g3_ = c3.st("eqtr4d", [c3.st("eqtrd", [up(p, f2, "%s = %s" % (FK, IN1), [c2.H, c3.H]), c3.st("iftrued", [pr], "%s = (/)" % IN1)], "%s = (/)" % FK), t00], "%s = %s" % (FK, T0))
    # Type
    c4 = Ctx(p, (c2.t, "-. %s" % PRs))
    ch4 = ch2 + [c4.H]
    L4 = lambda lab, st: up(p, lab, st, ch4)
    npr = c4.get("-. %s" % PRs)
    KCUq = KCU(dmK("n"), NYK("n"), CHFb("n", "q'"), "S", ZLn("n"), "U")
    f4 = c4.st("eqtrd", [up(p, f2, "%s = %s" % (FK, IN1), [c2.H, c4.H]), c4.st("iffalsed", [npr], "%s = %s" % (IN1, KCUq))], "%s = %s" % (FK, KCUq))
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, k), NY3(DM3("D", o, k)), KPS(DM3("D", o, k), NY3(DM3("D", o, k)), "j"))
    gJ = rsp_at(p, c4, "o", "J", Mm, lambda o: "A. k e. %s %s" % (k28c.RP("D", o), G3Rb(o, "k")), L4(gs(G3R), G3R), L4(jM, "J e. %s" % Mm))
    gK = rsp_at(p, c4, "k", "n", RPJ, lambda k: G3Rb("J", k), gJ, up(p, nR, "n e. %s" % RPJ, [c2.H, c4.H]))
    DMn, NY = dmK("n"), NYK("n")
    dK, nY, kpd = c4.st("simp1d", [gK], "%s e. KEx" % DMn), c4.st("simp2d", [gK], "%s e. _om" % NY), c4.st("simp3d", [gK], KPS(DMn, NY, "j"))
    kpdk = c4.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMn, DMn))],
                                     "( %s <-> %s )" % (KPS(DMn, NY, "j"), KPS(DMn, NY)))], KPS(DMn, NY))
    XTK = KXT(DMn, NY, "S", ZLn("n"), "U")
    AWt = "( h e. %s |-> ( KAw ` <. %s , <. %s , h >. >. ) )" % (D2, T0, NY)
    CHq = CHFb("n", "q'")
    SU = "( S e. %s /\\ U e. %s )" % (D1, D3)
    su = c4.st("jca", [L4(sS, "S e. %s" % D1), L4(sU, "U e. %s" % D3)], SU)
    # the children and the applications as functions of the valuation
    chD = fd_by(p, c4, CHFb("n", "l"), "l", lambda l: "( F \" { <. n , ( %s KTu %s ) >. } )" % (l, NY),
                lambda cv: cv.st("syl", [up(p, fL, "F e. LW", ch4 + [cv.H]), p.st("kuima", [], "( F e. LW -> ( F \" { <. n , ( l KTu %s ) >. } ) e. LW )" % NY)], "( F \" { <. n , ( l KTu %s ) >. } ) e. LW" % NY))
    cbq = p.st("cbvmptv", [p.st("!cong", [], "( l = q' -> ( F \" { <. n , ( l KTu %s ) >. } ) = ( F \" { <. n , ( q' KTu %s ) >. } ) )" % (NY, NY))], "%s = %s" % (CHFb("n", "l"), CHq))
    chqD = c4.st("eqeltrrd", [c4.st("a1i", [cbq], "%s = %s" % (CHFb("n", "l"), CHq)), chD], "%s e. %s" % (CHq, FD))
    AWl = "( l e. %s |-> ( KAw ` <. %s , <. %s , l >. >. ) )" % (D2, T0, NY)
    awD0 = fd_by(p, c4, AWl, "l", None,
                 lambda cv: cv.st("syl3anc", [up(p, nY, "%s e. _om" % NY, [c4.H, cv.H]), up(p, t0L, "%s e. LW" % T0, ch4 + [cv.H]),
                                              cv.st("elexd", [cv.get("l e. %s" % D2)], "l e. _V"),
                                              p.st("kawlw2", [], "( ( %s e. _om /\\ %s e. LW /\\ l e. _V ) -> ( KAw ` <. %s , <. %s , l >. >. ) e. LW )" % (NY, T0, T0, NY))],
                                  "( KAw ` <. %s , <. %s , l >. >. ) e. LW" % (T0, NY)))
    cba = p.st("cbvmptv", [p.st("!cong", [], "( l = h -> ( KAw ` <. %s , <. %s , l >. >. ) = ( KAw ` <. %s , <. %s , h >. >. ) )" % (T0, NY, T0, NY))], "%s = %s" % (AWl, AWt))
    awD = c4.st("eqeltrrd", [c4.st("a1i", [cba], "%s = %s" % (AWl, AWt)), awD0], "%s e. %s" % (AWt, FD))
    # the branch sets and the label's valuation
    BIM = "%s = %s" % (BRX, INNER("X"))
    bim = kasm.apply(p, cs, "kbrim", (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), "Z e. %s" % D2, "X e. %s" % LB("D", "S", "T", "Z")), BIM, {})
    INJ = INNER("X").replace(X1, "J")
    bimJ = cg(p, cs, bim, x1, X1, "J", BIM)
    assert INJ.startswith("LamL k e. %s " % RPJ)
    INb = lambda k: trep(INJ[len("LamL k e. %s " % RPJ):], "k", k)
    assert INb("n") == KCU(DMn, NY, ONE, "S", k28c.SHQ("n"), UTt)
    ut = gs(k28c.UTD3)
    vqD = cs.st("simpld", [xtsh2(p, cs, BJ, bK, "Z", sZ, fJ, fO, kpb, UTt, ut, VQX, VQXl)], "%s e. %s" % (VQX, D2))
    ksk = cs.st("syl2anc", [fO, nF, p.st("ksbkg", [], "( ( %s e. _om /\\ n e. %s ) -> ( %s e. _om /\\ ( n +o %s ) = %s ) )" % (fJ, fJ, KSB(fJ, "n"), KSB(fJ, "n"), fJ))],
                "( %s e. _om /\\ ( n +o %s ) = %s )" % (KSB(fJ, "n"), KSB(fJ, "n"), fJ))
    shqD = cs.st("syl2anc", [vqD, cs.st("simpld", [ksk], "%s e. _om" % KSB(fJ, "n")), p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (VQX, D2, KSB(fJ, "n"), k28c.SHQ("n"), D2))],
                 "%s e. %s" % (k28c.SHQ("n"), D2))
    oneD = cs.st("a1i", [one_fd_closed(p)], "%s e. %s" % (ONE, FD))
    from k30e import rsp_self
    from k24l import KVYXT_H, KVYXT_C

    def pq(cq):
        ch5 = ch4 + [cq.H]
        L5 = lambda lab, st: up(p, lab, st, ch5)
        Lc = lambda lab, st: up(p, lab, st, [c4.H, cq.H])
        qX = cq.get("q e. %s" % XTK)
        qsh = xtshr(p, cq, "S", L5(sS, "S e. %s" % D1), ZLn("n"), L5(znD, "%s e. %s" % (ZLn("n"), D2)), "U", L5(sU, "U e. %s" % D3), DMn, Lc(dK, "%s e. KEx" % DMn), NY, Lc(nY, "%s e. _om" % NY), Lc(kpdk, KPS(DMn, NY)), "q", qX)
        qD = cq.st("simpld", [qsh], "q e. %s" % D2)
        B0 = "<. n , ( q KTu %s ) >." % NY
        FB = "( F \" { %s } )" % B0
        fbV = cq.st("syl", [L5(fL, "F e. LW"), p.st("imaexg", [], "( F e. LW -> %s e. _V )" % FB)], "%s e. _V" % FB)
        c1q = cq.st("syl2anc", [qD, fbV, p.st("fvmptg", [p.st("!cong", [], "( q' = q -> ( F \" { <. n , ( q' KTu %s ) >. } ) = %s )" % (NY, FB)), p.st("eqid", [], "%s = %s" % (CHq, CHq))],
                                              "( ( q e. %s /\\ %s e. _V ) -> ( %s ` q ) = %s )" % (D2, FB, CHq, FB))], "( %s ` q ) = %s" % (CHq, FB))
        AWq = "( KAw ` <. %s , <. %s , q >. >. )" % (T0, NY)
        c2q = cq.st("syl2anc", [qD, cq.st("a1i", [p.st("fvex", [], "%s e. _V" % AWq)], "%s e. _V" % AWq),
                                p.st("fvmptg", [p.st("!cong", [], "( h = q -> ( KAw ` <. %s , <. %s , h >. >. ) = %s )" % (T0, NY, AWq)), p.st("eqid", [], "%s = %s" % (AWt, AWt))],
                                     "( ( q e. %s /\\ %s e. _V ) -> ( %s ` q ) = %s )" % (D2, AWq, AWt, AWq))], "( %s ` q ) = %s" % (AWt, AWq))
        # the tuple is a branch
        CUT = lambda e, r: "( %s -> A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s ) )" % (KPS(e, NY), KXT(e, NY, "S", r, "U"), ONE, NY, KCU(e, NY, ONE, "S", r, "U"))
        k0 = V16.ral2_inst(p, cq, "kcutu", NY, Lc(nY, "%s e. _om" % NY), "( %s /\\ %s e. %s )" % (SU, ONE, FD),
                           cq.st("jca", [Lc(su, SU), L5(oneD, "%s e. %s" % (ONE, FD))], "( %s /\\ %s e. %s )" % (SU, ONE, FD)), "KEx", D2, CUT, DMn, Lc(dK, "%s e. KEx" % DMn), ZLn("n"), L5(znD, "%s e. %s" % (ZLn("n"), D2)))
        k1 = cq.st("mpd", [Lc(kpdk, KPS(DMn, NY)), k0], "A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s )" % (XTK, ONE, NY, KCU(DMn, NY, ONE, "S", ZLn("n"), "U")))
        k2 = rsp_self(p, cq, "q", XTK, "( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s )" % (ONE, NY, KCU(DMn, NY, ONE, "S", ZLn("n"), "U")), k1, qX)
        o1 = cq.st("syl", [qD, p.st("fvmpt", [p.st("!cong", [], "( h = q -> 1o = 1o )"), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                    "( q e. %s -> ( %s ` q ) = 1o )" % (D2, ONE))], "( %s ` q ) = 1o" % ONE)
        o0 = cq.st("eleqtrrd", [cq.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), o1], "(/) e. ( %s ` q )" % ONE)
        tq0 = cq.st("mpd", [o0, k2], "( q KTu %s ) e. %s" % (NY, KCU(DMn, NY, ONE, "S", ZLn("n"), "U")))
        h1 = rsp_at(p, cq, "k", "n", RPJ, lambda k: "A. r e. %s %s" % (XTh(k, "U"), HBRb(k, "r")), L5(gs(HBRp), HBRp), up(p, nR, "n e. %s" % RPJ, [c2.H, c4.H, cq.H]))
        h2 = rsp_at(p, cq, "r", ZLn("n"), XTh("n", "U"), lambda r: HBRb("n", r), h1, L5(znX, "%s e. %s" % (ZLn("n"), XTh("n", "U"))))
        h3, H3 = rw(p, cq, h2, HBRb("n", ZLn("n")), L5(znB, "%s = %s" % (BL(ZLn("n"), "n"), k28c.SHQ("n"))), BL(ZLn("n"), "n"), k28c.SHQ("n"))
        tq = cq.st("eleqtrd", [tq0, h3], "( q KTu %s ) e. %s" % (NY, INb("n")))
        lam = p.st("opellaml", [p.st("!cong", [], "( k = n -> %s = %s )" % (INb("k"), INb("n")))], "( ( n e. %s /\\ ( q KTu %s ) e. %s ) -> %s e. %s )" % (RPJ, NY, INb("n"), B0, INJ))
        bI = cq.st("syl2anc", [up(p, nR, "n e. %s" % RPJ, [c2.H, c4.H, cq.H]), tq, lam], "%s e. %s" % (B0, INJ))
        bX = cq.st("eleqtrrd", [bI, L5(bimJ, "%s = %s" % (BRX, INJ))], "%s e. %s" % (B0, BRX))
        # the child at the branch
        vch = cq.st("mpd", [Lc(npr, "-. %s" % PRs), L5(gs(VCH), VCH)], "A. y e. %s ( F \" { y } ) = %s" % (BRX, CHy("y")))
        cy = rsp_at(p, cq, "y", B0, BRX, lambda y: "( F \" { %s } ) = %s" % (y, CHy(y)), vch, bX)
        TQ = "( q KTu %s )" % NY
        nV = cq.st("elexd", [L5(nO, "n e. _om")], "n e. _V")
        tV = cq.st("a1i", [p.st("ovex", [], "%s e. _V" % TQ)], "%s e. _V" % TQ)
        b1 = cq.st("syl2anc", [nV, tV, p.st("op1stg", [], "( ( n e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = n )" % (TQ, B0))], "( 1st ` %s ) = n" % B0)
        b2 = cq.st("syl2anc", [nV, tV, p.st("op2ndg", [], "( ( n e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (TQ, B0, TQ))], "( 2nd ` %s ) = %s" % (B0, TQ))
        CH1 = trep(CHy(B0), "( 1st ` %s )" % B0, "n")
        assert CH1 == "( KAw ` <. %s , <. %s , %s >. >. )" % (T0, NY, VYb(B0))
        ch1 = cq.st("syl", [b1, p.st("!cong", [], "( ( 1st ` %s ) = n -> %s = %s )" % (B0, CHy(B0), CH1))], "%s = %s" % (CHy(B0), CH1))
        mY = {"Y": B0}
        VYC = tsub(KVYXT_C, mY)
        vy = kasm.apply(p, cq, "kvyxt", tinst(KVYXT_H, mY), VYC, {"%s e. %s" % (B0, BRX): bX})
        K1 = "( 1st ` %s )" % B0
        VYa = VYb(B0)
        DMy = DM3("D", X1, K1)
        XTy = KXT(DMy, NY3(DMy), "S", SH(VQX, KSB(k28c.fo(X1), K1)), UTt)
        vyX0 = cq.st("simprld", [vy], "%s e. %s" % (VYa, XTy))
        vyT0 = cq.st("simprrd", [vy], "( 2nd ` %s ) = ( %s KTu %s )" % (B0, VYa, NY3(DMy)))
        vyX1 = cg(p, cq, vyX0, L5(x1, "( 1st ` X ) = J"), X1, "J", "%s e. %s" % (VYa, XTy))
        vyT1 = cg(p, cq, vyT0, L5(x1, "( 1st ` X ) = J"), X1, "J", "( 2nd ` %s ) = ( %s KTu %s )" % (B0, VYa, NY3(DMy)))
        XTyJ, NYJ = XTy.replace(X1, "J"), NY3(DMy).replace(X1, "J")
        vyX, _ = rw(p, cq, vyX1, "%s e. %s" % (VYa, XTyJ), b1, K1, "n")
        assert XTyJ.replace(K1, "n") == KXT(DMn, NY, "S", k28c.SHQ("n"), UTt)
        vyT2, VT2 = rw(p, cq, vyT1, "( 2nd ` %s ) = ( %s KTu %s )" % (B0, VYa, NYJ), b1, K1, "n")
        assert VT2 == "( 2nd ` %s ) = ( %s KTu %s )" % (B0, VYa, NY)
        vyT = cq.st("eqtr3d", [b2, vyT2], "%s = ( %s KTu %s )" % (TQ, VYa, NY))
        vysh = xtshr(p, cq, "S", L5(sS, "S e. %s" % D1), k28c.SHQ("n"), L5(shqD, "%s e. %s" % (k28c.SHQ("n"), D2)), UTt, L5(ut, k28c.UTD3),
                     DMn, Lc(dK, "%s e. KEx" % DMn), NY, Lc(nY, "%s e. _om" % NY), Lc(kpdk, KPS(DMn, NY)), VYa, vyX, bv="y")
        vyD = cq.st("simpld", [vysh], "%s e. %s" % (VYa, D2))
        TI = "( ( ( %s e. _V /\\ q e. _V ) /\\ %s e. _om ) -> ( ( %s KTu %s ) = %s -> A. k e. %s ( %s ` k ) = ( q ` k ) ) )" % (VYa, NY, VYa, NY, TQ, NY, VYa)
        ag = cq.st("mpd", [cq.st("eqcomd", [vyT], "( %s KTu %s ) = %s" % (VYa, NY, TQ)),
                           cq.st("syl2anc", [cq.st("jca", [cq.st("elexd", [vyD], "%s e. _V" % VYa), cq.st("elexd", [qD], "q e. _V")], "( %s e. _V /\\ q e. _V )" % VYa), Lc(nY, "%s e. _om" % NY),
                                             p.st("ktuinj", [], TI)], "( ( %s KTu %s ) = %s -> A. k e. %s ( %s ` k ) = ( q ` k ) )" % (VYa, NY, TQ, NY, VYa))],
                    "A. k e. %s ( %s ` k ) = ( q ` k )" % (NY, VYa))
        ago = cq.st("sylib", [ag, p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( ( %s ` k ) = ( q ` k ) <-> ( %s ` o ) = ( q ` o ) ) )" % (VYa, VYa))],
                                       "( A. k e. %s ( %s ` k ) = ( q ` k ) <-> A. o e. %s ( %s ` o ) = ( q ` o ) )" % (NY, VYa, NY, VYa))], "A. o e. %s ( %s ` o ) = ( q ` o )" % (NY, VYa))
        kx = kawext(p, cq, NY, Lc(nY, "%s e. _om" % NY), "q", qD, T0, L5(t0V, "%s e. _V" % T0), VYa, vyD, ago)
        r1 = cq.st("eqtrd", [cq.st("eqtrd", [cq.st("eqtrd", [c1q, cy], "( %s ` q ) = %s" % (CHq, CHy(B0))), ch1], "( %s ` q ) = %s" % (CHq, CH1)), kx], "( %s ` q ) = %s" % (CHq, AWq))
        return cq.st("eqtr4d", [r1, c2q], "( %s ` q ) = ( %s ` q )" % (CHq, AWt))
    agr = ral_intro(p, c4, "q", "q", XTK, lambda q: "( %s ` %s ) = ( %s ` %s )" % (CHq, q, AWt, q), pq)
    # kcuext and kcueta
    znD4 = up(p, znD, "%s e. %s" % (ZLn("n"), D2), ch4)
    BODYe = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) = ( %s ` q ) ) -> %s = %s )" % (KPS(e, NY), KXT(e, NY, "S", r, "U"), CHq, AWt, KCU(e, NY, CHq, "S", r, "U"), KCU(e, NY, AWt, "S", r, "U"))
    CXF = "( %s /\\ ( %s e. %s /\\ %s e. %s ) )" % (SU, CHq, FD, AWt, FD)
    ce = V16.ral2_inst(p, c4, "kcuext", NY, nY, CXF, c4.st("jca", [su, c4.st("jca", [chqD, awD], "( %s e. %s /\\ %s e. %s )" % (CHq, FD, AWt, FD))], CXF), "KEx", D2, BODYe, DMn, dK, ZLn("n"), znD4)
    kce = c4.st("mpd", [c4.st("jca", [kpdk, agr], "( %s /\\ A. q e. %s ( %s ` q ) = ( %s ` q ) )" % (KPS(DMn, NY), XTK, CHq, AWt)), ce], "%s = %s" % (KCUq, KCU(DMn, NY, AWt, "S", ZLn("n"), "U")))
    AWv = lambda t: "( h e. %s |-> ( KAw ` <. %s , <. %s , h >. >. ) )" % (D2, t, NY)
    KIZ = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DMn, ZLn("n"))
    ETA = lambda e, r: "( %s -> A. t e. ( ( ( KI ` %s ) ` <. S , <. %s , U >. >. ) i^i LW ) %s = t )" % (KPS(e, NY), e, r, KCU(e, NY, AWv("t"), "S", r, "U"))
    et = V16.ral2_inst(p, c4, "kcueta", NY, nY, SU, su, "KEx", D2, ETA, DMn, dK, ZLn("n"), znD4)
    et2 = c4.st("mpd", [kpdk, et], "A. t e. ( %s i^i LW ) %s = t" % (KIZ, KCU(DMn, NY, AWv("t"), "S", ZLn("n"), "U")))
    SVn = SVm("n")
    kf2 = L4(kf2cs, "%s e. ( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (T0, DMn, ZLn("n")))
    tin = c4.st("elind", [kf2, L4(t0L, "%s e. LW" % T0)], "%s e. ( %s i^i LW )" % (T0, KIZ))
    et3 = rsp_at(p, c4, "t", T0, "( %s i^i LW )" % KIZ, lambda t: "%s = %s" % (KCU(DMn, NY, AWv(t), "S", ZLn("n"), "U"), t), et2, tin)
    assert AWv(T0) == AWt
    g4 = c4.st("eqtrd", [c4.st("eqtrd", [f4, kce], "%s = %s" % (FK, KCU(DMn, NY, AWt, "S", ZLn("n"), "U"))), et3], "%s = %s" % (FK, T0))
    grec = p.st("pm2.61dan", [g3_, g4], "( %s -> %s = %s )" % (c2.H, FK, T0))
    fe = p.st("pm2.61dan", [grec, g1], "( %s -> %s = %s )" % (cs.H, FK, T0))
    # ---- the step: ZLn ( suc n ) = SVm ( suc n )
    zsu = cs.st("syl", [nO, p.st("kzlsuc", [], "( n e. _om -> %s = ( %s KCons %s ) )" % (ZLn("suc n"), ZLn("n"), FK))], "%s = ( %s KCons %s )" % (ZLn("suc n"), ZLn("n"), FK))
    KC1 = "( %s KCons %s )" % (SVn, T0)
    z1 = cs.st("oveq12d", [ih, fe], "( %s KCons %s ) = %s" % (ZLn("n"), FK, KC1))
    CVj = "( j e. _om |-> if ( j = (/) , %s , ( %s ` U. j ) ) )" % (T0, SVn)
    kcv = p.st("mp2an", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % SVn), p.st("fvex", [], "%s e. _V" % T0),
                         p.st("kconsval", [], "( ( %s e. _V /\\ %s e. _V ) -> %s = %s )" % (SVn, T0, KC1, CVj))], "%s = %s" % (KC1, CVj))
    IFa = lambda x: "if ( %s = (/) , %s , ( %s ` U. %s ) )" % (x, T0, SVn, x)
    RHa = lambda x: "( V ` ( %s +o %s ) )" % (SB1, x)
    EQa = lambda x: "%s = %s" % (IFa(x), RHa(x))
    ca2 = Ctx(p, (cs.t, "a e. _om"))
    cha = [cs.H, ca2.H]
    La = lambda lab, st: up(p, lab, st, cha)
    aO = ca2.get("a e. _om")
    if0 = p.st("ax-mp", [p.st("eqid", [], "(/) = (/)"), p.st("iftrue", [], "( (/) = (/) -> %s = %s )" % (IFa("(/)"), T0))], "%s = %s" % (IFa("(/)"), T0))
    rh0 = ca2.st("fveq2d", [ca2.st("syl", [La(sbO, "%s e. _om" % SB1), p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (SB1, SB1, SB1))], "( %s +o (/) ) = %s" % (SB1, SB1))], "%s = %s" % (RHa("(/)"), T0))
    eq0 = ca2.st("eqtr4d", [ca2.st("a1i", [if0], "%s = %s" % (IFa("(/)"), T0)), rh0], EQa("(/)"))
    jA = ca2.st("syl5ibrcom", [eq0, p.st("!cong", [], "( a = (/) -> ( %s <-> %s ) )" % (EQa("a"), EQa("(/)")))], "( a = (/) -> %s )" % EQa("a"))
    cl = Ctx(p, (ca2.t, "l e. _om"))
    chl = cha + [cl.H]
    Ll = lambda lab, st: up(p, lab, st, chl)
    lO = cl.get("l e. _om")
    sn0 = cl.st("a1i", [p.st("neii", [p.st("nsuceq0", [], "suc l =/= (/)")], "-. suc l = (/)")], "-. suc l = (/)")
    i1 = cl.st("iffalsed", [sn0], "%s = ( %s ` U. suc l )" % (IFa("suc l"), SVn))
    us = cl.st("syl", [cl.st("syl", [lO, p.st("nnon", [], "( l e. _om -> l e. On )")], "l e. On"), p.st("onunisuc", [], "( l e. On -> U. suc l = l )")], "U. suc l = l")
    KSn = KSB(fJ, "n")
    svl = cl.st("syl", [lO, p.st("fvmpt", [p.st("!cong", [], "( v = l -> ( V ` ( %s +o v ) ) = ( V ` ( %s +o l ) ) )" % (KSn, KSn)), p.st("eqid", [], "%s = %s" % (SVn, SVn)),
                                         p.st("fvex", [], "( V ` ( %s +o l ) ) e. _V" % KSn)], "( l e. _om -> ( %s ` l ) = ( V ` ( %s +o l ) ) )" % (SVn, KSn))], "( %s ` l ) = ( V ` ( %s +o l ) )" % (SVn, KSn))
    lhs = cl.st("eqtrd", [cl.st("eqtrd", [i1, cl.st("fveq2d", [us], "( %s ` U. suc l ) = ( %s ` l )" % (SVn, SVn))], "%s = ( %s ` l )" % (IFa("suc l"), SVn)), svl], "%s = ( V ` ( %s +o l ) )" % (IFa("suc l"), KSn))
    Al = Arith(p, cl, {SB1: Ll(sbO, "%s e. _om" % SB1), "n": Ll(nO, "n e. _om"), "l": lO})
    inv = cl.st("syl2anc", [Ll(fO, "%s e. _om" % fJ), Ll(nF, "n e. %s" % fJ), p.st("ksbinvg", [], "( ( %s e. _om /\\ n e. %s ) -> ( suc n +o %s ) = %s )" % (fJ, fJ, SB1, fJ))], "( suc n +o %s ) = %s" % (SB1, fJ))
    nf = cl.st("eqtrd", [Al.eq("( n +o suc %s )" % SB1, "( suc n +o %s )" % SB1), inv], "( n +o suc %s ) = %s" % (SB1, fJ))
    ksa = cl.st("syl2anc", [Ll(nO, "n e. _om"), Al.mem("suc %s" % SB1), p.st("ksbadd", [], "( ( n e. _om /\\ suc %s e. _om ) -> ( KSb ` <. ( n +o suc %s ) , n >. ) = suc %s )" % (SB1, SB1, SB1))],
                "( KSb ` <. ( n +o suc %s ) , n >. ) = suc %s" % (SB1, SB1))
    ksn = cl.st("eqtr3d", [cl.st("syl", [nf, p.st("!cong", [], "( ( n +o suc %s ) = %s -> ( KSb ` <. ( n +o suc %s ) , n >. ) = %s )" % (SB1, fJ, SB1, KSn))], "( KSb ` <. ( n +o suc %s ) , n >. ) = %s" % (SB1, KSn)), ksa],
                 "%s = suc %s" % (KSn, SB1))
    ar = cl.st("eqtr4d", [Al.eq("( %s +o suc l )" % SB1, "( suc %s +o l )" % SB1), cl.st("oveq1d", [ksn], "( %s +o l ) = ( suc %s +o l )" % (KSn, SB1))], "( %s +o suc l ) = ( %s +o l )" % (SB1, KSn))
    eqs = cl.st("eqtr4d", [lhs, cl.st("fveq2d", [ar], "%s = ( V ` ( %s +o l ) )" % (RHa("suc l"), KSn))], EQa("suc l"))
    jB0 = cl.st("syl5ibrcom", [eqs, p.st("!cong", [], "( a = suc l -> ( %s <-> %s ) )" % (EQa("a"), EQa("suc l")))], "( a = suc l -> %s )" % EQa("a"))
    jB = p.st("rexlimdva", [jB0], "( %s -> ( E. l e. _om a = suc l -> %s ) )" % (ca2.H, EQa("a")))
    jC = ca2.st("syl", [aO, p.st("nn0suc", [], "( a e. _om -> ( a = (/) \\/ E. l e. _om a = suc l ) )")], "( a = (/) \\/ E. l e. _om a = suc l )")
    pw = ca2.st("mpjaod", [jA, jB, jC], EQa("a"))
    mm = p.st("mpteq2dva", [pw], "( %s -> ( a e. _om |-> %s ) = ( a e. _om |-> %s ) )" % (cs.H, IFa("a"), RHa("a")))
    cv1 = p.st("cbvmptv", [p.st("!cong", [], "( j = a -> %s = %s )" % (IFa("j"), IFa("a")))], "%s = ( a e. _om |-> %s )" % (CVj, IFa("a")))
    cv2 = p.st("cbvmptv", [p.st("!cong", [], "( v = a -> ( V ` ( %s +o v ) ) = %s )" % (SB1, RHa("a")))], "%s = ( a e. _om |-> %s )" % (SVm("suc n"), RHa("a")))
    kc = cs.st("eqtr4d", [cs.st("eqtrd", [cs.st("a1i", [p.st("eqtri", [kcv, cv1], "%s = ( a e. _om |-> %s )" % (KC1, IFa("a")))], "%s = ( a e. _om |-> %s )" % (KC1, IFa("a"))), mm],
                                 "%s = ( a e. _om |-> %s )" % (KC1, RHa("a"))), cs.st("a1i", [cv2], "%s = ( a e. _om |-> %s )" % (SVm("suc n"), RHa("a")))], "%s = %s" % (KC1, SVm("suc n")))
    clsn = cs.st("eqtrd", [cs.st("eqtrd", [zsu, z1], "%s = %s" % (ZLn("suc n"), KC1)), kc], EQ("suc n"))
    s1 = p.st("ex", [clsn], "( ( n e. _om /\\ %s ) -> ( ( %s /\\ suc n C_ %s ) -> %s ) )" % (PH("n"), CTX, fJ, EQ("suc n")))
    s2 = p.st("expd", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    stp = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, stp], "( %s e. _om -> %s )" % (fJ, PH(fJ)))
    ph1 = c.st("syl", [fO0, fin], PH(fJ))
    assert c.H == CTX
    ph2 = p.st("pm2.43i", [ph1], PH(fJ))
    eqf = p.st("mpi", [ph2, p.st("ssid", [], "%s C_ %s" % (fJ, fJ))], "( %s -> %s )" % (CTX, EQ(fJ)))
    # SVm ( fJ ) = V
    KSf = KSB(fJ, fJ)
    ka2 = c.st("syl2anc", [fO0, z0O, p.st("ksbadd", [], "( ( %s e. _om /\\ (/) e. _om ) -> ( KSb ` <. ( %s +o (/) ) , %s >. ) = (/) )" % (fJ, fJ, fJ))], "( KSb ` <. ( %s +o (/) ) , %s >. ) = (/)" % (fJ, fJ))
    na = c.st("syl", [fO0, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (fJ, fJ, fJ))], "( %s +o (/) ) = %s" % (fJ, fJ))
    kff = c.st("eqtr3d", [c.st("syl", [na, p.st("!cong", [], "( ( %s +o (/) ) = %s -> ( KSb ` <. ( %s +o (/) ) , %s >. ) = %s )" % (fJ, fJ, fJ, fJ, KSf))],
                                "( KSb ` <. ( %s +o (/) ) , %s >. ) = %s" % (fJ, fJ, KSf)), ka2], "%s = (/)" % KSf)
    cb2 = Ctx(p, (c.t, "a e. _om"))
    bO = cb2.get("a e. _om")
    e3 = cb2.st("eqtrd", [cb2.st("fveq2d", [cb2.st("oveq1d", [up(p, kff, "%s = (/)" % KSf, [c.H, cb2.H])], "( %s +o a ) = ( (/) +o a )" % KSf)], "( V ` ( %s +o a ) ) = ( V ` ( (/) +o a ) )" % KSf),
                          cb2.st("fveq2d", [cb2.st("syl", [bO, p.st("nna0r", [], "( a e. _om -> ( (/) +o a ) = a )")], "( (/) +o a ) = a")], "( V ` ( (/) +o a ) ) = ( V ` a )")],
                 "( V ` ( %s +o a ) ) = ( V ` a )" % KSf)
    m3 = p.st("mpteq2dva", [e3], "( %s -> ( a e. _om |-> ( V ` ( %s +o a ) ) ) = ( a e. _om |-> ( V ` a ) ) )" % (c.H, KSf))
    cv3 = p.st("cbvmptv", [p.st("!cong", [], "( v = a -> ( V ` ( %s +o v ) ) = ( V ` ( %s +o a ) ) )" % (KSf, KSf))], "%s = ( a e. _om |-> ( V ` ( %s +o a ) ) )" % (SVm(fJ), KSf))
    vfn = c.st("syl", [c.st("syl", [vD0, p.st("elmapi", [], "( V e. %s -> V : _om --> LW )" % D2)], "V : _om --> LW"), p.st("ffn", [], "( V : _om --> LW -> V Fn _om )")], "V Fn _om")
    vm = c.st("sylib", [vfn, p.st("dffn5", [], "( V Fn _om <-> V = ( a e. _om |-> ( V ` a ) ) )")], "V = ( a e. _om |-> ( V ` a ) )")
    svf = c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cv3], "%s = ( a e. _om |-> ( V ` ( %s +o a ) ) )" % (SVm(fJ), KSf)), m3], "%s = ( a e. _om |-> ( V ` a ) )" % SVm(fJ)), vm], "%s = V" % SVm(fJ))
    c.st("eqtrd", [eqf, svf], KZLW_C)
    p.done()


DM3_BJ = lambda k: "( 1st ` ( 2nd ` ( ( KBd ` %s ) ` %s ) ) )" % (BJ, k)


def elnn_(p, c, jM, mO):
    return c.st("syl2anc", [jM, mO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")



if __name__ == "__main__":
    gen_kiprop()
    gen_kzlw()
    open("k30s.msrc", "w").write("\n".join(kh.L) + "\n")
