#!/usr/bin/env python3
"""v3 copy of k96f: krcnvwp, converting a valuation of a rule's binders,
with the parameters ( ` Pp ` many, valued by ` Z ` ) below the motives.
Changes from krcnvw: the base of the valuations is ` Z ` ; the motives'
types are ` MOTp ` ( krcvmwp , at valuations whose shift by the binder is
` Z ` ); the minor premises' hypothesis ` HN ` is applied with the shift
facts ` SHZj ` ; the constructor's fields are those of ` CpP ` , the body
of its type after the parameters; an auxiliary field's domain is a former
applied to the parameters ( kfapzn , at the field's unlifted prefixes,
whose shift by the field's position is ` Z ` ); a kept field's domain is
compared at the unlifted prefixes, which are equal (they agree below the
field and both shift to ` Z ` past it).
Writes k106g.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from karith import Arith
from k13b import KPS, up, trep, rw, eq_sub
from k13c import rsp_at, ral_intro
from k16a import DM
from k63a import D1, D2, D3, CV
from k64b import RB, KXTCNVR_H, KXTCNVR_C
from k72a import NFM, KB
from k105a import MOTp
from k72b import KCVSEQ_H, KCVSEQ_C
from k105b import MCV, AX, AXA, HM1, HM2, SGs, SH, ZP, KRCVM_H, KRCVM_C
from k41h import NF, Mm, Ie, MOFF, USp, Fs, Pp
from k43e import INM
from k105e import B0, KIa, MNj, HN, BRj, HMb, HMT, SHZj
from k106b import RFT, RFTb, CK, TGr, CpP
from k106c import KFAPZN_H, KFAPZN_C
from k106d import C3X, CLS, NMS, TNM, CLX
del kh.L[:]

KTW = k92b.KTW

F = Fs("J")
NLr = "( %s +o %s )" % (NFM, F)
CJ = CpP
LFr = "( ( KLift ` %s ) ` <. %s , (/) >. )" % (CJ, NFM)
XTe = lambda r, X: "( ( KXt ` E ) ` <. %s , <. s , <. %s , %s >. >. >. )" % (NLr, r, X)
PFr = lambda q, b: "( v e. _om |-> ( %s ` ( ( KSb ` <. %s , %s >. ) +o v ) ) )" % (q, NLr, b)
NCr = lambda q, b, a, y: "( Y' ` <. ( KSb ` <. %s , %s >. ) , <. %s , <. %s , %s >. >. >. )" % (b, NF, a, PFr(q, b), y)
FTr = lambda b: "( KSb ` <. %s , %s >. )" % (b, NFM)
TGF = lambda t: TGr("( KSb ` <. %s , A >. )" % t)
FCV = lambda b, y: "if ( %s e. X , ( ( L' ` %s ) ` %s ) , %s )" % (FTr(b), TGF(FTr(b)), y, y)
GRq = lambda q, b, a, y: "if ( %s e. %s , %s , if ( %s e. %s , %s , %s ) )" % (b, NF, MCV(b, y), b, NFM, NCr(q, b, a, y), FCV(b, y))
GRL = lambda q, b, a, y: "if ( %s e. LW , %s , (/) )" % (GRq(q, b, a, y), GRq(q, b, a, y))
FRq = lambda q: "( d0 e. _om |-> ( d1 e. %s , z0 e. LW |-> %s ) )" % (D2, GRL(q, "d0", "d1", "z0"))
STEPr = lambda q: "( t0 e. _om , e0 e. _V |-> ( e0 KCons ( ( %s ` t0 ) ` <. e0 , ( %s ` ( KSb ` <. %s , suc t0 >. ) ) >. ) ) )" % (FRq(q), q, NLr)
CVSr = lambda q, k: "( seqom ( %s , %s ) ` %s )" % (STEPr(q), B0, k)
Gr = lambda q: "( l0 e. _om |-> ( y0 e. LW |-> ( ( %s ` l0 ) ` <. %s , y0 >. ) ) )" % (FRq(q), CVSr(q, "l0"))
CVr = lambda q, K, z: trep(CV(K, z), "G", Gr(q))
CNV = lambda q: RB(CVr(q, NLr, q), NLr, B0)
Z2E = "A. t e. %s %s = %s" % (NF, DM("E", "t"), MOTp("t"))
Z3E = "A. j e. %s %s = %s" % (Mm, DM("E", "( %s +o j )" % NF), MNj("j"))
ZFE = "A. t e. %s %s = %s" % (F, DM("E", "( %s +o t )" % NFM), DM(LFr, "t"))
RFTR = tinst(RFT, {"M": "R"})
HJF = "A. e e. R ( -. %s e. N -> A. y' e. %s ( ( L' ` %s ) ` y' ) e. %s )" % (TGr("e"), AX("V", TGr("e")), TGr("e"), AX("U", TGr("e")))
MODV = ("Y e. ~P _om", "A. o e. Y ( U ` o ) = ( V ` o )", HJF)
KRCNV_H = ((("s e. %s" % D1, "S = %s" % SGs, "U e. %s" % D3), ("V e. %s" % D3, "%s e. _om" % NF, "%s e. _om" % Mm), (INM, "%s e. _om" % F, ZP)),
           (("E e. KEx", KPS("E", NLr)), (Z2E, Z3E), (ZFE, "%s e. KEx" % CJ, KPS(CJ, F))),
           ((HMT, HN), (("X C_ %s" % F, C3X, "A. k e. X -. k e. A"), (("A e. _om", "R e. _om", "( A +o R ) = %s" % F), RFTR, CLX), (TNM, CLS, NMS)), (MODV, "w0 e. %s" % XTe(B0, "V"))))
KRCNV_C = "%s e. %s" % (CNV("w0"), XTe(B0, "U"))


UNLf = lambda r, T: "( v1 e. _om |-> ( %s ` if ( v1 e. %s , v1 , ( %s +o v1 ) ) ) )" % (r, T, NFM)


def unl_d2(p, cc, r, rl, T):
    """( cc.H -> UNLf ( r , T ) e. D2 ) from rl : ( cc.H -> r e. D2 )"""
    cv = Ctx(p, (cc.t, "v1 e. _om"))
    IFv = "if ( v1 e. %s , v1 , ( %s +o v1 ) )" % (T, NFM)
    U_ = UNLf(r, T)
    val = cv.st("syl", [up(p, rl, "%s e. %s" % (r, D2), [cc.H, cv.H]), p.st("kfvlw", [], "( %s e. %s -> ( %s ` %s ) e. LW )" % (r, D2, r, IFv))], "( %s ` %s ) e. LW" % (r, IFv))
    fm = cc.st("fmptd", [val, p.st("eqid", [], "%s = %s" % (U_, U_))], "%s : _om --> LW" % U_)
    em = p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (U_, D2, U_))
    em2 = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), em], "( %s e. %s <-> %s : _om --> LW )" % (U_, D2, U_))
    return cc.st("mpbird", [fm, cc.st("a1i", [em2], "( %s e. %s <-> %s : _om --> LW )" % (U_, D2, U_))], "%s e. %s" % (U_, D2))


KSBGEG_H = "( O e. _om /\\ B e. _om /\\ -. B e. O )"
KSBGEG_C = "( ( KSb ` <. B , O >. ) e. _om /\\ ( O +o ( KSb ` <. B , O >. ) ) = B )"


def gen_krcnvwp():
    p = P("krcnvwp", "v3: a valuation of a rule's binders at the restored constant values ` V ` , converted binder by binder (motives by ` KTw ` , minor premises by ` Y' ` , auxiliary fields by "
          "` L' ` at their targets, other fields kept), is a valuation of the binders at the auxiliary model ` U ` .")
    c = Ctx(p, KRCNV_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    L_ = lambda ch: (lambda lab, st: up(p, lab, st, ch))
    ch0 = [c.H]
    L0 = L_(ch0)

    def elnn(cc, a, al, b, bl):
        return cc.st("syl2anc", [al, bl, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (a, b, b, a))], om(a))

    def ksbre(cc, N, Nl, o, ol):
        st = "( ( KSb ` <. %s , suc %s >. ) e. %s /\\ ( KSb ` <. %s , suc ( KSb ` <. %s , suc %s >. ) >. ) = %s )" % (N, o, N, N, N, o, o)
        return cc.st("syl2anc", [Nl, ol, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (N, o, N, st))], st)

    def chain(cc, lhs, steps):
        lab = steps[0][0]
        for sl, rhs in steps[1:]:
            lab = cc.st("eqtrd", [lab, sl], "%s = %s" % (lhs, rhs))
        return lab

    sD, uD, vD, nfO, mO, fO = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3), g(om(NF)), g(om(Mm)), g(om(F))
    eK, kpE = g("E e. KEx"), g(KPS("E", NLr))
    KPSo = "A. o e. %s ( 1st ` ( ( KBd ` E ) ` o ) ) = 5o" % NLr
    kpo = c.st("sylib", [kpE, p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( ( 1st ` ( ( KBd ` E ) ` k ) ) = 5o <-> ( 1st ` ( ( KBd ` E ) ` o ) ) = 5o ) )")], "( %s <-> %s )" % (KPS("E", NLr), KPSo))], KPSo)
    b0D = g("%s e. %s" % (B0, D2))
    pO = g(om(Pp))
    nfm = c.st("syl2anc", [nfO, mO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (NF, Mm, NFM))], om(NFM))
    nlO = c.st("syl2anc", [nfm, fO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (NFM, F, NLr))], om(NLr))
    nfN = c.st("syl2anc", [nfO, mO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NF, Mm, NF, NFM))], "%s C_ %s" % (NF, NFM))
    nmL = c.st("syl2anc", [nfm, fO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NFM, F, NFM, NLr))], "%s C_ %s" % (NFM, NLr))
    nfS = c.st("sstrd", [nfN, nmL], "%s C_ %s" % (NF, NLr))
    wX = g("w0 e. %s" % XTe(B0, "V"))

    # the source valuation
    FFw, Gw = FRq("w0"), Gr("w0")
    CVSw = lambda k: CVSr("w0", k)
    PFk = lambda k: PFr("w0", k)
    XK = lambda k: "( w0 ` ( KSb ` <. %s , suc %s >. ) )" % (NLr, k)
    WRw = lambda k: RB(CVr("w0", k, PFk(k)), k, B0)
    CVD = lambda k: "%s e. %s" % (CVr("w0", k, PFk(k)), D2)
    RES = lambda k: "( ( %s ` %s ) ` %s ) e. ( %s i^i LW )" % (Gw, k, XK(k), KIa(DM("E", k), WRw(k), "U"))
    FV = lambda b, a, y: "( ( %s ` %s ) ` <. %s , %s >. )" % (FFw, b, a, y)
    XQ = lambda X: "A. q e. %s ( q e. %s /\\ A. w e. _om ( q ` ( %s +o w ) ) = ( %s ` w ) )" % (XTe(B0, X), D2, NLr, B0)

    def xq(cc, ch, X, Xl):
        L = L_(ch)
        XQe = lambda e, r: "A. q e. ( ( KXt ` %s ) ` <. %s , <. s , <. %s , %s >. >. >. ) ( q e. %s /\\ A. w e. _om ( q ` ( %s +o w ) ) = ( %s ` w ) )" % (e, NLr, r, X, D2, NLr, r)
        XR = lambda e: "A. r e. %s ( %s -> %s )" % (D2, KPS(e, NLr), XQe(e, "r"))
        k1 = cc.st("mpd", [cc.st("jca", [L(sD, "s e. %s" % D1), Xl], "( s e. %s /\\ %s e. %s )" % (D1, X, D3)),
                           cc.st("syl", [L(nlO, om(NLr)), p.st("kxtsh", [], "( %s e. _om -> ( ( s e. %s /\\ %s e. %s ) -> A. e e. KEx %s ) )" % (NLr, D1, X, D3, XR("e")))],
                                 "( ( s e. %s /\\ %s e. %s ) -> A. e e. KEx %s )" % (D1, X, D3, XR("e")))], "A. e e. KEx %s" % XR("e"))
        k2 = rsp_at(p, cc, "e", "E", "KEx", XR, k1, L(eK, "E e. KEx"))
        k3 = rsp_at(p, cc, "r", B0, D2, lambda r: "( %s -> %s )" % (KPS("E", NLr), XQe("E", r)), k2, L(b0D, "%s e. %s" % (B0, D2)))
        return cc.st("mpd", [L(kpE, KPS("E", NLr)), k3], XQ(X))

    SHq = lambda q: "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w ) )" % (q, D2, q, NLr, B0)
    sh = rsp_at(p, c, "q", "w0", XTe(B0, "V"), SHq, xq(c, ch0, "V", vD), wX)
    WSH = "A. w e. _om ( w0 ` ( %s +o w ) ) = ( %s ` w )" % (NLr, B0)
    wD = c.st("simpld", [sh], "w0 e. %s" % D2)
    wsh = c.st("simprd", [sh], WSH)
    wf = c.st("syl", [wD, p.st("elmapi", [], "( w0 e. %s -> w0 : _om --> LW )" % D2)], "w0 : _om --> LW")

    def xval(cc, ch, K, Kl):
        """( XK ( K ) e. LW , XK ( K ) e. KI ( DM ( E , K ) ) at the prefix ) for K e. NLr"""
        L = L_(ch)
        nll = L(nlO, om(NLr))
        kr = ksbre(cc, NLr, nll, K, Kl)
        sO = elnn(cc, "( KSb ` <. %s , suc %s >. )" % (NLr, K), cc.st("simpld", [kr], "( KSb ` <. %s , suc %s >. ) e. %s" % (NLr, K, NLr)), NLr, nll)
        xL = cc.st("ffvelcdmd", [L(wf, "w0 : _om --> LW"), sO], "%s e. LW" % XK(K))
        V3 = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, B0, D2, D3)
        E3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPSo)
        XI = "%s e. %s" % (XK(K), KIa(DM("E", K), PFk(K), "V"))
        FLD = "( ( %s /\\ %s /\\ ( w0 e. %s /\\ %s e. %s ) ) -> %s )" % (V3, E3, XTe(B0, "V"), K, NLr, XI)
        xi = cc.st("syl3anc", [cc.st("3jca", [L(sD, "s e. %s" % D1), L(b0D, "%s e. %s" % (B0, D2)), L(vD, "V e. %s" % D3)], V3),
                               cc.st("3jca", [L(eK, "E e. KEx"), nll, L(kpo, KPSo)], E3),
                               cc.st("jca", [L(wX, "w0 e. %s" % XTe(B0, "V")), Kl], "( w0 e. %s /\\ %s e. %s )" % (XTe(B0, "V"), K, NLr)), p.st("kxtfld", [], FLD)], XI)
        return xL, xi

    def pfat(cc, ch, K, Kl):
        """( cc.H -> PFk ( K ) e. D2 ) for K e. NLr"""
        L = L_(ch)
        st = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w ) )" % (PFk(K), D2, PFk(K), K, B0)
        r = cc.st("syl22anc", [L(wD, "w0 e. %s" % D2), L(nlO, om(NLr)), Kl, L(wsh, WSH),
                               p.st("kpfsh", [], "( ( ( w0 e. %s /\\ %s e. _om ) /\\ ( %s e. %s /\\ %s ) ) -> %s )" % (D2, NLr, K, NLr, WSH, st))], st)
        return cc.st("simpld", [r], "%s e. %s" % (PFk(K), D2))

    def pfsh(cc, ch, K, Kl):
        """( cc.H -> SH ( PFk ( K ) , K ) ) for K e. NLr"""
        L = L_(ch)
        st = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w ) )" % (PFk(K), D2, PFk(K), K, B0)
        r = cc.st("syl22anc", [L(wD, "w0 e. %s" % D2), L(nlO, om(NLr)), Kl, L(wsh, WSH),
                               p.st("kpfsh", [], "( ( ( w0 e. %s /\\ %s e. _om ) /\\ ( %s e. %s /\\ %s ) ) -> %s )" % (D2, NLr, K, NLr, WSH, st))], st)
        return cc.st("simprd", [r], SH(PFk(K), K))

    def gvl_lw(cc, b, a, y):
        G_ = GRq("w0", b, a, y)
        return cc.st("ifclda", [p.st("simpr", [], "( ( %s /\\ %s e. LW ) -> %s e. LW )" % (cc.H, G_, G_)),
                                p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. %s e. LW ) -> (/) e. LW )" % (cc.H, G_))], "%s e. LW" % GRL("w0", b, a, y))

    def gvl_eq(cc, b, a, y, gl):
        return cc.st("iftrued", [gl], "%s = %s" % (GRL("w0", b, a, y), GRq("w0", b, a, y)))

    # the values of FR
    MP = lambda b: "( d1 e. %s , z0 e. LW |-> %s )" % (D2, GRL("w0", b, "d1", "z0"))
    cf = Ctx(p, (c.t, ("i1 e. %s" % NLr, "j1 e. %s" % D2, "u1 e. LW")))
    i1N, j1D, u1L = cf.get("i1 e. %s" % NLr), cf.get("j1 e. %s" % D2), cf.get("u1 e. LW")
    i1O = elnn(cf, "i1", i1N, NLr, up(p, nlO, om(NLr), [c.H, cf.H]))
    f1 = cf.st("syl", [i1O, p.st("fvmpt", [p.st("!cong", [], "( d0 = i1 -> ( d1 e. %s , z0 e. LW |-> %s ) = %s )" % (D2, GRL("w0", "d0", "d1", "z0"), MP("i1"))),
                                           p.st("eqid", [], "%s = %s" % (FFw, FFw)),
                                           p.st("mpoex", [p.st("ovex", [], "%s e. _V" % D2), p.st("lwex", [], "LW e. _V")], "%s e. _V" % MP("i1"))],
                                 "( i1 e. _om -> ( %s ` i1 ) = %s )" % (FFw, MP("i1")))], "( %s ` i1 ) = %s" % (FFw, MP("i1")))
    GI = GRL("w0", "i1", "j1", "u1")
    giL = gvl_lw(cf, "i1", "j1", "u1")
    f2 = cf.st("syl3anc", [j1D, u1L, giL,
                           p.st("ovmpog", [p.st("!cong", [], "( d1 = j1 -> %s = %s )" % (GRL("w0", "i1", "d1", "z0"), GRL("w0", "i1", "j1", "z0"))),
                                           p.st("!cong", [], "( z0 = u1 -> %s = %s )" % (GRL("w0", "i1", "j1", "z0"), GI)),
                                           p.st("eqid", [], "%s = %s" % (MP("i1"), MP("i1")))],
                                 "( ( j1 e. %s /\\ u1 e. LW /\\ %s e. LW ) -> ( j1 %s u1 ) = %s )" % (D2, GI, MP("i1"), GI))], "( j1 %s u1 ) = %s" % (MP("i1"), GI))
    DOV = "( %s ` <. j1 , u1 >. ) = ( j1 %s u1 )" % (MP("i1"), MP("i1"))
    f3 = cf.st("3eqtrd", [cf.st("fveq1d", [f1], "%s = ( %s ` <. j1 , u1 >. )" % (FV("i1", "j1", "u1"), MP("i1"))),
                          cf.st("a1i", [p.st("eqcomi", [p.st("df-ov", [], "( j1 %s u1 ) = ( %s ` <. j1 , u1 >. )" % (MP("i1"), MP("i1")))], DOV)], DOV), f2],
               "%s = %s" % (FV("i1", "j1", "u1"), GI))
    FFEb = lambda b, a, y: "%s = %s" % (FV(b, a, y), GRL("w0", b, a, y))
    FFE = "A. i1 e. %s A. j1 e. %s A. u1 e. LW %s" % (NLr, D2, FFEb("i1", "j1", "u1"))
    ffe = p.st("ralrimivvva", [f3], "( %s -> %s )" % (c.H, FFE))
    HLs = "A. i1 e. %s A. j1 e. %s A. u1 e. LW %s e. LW" % (NLr, D2, FV("i1", "j1", "u1"))
    hl = p.st("ralrimivvva", [cf.st("eqeltrd", [f3, giL], "%s e. LW" % FV("i1", "j1", "u1"))], "( %s -> %s )" % (c.H, HLs))

    def ff_at(cc, ch, b, bl, a, al, y, yl):
        """( cc.H -> FV ( b , a , y ) = GRL ( w0 , b , a , y ) ) from b e. NLr , a e. D2 , y e. LW"""
        L = L_(ch)
        f_1 = rsp_at(p, cc, "i1", b, NLr, lambda i: "A. j1 e. %s A. u1 e. LW %s" % (D2, FFEb(i, "j1", "u1")), L(ffe, FFE), bl)
        f_2 = rsp_at(p, cc, "j1", a, D2, lambda j: "A. u1 e. LW %s" % FFEb(b, j, "u1"), f_1, al)
        return rsp_at(p, cc, "u1", y, "LW", lambda u: FFEb(b, a, u), f_2, yl)

    GMb = lambda b: "( y0 e. LW |-> ( ( %s ` %s ) ` <. %s , y0 >. ) )" % (FFw, b, CVSw(b))

    def gw_at(cc, b, bl, y, yl):
        """( cc.H -> ( ( Gw ` b ) ` y ) = FV ( b , CVSw ( b ) , y ) ) from b e. _om , y e. LW"""
        g1 = cc.st("syl", [bl, p.st("fvmpt", [p.st("!cong", [], "( l0 = %s -> ( y0 e. LW |-> ( ( %s ` l0 ) ` <. %s , y0 >. ) ) = %s )" % (b, FFw, CVSw("l0"), GMb(b))),
                                              p.st("eqid", [], "%s = %s" % (Gw, Gw)), p.st("mptex", [p.st("lwex", [], "LW e. _V")], "%s e. _V" % GMb(b))],
                                    "( %s e. _om -> ( %s ` %s ) = %s )" % (b, Gw, b, GMb(b)))], "( %s ` %s ) = %s" % (Gw, b, GMb(b)))
        V_ = FV(b, CVSw(b), y)
        g2 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (GMb(b), GMb(b))), p.st("!cong", [], "( y0 = %s -> ( ( %s ` %s ) ` <. %s , y0 >. ) = %s )" % (y, FFw, b, CVSw(b), V_)), yl,
                               cc.st("a1i", [p.st("fvex", [], "%s e. _V" % V_)], "%s e. _V" % V_)], "( %s ` %s ) = %s" % (GMb(b), y, V_))
        return cc.st("eqtrd", [cc.st("fveq1d", [g1], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (Gw, b, y, GMb(b), y)), g2], "( ( %s ` %s ) ` %s ) = %s" % (Gw, b, y, V_))

    def cvat(cc, K, Kl, z, o, ol):
        """( cc.H -> ( CVr ( w0 , K , z ) ` o ) = ( ( Gw ` KSb <. K , suc o >. ) ` ( z ` o ) ) ) for o e. K"""
        oO = elnn(cc, o, ol, K, Kl)
        T1 = "( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) )" % (Gw, K, o, z, o)
        IFo = "if ( %s e. %s , %s , ( %s ` %s ) )" % (o, K, T1, z, o)
        IFi = "if ( i e. %s , ( ( %s ` ( KSb ` <. %s , suc i >. ) ) ` ( %s ` i ) ) , ( %s ` i ) )" % (K, Gw, K, z, z)
        CVv = CVr("w0", K, z)
        ifV = cc.st("ifcld", [cc.st("a1i", [p.st("fvex", [], "%s e. _V" % T1)], "%s e. _V" % T1), cc.st("a1i", [p.st("fvex", [], "( %s ` %s ) e. _V" % (z, o))], "( %s ` %s ) e. _V" % (z, o))], "%s e. _V" % IFo)
        e1 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (CVv, CVv)), p.st("!cong", [], "( i = %s -> %s = %s )" % (o, IFi, IFo)), oO, ifV], "( %s ` %s ) = %s" % (CVv, o, IFo))
        return cc.st("eqtrd", [e1, cc.st("iftrued", [ol], "%s = %s" % (IFo, T1))], "( %s ` %s ) = %s" % (CVv, o, T1))

    def mcv_in(cc, ch, t, tNF, Q, Ql, Qsh):
        """( cc.H -> MCV ( t , XK ( t ) ) e. ( KIa ( MOTp t , Q , U ) i^i LW ) ) for t e. NF; also XK ( t ) e. LW"""
        L = L_(ch)
        tNS = cc.st("sseldd", [L(nfS, "%s C_ %s" % (NF, NLr)), tNF], "%s e. %s" % (t, NLr))
        xL, xi = xval(cc, ch, t, tNS)
        dm = rsp_at(p, cc, "t", t, NF, lambda u: "%s = %s" % (DM("E", u), MOTp(u)), L(g(Z2E), Z2E), tNF)
        xm, _ = rw(p, cc, xi, "%s e. %s" % (XK(t), KIa(DM("E", t), PFk(t), "V")), dm, DM("E", t), MOTp(t))
        pf = pfat(cc, ch, t, tNS)
        it = rsp_at(p, cc, "e", t, NF, lambda e: "%s e. _om" % Ie(e), L(g(INM), INM), tNF)
        hm = rsp_at(p, cc, "t", t, NF, HMb, L(g(HMT), HMT), tNF)
        m = {"C": t, "Y": XK(t), "R": PFk(t), "Q": Q}
        Hk, Ck = tinst(KRCVM_H, m), tinst(KRCVM_C, m)
        assert Ck == "%s e. ( %s i^i LW )" % (MCV(t, XK(t)), KIa(MOTp(t), Q, "U")), Ck[:400]
        facts = {"s e. %s" % D1: L(sD, "s e. %s" % D1), "%s e. _om" % Ie(t): it, "U e. %s" % D3: L(uD, "U e. %s" % D3), "V e. %s" % D3: L(vD, "V e. %s" % D3),
                 "%s e. %s" % (PFk(t), D2): pf, "%s e. %s" % (Q, D2): Ql, HM1(t): cc.st("simpld", [hm], HM1(t)), HM2(t): cc.st("simprd", [hm], HM2(t)),
                 "%s e. %s" % (XK(t), KIa(MOTp(t), PFk(t), "V")): xm, "S = %s" % SGs: L(g("S = %s" % SGs), "S = %s" % SGs),
                 ZP[0]: L(pO, ZP[0]), ZP[1]: L(b0D, ZP[1]), "%s e. _om" % t: elnn(cc, t, tNF, NF, L(nfO, om(NF))), SH(PFk(t), t): pfsh(cc, ch, t, tNS), SH(Q, t): Qsh}
        return kasm.apply(p, cc, "krcvmwp", Hk, Ck, facts), xL

    def mcv_at(cc, ch, t, tNF, Q, Ql, Qsh):
        """mcv_in at Q through a fresh valuation r0 ( Q may bind x' , which krcvmwp keeps apart from Q )"""
        assert "r0" not in cc.H.split()
        c0 = Ctx(p, (cc.t, "r0 e. %s" % D2))
        c1 = Ctx(p, (c0.t, SH("r0", t)))
        MQ = lambda r: "%s e. ( %s i^i LW )" % (MCV(t, XK(t)), KIa(MOTp(t), r, "U"))
        MQi = lambda r: "( %s -> %s )" % (SH(r, t), MQ(r))
        mr, _ = mcv_in(c1, ch + [c0.H, c1.H], t, up(p, tNF, "%s e. %s" % (t, NF), [cc.H, c0.H, c1.H]), "r0", c1.get("r0 e. %s" % D2), c1.get(SH("r0", t)))
        mri = p.st("ex", [mr], "( %s -> %s )" % (c0.H, MQi("r0")))
        mral = p.st("ralrimiva", [mri], "( %s -> A. r0 e. %s %s )" % (cc.H, D2, MQi("r0")))
        m0 = rsp_at(p, cc, "r0", Q, D2, MQi, mral, Ql)
        tNS = cc.st("sseldd", [L_(ch)(nfS, "%s C_ %s" % (NF, NLr)), tNF], "%s e. %s" % (t, NLr))
        xL, _ = xval(cc, ch, t, tNS)
        return cc.st("mpd", [Qsh, m0], MQ(Q)), xL

    # the converted prefixes ( kcvseq )
    cg = Ctx(p, (c.t, ("i1 e. %s" % NLr, "u1 e. LW")))
    i1g = elnn(cg, "i1", cg.get("i1 e. %s" % NLr), NLr, up(p, nlO, om(NLr), [c.H, cg.H]))
    HGs = "A. i1 e. %s A. u1 e. LW ( ( %s ` i1 ) ` u1 ) = %s" % (NLr, Gw, FV("i1", CVSw("i1"), "u1"))
    hg = p.st("ralrimivva", [gw_at(cg, "i1", i1g, "u1", cg.get("u1 e. LW"))], "( %s -> %s )" % (c.H, HGs))
    KSb_ = lambda k: "( %s = %s /\\ %s e. %s /\\ %s e. %s )" % (WRw(k), CVSw(k), CVr("w0", k, PFk(k)), D2, CVSw(k), D2)
    KSs = "A. k e. suc %s %s" % (NLr, KSb_("k"))
    mq = {"N": NLr, "Q": B0, "Z": "w0", "G": Gw, "F": FFw, "b'": "t0", "a'": "e0", "b": "i1", "y": "u1", "a": "j1"}
    Hq, Cq = tinst(KCVSEQ_H, mq), tinst(KCVSEQ_C, mq)
    assert Hq[1][0] == HGs, (Hq[1][0][:300], HGs[:300])
    assert Hq[1][1] == HLs, (Hq[1][1][:300], HLs[:300])
    assert Cq == KSs, (Cq[:300], KSs[:300])
    ks = kasm.apply(p, c, "kcvseq", Hq, Cq, {om(NLr): nlO, "%s e. %s" % (B0, D2): b0D, "w0 e. %s" % D2: wD, HGs: hg, HLs: hl})

    def ksat(cc, ch, K, Kl):
        L = L_(ch)
        k1 = cc.st("syl", [Kl, p.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (K, NLr, K, NLr))], "%s e. suc %s" % (K, NLr))
        return rsp_at(p, cc, "k", K, "suc %s" % NLr, KSb_, L(ks, KSs), k1)

    def cvs_sh(cc, ch, K, Kl, kO):
        """( cc.H -> SH ( CVSw ( K ) , K ) ) for K e. NLr"""
        L = L_(ch)
        ksk = ksat(cc, ch, K, Kl)
        wrq = cc.st("simp1d", [ksk], "%s = %s" % (WRw(K), CVSw(K)))
        CVk = CVr("w0", K, PFk(K))
        cvD = cc.st("simp2d", [ksk], "%s e. %s" % (CVk, D2))
        WSk = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w ) /\\ A. x e. %s ( %s ` x ) = ( %s ` x ) )" % (WRw(K), D2, WRw(K), K, B0, K, WRw(K), CVk)
        wrk = cc.st("syl3anc", [cvD, L(b0D, "%s e. %s" % (B0, D2)), kO, p.st("krbsh", [], "( ( %s e. %s /\\ %s e. %s /\\ %s e. _om ) -> %s )" % (CVk, D2, B0, D2, K, WSk))], WSk)
        s1 = cc.st("simp2d", [wrk], SH(WRw(K), K))
        r, _ = rw(p, cc, s1, SH(WRw(K), K), wrq, WRw(K), CVSw(K))
        return r

    def unl_far(cc, r, rsh, T, K, tOl, tkl, nfml, o, oO, nT, W, WO, eqTW):
        """( cc.H -> ( UNLf ( r , T ) ` o ) = ( Z ` W ) ) from -. o e. T , ( T +o W ) = o , SH ( r , K ) and ( NFM +o T ) = K"""
        U_ = UNLf(r, T)
        IFo = "if ( %s e. %s , %s , ( %s +o %s ) )" % (o, T, o, NFM, o)
        IFv = "if ( v1 e. %s , v1 , ( %s +o v1 ) )" % (T, NFM)
        NO = "( %s +o %s )" % (NFM, o)
        e1 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (U_, U_)), p.st("!cong", [], "( v1 = %s -> ( %s ` %s ) = ( %s ` %s ) )" % (o, r, IFv, r, IFo)), oO,
                               cc.st("a1i", [p.st("fvex", [], "( %s ` %s ) e. _V" % (r, IFo))], "( %s ` %s ) e. _V" % (r, IFo))], "( %s ` %s ) = ( %s ` %s )" % (U_, o, r, IFo))
        e2 = cc.st("fveq2d", [cc.st("iffalsed", [nT], "%s = %s" % (IFo, NO))], "( %s ` %s ) = ( %s ` %s )" % (r, IFo, r, NO))
        a1 = cc.st("oveq2d", [cc.st("eqcomd", [eqTW], "%s = ( %s +o %s )" % (o, T, W))], "%s = ( %s +o ( %s +o %s ) )" % (NO, NFM, T, W))
        a2 = cc.st("syl3anc", [nfml, tOl, WO, p.st("nnaass", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) ) )" % (NFM, T, W, NFM, T, W, NFM, T, W))],
                   "( ( %s +o %s ) +o %s ) = ( %s +o ( %s +o %s ) )" % (NFM, T, W, NFM, T, W))
        a3 = cc.st("oveq1d", [tkl], "( ( %s +o %s ) +o %s ) = ( %s +o %s )" % (NFM, T, W, K, W))
        nk = cc.st("eqtrd", [cc.st("eqtr4d", [a1, a2], "%s = ( ( %s +o %s ) +o %s )" % (NO, NFM, T, W)), a3], "%s = ( %s +o %s )" % (NO, K, W))
        e3 = cc.st("fveq2d", [nk], "( %s ` %s ) = ( %s ` ( %s +o %s ) )" % (r, NO, r, K, W))
        e4 = rsp_at(p, cc, "w", W, "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (r, K, w, w), rsh, WO)
        return chain(cc, "( %s ` %s )" % (U_, o), [(e1, "( %s ` %s )" % (r, IFo)), (e2, "( %s ` %s )" % (r, NO)), (e3, "( %s ` ( %s +o %s ) )" % (r, K, W)), (e4, "( Z ` %s )" % W)])

    def unl_sh(cc, r, rsh, T, K, tOl, tkl, nfml):
        """( cc.H -> SH ( UNLf ( r , T ) , T ) ) from SH ( r , K ) and ( NFM +o T ) = K"""
        assert "m1" not in cc.H.split()

        def pv(cv):
            Lv = lambda lab, st: up(p, lab, st, [cc.H, cv.H])
            mO_ = cv.get("m1 e. _om")
            tO_ = Lv(tOl, om(T))
            o = "( %s +o m1 )" % T
            oO = cv.st("syl2anc", [tO_, mO_, p.st("nnacl", [], "( ( %s e. _om /\\ m1 e. _om ) -> %s e. _om )" % (T, o))], om(o))
            sb = cv.st("syl2anc", [tO_, mO_, p.st("nnaword1", [], "( ( %s e. _om /\\ m1 e. _om ) -> %s C_ %s )" % (T, T, o))], "%s C_ %s" % (T, o))
            on = lambda x, xl: cv.st("syl", [xl, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (x, x))], "%s e. On" % x)
            nT = cv.st("mpbid", [sb, cv.st("syl2anc", [on(T, tO_), on(o, oO), p.st("ontri1", [], "( ( %s e. On /\\ %s e. On ) -> ( %s C_ %s <-> -. %s e. %s ) )" % (T, o, T, o, o, T))],
                                            "( %s C_ %s <-> -. %s e. %s )" % (T, o, o, T))], "-. %s e. %s" % (o, T))
            return unl_far(cv, r, Lv(rsh, SH(r, K)), T, K, tO_, Lv(tkl, "( %s +o %s ) = %s" % (NFM, T, K)), Lv(nfml, om(NFM)), o, oO, nT, "m1", mO_,
                           cv.st("eqidd", [], "%s = %s" % (o, o)))
        return ral_intro(p, cc, "w", "m1", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (UNLf(r, T), T, w, w), pv)

    # the per-binder hypothesis of kxtcnvr, through a fresh binder index h0
    K = "h0"

    def prove_hyp(c2):
        ck = Ctx(p, (c2.t, CVD(K)))
        chk = [c.H, c2.H, ck.H]
        Lk = L_(chk)
        kNS = ck.get("%s e. %s" % (K, NLr))
        kO = elnn(ck, K, kNS, NLr, Lk(nlO, om(NLr)))
        ksk = ksat(ck, chk, K, kNS)
        wrq = ck.st("simp1d", [ksk], "%s = %s" % (WRw(K), CVSw(K)))
        cvsD = ck.st("simp3d", [ksk], "%s e. %s" % (CVSw(K), D2))
        pfK = pfat(ck, chk, K, kNS)
        xL, xi = xval(ck, chk, K, kNS)
        XI = "%s e. %s" % (XK(K), KIa(DM("E", K), PFk(K), "V"))
        CVk = CVr("w0", K, PFk(K))
        WSk = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w ) /\\ A. x e. %s ( %s ` x ) = ( %s ` x ) )" % (WRw(K), D2, WRw(K), K, B0, K, WRw(K), CVk)
        wrk = ck.st("syl3anc", [ck.get(CVD(K)), Lk(b0D, "%s e. %s" % (B0, D2)), kO, p.st("krbsh", [], "( ( %s e. %s /\\ %s e. %s /\\ %s e. _om ) -> %s )" % (CVk, D2, B0, D2, K, WSk))], WSk)
        shP = pfsh(ck, chk, K, kNS)
        shC = cvs_sh(ck, chk, K, kNS, kO)
        GQK = GRq("w0", K, CVSw(K), XK(K))
        MAIN = "%s e. ( %s i^i LW )" % (GQK, KIa(DM("E", K), CVSw(K), "U"))
        NQ = NCr("w0", K, CVSw(K), XK(K))
        # a motive
        ckA = Ctx(p, (ck.t, "%s e. %s" % (K, NF)))
        chA = chk + [ckA.H]
        LA = L_([ck.H, ckA.H])
        hNF = ckA.get("%s e. %s" % (K, NF))
        dmA = rsp_at(p, ckA, "t", K, NF, lambda u: "%s = %s" % (DM("E", u), MOTp(u)), ckA.get(Z2E), hNF)
        mA, _ = mcv_at(ckA, chA, K, hNF, CVSw(K), LA(cvsD, "%s e. %s" % (CVSw(K), D2)), LA(shC, SH(CVSw(K), K)))
        gqA = ckA.st("iftrued", [hNF], "%s = %s" % (GQK, MCV(K, XK(K))))
        MA2 = "%s e. ( %s i^i LW )" % (GQK, KIa(MOTp(K), CVSw(K), "U"))
        mainA, ph = rw(p, ckA, ckA.st("eqeltrd", [gqA, mA], MA2), MA2, ckA.st("eqcomd", [dmA], "%s = %s" % (MOTp(K), DM("E", K))), MOTp(K), DM("E", K))
        assert ph == MAIN
        # not a motive
        ckN = Ctx(p, (ck.t, "-. %s e. %s" % (K, NF)))
        NNF = "-. %s e. %s" % (K, NF)
        IF2 = "if ( %s e. %s , %s , %s )" % (K, NFM, NQ, FCV(K, XK(K)))
        # a minor premise
        ckC = Ctx(p, (ckN.t, "%s e. %s" % (K, NFM)))
        chC = chk + [ckN.H, ckC.H]
        LC = L_([ck.H, ckN.H, ckC.H])
        LCc = L_(chC)
        kNFM = ckC.get("%s e. %s" % (K, NFM))
        nfC = LCc(nfO, om(NF))
        J = "( KSb ` <. %s , %s >. )" % (K, NF)
        jg = ckC.st("syl3anc", [nfC, LC(kO, om(K)), ckC.get(NNF), p.st("ksbge", [], "( ( %s e. _om /\\ %s e. _om /\\ -. %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (NF, K, K, NF, J, NF, J, K))],
                    "( %s e. _om /\\ ( %s +o %s ) = %s )" % (J, NF, J, K))
        jO = ckC.st("simpld", [jg], om(J))
        jk = ckC.st("simprd", [jg], "( %s +o %s ) = %s" % (NF, J, K))
        jkN = ckC.st("eqeltrd", [jk, kNFM], "( %s +o %s ) e. %s" % (NF, J, NFM))
        jM = ckC.st("mpbird", [jkN, ckC.st("syl3anc", [jO, LCc(mO, om(Mm)), nfC, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (J, Mm, NF, J, Mm, NF, J, NF, Mm))],
                                                  "( %s e. %s <-> ( %s +o %s ) e. %s )" % (J, Mm, NF, J, NFM))], "%s e. %s" % (J, Mm))
        Z3b = lambda j: "%s = %s" % (DM("E", "( %s +o %s )" % (NF, j)), MNj(j))
        z3j = rsp_at(p, ckC, "j", J, Mm, Z3b, ckC.get(Z3E), jM)
        dq, _ = eq_sub(p, ckC, jk, "( %s +o %s )" % (NF, J), K, DM("E", "( %s +o %s )" % (NF, J)))
        dmC = ckC.st("eqtr3d", [dq, z3j], "%s = %s" % (DM("E", K), MNj(J)))
        xC, _ = rw(p, ckC, LC(xi, XI), XI, dmC, DM("E", K), MNj(J))
        BRb = lambda t: "( %s ` ( %s +o %s ) ) = %s" % (CVSw(K), J, MOFF(t), MCV(t, "( %s ` ( %s +o %s ) )" % (PFk(K), J, MOFF(t))))

        def prove_br(c3):
            ch3 = chC + [c3.H]
            L3 = L_(ch3)
            LC3 = L_([ckC.H, c3.H])
            Lk3 = L_([ck.H, ckN.H, ckC.H, c3.H])
            f = "t1"
            MF = MOFF(f)
            pos = "( %s +o %s )" % (J, MF)
            fNF = c3.get("t1 e. %s" % NF)
            nf3, ns3 = L3(nfO, om(NF)), L3(nlO, om(NLr))
            fO_ = elnn(c3, f, fNF, NF, nf3)
            fNS = c3.st("sseldd", [L3(nfS, "%s C_ %s" % (NF, NLr)), fNF], "%s e. %s" % (f, NLr))
            krF = ksbre(c3, NF, nf3, f, fNF)
            mfNF = c3.st("simpld", [krF], "%s e. %s" % (MF, NF))
            mfO = elnn(c3, MF, mfNF, NF, nf3)
            jO3, jk3, kO3 = LC3(jO, om(J)), LC3(jk, "( %s +o %s ) = %s" % (NF, J, K)), Lk3(kO, om(K))
            posO = c3.st("syl2anc", [jO3, mfO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (J, MF, pos))], om(pos))
            q1 = c3.st("mpbid", [mfNF, c3.st("syl3anc", [mfO, nf3, jO3, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (MF, NF, J, MF, NF, J, MF, J, NF))],
                                                 "( %s e. %s <-> %s e. ( %s +o %s ) )" % (MF, NF, pos, J, NF))], "%s e. ( %s +o %s )" % (pos, J, NF))
            cm = c3.st("syl2anc", [jO3, nf3, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = ( %s +o %s ) )" % (J, NF, J, NF, NF, J))], "( %s +o %s ) = ( %s +o %s )" % (J, NF, NF, J))
            posk = c3.st("eleqtrd", [q1, c3.st("eqtrd", [cm, jk3], "( %s +o %s ) = %s" % (J, NF, K))], "%s e. %s" % (pos, K))
            sf, sp = "suc %s" % f, "suc %s" % pos
            SPF = "( %s +o %s )" % (sp, f)
            e1 = c3.st("syl2anc", [nf3, fNF, p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s +o %s ) = %s )" % (NF, f, NF, sf, MF, NF))], "( %s +o %s ) = %s" % (sf, MF, NF))
            ar1 = Arith(p, c3, {f: fO_, MF: mfO, J: jO3}).eq("( ( %s +o %s ) +o %s )" % (sf, MF, J), SPF)
            kE = c3.st("3eqtrd", [c3.st("eqcomd", [jk3], "%s = ( %s +o %s )" % (K, NF, J)),
                                  c3.st("oveq1d", [c3.st("eqcomd", [e1], "%s = ( %s +o %s )" % (NF, sf, MF))], "( %s +o %s ) = ( ( %s +o %s ) +o %s )" % (NF, J, sf, MF, J)), ar1], "%s = %s" % (K, SPF))
            spO = c3.st("syl", [posO, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (pos, sp))], om(sp))
            ka = c3.st("syl2anc", [spO, fO_, p.st("ksbadd", [], "( ( %s e. _om /\\ %s e. _om ) -> ( KSb ` <. %s , %s >. ) = %s )" % (sp, f, SPF, sp, f))], "( KSb ` <. %s , %s >. ) = %s" % (SPF, sp, f))
            kop = c3.st("opeq1d", [kE], "<. %s , %s >. = <. %s , %s >." % (K, sp, SPF, sp))
            KSP = "( KSb ` <. %s , %s >. )" % (K, sp)
            ksf = c3.st("eqtrd", [c3.st("fveq2d", [kop], "%s = ( KSb ` <. %s , %s >. )" % (KSP, SPF, sp)), ka], "%s = %s" % (KSP, f))
            a_ = "( KSb ` <. %s , %s >. )" % (NLr, K)
            kg = c3.st("syl2anc", [ns3, Lk3(kNS, "%s e. %s" % (K, NLr)), p.st("ksbkg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (NLr, K, NLr, a_, K, a_, NLr))],
                       "( %s e. _om /\\ ( %s +o %s ) = %s )" % (a_, K, a_, NLr))
            aO = c3.st("simpld", [kg], om(a_))
            ka2 = c3.st("simprd", [kg], "( %s +o %s ) = %s" % (K, a_, NLr))
            cF = "( KSb ` <. %s , suc %s >. )" % (NLr, f)
            krN = ksbre(c3, NLr, ns3, f, fNS)
            cFO = elnn(c3, cF, c3.st("simpld", [krN], "%s e. %s" % (cF, NLr)), NLr, ns3)
            e4 = c3.st("syl2anc", [ns3, fNS, p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s +o %s ) = %s )" % (NLr, f, NLr, sf, cF, NLr))], "( %s +o %s ) = %s" % (sf, cF, NLr))
            AP = "( %s +o %s )" % (a_, pos)
            ar2 = Arith(p, c3, {f: fO_, MF: mfO, J: jO3, a_: aO}).eq("( %s +o %s )" % (sf, AP), "( %s +o %s )" % (SPF, a_))
            m1 = c3.st("oveq1d", [kE], "( %s +o %s ) = ( %s +o %s )" % (K, a_, SPF, a_))
            m2 = c3.st("eqtr3d", [m1, ka2], "( %s +o %s ) = %s" % (SPF, a_, NLr))
            x2 = c3.st("eqtr4d", [c3.st("eqtrd", [ar2, m2], "( %s +o %s ) = %s" % (sf, AP, NLr)), e4], "( %s +o %s ) = ( %s +o %s )" % (sf, AP, sf, cF))
            sfO = c3.st("syl", [fO_, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (f, sf))], om(sf))
            apO = c3.st("syl2anc", [aO, posO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (a_, pos, AP))], om(AP))
            can = c3.st("mpbid", [x2, c3.st("syl3anc", [sfO, apO, cFO, p.st("nnacan", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( %s +o %s ) = ( %s +o %s ) <-> %s = %s ) )" % (sf, AP, cF, sf, AP, sf, cF, AP, cF))],
                                                "( ( %s +o %s ) = ( %s +o %s ) <-> %s = %s )" % (sf, AP, sf, cF, AP, cF))], "%s = %s" % (AP, cF))
            PV = "( %s ` %s )" % (PFk(K), pos)
            pfv = c3.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (PFk(K), PFk(K))), p.st("!cong", [], "( v = %s -> ( w0 ` ( %s +o v ) ) = ( w0 ` %s ) )" % (pos, a_, AP)), posO,
                                    c3.st("a1i", [p.st("fvex", [], "( w0 ` %s ) e. _V" % AP)], "( w0 ` %s ) e. _V" % AP)], "%s = ( w0 ` %s )" % (PV, AP))
            pfX = c3.st("eqtrd", [pfv, c3.st("fveq2d", [can], "( w0 ` %s ) = %s" % (AP, XK(f)))], "%s = %s" % (PV, XK(f)))
            wr = rsp_at(p, c3, "x", pos, K, lambda x: "( %s ` %s ) = ( %s ` %s )" % (WRw(K), x, CVk, x),
                        c3.st("simp3d", [Lk3(wrk, WSk)], "A. x e. %s ( %s ` x ) = ( %s ` x )" % (K, WRw(K), CVk)), posk)
            cvv = cvat(c3, K, kO3, PFk(K), pos, posk)
            fq = c3.st("fveq12d", [c3.st("fveq2d", [ksf], "( %s ` %s ) = ( %s ` %s )" % (Gw, KSP, Gw, f)), pfX], "( ( %s ` %s ) ` %s ) = ( ( %s ` %s ) ` %s )" % (Gw, KSP, PV, Gw, f, XK(f)))
            cvsf = c3.st("simp3d", [ksat(c3, ch3, f, fNS)], "%s e. %s" % (CVSw(f), D2))
            mcvf, xfL = mcv_at(c3, ch3, f, fNF, CVSw(f), cvsf, cvs_sh(c3, ch3, f, fNS, fO_))
            gwf = gw_at(c3, f, fO_, XK(f), xfL)
            fff = ff_at(c3, ch3, f, fNS, CVSw(f), cvsf, XK(f), xfL)
            GQf = GRq("w0", f, CVSw(f), XK(f))
            gq = c3.st("iftrued", [fNF], "%s = %s" % (GQf, MCV(f, XK(f))))
            mcvL = c3.st("elin2d", [mcvf], "%s e. LW" % MCV(f, XK(f)))
            gl = gvl_eq(c3, f, CVSw(f), XK(f), c3.st("eqeltrd", [gq, mcvL], "%s e. LW" % GQf))
            CVSp = "( %s ` %s )" % (CVSw(K), pos)
            s1 = c3.st("fveq1d", [c3.st("eqcomd", [Lk3(wrq, "%s = %s" % (WRw(K), CVSw(K)))], "%s = %s" % (CVSw(K), WRw(K)))], "%s = ( %s ` %s )" % (CVSp, WRw(K), pos))
            lhs = chain(c3, CVSp, [(s1, "( %s ` %s )" % (WRw(K), pos)), (wr, "( %s ` %s )" % (CVk, pos)), (cvv, "( ( %s ` %s ) ` %s )" % (Gw, KSP, PV)),
                                   (fq, "( ( %s ` %s ) ` %s )" % (Gw, f, XK(f))), (gwf, FV(f, CVSw(f), XK(f))), (fff, GRL("w0", f, CVSw(f), XK(f))), (gl, GQf), (gq, MCV(f, XK(f)))])
            rhs, _ = eq_sub(p, c3, pfX, PV, XK(f), MCV(f, PV))
            return c3.st("eqtr4d", [lhs, rhs], BRb(f))

        br = ral_intro(p, ckC, "t", "t1", NF, BRb, prove_br)
        assert "A. t e. %s %s" % (NF, BRb("t")) == BRj(J, CVSw(K), PFk(K))
        HN1 = lambda j: "A. a e. %s A. b e. %s ( ( %s /\\ %s /\\ %s ) -> A. y e. %s ( Y' ` <. %s , <. a , <. b , y >. >. >. ) e. ( %s i^i LW ) )" % (D2, D2, BRj(j, "a", "b"), SHZj(j, "a"), SHZj(j, "b"), KIa(MNj(j), "b", "V"), j, KIa(MNj(j), "a", "U"))
        assert "A. j e. %s %s" % (Mm, HN1("j")) == HN
        HN2 = lambda a: "A. b e. %s ( ( %s /\\ %s /\\ %s ) -> A. y e. %s ( Y' ` <. %s , <. %s , <. b , y >. >. >. ) e. ( %s i^i LW ) )" % (D2, BRj(J, a, "b"), SHZj(J, a), SHZj(J, "b"), KIa(MNj(J), "b", "V"), J, a, KIa(MNj(J), a, "U"))
        HN3 = lambda b: "( ( %s /\\ %s /\\ %s ) -> A. y e. %s ( Y' ` <. %s , <. %s , <. %s , y >. >. >. ) e. ( %s i^i LW ) )" % (BRj(J, CVSw(K), b), SHZj(J, CVSw(K)), SHZj(J, b), KIa(MNj(J), b, "V"), J, CVSw(K), b, KIa(MNj(J), CVSw(K), "U"))
        HN4 = lambda y: "( Y' ` <. %s , <. %s , <. %s , %s >. >. >. ) e. ( %s i^i LW )" % (J, CVSw(K), PFk(K), y, KIa(MNj(J), CVSw(K), "U"))
        h1 = rsp_at(p, ckC, "j", J, Mm, HN1, ckC.get(HN), jM)
        h2 = rsp_at(p, ckC, "a", CVSw(K), D2, HN2, h1, LC(cvsD, "%s e. %s" % (CVSw(K), D2)))
        h3 = rsp_at(p, ckC, "b", PFk(K), D2, HN3, h2, LC(pfK, "%s e. %s" % (PFk(K), D2)))
        JNK = ckC.st("eqtrd", [ckC.st("syl2anc", [jO, nfC, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = ( %s +o %s ) )" % (J, NF, J, NF, NF, J))], "( %s +o %s ) = ( %s +o %s )" % (J, NF, NF, J)), jk],
                         "( %s +o %s ) = %s" % (J, NF, K))
        SHk = lambda a: "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (a, K)
        JN_ = "( %s +o %s )" % (J, NF)

        def shz_of(a, shK):
            """( ckC.H -> SHZj ( J , a ) ) from ( ckC.H -> SH ( a , K ) )"""
            assert "v1" not in ckC.H.split()

            def pv(cv):
                Lv = L_([ckC.H, cv.H])
                vO = cv.get("v1 e. _om")
                e1 = cv.st("fveq2d", [cv.st("oveq1d", [Lv(JNK, "%s = %s" % (JN_, K))], "( %s +o v1 ) = ( %s +o v1 )" % (JN_, K))], "( %s ` ( %s +o v1 ) ) = ( %s ` ( %s +o v1 ) )" % (a, JN_, a, K))
                e2 = rsp_at(p, cv, "w", "v1", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (a, K, w, w), Lv(shK, SHk(a)), vO)
                return cv.st("eqtrd", [e1, e2], "( %s ` ( %s +o v1 ) ) = ( Z ` v1 )" % (a, JN_))
            return ral_intro(p, ckC, "w", "v1", "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( Z ` %s )" % (a, JN_, w, w), pv)
        szA = shz_of(CVSw(K), LC(shC, SH(CVSw(K), K)))
        szB = shz_of(PFk(K), LC(shP, SH(PFk(K), K)))
        B3H = "( %s /\\ %s /\\ %s )" % (BRj(J, CVSw(K), PFk(K)), SHZj(J, CVSw(K)), SHZj(J, PFk(K)))
        h4 = ckC.st("mpd", [ckC.st("3jca", [br, szA, szB], B3H), h3], "A. y e. %s %s" % (KIa(MNj(J), PFk(K), "V"), HN4("y")))
        h5 = rsp_at(p, ckC, "y", XK(K), KIa(MNj(J), PFk(K), "V"), HN4, h4, xC)
        assert HN4(XK(K)) == "%s e. ( %s i^i LW )" % (NQ, KIa(MNj(J), CVSw(K), "U"))
        gqC = ckC.st("eqtrd", [ckC.st("iffalsed", [ckC.get(NNF)], "%s = %s" % (GQK, IF2)), ckC.st("iftrued", [kNFM], "%s = %s" % (IF2, NQ))], "%s = %s" % (GQK, NQ))
        MC2 = "%s e. ( %s i^i LW )" % (GQK, KIa(MNj(J), CVSw(K), "U"))
        mainC, ph = rw(p, ckC, ckC.st("eqeltrd", [gqC, h5], MC2), MC2, ckC.st("eqcomd", [dmC], "%s = %s" % (MNj(J), DM("E", K))), MNj(J), DM("E", K))
        assert ph == MAIN
        # a field
        ckF = Ctx(p, (ckN.t, "-. %s e. %s" % (K, NFM)))
        chF = chk + [ckN.H, ckF.H]
        LF = L_([ck.H, ckN.H, ckF.H])
        LFc = L_(chF)
        nkM = ckF.get("-. %s e. %s" % (K, NFM))
        nfmF = LFc(nfm, om(NFM))
        TT = FTr(K)
        tg = ckF.st("syl3anc", [nfmF, LF(kO, om(K)), nkM, p.st("ksbge", [], "( ( %s e. _om /\\ %s e. _om /\\ -. %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (NFM, K, K, NFM, TT, NFM, TT, K))],
                    "( %s e. _om /\\ ( %s +o %s ) = %s )" % (TT, NFM, TT, K))
        tO = ckF.st("simpld", [tg], om(TT))
        tk = ckF.st("simprd", [tg], "( %s +o %s ) = %s" % (NFM, TT, K))
        tkL = ckF.st("eqeltrd", [tk, LF(kNS, "%s e. %s" % (K, NLr))], "( %s +o %s ) e. %s" % (NFM, TT, NLr))
        fF = LFc(fO, om(F))
        tF = ckF.st("mpbird", [tkL, ckF.st("syl3anc", [tO, fF, nfmF, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (TT, F, NFM, TT, F, NFM, TT, NFM, F))],
                                                  "( %s e. %s <-> ( %s +o %s ) e. %s )" % (TT, F, NFM, TT, NLr))], "%s e. %s" % (TT, F))
        zf = rsp_at(p, ckF, "t", TT, F, lambda t: "%s = %s" % (DM("E", "( %s +o %s )" % (NFM, t)), DM(LFr, t)), LFc(g(ZFE), ZFE), tF)
        dq, _ = eq_sub(p, ckF, tk, "( %s +o %s )" % (NFM, TT), K, DM("E", "( %s +o %s )" % (NFM, TT)))
        dmF = ckF.st("eqtr3d", [dq, zf], "%s = %s" % (DM("E", K), DM(LFr, TT)))
        # the lifted field's values
        cjK, kpC = LFc(g("%s e. KEx" % CJ), "%s e. KEx" % CJ), LFc(g(KPS(CJ, F)), KPS(CJ, F))
        sTF = ckF.st("mpd", [tF, ckF.st("syl", [ckF.st("syl", [fF, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (F, F))], "Ord %s" % F), p.st("ordsucss", [], "( Ord %s -> ( %s e. %s -> suc %s C_ %s ) )" % (F, TT, F, TT, F))],
                                                "( %s e. %s -> suc %s C_ %s )" % (TT, F, TT, F))], "suc %s C_ %s" % (TT, F))
        kpS = ckF.st("mpd", [kpC, ckF.st("syl", [sTF, p.st("ssralv", [], "( suc %s C_ %s -> ( %s -> %s ) )" % (TT, F, KPS(CJ, F), KPS(CJ, "suc %s" % TT)))], "( %s -> %s )" % (KPS(CJ, F), KPS(CJ, "suc %s" % TT)))],
                         KPS(CJ, "suc %s" % TT))
        DMT = DM(CJ, TT)
        UNL = lambda r: UNLf(r, TT)
        ushP = unl_sh(ckF, PFk(K), LF(shP, SH(PFk(K), K)), TT, K, tO, tk, nfmF)
        ushC = unl_sh(ckF, CVSw(K), LF(shC, SH(CVSw(K), K)), TT, K, tO, tk, nfmF)

        def liftv(r, rl, X, Xl):
            """( ckF.H -> KIa ( DM ( LFr , TT ) , r , X ) = KIa ( DMT , UNL ( r ) , X ) )"""
            V3 = "( s e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, r, D2, X, D3)
            E3 = "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, TT, KPS(CJ, "suc %s" % TT))
            st = "%s = %s" % (KIa(DM(LFr, TT), r, X), KIa(DMT, UNL(r), X))
            return ckF.st("syl3anc", [ckF.st("3jca", [LFc(sD, "s e. %s" % D1), rl, Xl], V3), ckF.st("3jca", [cjK, tO, kpS], E3), nfmF,
                                      p.st("kdmliftv", [], "( ( %s /\\ %s /\\ %s e. _om ) -> %s )" % (V3, E3, NFM, st))], st)
        pfF, cvsF = LF(pfK, "%s e. %s" % (PFk(K), D2)), LF(cvsD, "%s e. %s" % (CVSw(K), D2))
        vF, uF = LFc(vD, "V e. %s" % D3), LFc(uD, "U e. %s" % D3)
        lvP = liftv(PFk(K), pfF, "V", vF)
        lvC = liftv(CVSw(K), cvsF, "U", uF)
        xiF, _ = rw(p, ckF, LF(xi, XI), XI, dmF, DM("E", K), DM(LFr, TT))
        xiT = ckF.st("eleqtrd", [xiF, lvP], "%s e. %s" % (XK(K), KIa(DMT, UNL(PFk(K)), "V")))
        xLF = LF(xL, "%s e. LW" % XK(K))
        IF3 = FCV(K, XK(K))
        gqF0 = ckF.st("eqtrd", [ckF.st("iffalsed", [ckF.get(NNF)], "%s = %s" % (GQK, IF2)), ckF.st("iffalsed", [nkM], "%s = %s" % (IF2, IF3))], "%s = %s" % (GQK, IF3))
        RHSf = "( %s i^i LW )" % KIa(DM("E", K), CVSw(K), "U")
        # an auxiliary field
        ckX = Ctx(p, (ckF.t, "%s e. X" % TT))
        chX = chF + [ckX.H]
        LX = L_([ckF.H, ckX.H])
        LXc = L_(chX)
        tX = ckX.get("%s e. X" % TT)
        EE = "( KSb ` <. %s , A >. )" % TT
        nA = rsp_at(p, ckX, "k", TT, "X", lambda k: "-. %s e. A" % k, LXc(g("A. k e. X -. k e. A"), "A. k e. X -. k e. A"), tX)
        aO = LXc(g("A e. _om"), "A e. _om")
        eg = ckX.st("syl3anc", [aO, LX(tO, om(TT)), nA, p.st("ksbgeg", [], "( ( A e. _om /\\ %s e. _om /\\ -. %s e. A ) -> ( %s e. _om /\\ ( A +o %s ) = %s ) )" % (TT, TT, EE, EE, TT))],
                    "( %s e. _om /\\ ( A +o %s ) = %s )" % (EE, EE, TT))
        eO, ea = ckX.st("simpld", [eg], om(EE)), ckX.st("simprd", [eg], "( A +o %s ) = %s" % (EE, TT))
        rO = LXc(g("R e. _om"), "R e. _om")
        aR = LXc(g("( A +o R ) = %s" % F), "( A +o R ) = %s" % F)
        eaF = ckX.st("eleqtrrd", [ckX.st("eqeltrd", [ea, LX(tF, "%s e. %s" % (TT, F))], "( A +o %s ) e. %s" % (EE, F)), aR], "( A +o %s ) e. ( A +o R )" % EE)
        eR = ckX.st("mpbird", [eaF, ckX.st("syl3anc", [eO, rO, aO, p.st("nnaord", [], "( ( %s e. _om /\\ R e. _om /\\ A e. _om ) -> ( %s e. R <-> ( A +o %s ) e. ( A +o R ) ) )" % (EE, EE, EE))],
                                           "( %s e. R <-> ( A +o %s ) e. ( A +o R ) )" % (EE, EE))], "%s e. R" % EE)
        rf = rsp_at(p, ckX, "e", EE, "R", RFTb, LXc(g(RFTR), RFTR), eR)
        DCK = "%s = %s" % (DM(CJ, "( A +o %s )" % EE), KB(CK(EE), Pp, "( A +o %s )" % EE))
        dck = ckX.st("simp2d", [rf], DCK)
        dck2, ph = rw(p, ckX, dck, DCK, ea, "( A +o %s )" % EE, TT)
        assert ph == "%s = %s" % (DMT, KB(CK(EE), Pp, TT))
        TGE = TGr(EE)
        tn = rsp_at(p, ckX, "e", EE, "R", lambda e: "( B ` %s ) = %s" % (e, Ie(TGr(e))), LXc(g(TNM), TNM), eR)
        BE = "( B ` %s )" % EE
        IT = Ie(TGE)
        CKT = "<. 2o , <. %s , %s >. >." % (IT, USp)
        dck3, _ = eq_sub(p, ckX, tn, BE, IT, KB(CK(EE), Pp, TT))
        dkt = ckX.st("eqtrd", [dck2, dck3], "%s = %s" % (DMT, KB(CKT, Pp, TT)))

        def kict_ck(r, rl, rsh, X, Xl):
            """( ckX.H -> ( KIa ( DMT , r , X ) i^i LW ) = AX ( X , TGE ) ) from SH ( r , TT )"""
            m = {"Y": "( ( 1st ` D ) ` %s )" % TGE, "R": r, "X": X, "K": TT}
            Hk, Ck = tinst(KFAPZN_H, m), tinst(KFAPZN_C, m)
            assert Ck == "%s = %s" % (KIa(KB(CKT, Pp, TT), r, X), AXA(X, TGE)), Ck[:300]
            facts = {"s e. %s" % D1: LXc(sD, "s e. %s" % D1), "S = %s" % SGs: LXc(g("S = %s" % SGs), "S = %s" % SGs), "%s e. %s" % (X, D3): Xl, "%s e. %s" % (r, D2): rl,
                     om(Pp): LXc(pO, om(Pp)), "%s e. %s" % (B0, D2): LXc(b0D, "%s e. %s" % (B0, D2)), om(TT): LX(tO, om(TT)), SH(r, TT): rsh}
            kf = kasm.apply(p, ckX, "kfapzn", Hk, Ck, facts)
            k0, _ = eq_sub(p, ckX, dkt, DMT, KB(CKT, Pp, TT), KIa(DMT, r, X))
            return ckX.st("ineq1d", [ckX.st("eqtrd", [k0, kf], "%s = %s" % (KIa(DMT, r, X), AXA(X, TGE)))], "( %s i^i LW ) = %s" % (KIa(DMT, r, X), AX(X, TGE)))
        axV = kict_ck(UNL(PFk(K)), unl_d2(p, ckX, PFk(K), LX(pfF, "%s e. %s" % (PFk(K), D2)), TT), LX(ushP, SH(UNL(PFk(K)), TT)), "V", LXc(vD, "V e. %s" % D3))
        xAX = ckX.st("eleqtrd", [ckX.st("elind", [LX(xiT, "%s e. %s" % (XK(K), KIa(DMT, UNL(PFk(K)), "V"))), LX(xLF, "%s e. LW" % XK(K))], "%s e. ( %s i^i LW )" % (XK(K), KIa(DMT, UNL(PFk(K)), "V"))), axV],
                     "%s e. %s" % (XK(K), AX("V", TGE)))
        cl = rsp_at(p, ckX, "e", EE, "R", lambda e: "( ( A +o %s ) e. X <-> -. %s e. N )" % (e, TGr(e)), LXc(g(CLX), CLX), eR)
        aX = ckX.st("eqeltrd", [ea, tX], "( A +o %s ) e. X" % EE)
        nN = ckX.st("mpbid", [aX, cl], "-. %s e. N" % TGE)
        HJb = lambda e: "( -. %s e. N -> A. y' e. %s ( ( L' ` %s ) ` y' ) e. %s )" % (TGr(e), AX("V", TGr(e)), TGr(e), AX("U", TGr(e)))
        hj = ckX.st("mpd", [nN, rsp_at(p, ckX, "e", EE, "R", HJb, LXc(g(HJF), HJF), eR)], "A. y' e. %s ( ( L' ` %s ) ` y' ) e. %s" % (AX("V", TGE), TGE, AX("U", TGE)))
        lin = rsp_at(p, ckX, "y'", XK(K), AX("V", TGE), lambda y: "( ( L' ` %s ) ` %s ) e. %s" % (TGE, y, AX("U", TGE)), hj, xAX)
        axU = kict_ck(UNL(CVSw(K)), unl_d2(p, ckX, CVSw(K), LX(cvsF, "%s e. %s" % (CVSw(K), D2)), TT), LX(ushC, SH(UNL(CVSw(K)), TT)), "U", LXc(uD, "U e. %s" % D3))
        LV = "( ( L' ` %s ) ` %s )" % (TGE, XK(K))
        gqX = ckX.st("eqtrd", [LX(gqF0, "%s = %s" % (GQK, IF3)), ckX.st("iftrued", [tX], "%s = %s" % (IF3, LV))], "%s = %s" % (GQK, LV))
        e1 = ckX.st("eqtrd", [ckX.st("ineq1d", [ckX.st("fveq1d", [ckX.st("fveq2d", [LX(dmF, "%s = %s" % (DM("E", K), DM(LFr, TT)))], "( KI ` %s ) = ( KI ` %s )" % (DM("E", K), DM(LFr, TT)))],
                                                                 "%s = %s" % (KIa(DM("E", K), CVSw(K), "U"), KIa(DM(LFr, TT), CVSw(K), "U")))], "%s = ( %s i^i LW )" % (RHSf, KIa(DM(LFr, TT), CVSw(K), "U"))),
                              ckX.st("ineq1d", [LX(lvC, "%s = %s" % (KIa(DM(LFr, TT), CVSw(K), "U"), KIa(DMT, UNL(CVSw(K)), "U")))], "( %s i^i LW ) = ( %s i^i LW )" % (KIa(DM(LFr, TT), CVSw(K), "U"), KIa(DMT, UNL(CVSw(K)), "U")))],
                     "%s = ( %s i^i LW )" % (RHSf, KIa(DMT, UNL(CVSw(K)), "U")))
        rhsX = ckX.st("eqtrd", [e1, axU], "%s = %s" % (RHSf, AX("U", TGE)))
        mainX = ckX.st("eleqtrrd", [ckX.st("eqeltrd", [gqX, lin], "%s e. %s" % (GQK, AX("U", TGE))), rhsX], MAIN)
        # a field outside X
        ckY = Ctx(p, (ckF.t, "-. %s e. X" % TT))
        chY = chF + [ckY.H]
        LY = L_([ckF.H, ckY.H])
        LYc = L_(chY)
        ntX = ckY.get("-. %s e. X" % TT)
        gqY = ckY.st("eqtrd", [LY(gqF0, "%s = %s" % (GQK, IF3)), ckY.st("iffalsed", [ntX], "%s = %s" % (IF3, XK(K)))], "%s = %s" % (GQK, XK(K)))
        tFX = ckY.st("eldifd", [LY(tF, "%s e. %s" % (TT, F)), ntX], "%s e. ( %s \\ X )" % (TT, F))
        nm = rsp_at(p, ckY, "c", TT, "( %s \\ X )" % F, lambda cc_: "( ( KNm ` %s ) ` Y ) = 1o" % DM(CJ, cc_), LYc(g(NMS), NMS), tFX)
        cls = rsp_at(p, ckY, "c", TT, F, lambda cc_: "( %s e. KEx /\\ ( ( KCl ` %s ) ` ( %s +o %s ) ) = 1o )" % (DM(CJ, cc_), DM(CJ, cc_), cc_, Pp), LYc(g(CLS), CLS), LY(tF, "%s e. %s" % (TT, F)))
        dK = ckY.st("simpld", [cls], "%s e. KEx" % DMT)
        uP = unl_d2(p, ckY, PFk(K), LY(pfF, "%s e. %s" % (PFk(K), D2)), TT)
        uC = unl_d2(p, ckY, CVSw(K), LY(cvsF, "%s e. %s" % (CVSw(K), D2)), TT)
        yP, yA = LYc(g("Y e. ~P _om"), "Y e. ~P _om"), LYc(g("A. o e. Y ( U ` o ) = ( V ` o )"), "A. o e. Y ( U ` o ) = ( V ` o )")
        sY = LYc(sD, "s e. %s" % D1)
        NM1 = "( ( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o ) /\\ ( s e. %s /\\ %s e. %s ) /\\ ( ( U e. %s /\\ V e. %s ) /\\ A. o e. Y ( U ` o ) = ( V ` o ) ) )" % (
            DMT, DMT, D1, UNL(PFk(K)), D2, D3, D3)
        km = ckY.st("syl3anc", [ckY.st("3jca", [dK, yP, nm], "( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o )" % (DMT, DMT)), ckY.st("jca", [sY, uP], "( s e. %s /\\ %s e. %s )" % (D1, UNL(PFk(K)), D2)),
                                ckY.st("jca", [ckY.st("jca", [LYc(uD, "U e. %s" % D3), LYc(vD, "V e. %s" % D3)], "( U e. %s /\\ V e. %s )" % (D3, D3)), yA],
                                       "( ( U e. %s /\\ V e. %s ) /\\ A. o e. Y ( U ` o ) = ( V ` o ) )" % (D3, D3)),
                                p.st("kinmo", [], "( ( ( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o ) /\\ ( s e. %s /\\ %s e. %s ) /\\ ( ( U e. %s /\\ V e. %s ) /\\ A. o e. Y ( U ` o ) = ( V ` o ) ) ) -> %s = %s )" % (
                                    DMT, DMT, D1, UNL(PFk(K)), D2, D3, D3, KIa(DMT, UNL(PFk(K)), "U"), KIa(DMT, UNL(PFk(K)), "V")))],
                     "%s = %s" % (KIa(DMT, UNL(PFk(K)), "U"), KIa(DMT, UNL(PFk(K)), "V")))
        # the converted fields below TT are the fields themselves
        AGb = lambda o: "( %s ` %s ) = ( %s ` %s )" % (UNL(PFk(K)), o, UNL(CVSw(K)), o)

        def prove_ag(c3):
            ch3 = chY + [c3.H]
            L3 = L_(ch3)
            Ly3 = L_([ckF.H, ckY.H, c3.H])
            o = "j0"
            oT = c3.get("%s e. %s" % (o, TT))
            tO3 = L_([ckF.H, ckY.H, c3.H])(tO, om(TT))
            oO = elnn(c3, o, oT, TT, tO3)
            # UNL at o
            def unl_at(r):
                IFo = "if ( %s e. %s , %s , ( %s +o %s ) )" % (o, TT, o, NFM, o)
                ia = c3.st("iftrued", [oT], "%s = %s" % (IFo, o))
                IFv = "if ( v1 e. %s , v1 , ( %s +o v1 ) )" % (TT, NFM)
                e1_ = c3.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (UNL(r), UNL(r))), p.st("!cong", [], "( v1 = %s -> ( %s ` %s ) = ( %s ` %s ) )" % (o, r, IFv, r, IFo)), oO,
                                        c3.st("a1i", [p.st("fvex", [], "( %s ` %s ) e. _V" % (r, IFo))], "( %s ` %s ) e. _V" % (r, IFo))], "( %s ` %s ) = ( %s ` %s )" % (UNL(r), o, r, IFo))
                return c3.st("eqtrd", [e1_, c3.st("fveq2d", [ia], "( %s ` %s ) = ( %s ` %s )" % (r, IFo, r, o))], "( %s ` %s ) = ( %s ` %s )" % (UNL(r), o, r, o))
            uPo, uCo = unl_at(PFk(K)), unl_at(CVSw(K))
            # o e. K
            tK = c3.st("syl2anc", [tO3, L3(nfm, om(NFM)), p.st("nnaword2", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ ( %s +o %s ) )" % (TT, NFM, TT, NFM, TT))], "%s C_ ( %s +o %s )" % (TT, NFM, TT))
            tK2, _ = rw(p, c3, tK, "%s C_ ( %s +o %s )" % (TT, NFM, TT), Ly3(tk, "( %s +o %s ) = %s" % (NFM, TT, K)), "( %s +o %s )" % (NFM, TT), K)
            oK = c3.st("sseldd", [tK2, oT], "%s e. %s" % (o, K))
            kO3 = Ly3(LF(kO, om(K)), om(K))
            # the converted prefix at o
            cvo = cvat(c3, K, kO3, PFk(K), o, oK)
            wr = rsp_at(p, c3, "x", o, K, lambda x: "( %s ` %s ) = ( %s ` %s )" % (WRw(K), x, CVk, x),
                        c3.st("simp3d", [L_([ck.H, ckN.H, ckF.H, ckY.H, c3.H])(wrk, WSk)], "A. x e. %s ( %s ` x ) = ( %s ` x )" % (K, WRw(K), CVk)), oK)
            s1 = c3.st("fveq1d", [c3.st("eqcomd", [L_([ck.H, ckN.H, ckF.H, ckY.H, c3.H])(wrq, "%s = %s" % (WRw(K), CVSw(K)))], "%s = %s" % (CVSw(K), WRw(K)))], "( %s ` %s ) = ( %s ` %s )" % (CVSw(K), o, WRw(K), o))
            # KSb <. K , suc o >. = NFM +o t' with t' = KSb <. TT , suc o >.
            TP = "( KSb ` <. %s , suc %s >. )" % (TT, o)
            KSP = "( KSb ` <. %s , suc %s >. )" % (K, o)
            so = "suc %s" % o
            soO = c3.st("syl", [oO, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (o, so))], om(so))
            kt = ksbre(c3, TT, tO3, o, oT)
            tpT = c3.st("simpld", [kt], "%s e. %s" % (TP, TT))
            tpO = elnn(c3, TP, tpT, TT, tO3)
            i1 = c3.st("syl2anc", [tO3, oT, p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s +o %s ) = %s )" % (TT, o, TT, so, TP, TT))], "( %s +o %s ) = %s" % (so, TP, TT))
            i2 = c3.st("syl2anc", [kO3, oK, p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s +o %s ) = %s )" % (K, o, K, so, KSP, K))], "( %s +o %s ) = %s" % (so, KSP, K))
            nf3 = L3(nfm, om(NFM))
            NT = "( %s +o %s )" % (NFM, TP)
            ar = Arith(p, c3, {o: oO, NFM: nf3, NF: L3(nfO, om(NF)), Mm: L3(mO, om(Mm)), TP: tpO}).eq("( %s +o %s )" % (so, NT), "( %s +o ( %s +o %s ) )" % (NFM, so, TP))
            x1 = c3.st("eqtrd", [ar, c3.st("oveq2d", [i1], "( %s +o ( %s +o %s ) ) = ( %s +o %s )" % (NFM, so, TP, NFM, TT))], "( %s +o %s ) = ( %s +o %s )" % (so, NT, NFM, TT))
            x2 = c3.st("eqtr4d", [c3.st("eqtrd", [x1, Ly3(tk, "( %s +o %s ) = %s" % (NFM, TT, K))], "( %s +o %s ) = %s" % (so, NT, K)), i2], "( %s +o %s ) = ( %s +o %s )" % (so, NT, so, KSP))
            ntO = c3.st("syl2anc", [nf3, tpO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (NFM, TP, NT))], om(NT))
            ksO = elnn(c3, KSP, c3.st("simpld", [ksbre(c3, K, kO3, o, oK)], "%s e. %s" % (KSP, K)), K, kO3)
            bq = c3.st("mpbid", [x2, c3.st("syl3anc", [soO, ntO, ksO, p.st("nnacan", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( %s +o %s ) = ( %s +o %s ) <-> %s = %s ) )" % (so, NT, KSP, so, NT, so, KSP, NT, KSP))],
                                           "( ( %s +o %s ) = ( %s +o %s ) <-> %s = %s )" % (so, NT, so, KSP, NT, KSP))], "%s = %s" % (NT, KSP))
            # t' is not in X ( C3X )
            C3b = lambda cc_: "A. l e. %s ( %s e. l -> l e. X )" % (F, cc_)
            r1 = p.st("rspcv", [p.st("!cong", [], "( c = %s -> ( A. l e. %s ( c e. l -> l e. X ) <-> %s ) )" % (TP, F, C3b(TP)))], "( %s e. X -> ( %s -> %s ) )" % (TP, C3X, C3b(TP)))
            al1 = c3.st("syl", [L3(g(C3X), C3X), p.st("com12", [r1], "( %s -> ( %s e. X -> %s ) )" % (C3X, TP, C3b(TP)))], "( %s e. X -> %s )" % (TP, C3b(TP)))
            BODl = "( %s e. %s -> %s e. X )" % (TP, TT, TT)
            r2 = p.st("rspcv", [p.st("!cong", [], "( l = %s -> ( ( %s e. l -> l e. X ) <-> %s ) )" % (TT, TP, BODl))], "( %s e. %s -> ( %s -> %s ) )" % (TT, F, C3b(TP), BODl))
            al2 = c3.st("syl", [Ly3(tF, "%s e. %s" % (TT, F)), r2], "( %s -> %s )" % (C3b(TP), BODl))
            x3 = c3.st("syld", [al1, al2], "( %s e. X -> %s )" % (TP, BODl))
            x4 = c3.st("mpid", [x3, tpT], "( %s e. X -> %s e. X )" % (TP, TT))
            ntp = c3.st("mtod", [L_([ckY.H, c3.H])(ntX, "-. %s e. X" % TT), x4], "-. %s e. X" % TP)
            # the conversion of binder KSP keeps the value
            YV = "( %s ` %s )" % (PFk(K), o)
            yL = c3.st("syl", [L_([ck.H, ckN.H, ckF.H, ckY.H, c3.H])(pfK, "%s e. %s" % (PFk(K), D2)), p.st("kfvlw", [], "( %s e. %s -> %s e. LW )" % (PFk(K), D2, YV))], "%s e. LW" % YV)
            nl3 = L3(nlO, om(NLr))
            ksK = c3.st("simpld", [ksbre(c3, K, kO3, o, oK)], "%s e. %s" % (KSP, K))
            ksN = c3.st("mpd", [c3.st("jca", [ksK, L_([ck.H, ckN.H, ckF.H, ckY.H, c3.H])(kNS, "%s e. %s" % (K, NLr))], "( %s e. %s /\\ %s e. %s )" % (KSP, K, K, NLr)),
                                c3.st("syl", [c3.st("syl", [nl3, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NLr, NLr))], "Ord %s" % NLr),
                                              p.st("ordtr1", [], "( Ord %s -> ( ( %s e. %s /\\ %s e. %s ) -> %s e. %s ) )" % (NLr, KSP, K, K, NLr, KSP, NLr))],
                                      "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (KSP, K, K, NLr, KSP, NLr))], "%s e. %s" % (KSP, NLr))
            cvsP = c3.st("simp3d", [ksat(c3, ch3, KSP, ksN)], "%s e. %s" % (CVSw(KSP), D2))
            gwk = gw_at(c3, KSP, ksO, YV, yL)
            ffk = ff_at(c3, ch3, KSP, ksN, CVSw(KSP), cvsP, YV, yL)
            # KSP is past the motives and minor premises
            nnon_ = lambda x, xl: c3.st("syl", [xl, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (x, x))], "%s e. On" % x)
            mN = c3.st("syl2anc", [nf3, tpO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NFM, TP, NFM, NT))], "%s C_ %s" % (NFM, NT))
            mK = c3.st("sseqtrd", [mN, bq], "%s C_ %s" % (NFM, KSP))
            nkm = c3.st("mpbid", [mK, c3.st("syl2anc", [nnon_(NFM, nf3), nnon_(KSP, ksO), p.st("ontri1", [], "( ( %s e. On /\\ %s e. On ) -> ( %s C_ %s <-> -. %s e. %s ) )" % (NFM, KSP, NFM, KSP, KSP, NFM))],
                                         "( %s C_ %s <-> -. %s e. %s )" % (NFM, KSP, KSP, NFM))], "-. %s e. %s" % (KSP, NFM))
            fK = c3.st("sstrd", [L3(nfN, "%s C_ %s" % (NF, NFM)), mK], "%s C_ %s" % (NF, KSP))
            nkf = c3.st("mpbid", [fK, c3.st("syl2anc", [nnon_(NF, L3(nfO, om(NF))), nnon_(KSP, ksO), p.st("ontri1", [], "( ( %s e. On /\\ %s e. On ) -> ( %s C_ %s <-> -. %s e. %s ) )" % (NF, KSP, NF, KSP, KSP, NF))],
                                         "( %s C_ %s <-> -. %s e. %s )" % (NF, KSP, KSP, NF))], "-. %s e. %s" % (KSP, NF))
            # FTr ( KSP ) = t'
            fa = c3.st("syl2anc", [nf3, tpO, p.st("ksbadd", [], "( ( %s e. _om /\\ %s e. _om ) -> ( KSb ` <. %s , %s >. ) = %s )" % (NFM, TP, NT, NFM, TP))], "( KSb ` <. %s , %s >. ) = %s" % (NT, NFM, TP))
            ftq = c3.st("eqtr3d", [c3.st("fveq2d", [c3.st("opeq1d", [bq], "<. %s , %s >. = <. %s , %s >." % (NT, NFM, KSP, NFM))], "( KSb ` <. %s , %s >. ) = %s" % (NT, NFM, FTr(KSP))), fa], "%s = %s" % (FTr(KSP), TP))
            nfx, _ = rw(p, c3, ntp, "-. %s e. X" % TP, c3.st("eqcomd", [ftq], "%s = %s" % (TP, FTr(KSP))), TP, FTr(KSP))
            GQP = GRq("w0", KSP, CVSw(KSP), YV)
            IFP = "if ( %s e. %s , %s , %s )" % (KSP, NFM, NCr("w0", KSP, CVSw(KSP), YV), FCV(KSP, YV))
            gqp = chain(c3, GQP, [(c3.st("iffalsed", [nkf], "%s = %s" % (GQP, IFP)), IFP), (c3.st("iffalsed", [nkm], "%s = %s" % (IFP, FCV(KSP, YV))), FCV(KSP, YV)),
                                  (c3.st("iffalsed", [nfx], "%s = %s" % (FCV(KSP, YV), YV)), YV)])
            glk = gvl_eq(c3, KSP, CVSw(KSP), YV, c3.st("eqeltrd", [gqp, yL], "%s e. LW" % GQP))
            CVSo = "( %s ` %s )" % (CVSw(K), o)
            lhs = chain(c3, CVSo, [(s1, "( %s ` %s )" % (WRw(K), o)), (wr, "( %s ` %s )" % (CVk, o)), (cvo, "( ( %s ` %s ) ` %s )" % (Gw, KSP, YV)),
                                   (gwk, FV(KSP, CVSw(KSP), YV)), (ffk, GRL("w0", KSP, CVSw(KSP), YV)), (glk, GQP), (gqp, YV)])
            return c3.st("eqtr4d", [uPo, c3.st("eqtrd", [uCo, lhs], "( %s ` %s ) = %s" % (UNL(CVSw(K)), o, YV))], AGb(o))
        ag = ral_intro(p, ckY, "o", "j0", TT, AGb, prove_ag)

        def prove_agf(c3):
            ch3 = chY + [c3.H]
            L3 = L_(ch3)
            o = "j0"
            oO = c3.get("%s e. _om" % o)
            ca = Ctx(p, (c3.t, "%s e. %s" % (o, TT)))
            ina = rsp_at(p, ca, "o", o, TT, AGb, up(p, ag, "A. o e. %s %s" % (TT, AGb("o")), [ckY.H, c3.H, ca.H]), ca.get("%s e. %s" % (o, TT)))
            cb = Ctx(p, (c3.t, "-. %s e. %s" % (o, TT)))
            Lb = lambda lab, st: up(p, lab, st, [c3.H, cb.H])
            Lfb = lambda lab, st: up(p, lab, st, [ckF.H, ckY.H, c3.H, cb.H])
            nT = cb.get("-. %s e. %s" % (o, TT))
            W = "( KSb ` <. %s , %s >. )" % (o, TT)
            tOb = Lfb(tO, om(TT))
            wg = cb.st("syl3anc", [tOb, Lb(oO, om(o)), nT, p.st("ksbge", [], "( ( %s e. _om /\\ %s e. _om /\\ -. %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (TT, o, o, TT, W, TT, W, o))],
                       "( %s e. _om /\\ ( %s +o %s ) = %s )" % (W, TT, W, o))
            wO, wq = cb.st("simpld", [wg], om(W)), cb.st("simprd", [wg], "( %s +o %s ) = %s" % (TT, W, o))
            tkb, nfb = Lfb(tk, "( %s +o %s ) = %s" % (NFM, TT, K)), up(p, L3(nfm, om(NFM)), om(NFM), [c3.H, cb.H])
            fP = unl_far(cb, PFk(K), Lfb(LF(shP, SH(PFk(K), K)), SH(PFk(K), K)), TT, K, tOb, tkb, nfb, o, Lb(oO, om(o)), nT, W, wO, wq)
            fC = unl_far(cb, CVSw(K), Lfb(LF(shC, SH(CVSw(K), K)), SH(CVSw(K), K)), TT, K, tOb, tkb, nfb, o, Lb(oO, om(o)), nT, W, wO, wq)
            inb = cb.st("eqtr4d", [fP, fC], AGb(o))
            return p.st("pm2.61dan", [ina, inb], "( %s -> %s )" % (c3.H, AGb(o)))
        agf = ral_intro(p, ckY, "o", "j0", "_om", AGb, prove_agf)
        fnU = lambda r, rl: ckY.st("syl", [ckY.st("syl", [rl, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (r, D2, r))], "%s : _om --> LW" % r),
                                           p.st("ffn", [], "( %s : _om --> LW -> %s Fn _om )" % (r, r))], "%s Fn _om" % r)
        UP, UC = UNL(PFk(K)), UNL(CVSw(K))
        eqf = ckY.st("mpbird", [agf, ckY.st("syl2anc", [fnU(UP, uP), fnU(UC, uC), p.st("eqfnfv", [], "( ( %s Fn _om /\\ %s Fn _om ) -> ( %s = %s <-> A. o e. _om %s ) )" % (UP, UC, UP, UC, AGb("o")))],
                                                 "( %s = %s <-> A. o e. _om %s )" % (UP, UC, AGb("o")))], "%s = %s" % (UP, UC))
        kc, _ = eq_sub(p, ckY, eqf, UP, UC, KIa(DMT, UP, "U"))
        dmFY = LY(dmF, "%s = %s" % (DM("E", K), DM(LFr, TT)))
        kE = ckY.st("fveq1d", [ckY.st("fveq2d", [dmFY], "( KI ` %s ) = ( KI ` %s )" % (DM("E", K), DM(LFr, TT)))], "%s = %s" % (KIa(DM("E", K), CVSw(K), "U"), KIa(DM(LFr, TT), CVSw(K), "U")))
        teq = chain(ckY, KIa(DMT, UNL(PFk(K)), "V"), [(ckY.st("eqcomd", [km], "%s = %s" % (KIa(DMT, UNL(PFk(K)), "V"), KIa(DMT, UNL(PFk(K)), "U"))), KIa(DMT, UNL(PFk(K)), "U")),
                                                      (kc, KIa(DMT, UNL(CVSw(K)), "U")),
                                                      (ckY.st("eqcomd", [LY(lvC, "%s = %s" % (KIa(DM(LFr, TT), CVSw(K), "U"), KIa(DMT, UNL(CVSw(K)), "U")))], "%s = %s" % (KIa(DMT, UNL(CVSw(K)), "U"), KIa(DM(LFr, TT), CVSw(K), "U"))),
                                                       KIa(DM(LFr, TT), CVSw(K), "U")),
                                                      (ckY.st("eqcomd", [kE], "%s = %s" % (KIa(DM(LFr, TT), CVSw(K), "U"), KIa(DM("E", K), CVSw(K), "U"))), KIa(DM("E", K), CVSw(K), "U"))])
        xU = ckY.st("eleqtrd", [LY(xiT, "%s e. %s" % (XK(K), KIa(DMT, UNL(PFk(K)), "V"))), teq], "%s e. %s" % (XK(K), KIa(DM("E", K), CVSw(K), "U")))
        mainY = ckY.st("eqeltrd", [gqY, ckY.st("elind", [xU, LY(xLF, "%s e. LW" % XK(K))], "%s e. ( %s i^i LW )" % (XK(K), KIa(DM("E", K), CVSw(K), "U")))], MAIN)
        mainF = p.st("pm2.61dan", [mainX, mainY], "( %s -> %s )" % (ckF.H, MAIN))
        mainN = p.st("pm2.61dan", [mainC, mainF], "( %s -> %s )" % (ckN.H, MAIN))
        mainL = p.st("pm2.61dan", [mainA, mainN], "( %s -> %s )" % (ck.H, MAIN))
        # the converted value
        GK = "( ( %s ` %s ) ` %s )" % (Gw, K, XK(K))
        gk1 = gw_at(ck, K, kO, XK(K), xL)
        gk2 = ff_at(ck, chk, K, kNS, CVSw(K), cvsD, XK(K), xL)
        gl = gvl_eq(ck, K, CVSw(K), XK(K), ck.st("elin2d", [mainL], "%s e. LW" % GQK))
        R1 = "%s e. ( %s i^i LW )" % (GK, KIa(DM("E", K), CVSw(K), "U"))
        r1 = ck.st("eqeltrd", [ck.st("3eqtrd", [gk1, gk2, gl], "%s = %s" % (GK, GQK)), mainL], R1)
        r2, ph = rw(p, ck, r1, R1, ck.st("eqcomd", [wrq], "%s = %s" % (CVSw(K), WRw(K))), CVSw(K), WRw(K))
        assert ph == RES(K)
        return p.st("ex", [r2], "( %s -> ( %s -> %s ) )" % (c2.H, CVD(K), RES(K)))

    HYb = lambda k: "( %s -> %s )" % (CVD(k), RES(k))
    hy = ral_intro(p, c, "k", K, NLr, HYb, prove_hyp)
    HYs = "A. k e. %s %s" % (NLr, HYb("k"))
    mx = {"S": "s", "L": "s", "R": B0, "Q": B0, "T": "U", "U": "V", "E": "E", "F": "E", "N": NLr, "Z": "w0", "G": Gw}
    Hx, Cx = tinst(KXTCNVR_H, mx), tinst(KXTCNVR_C, mx)
    assert Hx[2][1] == HYs, (Hx[2][1][:300], HYs[:300])
    assert Cx == KRCNV_C, Cx[:300]
    kasm.apply(p, c, "kxtcnvr", Hx, Cx, {HYs: hy, "s e. %s" % D1: sD, "%s e. %s" % (B0, D2): b0D, "U e. %s" % D3: uD, "V e. %s" % D3: vD, "E e. KEx": eK,
                                         om(NLr): nlO, KPS("E", NLr): kpE})
    p.done()


if __name__ == "__main__":
    gen_krcnvwp()
    open("k106g.msrc", "w").write("\n".join(kh.L) + "\n")
