#!/usr/bin/env python3
"""Step 4d (k74, first part): the typing of a restored recursor ( krecty ).
The recursor type ` RT = ( D KMrt E ) ` of a block with no parameters and
no indices ( kmrtz ) is evaluated at the constant values ` V ` (the
restored model with the auxiliary names at their templates' values,
krstsem) and at the auxiliary model ` U ` , whose recursor value ` G ` lies
in it.  The minor premise types are an arbitrary class function ` W `
here (kmrtz gives ` MNRF ` ).  A valuation of ` RT ` 's binders at ` V ` is
converted binder by binder ( ` FF ` ): motives by ` KTo ` ( krcvm ), the
major premise of an auxiliary former by ` L ` (the inverse of ` KTo ` ,
hypothesis HJ), the minor premise of constructor ` j ` by ` Y' ` at ` j ` and
the converted earlier values (hypothesis HN, given by krcvn2 when the base
holds the converted motives); ` kcvseq ` gives the converted prefixes,
` kxtcnvr ` the converted valuations, and the codomain, the motive of ` E `
at the major premise, takes the same values ( krcvmb ).  So ` kcuconv `
gives the restored recursor's value, ` KCu ` of ` G ` at the converted
valuations, in ` RT ` at ` V ` .  Writes k74a.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from karith import Arith
from k13b import KPS, up, trep, rw, eq_sub
from k13c import rsp_at, ral_intro
from k16a import BD, DM
from k63a import D1, D2, D3, CV
from k64a import KTO
from k64b import RB, KXTCNVR_H, KXTCNVR_C
from k71a import KCUCONV_H, KCUCONV_C
from k72a import RT, NFM, NS, ICz, MOTz, BODz, HDz, Z1, Z2, Z4, Z5, KLO
from k72b import KCVSEQ_H, KCVSEQ_C
from k72c import MCV, AX, HM1, HM2, SGs, KRCVM_H, KRCVM_C, KRCVMB_H, KRCVMB_C
from k41h import NF, Mm, Ie, MOFF, USp
from k43e import INM
del kh.L[:]

B0 = "( _om X. { (/) } )"
KIa = lambda e, r, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, r, X)
XTr = lambda r, X: "( ( KXt ` %s ) ` <. %s , <. s , <. %s , %s >. >. >. )" % (RT, NS, r, X)
JCV = lambda y: "if ( E e. N , %s , ( L ` %s ) )" % (y, y)
PFq = lambda q, b: "( v e. _om |-> ( %s ` ( ( KSb ` <. %s , %s >. ) +o v ) ) )" % (q, NS, b)
MNj = lambda j: "( W ` %s )" % j
Z3w = "A. j e. %s %s = %s" % (Mm, DM(RT, "( %s +o j )" % NF), MNj("j"))
NCq = lambda q, b, a, y: "( Y' ` <. ( KSb ` <. %s , %s >. ) , <. %s , <. %s , %s >. >. >. )" % (b, NF, a, PFq(q, b), y)
GVq = lambda q, b, a, y: "if ( %s e. %s , %s , if ( %s = %s , %s , %s ) )" % (b, NF, MCV(b, y), b, NFM, JCV(y), NCq(q, b, a, y))
GVL = lambda q, b, a, y: "if ( %s e. LW , %s , (/) )" % (GVq(q, b, a, y), GVq(q, b, a, y))
FFq = lambda q: "( d0 e. _om |-> ( d1 e. %s , z0 e. LW |-> %s ) )" % (D2, GVL(q, "d0", "d1", "z0"))
STEPq = lambda q: "( t0 e. _om , e0 e. _V |-> ( e0 KCons ( ( %s ` t0 ) ` <. e0 , ( %s ` ( KSb ` <. %s , suc t0 >. ) ) >. ) ) )" % (FFq(q), q, NS)
CVSq = lambda q, k: "( seqom ( %s , %s ) ` %s )" % (STEPq(q), B0, k)
Gq = lambda q: "( l0 e. _om |-> ( y0 e. LW |-> ( ( %s ` l0 ) ` <. %s , y0 >. ) ) )" % (FFq(q), CVSq(q, "l0"))
CVq = lambda q, K, z: trep(CV(K, z), "G", Gq(q))
CT = "( r1 e. %s |-> %s )" % (D2, RB(CVq("r1", NS, "r1"), NS, B0))
BRj = lambda j, a, b: "A. t e. %s ( %s ` ( %s +o %s ) ) = %s" % (NF, a, j, MOFF("t"), MCV("t", "( %s ` ( %s +o %s ) )" % (b, j, MOFF("t"))))
HN = "A. j e. %s A. a e. %s A. b e. %s ( %s -> A. y e. %s ( Y' ` <. j , <. a , <. b , y >. >. >. ) e. ( %s i^i LW ) )" % (Mm, D2, D2, BRj("j", "a", "b"), KIa(MNj("j"), "b", "V"), KIa(MNj("j"), "a", "U"))
HJ = "( -. E e. N -> A. y' e. %s ( ( L ` y' ) e. %s /\\ %s = y' ) )" % (AX("V", "E"), AX("U", "E"), KTO("( L ` y' )"))
HMb = lambda t: "( %s /\\ %s )" % (HM1(t), HM2(t))
HMT = "A. t e. %s %s" % (NF, HMb("t"))
KRECTY_H = ((("s e. %s" % D1, "S = %s" % SGs, "U e. %s" % D3), ("V e. %s" % D3, "G e. %s" % KIa(RT, B0, "U"), "%s e. _om" % NF), ("%s e. _om" % Mm, "E e. %s" % NF, INM)),
            (Z1, (Z2, Z3w), (Z4, Z5)), (HMT, HJ, HN))
BODYr = "( v0 e. %s |-> if ( ( KAw ` <. G , <. %s , ( %s ` v0 ) >. >. ) e. LW , ( KAw ` <. G , <. %s , ( %s ` v0 ) >. >. ) , (/) ) )" % (D2, NS, CT, NS, CT)
KCUR = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , V >. >. >. >. )" % (RT, NS, BODYr, B0)
KRECTY_C = "%s e. %s" % (KCUR, KIa(RT, B0, "V"))


def gen_krecty():
    p = P("krecty", "The restored recursor's value, ` KCu ` of the auxiliary recursor's value ` G ` at the converted valuations, lies in the recursor type at the restored constant values ` V ` .")
    c = Ctx(p, KRECTY_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    L_ = lambda ch: (lambda lab, st: up(p, lab, st, ch))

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

    sD, uD, vD, nfO, mO, eN = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3), g(om(NF)), g(om(Mm)), g("E e. %s" % NF)
    z1 = g(Z1)
    rK = c.st("simpld", [z1], "%s e. KEx" % RT)
    kpR = c.st("simprd", [z1], KPS(RT, NS))
    KPSo = "A. o e. %s ( 1st ` ( ( KBd ` %s ) ` o ) ) = 5o" % (NS, RT)
    kpo = c.st("sylib", [kpR, p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` o ) ) = 5o ) )" % (RT, RT))], "( %s <-> %s )" % (KPS(RT, NS), KPSo))], KPSo)
    b0D = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (B0, D2))], "%s e. %s" % (B0, D2))
    nfm = c.st("syl2anc", [nfO, mO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (NF, Mm, NFM))], om(NFM))
    nsO = c.st("syl", [nfm, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (NFM, NS))], om(NS))
    nfN = c.st("syl2anc", [nfO, mO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (NF, Mm, NF, NFM))], "%s C_ %s" % (NF, NFM))
    nfS = c.st("sstrd", [nfN, c.st("a1i", [p.st("sssucid", [], "%s C_ %s" % (NFM, NS))], "%s C_ %s" % (NFM, NS))], "%s C_ %s" % (NF, NS))
    eNS = c.st("sseldd", [nfS, eN], "E e. %s" % NS)
    eO = elnn(c, "E", eN, NF, nfO)
    nfmNS = c.st("syl", [nfm, p.st("sucidg", [], "( %s e. _om -> %s e. %s )" % (NFM, NFM, NS))], "%s e. %s" % (NFM, NS))
    usV = p.st("elexi", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. _V" % USp)

    # the source valuation
    cw = Ctx(p, (c.t, "w0 e. %s" % XTr(B0, "V")))
    chw = [c.H, cw.H]
    Lw = L_(chw)
    wX = cw.get("w0 e. %s" % XTr(B0, "V"))
    FFw, Gw = FFq("w0"), Gq("w0")
    CVSw = lambda k: CVSq("w0", k)
    PFk = lambda k: PFq("w0", k)
    XK = lambda k: "( w0 ` ( KSb ` <. %s , suc %s >. ) )" % (NS, k)
    WRw = lambda k: RB(CVq("w0", k, PFk(k)), k, B0)
    CVD = lambda k: "%s e. %s" % (CVq("w0", k, PFk(k)), D2)
    RES = lambda k: "( ( %s ` %s ) ` %s ) e. ( %s i^i LW )" % (Gw, k, XK(k), KIa(DM(RT, k), WRw(k), "U"))
    FV = lambda b, a, y: "( ( %s ` %s ) ` <. %s , %s >. )" % (FFw, b, a, y)
    XQ = lambda X: "A. q e. %s ( q e. %s /\\ A. w e. _om ( q ` ( %s +o w ) ) = ( %s ` w ) )" % (XTr(B0, X), D2, NS, B0)

    def xq(cc, ch, X, Xl):
        """( cc.H -> XQ ( X ) ): the valuations at X have the shape of kxtsh"""
        L = L_(ch)
        XQe = lambda e, r: "A. q e. ( ( KXt ` %s ) ` <. %s , <. s , <. %s , %s >. >. >. ) ( q e. %s /\\ A. w e. _om ( q ` ( %s +o w ) ) = ( %s ` w ) )" % (e, NS, r, X, D2, NS, r)
        XR = lambda e: "A. r e. %s ( %s -> %s )" % (D2, KPS(e, NS), XQe(e, "r"))
        k1 = cc.st("mpd", [cc.st("jca", [L(sD, "s e. %s" % D1), Xl], "( s e. %s /\\ %s e. %s )" % (D1, X, D3)),
                           cc.st("syl", [L(nsO, om(NS)), p.st("kxtsh", [], "( %s e. _om -> ( ( s e. %s /\\ %s e. %s ) -> A. e e. KEx %s ) )" % (NS, D1, X, D3, XR("e")))],
                                 "( ( s e. %s /\\ %s e. %s ) -> A. e e. KEx %s )" % (D1, X, D3, XR("e")))], "A. e e. KEx %s" % XR("e"))
        k2 = rsp_at(p, cc, "e", RT, "KEx", XR, k1, L(rK, "%s e. KEx" % RT))
        k3 = rsp_at(p, cc, "r", B0, D2, lambda r: "( %s -> %s )" % (KPS(RT, NS), XQe(RT, r)), k2, L(b0D, "%s e. %s" % (B0, D2)))
        return cc.st("mpd", [L(kpR, KPS(RT, NS)), k3], XQ(X))

    SHq = lambda q: "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w ) )" % (q, D2, q, NS, B0)
    sh = rsp_at(p, cw, "q", "w0", XTr(B0, "V"), SHq, xq(cw, chw, "V", Lw(vD, "V e. %s" % D3)), wX)
    WSH = "A. w e. _om ( w0 ` ( %s +o w ) ) = ( %s ` w )" % (NS, B0)
    wD = cw.st("simpld", [sh], "w0 e. %s" % D2)
    wsh = cw.st("simprd", [sh], WSH)
    wf = cw.st("syl", [wD, p.st("elmapi", [], "( w0 e. %s -> w0 : _om --> LW )" % D2)], "w0 : _om --> LW")

    def xval(cc, ch, K, Kl):
        """( XK ( K ) e. LW , XK ( K ) e. KI ( DM ( RT , K ) ) at the prefix ) for K e. NS"""
        L, Lv = L_(ch), L_(ch[1:])
        nsl = L(nsO, om(NS))
        kr = ksbre(cc, NS, nsl, K, Kl)
        sO = elnn(cc, "( KSb ` <. %s , suc %s >. )" % (NS, K), cc.st("simpld", [kr], "( KSb ` <. %s , suc %s >. ) e. %s" % (NS, K, NS)), NS, nsl)
        xL = cc.st("ffvelcdmd", [Lv(wf, "w0 : _om --> LW"), sO], "%s e. LW" % XK(K))
        V3 = "( s e. %s /\\ %s e. %s /\\ V e. %s )" % (D1, B0, D2, D3)
        E3 = "( %s e. KEx /\\ %s e. _om /\\ %s )" % (RT, NS, KPSo)
        XI = "%s e. %s" % (XK(K), KIa(DM(RT, K), PFk(K), "V"))
        FLD = "( ( %s /\\ %s /\\ ( w0 e. %s /\\ %s e. %s ) ) -> %s )" % (V3, E3, XTr(B0, "V"), K, NS, XI)
        xi = cc.st("syl3anc", [cc.st("3jca", [L(sD, "s e. %s" % D1), L(b0D, "%s e. %s" % (B0, D2)), L(vD, "V e. %s" % D3)], V3),
                               cc.st("3jca", [L(rK, "%s e. KEx" % RT), nsl, L(kpo, KPSo)], E3),
                               cc.st("jca", [cc.get("w0 e. %s" % XTr(B0, "V")), Kl], "( w0 e. %s /\\ %s e. %s )" % (XTr(B0, "V"), K, NS)), p.st("kxtfld", [], FLD)], XI)
        return xL, xi

    def pfat(cc, ch, K, Kl):
        """( cc.H -> PFk ( K ) e. D2 ) for K e. NS"""
        L, Lv = L_(ch), L_(ch[1:])
        st = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w ) )" % (PFk(K), D2, PFk(K), K, B0)
        r = cc.st("syl22anc", [Lv(wD, "w0 e. %s" % D2), L(nsO, om(NS)), Kl, Lv(wsh, WSH),
                               p.st("kpfsh", [], "( ( ( w0 e. %s /\\ %s e. _om ) /\\ ( %s e. %s /\\ %s ) ) -> %s )" % (D2, NS, K, NS, WSH, st))], st)
        return cc.st("simpld", [r], "%s e. %s" % (PFk(K), D2))

    def gvl_lw(cc, b, a, y):
        G_ = GVq("w0", b, a, y)
        return cc.st("ifclda", [p.st("simpr", [], "( ( %s /\\ %s e. LW ) -> %s e. LW )" % (cc.H, G_, G_)),
                                p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( ( %s /\\ -. %s e. LW ) -> (/) e. LW )" % (cc.H, G_))], "%s e. LW" % GVL("w0", b, a, y))

    def gvl_eq(cc, b, a, y, gl):
        return cc.st("iftrued", [gl], "%s = %s" % (GVL("w0", b, a, y), GVq("w0", b, a, y)))

    # the values of FF
    MP = lambda b: "( d1 e. %s , z0 e. LW |-> %s )" % (D2, GVL("w0", b, "d1", "z0"))
    cf = Ctx(p, (cw.t, ("i1 e. %s" % NS, "j1 e. %s" % D2, "u1 e. LW")))
    i1N, j1D, u1L = cf.get("i1 e. %s" % NS), cf.get("j1 e. %s" % D2), cf.get("u1 e. LW")
    i1O = elnn(cf, "i1", i1N, NS, up(p, nsO, om(NS), [c.H, cw.H, cf.H]))
    f1 = cf.st("syl", [i1O, p.st("fvmpt", [p.st("!cong", [], "( d0 = i1 -> ( d1 e. %s , z0 e. LW |-> %s ) = %s )" % (D2, GVL("w0", "d0", "d1", "z0"), MP("i1"))),
                                           p.st("eqid", [], "%s = %s" % (FFw, FFw)),
                                           p.st("mpoex", [p.st("ovex", [], "%s e. _V" % D2), p.st("lwex", [], "LW e. _V")], "%s e. _V" % MP("i1"))],
                                 "( i1 e. _om -> ( %s ` i1 ) = %s )" % (FFw, MP("i1")))], "( %s ` i1 ) = %s" % (FFw, MP("i1")))
    GI = GVL("w0", "i1", "j1", "u1")
    giL = gvl_lw(cf, "i1", "j1", "u1")
    f2 = cf.st("syl3anc", [j1D, u1L, giL,
                           p.st("ovmpog", [p.st("!cong", [], "( d1 = j1 -> %s = %s )" % (GVL("w0", "i1", "d1", "z0"), GVL("w0", "i1", "j1", "z0"))),
                                           p.st("!cong", [], "( z0 = u1 -> %s = %s )" % (GVL("w0", "i1", "j1", "z0"), GI)),
                                           p.st("eqid", [], "%s = %s" % (MP("i1"), MP("i1")))],
                                 "( ( j1 e. %s /\\ u1 e. LW /\\ %s e. LW ) -> ( j1 %s u1 ) = %s )" % (D2, GI, MP("i1"), GI))], "( j1 %s u1 ) = %s" % (MP("i1"), GI))
    DOV = "( %s ` <. j1 , u1 >. ) = ( j1 %s u1 )" % (MP("i1"), MP("i1"))
    f3 = cf.st("3eqtrd", [cf.st("fveq1d", [f1], "%s = ( %s ` <. j1 , u1 >. )" % (FV("i1", "j1", "u1"), MP("i1"))),
                          cf.st("a1i", [p.st("eqcomi", [p.st("df-ov", [], "( j1 %s u1 ) = ( %s ` <. j1 , u1 >. )" % (MP("i1"), MP("i1")))], DOV)], DOV), f2],
               "%s = %s" % (FV("i1", "j1", "u1"), GI))
    FFEb = lambda b, a, y: "%s = %s" % (FV(b, a, y), GVL("w0", b, a, y))
    FFE = "A. i1 e. %s A. j1 e. %s A. u1 e. LW %s" % (NS, D2, FFEb("i1", "j1", "u1"))
    ffe = p.st("ralrimivvva", [f3], "( %s -> %s )" % (cw.H, FFE))
    HLs = "A. i1 e. %s A. j1 e. %s A. u1 e. LW %s e. LW" % (NS, D2, FV("i1", "j1", "u1"))
    hl = p.st("ralrimivvva", [cf.st("eqeltrd", [f3, giL], "%s e. LW" % FV("i1", "j1", "u1"))], "( %s -> %s )" % (cw.H, HLs))

    def ff_at(cc, ch, b, bl, a, al, y, yl):
        """( cc.H -> FV ( b , a , y ) = GVL ( w0 , b , a , y ) ) from b e. NS , a e. D2 , y e. LW"""
        Lv = L_(ch[1:])
        f_1 = rsp_at(p, cc, "i1", b, NS, lambda i: "A. j1 e. %s A. u1 e. LW %s" % (D2, FFEb(i, "j1", "u1")), Lv(ffe, FFE), bl)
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
        """( cc.H -> ( CVq ( w0 , K , z ) ` o ) = ( ( Gw ` KSb <. K , suc o >. ) ` ( z ` o ) ) ) for o e. K"""
        oO = elnn(cc, o, ol, K, Kl)
        T1 = "( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) )" % (Gw, K, o, z, o)
        IFo = "if ( %s e. %s , %s , ( %s ` %s ) )" % (o, K, T1, z, o)
        IFi = "if ( i e. %s , ( ( %s ` ( KSb ` <. %s , suc i >. ) ) ` ( %s ` i ) ) , ( %s ` i ) )" % (K, Gw, K, z, z)
        CVv = CVq("w0", K, z)
        ifV = cc.st("ifcld", [cc.st("a1i", [p.st("fvex", [], "%s e. _V" % T1)], "%s e. _V" % T1), cc.st("a1i", [p.st("fvex", [], "( %s ` %s ) e. _V" % (z, o))], "( %s ` %s ) e. _V" % (z, o))], "%s e. _V" % IFo)
        e1 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (CVv, CVv)), p.st("!cong", [], "( i = %s -> %s = %s )" % (o, IFi, IFo)), oO, ifV], "( %s ` %s ) = %s" % (CVv, o, IFo))
        return cc.st("eqtrd", [e1, cc.st("iftrued", [ol], "%s = %s" % (IFo, T1))], "( %s ` %s ) = %s" % (CVv, o, T1))

    def rbat(cc, Vv, n, r, o, ol, oO):
        """( cc.H -> ( RB ( Vv , n , r ) ` o ) = ( Vv ` o ) ) for o e. n"""
        IFr = "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (o, n, Vv, o, r, o, n)
        IFu = "if ( u e. %s , ( %s ` u ) , ( %s ` ( KSb ` <. u , %s >. ) ) )" % (n, Vv, r, n)
        RBv = RB(Vv, n, r)
        A1, A2 = "( %s ` %s )" % (Vv, o), "( %s ` ( KSb ` <. %s , %s >. ) )" % (r, o, n)
        ifV = cc.st("ifcld", [cc.st("a1i", [p.st("fvex", [], "%s e. _V" % A1)], "%s e. _V" % A1), cc.st("a1i", [p.st("fvex", [], "%s e. _V" % A2)], "%s e. _V" % A2)], "%s e. _V" % IFr)
        e1 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (RBv, RBv)), p.st("!cong", [], "( u = %s -> %s = %s )" % (o, IFu, IFr)), oO, ifV], "( %s ` %s ) = %s" % (RBv, o, IFr))
        return cc.st("eqtrd", [e1, cc.st("iftrued", [ol], "%s = %s" % (IFr, A1))], "( %s ` %s ) = %s" % (RBv, o, A1))

    def kict_ax(cc, ch, r, rl, X, Xl):
        """( cc.H -> ( KIa ( ICz E , r , X ) i^i LW ) = AX ( X , E ) )"""
        L = L_(ch)
        V3 = "( s e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, r, D2, X, D3)
        v3 = cc.st("3jca", [L(sD, "s e. %s" % D1), rl, Xl], V3)
        IC = ICz("E")
        R2 = "( ( %s ` %s ) ` %s )" % (X, Ie("E"), SGs)
        R3 = "( ( %s ` %s ) ` S )" % (X, Ie("E"))
        k2 = cc.st("syl", [v3, p.st("kict", [p.st("fvex", [], "%s e. _V" % Ie("E")), usV], "( %s -> %s = %s )" % (V3, KIa(IC, r, X), R2))], "%s = %s" % (KIa(IC, r, X), R2))
        k3 = cc.st("fveq2d", [cc.st("eqcomd", [cc.get("S = %s" % SGs)], "%s = S" % SGs)], "%s = %s" % (R2, R3))
        return cc.st("ineq1d", [cc.st("eqtrd", [k2, k3], "%s = %s" % (KIa(IC, r, X), R3))], "( %s i^i LW ) = %s" % (KIa(IC, r, X), AX(X, "E")))

    HJb = lambda z: "( ( L ` %s ) e. %s /\\ %s = %s )" % (z, AX("U", "E"), KTO("( L ` %s )" % z), z)

    def jcv_ax(cc, ch, y, yl):
        """from ( cc.H -> y e. AX ( V , E ) ) get ( cc.H -> JCV ( y ) e. AX ( U , E ) )"""
        L = L_(ch)
        YV = "%s e. %s" % (y, AX("V", "E"))
        hmE = rsp_at(p, cc, "t", "E", NF, HMb, cc.get(HMT), L(eN, "E e. %s" % NF))
        ce = Ctx(p, (cc.t, "E e. N"))
        Le = L_([cc.H, ce.H])
        eNN = ce.get("E e. N")
        IE = Ie("E")
        vu = ce.st("mpd", [eNN, ce.st("simprd", [Le(hmE, HMb("E"))], HM2("E"))], "( V ` %s ) = ( U ` %s )" % (IE, IE))
        yU, _ = rw(p, ce, Le(yl, YV), YV, vu, "( V ` %s )" % IE, "( U ` %s )" % IE)
        r1 = ce.st("eqeltrd", [ce.st("iftrued", [eNN], "%s = %s" % (JCV(y), y)), yU], "%s e. %s" % (JCV(y), AX("U", "E")))
        cn = Ctx(p, (cc.t, "-. E e. N"))
        Ln = L_([cc.H, cn.H])
        nE = cn.get("-. E e. N")
        hj1 = cn.st("mpd", [nE, cn.get(HJ)], "A. y' e. %s %s" % (AX("V", "E"), HJb("y'")))
        hj2 = rsp_at(p, cn, "y'", y, AX("V", "E"), HJb, hj1, Ln(yl, YV))
        r2 = cn.st("eqeltrd", [cn.st("iffalsed", [nE], "%s = ( L ` %s )" % (JCV(y), y)), cn.st("simpld", [hj2], "( L ` %s ) e. %s" % (y, AX("U", "E")))], "%s e. %s" % (JCV(y), AX("U", "E")))
        return p.st("pm2.61dan", [r1, r2], "( %s -> %s e. %s )" % (cc.H, JCV(y), AX("U", "E")))

    def mcv_in(cc, ch, t, tNF, Q, Ql):
        """( cc.H -> MCV ( t , XK ( t ) ) e. ( KIa ( MOTz t , Q , U ) i^i LW ) ) for t e. NF; also XK ( t ) e. LW"""
        L = L_(ch)
        tNS = cc.st("sseldd", [L(nfS, "%s C_ %s" % (NF, NS)), tNF], "%s e. %s" % (t, NS))
        xL, xi = xval(cc, ch, t, tNS)
        dm = rsp_at(p, cc, "t", t, NF, lambda u: "%s = %s" % (DM(RT, u), MOTz(u)), cc.get(Z2), tNF)
        xm, _ = rw(p, cc, xi, "%s e. %s" % (XK(t), KIa(DM(RT, t), PFk(t), "V")), dm, DM(RT, t), MOTz(t))
        pf = pfat(cc, ch, t, tNS)
        it = rsp_at(p, cc, "e", t, NF, lambda e: "%s e. _om" % Ie(e), cc.get(INM), tNF)
        hm = rsp_at(p, cc, "t", t, NF, HMb, cc.get(HMT), tNF)
        m = {"C": t, "Y": XK(t), "R": PFk(t), "Q": Q}
        Hk, Ck = tinst(KRCVM_H, m), tinst(KRCVM_C, m)
        assert Ck == "%s e. ( %s i^i LW )" % (MCV(t, XK(t)), KIa(MOTz(t), Q, "U")), Ck[:400]
        facts = {"s e. %s" % D1: L(sD, "s e. %s" % D1), "%s e. _om" % Ie(t): it, "U e. %s" % D3: L(uD, "U e. %s" % D3), "V e. %s" % D3: L(vD, "V e. %s" % D3),
                 "%s e. %s" % (PFk(t), D2): pf, "%s e. %s" % (Q, D2): Ql, HM1(t): cc.st("simpld", [hm], HM1(t)), HM2(t): cc.st("simprd", [hm], HM2(t)),
                 "%s e. %s" % (XK(t), KIa(MOTz(t), PFk(t), "V")): xm}
        return kasm.apply(p, cc, "krcvm", Hk, Ck, facts), xL

    def bodv(cc, ch, r, rl, X, Xl):
        """( cc.H -> KIa ( BD ( RT , NS ) , r , X ) = ( ( r ` HDz ) " { ( r ` (/) ) } ) )"""
        L = L_(ch)
        V3 = "( s e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, r, D2, X, D3)
        v3 = cc.st("3jca", [L(sD, "s e. %s" % D1), rl, Xl], V3)
        bd, _ = eq_sub(p, cc, L(g(Z5), Z5), BD(RT, NS), BODz, KIa(BD(RT, NS), r, X))
        A_, B_ = "<. (/) , %s >." % HDz, "<. (/) , (/) >."
        IA = "( %s \" { %s } )" % (KIa(A_, r, X), KIa(B_, r, X))
        ka = cc.st("syl", [v3, p.st("kiat", [p.st("opex", [], "%s e. _V" % A_), p.st("opex", [], "%s e. _V" % B_)], "( %s -> %s = %s )" % (V3, KIa(BODz, r, X), IA))], "%s = %s" % (KIa(BODz, r, X), IA))
        kb1 = cc.st("syl", [v3, p.st("kibt", [p.st("ovex", [], "%s e. _V" % HDz)], "( %s -> %s = ( %s ` %s ) )" % (V3, KIa(A_, r, X), r, HDz))], "%s = ( %s ` %s )" % (KIa(A_, r, X), r, HDz))
        kb2 = cc.st("syl", [v3, p.st("kibt", [p.st("0ex", [], "(/) e. _V")], "( %s -> %s = ( %s ` (/) ) )" % (V3, KIa(B_, r, X), r))], "%s = ( %s ` (/) )" % (KIa(B_, r, X), r))
        IR = "( ( %s ` %s ) \" { ( %s ` (/) ) } )" % (r, HDz, r)
        im = cc.st("imaeq12d", [kb1, cc.st("sneqd", [kb2], "{ %s } = { ( %s ` (/) ) }" % (KIa(B_, r, X), r))], "%s = %s" % (IA, IR))
        return cc.st("3eqtrd", [bd, ka, im], "%s = %s" % (KIa(BD(RT, NS), r, X), IR))

    # the converted prefixes ( kcvseq )
    cg = Ctx(p, (cw.t, ("i1 e. %s" % NS, "u1 e. LW")))
    i1g = elnn(cg, "i1", cg.get("i1 e. %s" % NS), NS, up(p, nsO, om(NS), [c.H, cw.H, cg.H]))
    HGs = "A. i1 e. %s A. u1 e. LW ( ( %s ` i1 ) ` u1 ) = %s" % (NS, Gw, FV("i1", CVSw("i1"), "u1"))
    hg = p.st("ralrimivva", [gw_at(cg, "i1", i1g, "u1", cg.get("u1 e. LW"))], "( %s -> %s )" % (cw.H, HGs))
    KSb_ = lambda k: "( %s = %s /\\ %s e. %s /\\ %s e. %s )" % (WRw(k), CVSw(k), CVq("w0", k, PFk(k)), D2, CVSw(k), D2)
    KSs = "A. k e. suc %s %s" % (NS, KSb_("k"))
    mq = {"N": NS, "Q": B0, "Z": "w0", "G": Gw, "F": FFw, "b'": "t0", "a'": "e0", "b": "i1", "y": "u1", "a": "j1"}
    Hq, Cq = tinst(KCVSEQ_H, mq), tinst(KCVSEQ_C, mq)
    assert Hq[1][0] == HGs, (Hq[1][0][:300], HGs[:300])
    assert Hq[1][1] == HLs, (Hq[1][1][:300], HLs[:300])
    assert Cq == KSs, (Cq[:300], KSs[:300])
    ks = kasm.apply(p, cw, "kcvseq", Hq, Cq, {om(NS): Lw(nsO, om(NS)), "%s e. %s" % (B0, D2): Lw(b0D, "%s e. %s" % (B0, D2)), "w0 e. %s" % D2: wD, HGs: hg, HLs: hl})

    def ksat(cc, ch, K, Kl):
        Lv = L_(ch[1:])
        k1 = cc.st("syl", [Kl, p.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (K, NS, K, NS))], "%s e. suc %s" % (K, NS))
        return rsp_at(p, cc, "k", K, "suc %s" % NS, KSb_, Lv(ks, KSs), k1)

    # the per-binder hypothesis of kxtcnvr, through a fresh binder index h0
    K = "h0"

    def prove_hyp(c2):
        ck = Ctx(p, (c2.t, CVD(K)))
        chk = [c.H, cw.H, c2.H, ck.H]
        Lk, Lkw = L_(chk), L_(chk[1:])
        kNS = ck.get("%s e. %s" % (K, NS))
        kO = elnn(ck, K, kNS, NS, Lk(nsO, om(NS)))
        ksk = ksat(ck, chk, K, kNS)
        wrq = ck.st("simp1d", [ksk], "%s = %s" % (WRw(K), CVSw(K)))
        cvsD = ck.st("simp3d", [ksk], "%s e. %s" % (CVSw(K), D2))
        pfK = pfat(ck, chk, K, kNS)
        xL, xi = xval(ck, chk, K, kNS)
        XI = "%s e. %s" % (XK(K), KIa(DM(RT, K), PFk(K), "V"))
        CVk = CVq("w0", K, PFk(K))
        WSk = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( %s ` w ) /\\ A. x e. %s ( %s ` x ) = ( %s ` x ) )" % (WRw(K), D2, WRw(K), K, B0, K, WRw(K), CVk)
        wrk = ck.st("syl3anc", [ck.get(CVD(K)), Lk(b0D, "%s e. %s" % (B0, D2)), kO, p.st("krbsh", [], "( ( %s e. %s /\\ %s e. %s /\\ %s e. _om ) -> %s )" % (CVk, D2, B0, D2, K, WSk))], WSk)
        GQK = GVq("w0", K, CVSw(K), XK(K))
        MAIN = "%s e. ( %s i^i LW )" % (GQK, KIa(DM(RT, K), CVSw(K), "U"))
        NQ = NCq("w0", K, CVSw(K), XK(K))
        # a motive
        ckA = Ctx(p, (ck.t, "%s e. %s" % (K, NF)))
        chA = chk + [ckA.H]
        LA = L_([ck.H, ckA.H])
        hNF = ckA.get("%s e. %s" % (K, NF))
        dmA = rsp_at(p, ckA, "t", K, NF, lambda u: "%s = %s" % (DM(RT, u), MOTz(u)), ckA.get(Z2), hNF)
        ckr = Ctx(p, (ckA.t, "r0 e. %s" % D2))
        MQ = lambda r: "%s e. ( %s i^i LW )" % (MCV(K, XK(K)), KIa(MOTz(K), r, "U"))
        mr, _ = mcv_in(ckr, chA + [ckr.H], K, ckr.get("%s e. %s" % (K, NF)), "r0", ckr.get("r0 e. %s" % D2))
        mral = p.st("ralrimiva", [mr], "( %s -> A. r0 e. %s %s )" % (ckA.H, D2, MQ("r0")))
        mA = rsp_at(p, ckA, "r0", CVSw(K), D2, MQ, mral, LA(cvsD, "%s e. %s" % (CVSw(K), D2)))
        gqA = ckA.st("iftrued", [hNF], "%s = %s" % (GQK, MCV(K, XK(K))))
        MA2 = "%s e. ( %s i^i LW )" % (GQK, KIa(MOTz(K), CVSw(K), "U"))
        mainA, ph = rw(p, ckA, ckA.st("eqeltrd", [gqA, mA], MA2), MA2, ckA.st("eqcomd", [dmA], "%s = %s" % (MOTz(K), DM(RT, K))), MOTz(K), DM(RT, K))
        assert ph == MAIN
        # not a motive
        ckN = Ctx(p, (ck.t, "-. %s e. %s" % (K, NF)))
        NNF = "-. %s e. %s" % (K, NF)
        IF2 = "if ( %s = %s , %s , %s )" % (K, NFM, JCV(XK(K)), NQ)
        # the major premise
        ckB = Ctx(p, (ckN.t, "%s = %s" % (K, NFM)))
        chB = chk + [ckN.H, ckB.H]
        LB = L_([ck.H, ckN.H, ckB.H])
        LBc = L_(chB)
        kM = ckB.get("%s = %s" % (K, NFM))
        d1, _ = eq_sub(p, ckB, kM, K, NFM, DM(RT, K))
        dmB = ckB.st("eqtrd", [d1, ckB.get(Z4)], "%s = %s" % (DM(RT, K), ICz("E")))
        xB, _ = rw(p, ckB, LB(xi, XI), XI, dmB, DM(RT, K), ICz("E"))
        kxB = kict_ax(ckB, chB, PFk(K), LB(pfK, "%s e. %s" % (PFk(K), D2)), "V", LBc(vD, "V e. %s" % D3))
        yAX = ckB.st("eleqtrd", [ckB.st("elind", [xB, LB(xL, "%s e. LW" % XK(K))], "%s e. ( %s i^i LW )" % (XK(K), KIa(ICz("E"), PFk(K), "V"))), kxB], "%s e. %s" % (XK(K), AX("V", "E")))
        jA = jcv_ax(ckB, chB, XK(K), yAX)
        kuB = kict_ax(ckB, chB, CVSw(K), LB(cvsD, "%s e. %s" % (CVSw(K), D2)), "U", LBc(uD, "U e. %s" % D3))
        jT = ckB.st("eleqtrrd", [jA, kuB], "%s e. ( %s i^i LW )" % (JCV(XK(K)), KIa(ICz("E"), CVSw(K), "U")))
        gqB = ckB.st("eqtrd", [ckB.st("iffalsed", [ckB.get(NNF)], "%s = %s" % (GQK, IF2)), ckB.st("iftrued", [kM], "%s = %s" % (IF2, JCV(XK(K))))], "%s = %s" % (GQK, JCV(XK(K))))
        MB2 = "%s e. ( %s i^i LW )" % (GQK, KIa(ICz("E"), CVSw(K), "U"))
        mainB, ph = rw(p, ckB, ckB.st("eqeltrd", [gqB, jT], MB2), MB2, ckB.st("eqcomd", [dmB], "%s = %s" % (ICz("E"), DM(RT, K))), ICz("E"), DM(RT, K))
        assert ph == MAIN
        # a minor premise
        ckC = Ctx(p, (ckN.t, "-. %s = %s" % (K, NFM)))
        chC = chk + [ckN.H, ckC.H]
        LC = L_([ck.H, ckN.H, ckC.H])
        LCc = L_(chC)
        nkM = ckC.get("-. %s = %s" % (K, NFM))
        nfC = LCc(nfO, om(NF))
        J = "( KSb ` <. %s , %s >. )" % (K, NF)
        jg = ckC.st("syl3anc", [nfC, LC(kO, om(K)), ckC.get(NNF), p.st("ksbge", [], "( ( %s e. _om /\\ %s e. _om /\\ -. %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (NF, K, K, NF, J, NF, J, K))],
                    "( %s e. _om /\\ ( %s +o %s ) = %s )" % (J, NF, J, K))
        jO = ckC.st("simpld", [jg], om(J))
        jk = ckC.st("simprd", [jg], "( %s +o %s ) = %s" % (NF, J, K))
        o1 = ckC.st("syl", [LC(kNS, "%s e. %s" % (K, NS)), p.st("elsuci", [], "( %s e. %s -> ( %s e. %s \\/ %s = %s ) )" % (K, NS, K, NFM, K, NFM))], "( %s e. %s \\/ %s = %s )" % (K, NFM, K, NFM))
        o3 = ckC.st("ord", [ckC.st("orcomd", [o1], "( %s = %s \\/ %s e. %s )" % (K, NFM, K, NFM))], "( -. %s = %s -> %s e. %s )" % (K, NFM, K, NFM))
        kNFM = ckC.st("mpd", [nkM, o3], "%s e. %s" % (K, NFM))
        jkN = ckC.st("eqeltrd", [jk, kNFM], "( %s +o %s ) e. %s" % (NF, J, NFM))
        jM = ckC.st("mpbird", [jkN, ckC.st("syl3anc", [jO, LCc(mO, om(Mm)), nfC, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (J, Mm, NF, J, Mm, NF, J, NF, Mm))],
                                                  "( %s e. %s <-> ( %s +o %s ) e. %s )" % (J, Mm, NF, J, NFM))], "%s e. %s" % (J, Mm))
        Z3b = lambda j: "%s = %s" % (DM(RT, "( %s +o %s )" % (NF, j)), MNj(j))
        z3j = rsp_at(p, ckC, "j", J, Mm, Z3b, ckC.get(Z3w), jM)
        dq, _ = eq_sub(p, ckC, jk, "( %s +o %s )" % (NF, J), K, DM(RT, "( %s +o %s )" % (NF, J)))
        dmC = ckC.st("eqtr3d", [dq, z3j], "%s = %s" % (DM(RT, K), MNj(J)))
        xC, _ = rw(p, ckC, LC(xi, XI), XI, dmC, DM(RT, K), MNj(J))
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
            nf3, ns3 = L3(nfO, om(NF)), L3(nsO, om(NS))
            fO = elnn(c3, f, fNF, NF, nf3)
            fNS = c3.st("sseldd", [L3(nfS, "%s C_ %s" % (NF, NS)), fNF], "%s e. %s" % (f, NS))
            krF = ksbre(c3, NF, nf3, f, fNF)
            mfNF = c3.st("simpld", [krF], "%s e. %s" % (MF, NF))
            mfO = elnn(c3, MF, mfNF, NF, nf3)
            jO3, jk3, kO3 = LC3(jO, om(J)), LC3(jk, "( %s +o %s ) = %s" % (NF, J, K)), Lk3(kO, om(K))
            posO = c3.st("syl2anc", [jO3, mfO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (J, MF, pos))], om(pos))
            q1 = c3.st("mpbid", [mfNF, c3.st("syl3anc", [mfO, nf3, jO3, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (MF, NF, J, MF, NF, J, MF, J, NF))],
                                                 "( %s e. %s <-> %s e. ( %s +o %s ) )" % (MF, NF, pos, J, NF))], "%s e. ( %s +o %s )" % (pos, J, NF))
            cm = c3.st("syl2anc", [jO3, nf3, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = ( %s +o %s ) )" % (J, NF, J, NF, NF, J))], "( %s +o %s ) = ( %s +o %s )" % (J, NF, NF, J))
            posk = c3.st("eleqtrd", [q1, c3.st("eqtrd", [cm, jk3], "( %s +o %s ) = %s" % (J, NF, K))], "%s e. %s" % (pos, K))
            # K = ( suc pos +o t1 ) , so KSb <. K , suc pos >. = t1
            sf, sp = "suc %s" % f, "suc %s" % pos
            SPF = "( %s +o %s )" % (sp, f)
            e1 = c3.st("syl2anc", [nf3, fNF, p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s +o %s ) = %s )" % (NF, f, NF, sf, MF, NF))], "( %s +o %s ) = %s" % (sf, MF, NF))
            ar1 = Arith(p, c3, {f: fO, MF: mfO, J: jO3}).eq("( ( %s +o %s ) +o %s )" % (sf, MF, J), SPF)
            kE = c3.st("3eqtrd", [c3.st("eqcomd", [jk3], "%s = ( %s +o %s )" % (K, NF, J)),
                                  c3.st("oveq1d", [c3.st("eqcomd", [e1], "%s = ( %s +o %s )" % (NF, sf, MF))], "( %s +o %s ) = ( ( %s +o %s ) +o %s )" % (NF, J, sf, MF, J)), ar1], "%s = %s" % (K, SPF))
            spO = c3.st("syl", [posO, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (pos, sp))], om(sp))
            ka = c3.st("syl2anc", [spO, fO, p.st("ksbadd", [], "( ( %s e. _om /\\ %s e. _om ) -> ( KSb ` <. %s , %s >. ) = %s )" % (sp, f, SPF, sp, f))], "( KSb ` <. %s , %s >. ) = %s" % (SPF, sp, f))
            kop = c3.st("opeq1d", [kE], "<. %s , %s >. = <. %s , %s >." % (K, sp, SPF, sp))
            KSP = "( KSb ` <. %s , %s >. )" % (K, sp)
            ksf = c3.st("eqtrd", [c3.st("fveq2d", [kop], "%s = ( KSb ` <. %s , %s >. )" % (KSP, SPF, sp)), ka], "%s = %s" % (KSP, f))
            # ( KSb <. NS , K >. +o pos ) = KSb <. NS , suc t1 >.
            a_ = "( KSb ` <. %s , %s >. )" % (NS, K)
            kg = c3.st("syl2anc", [ns3, Lk3(kNS, "%s e. %s" % (K, NS)), p.st("ksbkg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = %s ) )" % (NS, K, NS, a_, K, a_, NS))],
                       "( %s e. _om /\\ ( %s +o %s ) = %s )" % (a_, K, a_, NS))
            aO = c3.st("simpld", [kg], om(a_))
            ka2 = c3.st("simprd", [kg], "( %s +o %s ) = %s" % (K, a_, NS))
            cF = "( KSb ` <. %s , suc %s >. )" % (NS, f)
            krN = ksbre(c3, NS, ns3, f, fNS)
            cFO = elnn(c3, cF, c3.st("simpld", [krN], "%s e. %s" % (cF, NS)), NS, ns3)
            e4 = c3.st("syl2anc", [ns3, fNS, p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s +o %s ) = %s )" % (NS, f, NS, sf, cF, NS))], "( %s +o %s ) = %s" % (sf, cF, NS))
            AP = "( %s +o %s )" % (a_, pos)
            ar2 = Arith(p, c3, {f: fO, MF: mfO, J: jO3, a_: aO}).eq("( %s +o %s )" % (sf, AP), "( %s +o %s )" % (SPF, a_))
            m1 = c3.st("oveq1d", [kE], "( %s +o %s ) = ( %s +o %s )" % (K, a_, SPF, a_))
            m2 = c3.st("eqtr3d", [m1, ka2], "( %s +o %s ) = %s" % (SPF, a_, NS))
            x2 = c3.st("eqtr4d", [c3.st("eqtrd", [ar2, m2], "( %s +o %s ) = %s" % (sf, AP, NS)), e4], "( %s +o %s ) = ( %s +o %s )" % (sf, AP, sf, cF))
            sfO = c3.st("syl", [fO, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (f, sf))], om(sf))
            apO = c3.st("syl2anc", [aO, posO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (a_, pos, AP))], om(AP))
            can = c3.st("mpbid", [x2, c3.st("syl3anc", [sfO, apO, cFO, p.st("nnacan", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( %s +o %s ) = ( %s +o %s ) <-> %s = %s ) )" % (sf, AP, cF, sf, AP, sf, cF, AP, cF))],
                                                "( ( %s +o %s ) = ( %s +o %s ) <-> %s = %s )" % (sf, AP, sf, cF, AP, cF))], "%s = %s" % (AP, cF))
            PV = "( %s ` %s )" % (PFk(K), pos)
            pfv = c3.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (PFk(K), PFk(K))), p.st("!cong", [], "( v = %s -> ( w0 ` ( %s +o v ) ) = ( w0 ` %s ) )" % (pos, a_, AP)), posO,
                                    c3.st("a1i", [p.st("fvex", [], "( w0 ` %s ) e. _V" % AP)], "( w0 ` %s ) e. _V" % AP)], "%s = ( w0 ` %s )" % (PV, AP))
            pfX = c3.st("eqtrd", [pfv, c3.st("fveq2d", [can], "( w0 ` %s ) = %s" % (AP, XK(f)))], "%s = %s" % (PV, XK(f)))
            # the converted prefix at pos
            wr = rsp_at(p, c3, "x", pos, K, lambda x: "( %s ` %s ) = ( %s ` %s )" % (WRw(K), x, CVk, x),
                        c3.st("simp3d", [Lk3(wrk, WSk)], "A. x e. %s ( %s ` x ) = ( %s ` x )" % (K, WRw(K), CVk)), posk)
            cvv = cvat(c3, K, kO3, PFk(K), pos, posk)
            fq = c3.st("fveq12d", [c3.st("fveq2d", [ksf], "( %s ` %s ) = ( %s ` %s )" % (Gw, KSP, Gw, f)), pfX], "( ( %s ` %s ) ` %s ) = ( ( %s ` %s ) ` %s )" % (Gw, KSP, PV, Gw, f, XK(f)))
            mcvf, xfL = mcv_in(c3, ch3, f, fNF, B0, L3(b0D, "%s e. %s" % (B0, D2)))
            cvsf = c3.st("simp3d", [ksat(c3, ch3, f, fNS)], "%s e. %s" % (CVSw(f), D2))
            gwf = gw_at(c3, f, fO, XK(f), xfL)
            fff = ff_at(c3, ch3, f, fNS, CVSw(f), cvsf, XK(f), xfL)
            GQf = GVq("w0", f, CVSw(f), XK(f))
            gq = c3.st("iftrued", [fNF], "%s = %s" % (GQf, MCV(f, XK(f))))
            mcvL = c3.st("elin2d", [mcvf], "%s e. LW" % MCV(f, XK(f)))
            gl = gvl_eq(c3, f, CVSw(f), XK(f), c3.st("eqeltrd", [gq, mcvL], "%s e. LW" % GQf))
            CVSp = "( %s ` %s )" % (CVSw(K), pos)
            s1 = c3.st("fveq1d", [c3.st("eqcomd", [Lk3(wrq, "%s = %s" % (WRw(K), CVSw(K)))], "%s = %s" % (CVSw(K), WRw(K)))], "%s = ( %s ` %s )" % (CVSp, WRw(K), pos))
            lhs = chain(c3, CVSp, [(s1, "( %s ` %s )" % (WRw(K), pos)), (wr, "( %s ` %s )" % (CVk, pos)), (cvv, "( ( %s ` %s ) ` %s )" % (Gw, KSP, PV)),
                                   (fq, "( ( %s ` %s ) ` %s )" % (Gw, f, XK(f))), (gwf, FV(f, CVSw(f), XK(f))), (fff, GVL("w0", f, CVSw(f), XK(f))), (gl, GQf), (gq, MCV(f, XK(f)))])
            rhs, _ = eq_sub(p, c3, pfX, PV, XK(f), MCV(f, PV))
            return c3.st("eqtr4d", [lhs, rhs], BRb(f))

        br = ral_intro(p, ckC, "t", "t1", NF, BRb, prove_br)
        assert "A. t e. %s %s" % (NF, BRb("t")) == BRj(J, CVSw(K), PFk(K))
        HN1 = lambda j: "A. a e. %s A. b e. %s ( %s -> A. y e. %s ( Y' ` <. %s , <. a , <. b , y >. >. >. ) e. ( %s i^i LW ) )" % (D2, D2, BRj(j, "a", "b"), KIa(MNj(j), "b", "V"), j, KIa(MNj(j), "a", "U"))
        assert "A. j e. %s %s" % (Mm, HN1("j")) == HN
        HN2 = lambda a: "A. b e. %s ( %s -> A. y e. %s ( Y' ` <. %s , <. %s , <. b , y >. >. >. ) e. ( %s i^i LW ) )" % (D2, BRj(J, a, "b"), KIa(MNj(J), "b", "V"), J, a, KIa(MNj(J), a, "U"))
        HN3 = lambda b: "( %s -> A. y e. %s ( Y' ` <. %s , <. %s , <. %s , y >. >. >. ) e. ( %s i^i LW ) )" % (BRj(J, CVSw(K), b), KIa(MNj(J), b, "V"), J, CVSw(K), b, KIa(MNj(J), CVSw(K), "U"))
        HN4 = lambda y: "( Y' ` <. %s , <. %s , <. %s , %s >. >. >. ) e. ( %s i^i LW )" % (J, CVSw(K), PFk(K), y, KIa(MNj(J), CVSw(K), "U"))
        h1 = rsp_at(p, ckC, "j", J, Mm, HN1, ckC.get(HN), jM)
        h2 = rsp_at(p, ckC, "a", CVSw(K), D2, HN2, h1, LC(cvsD, "%s e. %s" % (CVSw(K), D2)))
        h3 = rsp_at(p, ckC, "b", PFk(K), D2, HN3, h2, LC(pfK, "%s e. %s" % (PFk(K), D2)))
        h4 = ckC.st("mpd", [br, h3], "A. y e. %s %s" % (KIa(MNj(J), PFk(K), "V"), HN4("y")))
        h5 = rsp_at(p, ckC, "y", XK(K), KIa(MNj(J), PFk(K), "V"), HN4, h4, xC)
        assert HN4(XK(K)) == "%s e. ( %s i^i LW )" % (NQ, KIa(MNj(J), CVSw(K), "U"))
        gqC = ckC.st("eqtrd", [ckC.st("iffalsed", [ckC.get(NNF)], "%s = %s" % (GQK, IF2)), ckC.st("iffalsed", [nkM], "%s = %s" % (IF2, NQ))], "%s = %s" % (GQK, NQ))
        MC2 = "%s e. ( %s i^i LW )" % (GQK, KIa(MNj(J), CVSw(K), "U"))
        mainC, ph = rw(p, ckC, ckC.st("eqeltrd", [gqC, h5], MC2), MC2, ckC.st("eqcomd", [dmC], "%s = %s" % (MNj(J), DM(RT, K))), MNj(J), DM(RT, K))
        assert ph == MAIN
        mainN = p.st("pm2.61dan", [mainB, mainC], "( %s -> %s )" % (ckN.H, MAIN))
        mainL = p.st("pm2.61dan", [mainA, mainN], "( %s -> %s )" % (ck.H, MAIN))
        # the converted value
        GK = "( ( %s ` %s ) ` %s )" % (Gw, K, XK(K))
        gk1 = gw_at(ck, K, kO, XK(K), xL)
        gk2 = ff_at(ck, chk, K, kNS, CVSw(K), cvsD, XK(K), xL)
        gl = gvl_eq(ck, K, CVSw(K), XK(K), ck.st("elin2d", [mainL], "%s e. LW" % GQK))
        R1 = "%s e. ( %s i^i LW )" % (GK, KIa(DM(RT, K), CVSw(K), "U"))
        r1 = ck.st("eqeltrd", [ck.st("3eqtrd", [gk1, gk2, gl], "%s = %s" % (GK, GQK)), mainL], R1)
        r2, ph = rw(p, ck, r1, R1, ck.st("eqcomd", [wrq], "%s = %s" % (CVSw(K), WRw(K))), CVSw(K), WRw(K))
        assert ph == RES(K)
        return p.st("ex", [r2], "( %s -> ( %s -> %s ) )" % (c2.H, CVD(K), RES(K)))

    HYb = lambda k: "( %s -> %s )" % (CVD(k), RES(k))
    hy = ral_intro(p, cw, "k", K, NS, HYb, prove_hyp)
    HYs = "A. k e. %s %s" % (NS, HYb("k"))
    mx = {"S": "s", "L": "s", "R": B0, "Q": B0, "T": "U", "U": "V", "E": RT, "F": RT, "N": NS, "Z": "w0", "G": Gw}
    Hx, Cx = tinst(KXTCNVR_H, mx), tinst(KXTCNVR_C, mx)
    assert Hx[2][1] == HYs, (Hx[2][1][:300], HYs[:300])
    RBW = RB(CVq("w0", NS, "w0"), NS, B0)
    assert Cx == "%s e. %s" % (RBW, XTr(B0, "U")), Cx[:300]
    kx = kasm.apply(p, cw, "kxtcnvr", Hx, Cx, {HYs: hy, "s e. %s" % D1: Lw(sD, "s e. %s" % D1), "%s e. %s" % (B0, D2): Lw(b0D, "%s e. %s" % (B0, D2)),
                                                "U e. %s" % D3: Lw(uD, "U e. %s" % D3), "V e. %s" % D3: Lw(vD, "V e. %s" % D3), "%s e. KEx" % RT: Lw(rK, "%s e. KEx" % RT),
                                                om(NS): Lw(nsO, om(NS)), KPS(RT, NS): Lw(kpR, KPS(RT, NS))})
    CTW = "( %s ` w0 )" % CT
    ctw = cw.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (CT, CT)), p.st("!cong", [], "( r1 = w0 -> %s = %s )" % (RB(CVq("r1", NS, "r1"), NS, B0), RBW)), wD,
                            cw.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % RBW)], "%s e. _V" % RBW)], "%s = %s" % (CTW, RBW))
    xCW = cw.st("eqeltrd", [ctw, kx], "%s e. %s" % (CTW, XTr(B0, "U")))
    rbD = cw.st("simpld", [rsp_at(p, cw, "q", RBW, XTr(B0, "U"), SHq, xq(cw, chw, "U", Lw(uD, "U e. %s" % D3)), kx)], "%s e. %s" % (RBW, D2))

    # the codomain: the major premise sits at HDz , the motive of E at (/)
    nsw, nfw, mw, eOw = Lw(nsO, om(NS)), Lw(nfO, om(NF)), Lw(mO, om(Mm)), Lw(eO, om("E"))
    eNw, eNSw, nfmw, nfmNSw = Lw(eN, "E e. %s" % NF), Lw(eNS, "E e. %s" % NS), Lw(nfm, om(NFM)), Lw(nfmNS, "%s e. %s" % (NFM, NS))
    KSE = "( KSb ` <. %s , suc E >. )" % NS
    krE = ksbre(cw, NS, nsw, "E", eNSw)
    MFE = MOFF("E")
    krEN = ksbre(cw, NF, nfw, "E", eNw)
    mfEO = elnn(cw, MFE, cw.st("simpld", [krEN], "%s e. %s" % (MFE, NF)), NF, nfw)
    e1 = cw.st("syl2anc", [nfw, eNw, p.st("ksbinvg", [], "( ( %s e. _om /\\ E e. %s ) -> ( suc E +o %s ) = %s )" % (NF, NF, MFE, NF))], "( suc E +o %s ) = %s" % (MFE, NF))
    e2 = cw.st("syl2anc", [nsw, eNSw, p.st("ksbinvg", [], "( ( %s e. _om /\\ E e. %s ) -> ( suc E +o %s ) = %s )" % (NS, NS, KSE, NS))], "( suc E +o %s ) = %s" % (KSE, NS))
    arE = Arith(p, cw, {"E": eOw, MFE: mfEO, Mm: mw})
    SEM = "suc ( ( suc E +o %s ) +o %s )" % (MFE, Mm)
    a1 = arE.eq("( suc E +o %s )" % HDz, SEM)
    s2 = cw.st("suceqd", [cw.st("oveq1d", [e1], "( ( suc E +o %s ) +o %s ) = ( %s +o %s )" % (MFE, Mm, NF, Mm))], "%s = %s" % (SEM, NS))
    x2 = cw.st("eqtr4d", [cw.st("eqtrd", [a1, s2], "( suc E +o %s ) = %s" % (HDz, NS)), e2], "( suc E +o %s ) = ( suc E +o %s )" % (HDz, KSE))
    hdO, seO = arE.mem(HDz), arE.mem("suc E")
    kseO = elnn(cw, KSE, cw.st("simpld", [krE], "%s e. %s" % (KSE, NS)), NS, nsw)
    hdE = cw.st("mpbid", [x2, cw.st("syl3anc", [seO, hdO, kseO, p.st("nnacan", [], "( ( suc E e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( ( suc E +o %s ) = ( suc E +o %s ) <-> %s = %s ) )" % (HDz, KSE, HDz, KSE, HDz, KSE))],
                                            "( ( suc E +o %s ) = ( suc E +o %s ) <-> %s = %s )" % (HDz, KSE, HDz, KSE))], "%s = %s" % (HDz, KSE))
    hdNS = cw.st("eqeltrd", [hdE, cw.st("simpld", [krE], "%s e. %s" % (KSE, NS))], "%s e. %s" % (HDz, NS))
    KH0 = "( KSb ` <. %s , suc %s >. ) = E" % (NS, KSE)
    ksHD, _ = rw(p, cw, cw.st("simprd", [krE], KH0), KH0, cw.st("eqcomd", [hdE], "%s = %s" % (KSE, HDz)), KSE, HDz)
    zNS = Arith(p, cw, {NF: nfw, Mm: mw}).lt("(/)", NS)
    z0O = cw.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KS0 = "( KSb ` <. %s , suc (/) >. )" % NS
    k0a, _ = eq_sub(p, cw, cw.st("a1i", [p.st("eqcomi", [p.st("df-1o", [], "1o = suc (/)")], "suc (/) = 1o")], "suc (/) = 1o"), "suc (/)", "1o", KS0)
    k0b = cw.st("syl", [nfmw, p.st("ksb1", [], "( %s e. _om -> ( KSb ` <. %s , 1o >. ) = %s )" % (NFM, NS, NFM))], "( KSb ` <. %s , 1o >. ) = %s" % (NS, NFM))
    ks0 = cw.st("eqtrd", [k0a, k0b], "%s = %s" % (KS0, NFM))
    nnon_ = lambda x, xl: cw.st("syl", [xl, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (x, x))], "%s e. On" % x)
    nnf = cw.st("mpbid", [Lw(nfN, "%s C_ %s" % (NF, NFM)), cw.st("syl2anc", [nnon_(NF, nfw), nnon_(NFM, nfmw), p.st("ontri1", [], "( ( %s e. On /\\ %s e. On ) -> ( %s C_ %s <-> -. %s e. %s ) )" % (NF, NFM, NF, NFM, NFM, NF))],
                                                                         "( %s C_ %s <-> -. %s e. %s )" % (NF, NFM, NFM, NF))], "-. %s e. %s" % (NFM, NF))
    # the major premise's value at V lies in the auxiliary former's constant at V
    Y0 = "( w0 ` (/) )"
    xNL, xNi = xval(cw, chw, NFM, nfmNSw)
    n0 = cw.st("syl", [nsw, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (NS, NS, NS))], "( %s +o (/) ) = %s" % (NS, NS))
    ka0 = cw.st("syl2anc", [nsw, z0O, p.st("ksbadd", [], "( ( %s e. _om /\\ (/) e. _om ) -> ( KSb ` <. ( %s +o (/) ) , %s >. ) = (/) )" % (NS, NS, NS))], "( KSb ` <. ( %s +o (/) ) , %s >. ) = (/)" % (NS, NS))
    kb0, _ = eq_sub(p, cw, n0, "( %s +o (/) )" % NS, NS, "( KSb ` <. ( %s +o (/) ) , %s >. )" % (NS, NS))
    KNN = "( KSb ` <. %s , suc %s >. )" % (NS, NFM)
    knn = cw.st("eqtr3d", [kb0, ka0], "%s = (/)" % KNN)
    x0 = cw.st("fveq2d", [knn], "%s = %s" % (XK(NFM), Y0))
    XIN = "%s e. %s" % (XK(NFM), KIa(DM(RT, NFM), PFk(NFM), "V"))
    xN2, _ = rw(p, cw, xNi, XIN, cw.get(Z4), DM(RT, NFM), ICz("E"))
    kxN = kict_ax(cw, chw, PFk(NFM), pfat(cw, chw, NFM, nfmNSw), "V", Lw(vD, "V e. %s" % D3))
    XNA = "%s e. %s" % (XK(NFM), AX("V", "E"))
    xNA = cw.st("eleqtrd", [cw.st("elind", [xN2, xNL], "%s e. ( %s i^i LW )" % (XK(NFM), KIa(ICz("E"), PFk(NFM), "V"))), kxN], XNA)
    y0A, _ = rw(p, cw, xNA, XNA, x0, XK(NFM), Y0)
    y0L = cw.st("elin2d", [y0A], "%s e. LW" % Y0)
    # the converted valuation at HDz and at (/)
    CVW = CVq("w0", NS, "w0")
    mcvE, xEL = mcv_in(cw, chw, "E", eNw, B0, Lw(b0D, "%s e. %s" % (B0, D2)))
    w0HD = cw.st("fveq2d", [hdE], "( w0 ` %s ) = %s" % (HDz, XK("E")))
    rbH = rbat(cw, CVW, NS, B0, HDz, hdNS, hdO)
    cvH = cvat(cw, NS, nsw, "w0", HDz, hdNS)
    KSH = "( KSb ` <. %s , suc %s >. )" % (NS, HDz)
    fqH = cw.st("fveq12d", [cw.st("fveq2d", [ksHD], "( %s ` %s ) = ( %s ` E )" % (Gw, KSH, Gw)), w0HD], "( ( %s ` %s ) ` ( w0 ` %s ) ) = ( ( %s ` E ) ` %s )" % (Gw, KSH, HDz, Gw, XK("E")))
    cvsE = cw.st("simp3d", [ksat(cw, chw, "E", eNSw)], "%s e. %s" % (CVSw("E"), D2))
    gwE = gw_at(cw, "E", eOw, XK("E"), xEL)
    ffE = ff_at(cw, chw, "E", eNSw, CVSw("E"), cvsE, XK("E"), xEL)
    GQE = GVq("w0", "E", CVSw("E"), XK("E"))
    MCE = MCV("E", XK("E"))
    gqE = cw.st("iftrued", [eNw], "%s = %s" % (GQE, MCE))
    glE = gvl_eq(cw, "E", CVSw("E"), XK("E"), cw.st("eqeltrd", [gqE, cw.st("elin2d", [mcvE], "%s e. LW" % MCE)], "%s e. LW" % GQE))
    vHD = chain(cw, "( %s ` %s )" % (RBW, HDz), [(rbH, "( %s ` %s )" % (CVW, HDz)), (cvH, "( ( %s ` %s ) ` ( w0 ` %s ) )" % (Gw, KSH, HDz)), (fqH, "( ( %s ` E ) ` %s )" % (Gw, XK("E"))),
                                                 (gwE, FV("E", CVSw("E"), XK("E"))), (ffE, GVL("w0", "E", CVSw("E"), XK("E"))), (glE, GQE), (gqE, MCE)])
    rb0 = rbat(cw, CVW, NS, B0, "(/)", zNS, z0O)
    cv0 = cvat(cw, NS, nsw, "w0", "(/)", zNS)
    fq0 = cw.st("fveq1d", [cw.st("fveq2d", [ks0], "( %s ` %s ) = ( %s ` %s )" % (Gw, KS0, Gw, NFM))], "( ( %s ` %s ) ` %s ) = ( ( %s ` %s ) ` %s )" % (Gw, KS0, Y0, Gw, NFM, Y0))
    cvsN = cw.st("simp3d", [ksat(cw, chw, NFM, nfmNSw)], "%s e. %s" % (CVSw(NFM), D2))
    gwN = gw_at(cw, NFM, nfmw, Y0, y0L)
    ffN = ff_at(cw, chw, NFM, nfmNSw, CVSw(NFM), cvsN, Y0, y0L)
    GQN = GVq("w0", NFM, CVSw(NFM), Y0)
    IFN = "if ( %s = %s , %s , %s )" % (NFM, NFM, JCV(Y0), NCq("w0", NFM, CVSw(NFM), Y0))
    gqN = cw.st("eqtrd", [cw.st("iffalsed", [nnf], "%s = %s" % (GQN, IFN)), cw.st("iftrued", [cw.st("eqidd", [], "%s = %s" % (NFM, NFM))], "%s = %s" % (IFN, JCV(Y0)))], "%s = %s" % (GQN, JCV(Y0)))
    jN = jcv_ax(cw, chw, Y0, y0A)
    glN = gvl_eq(cw, NFM, CVSw(NFM), Y0, cw.st("eqeltrd", [gqN, cw.st("elin2d", [jN], "%s e. LW" % JCV(Y0))], "%s e. LW" % GQN))
    v0 = chain(cw, "( %s ` (/) )" % RBW, [(rb0, "( %s ` (/) )" % CVW), (cv0, "( ( %s ` %s ) ` %s )" % (Gw, KS0, Y0)), (fq0, "( ( %s ` %s ) ` %s )" % (Gw, NFM, Y0)),
                                          (gwN, FV(NFM, CVSw(NFM), Y0)), (ffN, GVL("w0", NFM, CVSw(NFM), Y0)), (glN, GQN), (gqN, JCV(Y0))])
    IMW = "( ( %s ` %s ) \" { ( %s ` (/) ) } )" % (RBW, HDz, RBW)
    MJ = "( %s \" { %s } )" % (MCE, JCV(Y0))
    XY = "( %s \" { %s } )" % (XK("E"), Y0)
    im1 = cw.st("imaeq12d", [vHD, cw.st("sneqd", [v0], "{ ( %s ` (/) ) } = { %s }" % (RBW, JCV(Y0)))], "%s = %s" % (IMW, MJ))
    ce = Ctx(p, (cw.t, "E e. N"))
    eNN = ce.get("E e. N")
    i1 = ce.st("imaeq12d", [ce.st("iftrued", [eNN], "%s = %s" % (MCE, XK("E"))), ce.st("sneqd", [ce.st("iftrued", [eNN], "%s = %s" % (JCV(Y0), Y0))], "{ %s } = { %s }" % (JCV(Y0), Y0))], "%s = %s" % (MJ, XY))
    cn = Ctx(p, (cw.t, "-. E e. N"))
    nE = cn.get("-. E e. N")
    LY = "( L ` %s )" % Y0
    hj1 = cn.st("mpd", [nE, cn.get(HJ)], "A. y' e. %s %s" % (AX("V", "E"), HJb("y'")))
    hj2 = rsp_at(p, cn, "y'", Y0, AX("V", "E"), HJb, hj1, up(p, y0A, "%s e. %s" % (Y0, AX("V", "E")), [cw.H, cn.H]))
    lA = cn.st("simpld", [hj2], "%s e. %s" % (LY, AX("U", "E")))
    lK = cn.st("simprd", [hj2], "%s = %s" % (KTO(LY), Y0))
    n1 = cn.st("imaeq2d", [cn.st("sneqd", [cn.st("iffalsed", [nE], "%s = %s" % (JCV(Y0), LY))], "{ %s } = { %s }" % (JCV(Y0), LY))], "%s = ( %s \" { %s } )" % (MJ, MCE, LY))
    mb = {"C": "E", "Y": XK("E"), "A": LY}
    Hb, Cb = tinst(KRCVMB_H, mb), tinst(KRCVMB_C, mb)
    assert Cb == "( %s \" { %s } ) = ( %s \" { %s } )" % (MCE, LY, XK("E"), KTO(LY)), Cb[:300]
    n2 = kasm.apply(p, cn, "krcvmb", Hb, Cb, {"-. E e. N": nE, "%s e. %s" % (LY, AX("U", "E")): lA})
    n3 = cn.st("imaeq2d", [cn.st("sneqd", [lK], "{ %s } = { %s }" % (KTO(LY), Y0))], "( %s \" { %s } ) = %s" % (XK("E"), KTO(LY), XY))
    i2 = cn.st("3eqtrd", [n1, n2, n3], "%s = %s" % (MJ, XY))
    imc = p.st("pm2.61dan", [i1, i2], "( %s -> %s = %s )" % (cw.H, MJ, XY))
    XYw = "( ( w0 ` %s ) \" { %s } )" % (HDz, Y0)
    i3 = cw.st("imaeq1d", [cw.st("eqcomd", [w0HD], "%s = ( w0 ` %s )" % (XK("E"), HDz))], "%s = %s" % (XY, XYw))
    bU = bodv(cw, chw, RBW, rbD, "U", Lw(uD, "U e. %s" % D3))
    bV = bodv(cw, chw, "w0", wD, "V", Lw(vD, "V e. %s" % D3))
    ctq, _ = eq_sub(p, cw, ctw, CTW, RBW, KIa(BD(RT, NS), CTW, "U"))
    KBW = KIa(BD(RT, NS), "w0", "V")
    cod = chain(cw, KIa(BD(RT, NS), CTW, "U"), [(ctq, KIa(BD(RT, NS), RBW, "U")), (bU, IMW), (im1, MJ), (imc, XY), (i3, XYw), (cw.st("eqcomd", [bV], "%s = %s" % (XYw, KBW)), KBW)])
    WB = "( %s e. %s /\\ %s = %s )" % (CTW, XTr(B0, "U"), KIa(BD(RT, NS), CTW, "U"), KBW)
    WALL = "A. w0 e. %s %s" % (XTr(B0, "V"), WB)
    wall = p.st("ralrimiva", [cw.st("jca", [xCW, cod], WB)], "( %s -> %s )" % (c.H, WALL))
    mk = {"N": NS, "S": "s", "T": "V", "U": "U", "E": RT, "F": RT, "R": B0, "Q": B0, "G": "G", "C": CT}
    Hc, Cc = tinst(KCUCONV_H, mk), tinst(KCUCONV_C, mk)
    assert Hc[2][1][1] == WALL, (Hc[2][1][1][:300], WALL[:300])
    assert Cc == KRECTY_C, (Cc[:300], KRECTY_C[:300])
    kasm.apply(p, c, "kcuconv", Hc, Cc, {WALL: wall, om(NS): nsO, "s e. %s" % D1: sD, "V e. %s" % D3: vD, "U e. %s" % D3: uD, "%s e. KEx" % RT: rK, KPS(RT, NS): kpR, "%s e. %s" % (B0, D2): b0D})
    p.done()


if __name__ == "__main__":
    gen_krecty()
    open("k74a.msrc", "w").write("\n".join(kh.L) + "\n")
