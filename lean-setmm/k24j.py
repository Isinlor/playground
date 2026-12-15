#!/usr/bin/env python3
"""Step 4b (k24, tenth part): the value of an application spine headed by
a constant whose value is an iterated lambda ( kspfi ), the step of 4a's
kvctyp made generic: if ` ( ( U ` H ) ` S ) ` is the iterated lambda of ` F `
over the ` N ` binders of ` A ` at ` T ` , the spine ` B ` applies ` H ` (at
the identity level instantiation) to the arguments listed by ` G ` , whose
values at ` R ` lie in the domains of ` A ` instantiated by the earlier
arguments, and ` T ` and ` U ` agree on the names of the arguments, then
the arguments' values form a valuation ` Z0 ` reached through the binders
of ` A ` and the value of ` B ` at ` R ` is ` ( F ` Z0 ) ` .
Writes k24j.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, KPS, up
from k13c import AW, ral_intro, rsp_at
from k14c import KPV
from k15b import R0
from k15d import XTg, KIg, LL, xtsh

ARGSw = lambda b, r, t: "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (b, KIg("( %s KAg w )" % b, r, t))
ARGSo = lambda b, r, t: "( o e. _om |-> if ( ( %s KAg o ) e. KEx , %s , (/) ) )" % (b, KIg("( %s KAg o )" % b, r, t))
CUSg = "( ( KCu ` A ) ` <. N , <. F , <. S , <. %s , T >. >. >. >. )" % R0
Ih = "( 1st ` ( 1st ` D ) )"
ICg = "<. 2o , <. %s , %s >. >." % (Ih, LL)
TYk = lambda k: "( 1st ` ( 2nd ` ( <. A , G >. KTy %s ) ) )" % k
VV = "( k e. _om |-> if ( ( G ` k ) e. KEx , %s , (/) ) )" % KIg("( G ` k )", "R", "T")
Z0 = KPV(R0, VV, "N")
TYPg = "A. k e. N %s e. %s" % (KIg("( G ` k )", "R", "T"), KIg(TYk("k"), "R", "T"))
SHGg = "A. o e. N A. k e. N ( ( o +o suc k ) = N -> ( B KAg o ) = ( G ` k ) )"
GKXg = "A. k e. N ( G ` k ) e. KEx"
NMGg = "A. k e. N ( ( KNm ` ( G ` k ) ) ` Y ) = 1o"
AGRg = "A. o e. Y ( T ` o ) = ( U ` o )"
KSPF_H = ((("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3), ("R e. %s" % D2, "G e. _V", "F e. %s" % FD), ("Y e. ~P _om", AGRg, "( ( U ` %s ) ` S ) = %s" % (Ih, CUSg))),
          (("A e. KEx", "( ( KCl ` A ) ` (/) ) = 1o", ("N e. _om", KPS("A", "N"))), ("B e. KEx", "A. o e. N ( 1st ` ( B KSp o ) ) = 3o", "( B KSp N ) = %s" % ICg), (SHGg, GKXg, NMGg)),
          TYPg)
KSPF_C = "( %s e. %s /\\ %s = ( F ` %s ) )" % (Z0, XTg("A", "N", R0, "T"), KIg("B", "R", "U"), Z0)


def gen_kspfi():
    p = P("kspfi", "The value of an application spine headed by a constant whose value is an iterated lambda, at arguments whose values lie in the binder domains.")
    c = Ctx(p, KSPF_H)
    g = c.get
    sS, sT, sU, sR, sG, fD, sY, agr, uis = (g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("R e. %s" % D2), g("G e. _V"), g("F e. %s" % FD), g("Y e. ~P _om"), g(AGRg),
                                           g("( ( U ` %s ) ` S ) = %s" % (Ih, CUSg)))
    sA, clA, nN, kpA, sB, sph, spn, shg, gK, nmG, typ = (g("A e. KEx"), g("( ( KCl ` A ) ` (/) ) = 1o"), g("N e. _om"), g(KPS("A", "N")), g("B e. KEx"),
                                                        g("A. o e. N ( 1st ` ( B KSp o ) ) = 3o"), g("( B KSp N ) = %s" % ICg), g(SHGg), g(GKXg), g(NMGg), g(TYPg))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    # kcuapp at T
    CUq = lambda e, r: "( ( KCu ` %s ) ` <. N , <. F , <. S , <. %s , T >. >. >. >. )" % (e, r)
    APB = lambda e, r: "( %s -> A. q e. %s %s = ( F ` q ) )" % (KPS(e, "N"), XTg(e, "N", r, "T"), AW(CUq(e, r), "N", "q"))
    kca = p.st("kcuapp", [], "( N e. _om -> ( ( ( S e. %s /\\ T e. %s ) /\\ F e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (D1, D3, FD, D2, APB("e", "r")))
    kca1 = c.st("sylc", [nN, c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), fD], "( ( S e. %s /\\ T e. %s ) /\\ F e. %s )" % (D1, D3, FD)), kca],
                "A. e e. KEx A. r e. %s %s" % (D2, APB("e", "r")))
    kca2 = c.st("sylc", [c.st("jca", [sA, r0], "( A e. KEx /\\ %s e. %s )" % (R0, D2)), kca1,
                         p.st("rspc2v", [p.st("!cong", [], "( e = A -> ( %s <-> %s ) )" % (APB("e", "r"), APB("A", "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, APB("A", "r"), APB("A", R0)))],
                              "( ( A e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (R0, D2, D2, APB("e", "r"), APB("A", R0)))], APB("A", R0))
    capp = c.st("mpd", [kpA, kca2], "A. q e. %s %s = ( F ` q )" % (XTg("A", "N", R0, "T"), AW(CUSg, "N", "q")))
    # kisp at U
    HD = "( B KSp N )"
    KSPB = lambda b, r: "( A. o e. N ( 1st ` ( %s KSp o ) ) = 3o -> %s = %s )" % (b, KIg(b, r, "U"), AW(KIg("( %s KSp N )" % b, r, "U"), "N", ARGSo(b, r, "U")))
    ks = p.st("kisp", [], "( N e. _om -> ( ( S e. %s /\\ U e. %s ) -> A. b e. KEx A. r e. %s %s ) )" % (D1, D3, D2, KSPB("b", "r")))
    ks1 = c.st("sylc", [nN, c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), ks], "A. b e. KEx A. r e. %s %s" % (D2, KSPB("b", "r")))
    ks2 = c.st("sylc", [c.st("jca", [sB, sR], "( B e. KEx /\\ R e. %s )" % D2), ks1,
                        p.st("rspc2v", [p.st("!cong", [], "( b = B -> ( %s <-> %s ) )" % (KSPB("b", "r"), KSPB("B", "r"))), p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (KSPB("B", "r"), KSPB("B", "R")))],
                             "( ( B e. KEx /\\ R e. %s ) -> ( A. b e. KEx A. r e. %s %s -> %s ) )" % (D2, D2, KSPB("b", "r"), KSPB("B", "R")))], KSPB("B", "R"))
    kiB = c.st("mpd", [sph, ks2], "%s = %s" % (KIg("B", "R", "U"), AW(KIg(HD, "R", "U"), "N", ARGSo("B", "R", "U"))))
    # the head
    h1 = c.st("fveq1d", [c.st("fveq2d", [spn], "( KI ` %s ) = ( KI ` %s )" % (HD, ICg))], "%s = %s" % (KIg(HD, "R", "U"), KIg(ICg, "R", "U")))
    LLS = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) )" % LL
    h2 = c.st("syl", [c.st("3jca", [sS, sR, sU], "( S e. %s /\\ R e. %s /\\ U e. %s )" % (D1, D2, D3)),
                      p.st("kict", [p.st("fvex", [], "%s e. _V" % Ih), p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % LL)],
                           "( ( S e. %s /\\ R e. %s /\\ U e. %s ) -> %s = ( ( U ` %s ) ` %s ) )" % (D1, D2, D3, KIg(ICg, "R", "U"), Ih, LLS))],
              "%s = ( ( U ` %s ) ` %s )" % (KIg(ICg, "R", "U"), Ih, LLS))
    h3 = c.st("fveq2d", [c.st("syl", [sS, p.st("klvid", [], "( S e. %s -> %s = S )" % (D1, LLS))], "%s = S" % LLS)], "( ( U ` %s ) ` %s ) = ( ( U ` %s ) ` S )" % (Ih, LLS, Ih))
    hv = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [h1, h2], "%s = ( ( U ` %s ) ` %s )" % (KIg(HD, "R", "U"), Ih, LLS)), h3], "%s = ( ( U ` %s ) ` S )" % (KIg(HD, "R", "U"), Ih)), uis],
              "%s = %s" % (KIg(HD, "R", "U"), CUSg))
    AO, AWW = ARGSo("B", "R", "U"), ARGSw("B", "R", "U")
    ITo = lambda o: "if ( ( B KAg %s ) e. KEx , %s , (/) )" % (o, KIg("( B KAg %s )" % o, "R", "U"))
    cbv = p.st("cbvmptv", [p.st("!cong", [], "( o = w -> %s = %s )" % (ITo("o"), ITo("w")))], "%s = %s" % (AO, AWW))
    e1 = c.st("syl", [hv, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KIg(HD, "R", "U"), CUSg, AW(KIg(HD, "R", "U"), "N", AO), AW(CUSg, "N", AO)))], "%s = %s" % (AW(KIg(HD, "R", "U"), "N", AO), AW(CUSg, "N", AO)))
    e2 = c.st("a1i", [p.st("ax-mp", [cbv, p.st("!cong", [], "( %s = %s -> %s = %s )" % (AO, AWW, AW(CUSg, "N", AO), AW(CUSg, "N", AWW)))], "%s = %s" % (AW(CUSg, "N", AO), AW(CUSg, "N", AWW)))],
              "%s = %s" % (AW(CUSg, "N", AO), AW(CUSg, "N", AWW)))
    kiB2 = c.st("eqtrd", [c.st("eqtrd", [kiB, e1], "%s = %s" % (KIg("B", "R", "U"), AW(CUSg, "N", AO))), e2], "%s = %s" % (KIg("B", "R", "U"), AW(CUSg, "N", AWW)))
    # kity at T
    KYH = (((("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("%s e. %s" % (R0, D2), "G e. _V")), (("A e. KEx", "( ( KCl ` A ) ` (/) ) = 1o"), ("N e. _om", KPS("A", "N")), GKXg)), TYPg)
    a1 = c.st("jca", [c.st("3jca", [sS, sR, sT], tstr(KYH[0][0][0])), c.st("jca", [r0, sG], tstr(KYH[0][0][1]))], tstr(KYH[0][0]))
    a2 = c.st("3jca", [c.st("jca", [sA, clA], tstr(KYH[0][1][0])), c.st("jca", [nN, kpA], tstr(KYH[0][1][1])), gK], tstr(KYH[0][1]))
    zX = c.st("syl2anc", [c.st("jca", [a1, a2], tstr(KYH[0])), typ, p.st("kity", [], "( %s -> %s e. %s )" % (tstr(KYH), Z0, XTg("A", "N", R0, "T")))], "%s e. %s" % (Z0, XTg("A", "N", R0, "T")))
    zsh = xtsh(p, c, "A", sA, R0, r0, "N", nN, kpA, Z0, zX)
    zD = c.st("simpld", [zsh], "%s e. %s" % (Z0, D2))
    vvD = c.st("syl2anc", [c.st("3jca", [sS, sR, sT], "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)), sG,
                           p.st("kvvd2", [], "( ( ( S e. %s /\\ R e. %s /\\ T e. %s ) /\\ G e. _V ) -> %s e. %s )" % (D1, D2, D3, VV, D2))], "%s e. %s" % (VV, D2))
    # positions
    KIT = lambda a: KIg("( B KAg %s )" % a, "R", "T")
    POS = lambda a: "( ( %s ` %s ) = %s /\\ ( %s ` %s ) = %s )" % (Z0, a, KIT(a), AWW, a, KIT(a))

    def pos(c4):
        ch4 = [c.H, c4.H]
        M4 = lambda lab, st: up(p, lab, st, ch4)
        cN = c4.get("c e. N")
        nN4 = M4(nN, "N e. _om")
        co = c4.st("syl2anc", [cN, nN4, p.st("elnn", [], "( ( c e. N /\\ N e. _om ) -> c e. _om )")], "c e. _om")
        ex = c4.st("syl2anc", [nN4, cN, p.st("nnsubsuc", [], "( ( N e. _om /\\ c e. N ) -> E. j e. N ( c +o suc j ) = N )")], "E. j e. N ( c +o suc j ) = N")
        c45 = Ctx(p, (c4.t, "j e. N"))
        c5 = Ctx(p, (c45.t, "( c +o suc j ) = N"))
        ch5 = ch4 + [c45.H, c5.H]
        M5 = lambda lab, st: up(p, lab, st, ch5)
        jN, cj = c5.get("j e. N"), c5.get("( c +o suc j ) = N")
        cN5 = up(p, cN, "c e. N", [c4.H, c45.H, c5.H])
        co5 = up(p, co, "c e. _om", [c4.H, c45.H, c5.H])
        jo = c5.st("syl2anc", [jN, M5(nN, "N e. _om"), p.st("elnn", [], "( ( j e. N /\\ N e. _om ) -> j e. _om )")], "j e. _om")
        SB = lambda o, k: "( ( %s +o suc %s ) = N -> ( B KAg %s ) = ( G ` %s ) )" % (o, k, o, k)
        r2 = p.st("rspc2v", [p.st("!cong", [], "( o = c -> ( %s <-> %s ) )" % (SB("o", "k"), SB("c", "k"))), p.st("!cong", [], "( k = j -> ( %s <-> %s ) )" % (SB("c", "k"), SB("c", "j")))],
                  "( ( c e. N /\\ j e. N ) -> ( %s -> %s ) )" % (SHGg, SB("c", "j")))
        sg = c5.st("mpd", [cj, c5.st("sylc", [c5.st("jca", [cN5, jN], "( c e. N /\\ j e. N )"), M5(shg, SHGg), r2], SB("c", "j"))], "( B KAg c ) = ( G ` j )")
        gj = rsp_at(p, c5, "k", "j", "N", lambda k: "( G ` %s ) e. KEx" % k, M5(gK, GKXg), jN)
        bk = c5.st("eqeltrd", [sg, gj], "( B KAg c ) e. KEx")
        nmj = rsp_at(p, c5, "k", "j", "N", lambda k: "( ( KNm ` ( G ` %s ) ) ` Y ) = 1o" % k, M5(nmG, NMGg), jN)
        km = p.st("kinmo", [], "( ( ( ( G ` j ) e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` ( G ` j ) ) ` Y ) = 1o ) /\\ ( S e. %s /\\ R e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) ) -> %s = %s )" % (
            D1, D2, D3, D3, AGRg, KIg("( G ` j )", "R", "T"), KIg("( G ` j )", "R", "U")))
        kin = c5.st("syl3anc", [c5.st("3jca", [gj, M5(sY, "Y e. ~P _om"), nmj], "( ( G ` j ) e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` ( G ` j ) ) ` Y ) = 1o )"),
                                c5.st("jca", [M5(sS, "S e. %s" % D1), M5(sR, "R e. %s" % D2)], "( S e. %s /\\ R e. %s )" % (D1, D2)),
                                c5.st("jca", [c5.st("jca", [M5(sT, "T e. %s" % D3), M5(sU, "U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3)), M5(agr, AGRg)], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGRg)), km],
                     "%s = %s" % (KIg("( G ` j )", "R", "T"), KIg("( G ` j )", "R", "U")))
        ITk = lambda k: "if ( ( G ` %s ) e. KEx , %s , (/) )" % (k, KIg("( G ` %s )" % k, "R", "T"))
        vv1 = c5.st("syl", [jo, p.st("fvmpt", [p.st("!cong", [], "( k = j -> %s = %s )" % (ITk("k"), ITk("j"))), p.st("eqid", [], "%s = %s" % (VV, VV)),
                                               p.st("ifex", [p.st("fvex", [], "%s e. _V" % KIg("( G ` j )", "R", "T")), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITk("j"))],
                                        "( j e. _om -> ( %s ` j ) = %s )" % (VV, ITk("j")))], "( %s ` j ) = %s" % (VV, ITk("j")))
        vvj = c5.st("eqtrd", [vv1, c5.st("iftrued", [gj], "%s = %s" % (ITk("j"), KIg("( G ` j )", "R", "T")))], "( %s ` j ) = %s" % (VV, KIg("( G ` j )", "R", "T")))
        zj = c5.st("syl3anc", [c5.st("jca", [M5(r0, "%s e. %s" % (R0, D2)), M5(vvD, "%s e. %s" % (VV, D2))], "( %s e. %s /\\ %s e. %s )" % (R0, D2, VV, D2)),
                               c5.st("3jca", [M5(nN, "N e. _om"), co5, jo], "( N e. _om /\\ c e. _om /\\ j e. _om )"), cj,
                               p.st("kppat", [], "( ( ( %s e. %s /\\ %s e. %s ) /\\ ( N e. _om /\\ c e. _om /\\ j e. _om ) /\\ ( c +o suc j ) = N ) -> ( %s ` c ) = ( %s ` j ) )" % (R0, D2, VV, D2, Z0, VV))],
                   "( %s ` c ) = ( %s ` j )" % (Z0, VV))
        kiaT = c5.st("fveq1d", [c5.st("fveq2d", [sg], "( KI ` ( B KAg c ) ) = ( KI ` ( G ` j ) )")], "%s = %s" % (KIT("c"), KIg("( G ` j )", "R", "T")))
        kiaU = c5.st("fveq1d", [c5.st("fveq2d", [sg], "( KI ` ( B KAg c ) ) = ( KI ` ( G ` j ) )")], "%s = %s" % (KIg("( B KAg c )", "R", "U"), KIg("( G ` j )", "R", "U")))
        p1 = c5.st("eqtr4d", [c5.st("eqtrd", [zj, vvj], "( %s ` c ) = %s" % (Z0, KIg("( G ` j )", "R", "T"))), kiaT], "( %s ` c ) = %s" % (Z0, KIT("c")))
        ITw = lambda o: "if ( ( B KAg %s ) e. KEx , %s , (/) )" % (o, KIg("( B KAg %s )" % o, "R", "U"))
        aw1 = c5.st("syl", [co5, p.st("fvmpt", [p.st("!cong", [], "( w = c -> %s = %s )" % (ITw("w"), ITw("c"))), p.st("eqid", [], "%s = %s" % (AWW, AWW)),
                                                p.st("ifex", [p.st("fvex", [], "%s e. _V" % KIg("( B KAg c )", "R", "U")), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITw("c"))],
                                         "( c e. _om -> ( %s ` c ) = %s )" % (AWW, ITw("c")))], "( %s ` c ) = %s" % (AWW, ITw("c")))
        aw2 = c5.st("eqtrd", [aw1, c5.st("iftrued", [bk], "%s = %s" % (ITw("c"), KIg("( B KAg c )", "R", "U")))], "( %s ` c ) = %s" % (AWW, KIg("( B KAg c )", "R", "U")))
        aw3 = c5.st("eqtr4d", [c5.st("eqtr4d", [c5.st("eqtrd", [aw2, kiaU], "( %s ` c ) = %s" % (AWW, KIg("( G ` j )", "R", "U"))), kin], "( %s ` c ) = %s" % (AWW, KIg("( G ` j )", "R", "T"))), kiaT],
                    "( %s ` c ) = %s" % (AWW, KIT("c")))
        pc = c5.st("jca", [p1, aw3], POS("c"))
        r = p.st("rexlimdva", [p.st("ex", [pc], "( %s -> ( ( c +o suc j ) = N -> %s ) )" % (c45.H, POS("c")))], "( %s -> ( E. j e. N ( c +o suc j ) = N -> %s ) )" % (c4.H, POS("c")))
        return c4.st("mpd", [ex, r], POS("c"))
    allpos = ral_intro(p, c, "c", "c", "N", POS, pos)

    def pos2(c4):
        pd = rsp_at(p, c4, "c", "d", "N", POS, up(p, allpos, "A. c e. N %s" % POS("c"), [c.H, c4.H]), c4.get("d e. N"))
        return c4.st("eqtr4d", [c4.st("simprd", [pd], "( %s ` d ) = %s" % (AWW, KIT("d"))), c4.st("simpld", [pd], "( %s ` d ) = %s" % (Z0, KIT("d")))], "( %s ` d ) = ( %s ` d )" % (AWW, Z0))
    aeq = ral_intro(p, c, "o", "d", "N", lambda o: "( %s ` %s ) = ( %s ` %s )" % (AWW, o, Z0, o), pos2)
    EXB = lambda a_, b_: "( A. o e. N ( %s ` o ) = ( %s ` o ) -> %s = %s )" % (b_, Z0, AW(a_, "N", b_), AW(a_, "N", Z0))
    kx = p.st("kawext", [], "( N e. _om -> ( %s e. %s -> A. a e. _V A. b e. %s %s ) )" % (Z0, D2, D2, EXB("a", "b")))
    kx1 = c.st("sylc", [nN, zD, kx], "A. a e. _V A. b e. %s %s" % (D2, EXB("a", "b")))
    ad2 = c.st("syl2anc", [c.st("3jca", [sS, sR, sU], "( S e. %s /\\ R e. %s /\\ U e. %s )" % (D1, D2, D3)), c.st("elexd", [sB], "B e. _V"),
                           p.st("kargsd2", [], "( ( ( S e. %s /\\ R e. %s /\\ U e. %s ) /\\ B e. _V ) -> %s e. %s )" % (D1, D2, D3, AWW, D2))], "%s e. %s" % (AWW, D2))
    kx2 = c.st("sylc", [c.st("jca", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % CUSg)], "%s e. _V" % CUSg), ad2], "( %s e. _V /\\ %s e. %s )" % (CUSg, AWW, D2)), kx1,
                        p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (CUSg, EXB("a", "b"), EXB(CUSg, "b"))), p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (AWW, EXB(CUSg, "b"), EXB(CUSg, AWW)))],
                             "( ( %s e. _V /\\ %s e. %s ) -> ( A. a e. _V A. b e. %s %s -> %s ) )" % (CUSg, AWW, D2, D2, EXB("a", "b"), EXB(CUSg, AWW)))], EXB(CUSg, AWW))
    awz = c.st("mpd", [aeq, kx2], "%s = %s" % (AW(CUSg, "N", AWW), AW(CUSg, "N", Z0)))
    apz = rsp_at(p, c, "q", Z0, XTg("A", "N", R0, "T"), lambda q: "%s = ( F ` %s )" % (AW(CUSg, "N", q), q), capp, zX)
    kiBz = c.st("eqtrd", [c.st("eqtrd", [kiB2, awz], "%s = %s" % (KIg("B", "R", "U"), AW(CUSg, "N", Z0))), apz], "%s = ( F ` %s )" % (KIg("B", "R", "U"), Z0))
    c.st("jca", [zX, kiBz], KSPF_C)
    p.done()


if __name__ == "__main__":
    gen_kspfi()
    open("k24j.msrc", "w").write("\n".join(kh.L) + "\n")
