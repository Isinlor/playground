#!/usr/bin/env python3
"""Step 4c, M3 (k40, sixth part), ported from k24i, k24j, k24l, k24m: the
label of the tree a constructor builds ( kmlabcb ), the value of a spine
headed by the name of former ` E ` ( kmspfi ), a branch of a label
( kmvyxt ), the value of former ` E ` at a level valuation ( kmvibs ) and
its body ( kmfibfd ).  Writes k40f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, FD, KPS, up
from k13c import AW, ral_intro, rsp_at
from k14c import KPV
from k15b import R0
from k15c import lw1o
from k15d import XTg, KIg, LL, xtsh
from k24a import ONE, KCU, KXT, SH, KSB, NY
from k24b import one_fd, kxtsh_q, labs
from k24h import KSP_H, CONC as KSP_C
from k40a import (mpr, Bo, DM, MUT as UT, MLB as LB, MLBbody as LBbody, MRP as RP, MVQ as VQ, MBR as BR, MVY as VY, MVYbody as VYbody,
                  MZR as ZR, MLAB as LAB, MWT as WT, MVI, MVIbody, MFI, MCY, MPAR)
from k40b import UTD3
from k40c import G3, G3R, KVQXT_H, KBR_H, g3_at, br_common, br_at
from k40d import HD, WTH
from k40e import ZRn, SNR, SRC, KZR_H, KVQEQ_H

Dq = mpr("D")
Pp, Mm, fo, Co = Dq["P"], Dq["M"], Dq["f"], Dq["C"]
Aa, Qq, uu = Dq["A"]("E"), Dq["Q"]("E"), Dq["u"]("E")
NN = "( %s +o %s )" % (Pp, Qq)
EVu = "( ( KEv ` %s ) ` S )" % Dq["u"]("(/)")


def CY(D, S, T, z):
    return MCY(D, S, T, z, "E")


def PAR(D, z):
    return MPAR(D, z, "E")


def FIb(D, S, T):
    return MFI(D, S, T, "E")


def VIB(D, T):
    return MVI(D, T, "E")


def VIBbody(D, T):
    return MVIbody(D, T, "E")


CJ, fJ, BJ = Co("J"), fo("J"), Bo("D", "J")


PF = "( %s +o %s )" % (Pp, fJ)


UTt = UT("D", "T")


SHv = SH("z", fJ)


SHw = "( w e. _om |-> ( z ` ( %s +o w ) ) )" % fJ


HSEM = "A. m e. %s ( %s /\\ %s )" % (KXT(CJ, Pp, "S", R0, "U"), tsub(SNR, {"Z": "m"}), tsub(SRC, {"Z": "m"}))


KLAB_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3),
          (("D e. _V", "J e. %s" % Mm, UTD3), "%s e. _om" % Pp, (G3, "%s e. KEx" % CJ, KPS(CJ, PF))),
          (HSEM, "z e. %s" % KXT(CJ, PF, "S", R0, "U")))


LABz = LAB("D", "J", "z")


ZRz = ZR("D", "J", "z")


KLAB_C = "( %s e. %s /\\ %s = %s )" % (LABz, LB("D", "S", "T", SHv), VQ("D", "S", "T", SHv, LABz), ZRz)


def gen_kmlabcb():
    p = P("kmlabcb", "The label of the tree built by a constructor is a label over the parameter valuation, with the blanked field valuation as its valuation.")
    c = Ctx(p, KLAB_H)
    g = c.get
    sS, sT, sU, sD, jM, ut, sP, g3, cK, kpc, hs, zX = (g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm), g(UTD3),
                                                                  g("%s e. _om" % Pp), g(G3), g("%s e. KEx" % CJ), g(KPS(CJ, PF)),
                                                                  g(HSEM), g("z e. %s" % KXT(CJ, PF, "S", R0, "U")))
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    m = {"R": R0, "T": "U", "E": CJ, "N": Pp, "K": fJ, "X": "z"}
    ks = kasm.apply(p, c, "kxtsplit", tinst(KSP_H, m), tsub(KSP_C, m), {"%s e. %s" % (R0, D2): r0, "%s e. KEx" % tsub("( ( KBd ` E ) ` N )", m): bK, "%s e. _om" % fJ: fO})
    cbv = p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( z ` ( %s +o w ) ) = ( z ` ( %s +o v ) ) )" % (fJ, fJ))], "%s = %s" % (SHw, SHv))
    s1 = c.st("simpld", [ks], "%s e. %s" % (SHw, KXT(CJ, Pp, "S", R0, "U")))
    XTv = KXT(BJ, fJ, "S", SHw, "U")
    s2 = c.st("simprd", [ks], "z e. %s" % XTv)
    # semantic hypotheses at the parameter valuation
    sem = rsp_at(p, c, "m", SHw, KXT(CJ, Pp, "S", R0, "U"), lambda mm: "( %s /\\ %s )" % (tsub(SNR, {"Z": mm}), tsub(SRC, {"Z": mm})), hs, s1)
    snr, src = c.st("simpld", [sem], tsub(SNR, {"Z": SHw})), c.st("simprd", [sem], tsub(SRC, {"Z": SHw}))
    zD = c.st("simpld", [kxtsh_q(p, c, CJ, cK, R0, r0, PF, c.st("syl2anc", [sP, fO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, fJ, PF))], "%s e. _om" % PF), kpc, "U", sU, "z", zX)],
              "z e. %s" % D2)
    shd = c.st("syl2anc", [zD, fO, p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, SHw, D2))], "%s e. %s" % (SHw, D2))
    kz = kasm.apply(p, c, "kmzrxt", tinst(KZR_H, {"Z": SHw}), "A. x e. %s %s e. %s" % (XTv, ZRn(fJ, "x"), KXT(BJ, fJ, "S", SHw, UTt)),
                    {"%s e. %s" % (SHw, D2): shd, "%s e. KEx" % BJ: bK, "%s e. _om" % fJ: fO, KPS(BJ, fJ): kpb, tsub(SNR, {"Z": SHw}): snr, tsub(SRC, {"Z": SHw}): src})
    assert ZRn(fJ, "z") == ZRz
    zr = rsp_at(p, c, "x", "z", XTv, lambda x: "%s e. %s" % (ZRn(fJ, x), KXT(BJ, fJ, "S", SHw, UTt)), kz, s2)
    XTU = KXT(BJ, fJ, "S", SHw, UTt)
    # the tuple lies in the iterated lambda
    ofd = one_fd(p, c)
    CT = "( ( S e. %s /\\ %s e. %s ) /\\ %s e. %s )" % (D1, UTt, D3, ONE, FD)
    BODY = lambda e, r: "( %s -> A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s ) )" % (KPS(e, fJ), KXT(e, fJ, "S", r, UTt), ONE, fJ, KCU(e, fJ, ONE, "S", r, UTt))
    kt = p.st("kcutu", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (fJ, CT, D2, BODY("e", "r")))
    al = c.st("sylc", [fO, c.st("jca", [c.st("jca", [sS, ut], "( S e. %s /\\ %s e. %s )" % (D1, UTt, D3)), ofd], CT), kt], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (BJ, BODY("e", "r"), BODY(BJ, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (SHw, BODY(BJ, "r"), BODY(BJ, SHw)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (BJ, SHw, D2, D2, BODY("e", "r"), BODY(BJ, SHw)))
    b1 = c.st("mpd", [kpb, c.st("sylc", [c.st("jca", [bK, shd], "( %s e. KEx /\\ %s e. %s )" % (BJ, SHw, D2)), al, r2], BODY(BJ, SHw))],
              "A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s )" % (XTU, ONE, fJ, KCU(BJ, fJ, ONE, "S", SHw, UTt)))
    b2 = rsp_at(p, c, "q", ZRz, XTU, lambda q: "( (/) e. ( %s ` %s ) -> ( %s KTu %s ) e. %s )" % (ONE, q, q, fJ, KCU(BJ, fJ, ONE, "S", SHw, UTt)), b1, zr)
    zd2 = c.st("simpld", [kxtsh_q(p, c, BJ, bK, SHw, shd, fJ, fO, kpb, UTt, ut, ZRz, zr)], "%s e. %s" % (ZRz, D2))
    o1 = c.st("syl", [zd2, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> 1o = 1o )" % ZRz), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                 "( %s e. %s -> ( %s ` %s ) = 1o )" % (ZRz, D2, ONE, ZRz))], "( %s ` %s ) = 1o" % (ONE, ZRz))
    e0 = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), o1], "(/) e. ( %s ` %s )" % (ONE, ZRz))
    TU = "( %s KTu %s )" % (ZRz, fJ)
    tin = c.st("mpd", [e0, b2], "%s e. %s" % (TU, KCU(BJ, fJ, ONE, "S", SHw, UTt)))
    LBB = LBbody("D", "S", "T", SHw)
    BOo = lambda o: KCU(Bo("D", o), fo(o), ONE, "S", SHw, UTt)
    ol = c.st("syl2anc", [jM, tin, p.st("opellaml", [p.st("!cong", [], "( o = J -> %s = %s )" % (BOo("o"), BOo("J")))], "( ( J e. %s /\\ %s e. %s ) -> <. J , %s >. e. %s )" % (Mm, TU, BOo("J"), TU, LBB))],
              "<. J , %s >. e. %s" % (TU, LBB))
    lv = c.st("syl22anc", [sD, c.st("elexd", [sS], "S e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [shd], "%s e. _V" % SHw),
                           p.st("kmlbval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (SHw, LB("D", "S", "T", SHw), LBB))], "%s = %s" % (LB("D", "S", "T", SHw), LBB))
    assert LABz == "<. J , %s >." % TU
    lab = c.st("eleqtrrd", [ol, lv], "%s e. %s" % (LABz, LB("D", "S", "T", SHw)))
    # its valuation
    jV = c.st("elexd", [jM], "J e. _V")
    tV = c.st("a1i", [p.st("ovex", [], "%s e. _V" % TU)], "%s e. _V" % TU)
    p1 = c.st("syl2anc", [jV, tV, p.st("op1stg", [], "( ( J e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = J )" % (TU, LABz))], "( 1st ` %s ) = J" % LABz)
    p2 = c.st("syl2anc", [jV, tV, p.st("op2ndg", [], "( ( J e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (TU, LABz, TU))], "( 2nd ` %s ) = %s" % (LABz, TU))
    o1s = "( 1st ` %s )" % LABz
    XQ1 = KXT(Bo("D", o1s), fo(o1s), "S", SHw, UTt)
    q1 = c.st("mpbird", [zr, c.st("syl", [p1, p.st("!cong", [], "( %s = J -> ( %s e. %s <-> %s e. %s ) )" % (o1s, ZRz, XQ1, ZRz, XTU))], "( %s e. %s <-> %s e. %s )" % (ZRz, XQ1, ZRz, XTU))],
              "%s e. %s" % (ZRz, XQ1))
    t0 = c.st("syl", [p1, p.st("!cong", [], "( %s = J -> ( %s KTu %s ) = %s )" % (o1s, ZRz, fo(o1s), TU))], "( %s KTu %s ) = %s" % (ZRz, fo(o1s), TU))
    t1 = c.st("eqtr4d", [p2, t0], "( 2nd ` %s ) = ( %s KTu %s )" % (LABz, ZRz, fo(o1s)))
    VQH = tinst(KVQXT_H, {"Z": SHw, "X": LABz})
    vqe = kasm.apply(p, c, "kmvqeq", (VQH, tsub("Q e. %s" % KXT(Bo("D", "( 1st ` X )"), fo("( 1st ` X )"), "S", "Z", UTt), {"Z": SHw, "X": LABz, "Q": ZRz}),
                                     tsub("( 2nd ` X ) = ( Q KTu %s )" % fo("( 1st ` X )"), {"Z": SHw, "X": LABz, "Q": ZRz})),
                     "%s = %s" % (VQ("D", "S", "T", SHw, LABz), ZRz),
                     {"%s e. %s" % (SHw, D2): shd, "%s e. %s" % (LABz, LB("D", "S", "T", SHw)): lab, "%s e. %s" % (ZRz, XQ1): q1, "( 2nd ` %s ) = ( %s KTu %s )" % (LABz, ZRz, fo(o1s)): t1})
    ev = c.st("a1i", [cbv], "%s = %s" % (SHw, SHv))
    labv = c.st("mpbid", [lab, c.st("syl", [ev, p.st("!cong", [], "( %s = %s -> ( %s e. %s <-> %s e. %s ) )" % (SHw, SHv, LABz, LB("D", "S", "T", SHw), LABz, LB("D", "S", "T", SHv)))],
                                     "( %s e. %s <-> %s e. %s )" % (LABz, LB("D", "S", "T", SHw), LABz, LB("D", "S", "T", SHv)))], "%s e. %s" % (LABz, LB("D", "S", "T", SHv)))
    vqv = c.st("eqtr3d", [c.st("syl", [ev, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SHw, SHv, VQ("D", "S", "T", SHw, LABz), VQ("D", "S", "T", SHv, LABz)))],
                                 "%s = %s" % (VQ("D", "S", "T", SHw, LABz), VQ("D", "S", "T", SHv, LABz))), vqe], "%s = %s" % (VQ("D", "S", "T", SHv, LABz), ZRz))
    c.st("jca", [labv, vqv], KLAB_C)
    p.done()


ARGSw = lambda b, r, t: "( w e. _om |-> if ( ( %s KAg w ) e. KEx , %s , (/) ) )" % (b, KIg("( %s KAg w )" % b, r, t))


ARGSo = lambda b, r, t: "( o e. _om |-> if ( ( %s KAg o ) e. KEx , %s , (/) ) )" % (b, KIg("( %s KAg o )" % b, r, t))


CUSg = "( ( KCu ` A ) ` <. N , <. F , <. S , <. %s , T >. >. >. >. )" % R0


Ih = Dq["I"]("E")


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


def gen_kmspfi():
    p = P("kmspfi", "The value of an application spine headed by a constant whose value is an iterated lambda, at arguments whose values lie in the binder domains.")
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


X1 = "( 1st ` X )"


K1 = "( 1st ` Y )"


DMy = DM("D", X1, K1)


NYy = NY(DMy)


VQX = VQ("D", "S", "T", "Z", "X")


SHy = SH(VQX, KSB(fo(X1), K1))


UTt = UT("D", "T")


XTy = KXT(DMy, NYy, "S", SHy, UTt)


VYy = VY("D", "S", "T", "Z", "<. X , Y >.")


KVYXT_H = (KBR_H, "Y e. ( %s \" { X } )" % BR("D", "S", "T", "Z"))


KVYXT_C = "( ( Y = <. %s , ( 2nd ` Y ) >. /\\ %s e. %s ) /\\ ( %s e. %s /\\ ( 2nd ` Y ) = ( %s KTu %s ) ) )" % (K1, K1, RP("D", X1), VYy, XTy, VYy, NYy)


def gen_kmvyxt():
    p = P("kmvyxt", "A branch of a label is a recursive position paired with the tuple of the valuation ` KVy ` , which is reached through the binders of that position's domain.")
    c = Ctx(p, KVYXT_H)
    g = c.get
    com = br_common(p, c)
    L = labs(com)
    yB = g("Y e. ( %s \" { X } )" % BR("D", "S", "T", "Z"))
    from k40c import INNER
    IN = INNER("X")
    yI = c.st("eleqtrd", [yB, L["bim"]], "Y e. %s" % IN)
    INb = lambda k: KCU(DM("D", X1, k), NY(DM("D", X1, k)), ONE, "S", SH(VQX, KSB(fo(X1), k)), UTt)
    assert IN == "LamL k e. %s %s" % (RP("D", X1), INb("k"))
    li = c.st("syl", [yI, p.st("lamlinv", [p.st("!cong", [], "( k = %s -> %s = %s )" % (K1, INb("k"), INb(K1)))],
                                "( Y e. %s -> ( Y = <. %s , ( 2nd ` Y ) >. /\\ ( %s e. %s /\\ ( 2nd ` Y ) e. %s ) ) )" % (IN, K1, K1, RP("D", X1), INb(K1)))],
              "( Y = <. %s , ( 2nd ` Y ) >. /\\ ( %s e. %s /\\ ( 2nd ` Y ) e. %s ) )" % (K1, K1, RP("D", X1), INb(K1)))
    yeq = c.st("simpld", [li], "Y = <. %s , ( 2nd ` Y ) >." % K1)
    kR = c.st("simprld", [li], "%s e. %s" % (K1, RP("D", X1)))
    tC = c.st("simprrd", [li], "( 2nd ` Y ) e. %s" % INb(K1))
    b = br_at(p, c, L, K1, kR, sbk="ksbkg")
    io = c.st("syl3anc", [c.st("3jca", [L["sS"], b["shd"], L["ut"]], "( S e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, SHy, D2, UTt, D3)),
                          c.st("3jca", [b["dK"], b["nY"], b["kpd"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DMy, NYy, KPS(DMy, NYy, "j"))), tC,
                          p.st("kxtio", [], "( ( ( S e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( 2nd ` Y ) e. %s ) -> ( %s e. %s /\\ ( 2nd ` Y ) = ( %s KTu %s ) ) )" % (
                              D1, SHy, D2, UTt, D3, DMy, NYy, KPS(DMy, NYy, "j"), INb(K1), "( iota_ q e. %s ( 2nd ` Y ) = ( q KTu %s ) )" % (XTy, NYy), XTy, "( iota_ q e. %s ( 2nd ` Y ) = ( q KTu %s ) )" % (XTy, NYy), NYy))],
              "( %s e. %s /\\ ( 2nd ` Y ) = ( %s KTu %s ) )" % ("( iota_ q e. %s ( 2nd ` Y ) = ( q KTu %s ) )" % (XTy, NYy), XTy, "( iota_ q e. %s ( 2nd ` Y ) = ( q KTu %s ) )" % (XTy, NYy), NYy))
    IOy = "( iota_ q e. %s ( 2nd ` Y ) = ( q KTu %s ) )" % (XTy, NYy)
    # the value of KVy at <. X , Y >.
    PR = "<. X , Y >."
    xV, yV = c.st("elexd", [g("X e. %s" % LB("D", "S", "T", "Z"))], "X e. _V"), c.st("elexd", [yB], "Y e. _V")
    vb = VYbody("D", "S", "T", "Z", PR)
    vyv = c.st("syl", [c.st("jca", [c.st("jca", [g("D e. _V"), c.st("elexd", [L["sS"]], "S e. _V")], "( D e. _V /\\ S e. _V )"),
                                    c.st("3jca", [c.st("elexd", [g("T e. %s" % D3)], "T e. _V"), c.st("elexd", [L["sZ"]], "Z e. _V"), c.st("a1i", [p.st("opex", [], "%s e. _V" % PR)], "%s e. _V" % PR)],
                                         "( T e. _V /\\ Z e. _V /\\ %s e. _V )" % PR)], "( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) )" % PR),
                      p.st("kmvyval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) ) -> %s = %s )" % (PR, VYy, vb))], "%s = %s" % (VYy, vb))
    o1 = c.st("syl2anc", [xV, yV, p.st("op1stg", [], "( ( X e. _V /\\ Y e. _V ) -> ( 1st ` %s ) = X )" % PR)], "( 1st ` %s ) = X" % PR)
    o2 = c.st("syl2anc", [xV, yV, p.st("op2ndg", [], "( ( X e. _V /\\ Y e. _V ) -> ( 2nd ` %s ) = Y )" % PR)], "( 2nd ` %s ) = Y" % PR)
    vb1 = vb.replace("( 1st ` %s )" % PR, "X")
    e1 = c.st("syl", [o1, p.st("!cong", [], "( ( 1st ` %s ) = X -> %s = %s )" % (PR, vb, vb1))], "%s = %s" % (vb, vb1))
    vb2 = vb1.replace("( 2nd ` %s )" % PR, "Y")
    assert vb2 == IOy, (vb2, IOy)
    e2 = c.st("syl", [o2, p.st("!cong", [], "( ( 2nd ` %s ) = Y -> %s = %s )" % (PR, vb1, vb2))], "%s = %s" % (vb1, vb2))
    vy = c.st("eqtrd", [c.st("eqtrd", [vyv, e1], "%s = %s" % (VYy, vb1)), e2], "%s = %s" % (VYy, IOy))
    GL = lambda v: "( %s e. %s /\\ ( 2nd ` Y ) = ( %s KTu %s ) )" % (v, XTy, v, NYy)
    g2 = c.st("mpbird", [io, c.st("syl", [vy, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (VYy, IOy, GL(VYy), GL(IOy)))], "( %s <-> %s )" % (GL(VYy), GL(IOy)))], GL(VYy))
    c.st("jca", [c.st("jca", [yeq, kR], "( Y = <. %s , ( 2nd ` Y ) >. /\\ %s e. %s )" % (K1, K1, RP("D", X1))), g2], KVYXT_C)
    p.done()


FI = FIb("D", "S", "T")


CUS = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (Aa, NN, FI, R0)


def gen_kmvibs():
    p = P("kmvibs", "The value of the type former at a level valuation.")
    c = Ctx(p, ("S e. %s" % D1, "D e. _V", ("T e. _V", "E e. _V")))
    sS, sD, tV = c.get("S e. %s" % D1), c.get("D e. _V"), c.get("T e. _V")
    vi = c.st("syl3anc", [sD, tV, c.get("E e. _V"), p.st("kmvival", [], "( ( D e. _V /\\ T e. _V /\\ E e. _V ) -> %s = %s )" % (VIB("D", "T"), VIBbody("D", "T")))], "%s = %s" % (VIB("D", "T"), VIBbody("D", "T")))
    body_s = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , T >. >. >. >. )" % (Aa, NN, FIb("D", "s", "T"), R0)
    f1 = c.st("fveq1d", [vi], "( %s ` S ) = ( %s ` S )" % (VIB("D", "T"), VIBbody("D", "T")))
    f2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (body_s, CUS)), p.st("eqid", [], "%s = %s" % (VIBbody("D", "T"), VIBbody("D", "T"))), p.st("fvex", [], "%s e. _V" % CUS)],
                                  "( S e. %s -> ( %s ` S ) = %s )" % (D1, VIBbody("D", "T"), CUS))], "( %s ` S ) = %s" % (VIBbody("D", "T"), CUS))
    c.st("eqtrd", [f1, f2], "( %s ` S ) = %s" % (VIB("D", "T"), CUS))
    p.done()


KFIBFD_H = (HD[0], (HD[1], "%s e. _om" % Qq), ((G3, G3R), "%s e. _om" % Mm))


def gen_kmfibfd():
    p = P("kmfibfd", "The body of the type former's value is a function from valuations to ` LW ` .")
    c = Ctx(p, KFIBFD_H)
    CYz = lambda z: CY("D", "S", "T", z)
    FV = lambda z: "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVu, CYz(z), CYz(z))
    c2 = Ctx(p, (c.t, "z e. %s" % D2))
    zD = c2.get("z e. %s" % D2)
    pz = c2.st("syl2anc", [zD, c2.get("%s e. _om" % Qq), p.st("kshncl", [], "( ( z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, Qq, PAR("D", "z"), D2))], "%s e. %s" % (PAR("D", "z"), D2))
    wlw = kasm.apply(p, c2, "kmwtlw", tinst(WTH, {"Z": PAR("D", "z")}), "%s e. LW" % WT("D", "S", "T", PAR("D", "z")), {"%s e. %s" % (PAR("D", "z"), D2): pz})
    ss = kasm.apply(p, c2, "kmcyss", (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), "z e. %s" % D2), "%s C_ %s" % (CYz("z"), WT("D", "S", "T", PAR("D", "z"))), {"z e. %s" % D2: zD})
    fl = c2.st("syl3anc", [c2.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ"), wlw, ss,
                           p.st("gruss", [], "( ( LW e. Univ /\\ %s e. LW /\\ %s C_ %s ) -> %s e. LW )" % (WT("D", "S", "T", PAR("D", "z")), CYz("z"), WT("D", "S", "T", PAR("D", "z")), CYz("z")))],
               "%s e. LW" % CYz("z"))
    i1 = c2.st("a1i", [p.st("ifcli", [p.st("lw0", [], "(/) e. LW"), lw1o(p)], "if ( %s = (/) , (/) , 1o ) e. LW" % CYz("z"))], "if ( %s = (/) , (/) , 1o ) e. LW" % CYz("z"))
    fvl = c2.st("ifcld", [i1, fl], "%s e. LW" % FV("z"))
    ff = p.st("fmptd", [fvl, p.st("eqid", [], "%s = %s" % (FI, FI))], "( %s -> %s : %s --> LW )" % (c.H, FI, D2))
    m = c.st("a1i", [p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FI, FD, FI, D2))], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FI, FD, FI, D2))
    m2 = c.st("mp2ani", [m, p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2)], "( %s e. %s <-> %s : %s --> LW )" % (FI, FD, FI, D2))
    c.st("mpbird", [ff, m2], "%s e. %s" % (FI, FD))
    p.done()


if __name__ == "__main__":
    gen_kmlabcb()
    gen_kmspfi()
    gen_kmvyxt()
    gen_kmvibs()
    gen_kmfibfd()
    open("k40f.msrc", "w").write("\n".join(kh.L) + "\n")
