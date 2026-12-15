#!/usr/bin/env python3
"""Step 4d (k84, sixth part): ` GI ` undoes ` GG ` on a valuation of an
auxiliary constructor's fields (v1).  kontgif, one field: at an auxiliary
field the value is a coherent tree of the target former (` krecdom ` ) and
` GI ` 's preimage of its conversion is the tree (` ktoinj ` , ` riota2 ` ),
elsewhere both maps are the identity on ` LW ` .  kontgi: so ` kontyp ` 's
body argument ` WH ` at the ` GG ` -converted and rebased valuation ` Q ` is
` Q ` (` ksbreg ` , ` krbrb ` ).  Writes k84f.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import up, rw, eq_sub
from k13c import rsp_at, ral_intro
from k24a import ROOT
from k40a import TGK
from k40c import G3, g3_at
from k42c import BJ
from k42d import RPJ, fJ, PRs, Mm, dmK
from k63a import D1, D2, D3, DM_
from k64a import KTO, IL, GG, GGb, COND, KF, CVG
from k64b import RB
from k69a import KRBRB_H, KRBRB_C
from k65b import AUX, gg_at, gg_il
from k66b import COt, RF, RXt, Glob, PJL0, WTt
from k67c import KTOINJ_H, KTOINJ_C, HI, HIP
from k68b import KRECDOM_H, KRECDOM_C, VNIK
from k69a import VNI
from k69b import QT, PFQ, GI, GIb, PI, CVI, gi_at, gi_il, xtsh_l, pj_at
from k70c import WH
from k84e import FX, XH, KONTG_CTX, common_g
del kh.L[:]

KONTGIF_H = (KONTG_CTX, "%s e. %s" % (FX, fJ))
GIGb = lambda k: "( ( %s ` %s ) ` ( ( %s ` %s ) ` %s ) ) = %s" % (GI, k, GG, k, QT(k), QT(k))
KONTGIF_C = GIGb(FX)
HQ = RB(CVG(fJ, "Q"), fJ, "Z")
CG1 = tsub(CVG(fJ, "Q"), {"i": "i1"})
HQ1 = tsub(HQ, {"u": "u1", "i": "i1"})
assert HQ.split().count("u") == 4 and HQ.split().count("i") == 5 and not set(["u1", "i1"]) & set(HQ.split())
assert HQ1 == tsub(RB(CG1, fJ, "Z"), {"u": "u1"})
KONTGI_C = "%s = Q" % WH(HQ1)
assert WH(HQ1) == RB(CVI(fJ, HQ1), fJ, "Z")


def gen_kontgif():
    p = P("kontgif", "v1: at each field of a valuation of an auxiliary constructor's fields, ` GI ` undoes ` GG ` .")
    c0 = Ctx(p, KONTG_CTX)
    G0 = Glob(p, c0)
    c = Ctx(p, (c0.t, KONTGIF_H[1]))
    assert c.H == tstr(KONTGIF_H)
    Y = QT(FX)
    # an auxiliary field
    ca = Ctx(p, (c.t, AUX(FX)))
    cha = [c0.H, c.H, ca.H]
    g = ca.get
    cm = common_g(p, ca)
    ax = g(AUX(FX))
    tR = ca.st("simpld", [ax], "%s e. %s" % (FX, RPJ))
    TG = TGK("D", "J", FX)
    nN = ca.st("simprd", [ax], "-. %s e. N" % TG)
    co = ca.st("jca", [tR, ca.st("jca", [g("-. %s" % PRs), nN], "( -. %s /\\ -. %s e. N )" % (PRs, TG))], COND(FX))
    gk = ca.st("eqtrd", [gg_at(p, ca, FX, cm["tO"]), ca.st("iftrued", [co], "%s = %s" % (GGb(FX), KF))], "( %s ` %s ) = %s" % (GG, FX, KF))
    kfa = ca.st("syl2anc", [cm["qtl"], ca.st("a1i", [p.st("fvex", [], "%s e. _V" % KTO(Y))], "%s e. _V" % KTO(Y)),
                            p.st("fvmptg", [p.st("!cong", [], "( w' = %s -> %s = %s )" % (Y, KTO("w'"), KTO(Y))), p.st("eqid", [], "%s = %s" % (KF, KF))],
                                 "( ( %s e. LW /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (Y, KTO(Y), KF, Y, KTO(Y)))], "( %s ` %s ) = %s" % (KF, Y, KTO(Y)))
    vK = ca.st("eqtrd", [ca.st("fveq1d", [gk], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GG, FX, Y, KF, Y)), kfa], "( ( %s ` %s ) ` %s ) = %s" % (GG, FX, Y, KTO(Y)))
    # the value is a coherent tree of the target former
    TGF = "A. k e. %s %s e. dom ( 1st ` D )" % (RPJ, TGK("D", "J", "k"))
    pj = pj_at(p, ca, set(PJL0))
    tgD = rsp_at(p, ca, "k", FX, RPJ, lambda k: "%s e. dom ( 1st ` D )" % TGK("D", "J", k), pj[TGF], tR)
    mR = {"K": FX, "H": PFQ(FX)}
    VNIt = tinst(VNIK, mR)
    assert VNIt == "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % TG
    vn = rsp_at(p, ca, "e", TG, "dom ( 1st ` D )", lambda e: "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % e, g(VNI), tgD)
    fr = dict(pj)
    fr.update({"%s e. %s" % (FX, RPJ): tR, "%s e. %s" % (PFQ(FX), D2): cm["pfD"], VNIt: vn})
    KRH = tinst(KRECDOM_H, mR)
    miss = kasm.missing(ca, KRH, fr)
    assert not miss, [m_[:200] for m_ in miss]
    kr = kasm.apply(p, ca, "krecdom", KRH, tinst(KRECDOM_C, mR), fr)
    assert dmK(FX) == DM_(BJ, FX)
    REC = "{ t e. %s | %s = <. %s , (/) >. }" % (COt, RXt(ROOT("t")), TG)
    assert tinst(KRECDOM_C, mR) == "%s = %s" % (cm["KX"], REC)
    qR = ca.st("eleqtrd", [cm["kx"], kr], "%s e. %s" % (Y, REC))
    CND = lambda w: "%s = <. %s , (/) >." % (RXt(ROOT(w)), TG)
    er = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (Y, CND("t"), CND(Y)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (Y, REC, Y, COt, CND(Y)))
    both = ca.st("sylib", [qR, er], "( %s e. %s /\\ %s )" % (Y, COt, CND(Y)))
    yC = ca.st("simpld", [both], "%s e. %s" % (Y, COt))
    rx = ca.st("simprd", [both], CND(Y))
    o1 = p.st("op1st", [p.st("fvex", [], "%s e. _V" % TG), p.st("0ex", [], "(/) e. _V")], "( 1st ` <. %s , (/) >. ) = %s" % (TG, TG))
    assert RF(Y) == "( 1st ` %s )" % RXt(ROOT(Y))
    rf = ca.st("eqtrd", [ca.st("fveq2d", [rx], "%s = ( 1st ` <. %s , (/) >. )" % (RF(Y), TG)), ca.st("a1i", [o1], "( 1st ` <. %s , (/) >. ) = %s" % (TG, TG))], "%s = %s" % (RF(Y), TG))
    # its conversion is in LW
    V3a, V3b = "( D e. _V /\\ S e. _V /\\ T e. _V )", "( Z e. _V /\\ N e. _V /\\ M e. _V )"
    V6 = "( %s /\\ %s )" % (V3a, V3b)
    v6 = ca.st("jca", [ca.st("3jca", [up(p, G0.vD, "D e. _V", cha), up(p, G0.vS, "S e. _V", cha), up(p, G0.vT, "T e. _V", cha)], V3a),
                       ca.st("3jca", [up(p, G0.vZ, "Z e. _V", cha), g("N e. _V"), g("M e. _V")], V3b)], V6)
    tW = ca.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), cha), yC], "%s e. %s" % (Y, WTt))
    kL = ca.st("syl2anc", [v6, tW, p.st("ktolw", [], "( ( %s /\\ %s e. %s ) -> %s e. LW )" % (V6, Y, WTt, KTO(Y)))], "%s e. LW" % KTO(Y))
    # GI at the field is the preimage map
    g1 = ca.st("eqtrd", [gi_at(p, ca, FX, cm["tO"]), ca.st("iftrued", [ax], "%s = %s" % (GIb(FX), PI(FX)))], "( %s ` %s ) = %s" % (GI, FX, PI(FX)))
    PSI = lambda v: "( %s = %s /\\ %s = %s )" % (RF(v), TG, KTO(v), KTO(Y))
    RIw = lambda w: "( iota_ t' e. %s ( %s = %s /\\ %s = %s ) )" % (COt, RF("t'"), TG, KTO("t'"), w)
    assert PI(FX) == "( z' e. LW |-> %s )" % RIw("z'")
    PIV = RIw(KTO(Y))
    assert PIV == "( iota_ t' e. %s %s )" % (COt, PSI("t'"))
    g2 = ca.st("syl", [kL, p.st("fvmpt", [p.st("!cong", [], "( z' = %s -> %s = %s )" % (KTO(Y), RIw("z'"), PIV)), p.st("eqid", [], "%s = %s" % (PI(FX), PI(FX))), p.st("riotaex", [], "%s e. _V" % PIV)],
                                       "( %s e. LW -> ( %s ` %s ) = %s )" % (KTO(Y), PI(FX), KTO(Y), PIV))], "( %s ` %s ) = %s" % (PI(FX), KTO(Y), PIV))
    # the preimage is the tree: KTo is injective on the target former's trees
    tij = kasm.apply(p, ca, "ktoinj", KTOINJ_H, KTOINJ_C, {})
    yI = ca.st("sseldd", [tij, yC], "%s e. %s" % (Y, HI))
    hp = ca.st("sylib", [yI, p.st("elab", [p.st("fvex", [], "%s e. _V" % Y), p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (Y, HIP("w"), HIP(Y)))],
                                   "( %s e. %s <-> %s )" % (Y, HI, HIP(Y)))], HIP(Y))
    hp2, H2 = rw(p, ca, hp, HIP(Y), rf, RF(Y), TG)
    BIM = lambda v: "( %s -> %s = %s )" % (PSI(v), v, Y)
    assert H2 == "( -. %s e. N -> A. v e. %s %s )" % (TG, COt, BIM("v")), H2[:300]
    al = ca.st("mpd", [nN, hp2], "A. v e. %s %s" % (COt, BIM("v")))
    used = set(ca.H.split()) | set(PSI("t'").split())
    XV = [v_ for v_ in ("t0", "z0", "d0", "l0", "e0", "h0", "j0") if v_ not in used][0]
    c7 = Ctx(p, (ca.t, "%s e. %s" % (XV, COt)))
    xC = c7.get("%s e. %s" % (XV, COt))
    c8 = Ctx(p, (c7.t, PSI(XV)))
    im = rsp_at(p, c8, "v", XV, COt, BIM, up(p, al, "A. v e. %s %s" % (COt, BIM("v")), [ca.H, c7.H, c8.H]), up(p, xC, "%s e. %s" % (XV, COt), [c7.H, c8.H]))
    f8 = c8.st("mpd", [c8.get(PSI(XV)), im], "%s = %s" % (XV, Y))
    i1 = p.st("ex", [f8], "( %s -> ( %s -> %s = %s ) )" % (c7.H, PSI(XV), XV, Y))
    psy = ca.st("jca", [rf, ca.st("a1i", [p.st("eqid", [], "%s = %s" % (KTO(Y), KTO(Y)))], "%s = %s" % (KTO(Y), KTO(Y)))], PSI(Y))
    c9 = Ctx(p, (c7.t, "%s = %s" % (XV, Y)))
    f9 = c9.st("mpbird", [up(p, psy, PSI(Y), [ca.H, c7.H, c9.H]), c9.st("syl", [c9.get("%s = %s" % (XV, Y)), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XV, Y, PSI(XV), PSI(Y)))],
                                                                     "( %s <-> %s )" % (PSI(XV), PSI(Y)))], PSI(XV))
    i2 = p.st("ex", [f9], "( %s -> ( %s = %s -> %s ) )" % (c7.H, XV, Y, PSI(XV)))
    bi = c7.st("impbid", [i1, i2], "( %s <-> %s = %s )" % (PSI(XV), XV, Y))
    RBI = "A. %s e. %s ( %s <-> %s = %s )" % (XV, COt, PSI(XV), XV, Y)
    ral = p.st("ralrimiva", [bi], "( %s -> %s )" % (ca.H, RBI))
    EU1 = "E! %s e. %s %s" % (XV, COt, PSI(XV))
    EU2 = "E! t' e. %s %s" % (COt, PSI("t'"))
    ru = ca.st("syl2anc", [yC, ral, p.st("reu6i", [], "( ( %s e. %s /\\ %s ) -> %s )" % (Y, COt, RBI, EU1))], EU1)
    cb = p.st("cbvreuvw", [p.st("!cong", [], "( %s = t' -> ( %s <-> %s ) )" % (XV, PSI(XV), PSI("t'")))], "( %s <-> %s )" % (EU1, EU2))
    ru2 = ca.st("sylib", [ru, cb], EU2)
    r2 = p.st("riota2", [p.st("!cong", [], "( t' = %s -> ( %s <-> %s ) )" % (Y, PSI("t'"), PSI(Y)))], "( ( %s e. %s /\\ %s ) -> ( %s <-> %s = %s ) )" % (Y, COt, EU2, PSI(Y), PIV, Y))
    pv = ca.st("mpbid", [psy, ca.st("syl2anc", [yC, ru2, r2], "( %s <-> %s = %s )" % (PSI(Y), PIV, Y))], "%s = %s" % (PIV, Y))
    s1 = ca.st("fveq2d", [vK], "( ( %s ` %s ) ` ( ( %s ` %s ) ` %s ) ) = ( ( %s ` %s ) ` %s )" % (GI, FX, GG, FX, Y, GI, FX, KTO(Y)))
    s2 = ca.st("fveq1d", [g1], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GI, FX, KTO(Y), PI(FX), KTO(Y)))
    ra = ca.st("eqtrd", [ca.st("eqtrd", [ca.st("eqtrd", [s1, s2], "( ( %s ` %s ) ` ( ( %s ` %s ) ` %s ) ) = ( %s ` %s )" % (GI, FX, GG, FX, Y, PI(FX), KTO(Y))), g2],
                                         "( ( %s ` %s ) ` ( ( %s ` %s ) ` %s ) ) = %s" % (GI, FX, GG, FX, Y, PIV)), pv], KONTGIF_C)
    # a field without a block former: both maps are the identity on LW
    cn = Ctx(p, (c.t, "-. %s" % AUX(FX)))
    cmn = common_g(p, cn)
    nax = cn.get("-. %s" % AUX(FX))
    il = cn.st("syl", [cmn["qtl"], p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (Y, IL, Y, Y))], "( %s ` %s ) = %s" % (IL, Y, Y))
    n1 = cn.st("eqtrd", [cn.st("fveq1d", [gg_il(p, cn, FX, cmn["tO"], nax)], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GG, FX, Y, IL, Y)), il], "( ( %s ` %s ) ` %s ) = %s" % (GG, FX, Y, Y))
    n2 = cn.st("fveq2d", [n1], "( ( %s ` %s ) ` ( ( %s ` %s ) ` %s ) ) = ( ( %s ` %s ) ` %s )" % (GI, FX, GG, FX, Y, GI, FX, Y))
    n3 = cn.st("eqtrd", [cn.st("fveq1d", [gi_il(p, cn, FX, cmn["tO"], nax)], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GI, FX, Y, IL, Y)), il], "( ( %s ` %s ) ` %s ) = %s" % (GI, FX, Y, Y))
    rn = cn.st("eqtrd", [n2, n3], KONTGIF_C)
    p.st("pm2.61dan", [ra, rn], "( %s -> %s )" % (c.H, KONTGIF_C))
    p.done()


def gen_kontgi():
    p = P("kontgi", "v1: ` kontyp ` 's body argument at the ` GG ` -converted and rebased valuation of an auxiliary constructor's fields is the valuation.")
    c = Ctx(p, KONTG_CTX)
    g = c.get
    sS, sU, sZ = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2)
    fO, bK, kpb = g3_at(p, c, "J", g("J e. %s" % Mm), g(G3))
    qs = xtsh_l(p, c, BJ, bK, "Z", sZ, fJ, fO, kpb, "S", sS, "U", sU, "Q", g("Q e. %s" % XH))
    qD = c.st("simpld", [qs], "Q e. %s" % D2)
    SHT = "A. t e. _om ( Q ` ( %s +o t ) ) = ( Z ` t )" % fJ
    SHW = "A. w e. _om ( Q ` ( %s +o w ) ) = ( Z ` w )" % fJ
    shw = c.st("sylib", [c.st("simprd", [qs], SHT), p.st("cbvralvw", [p.st("!cong", [], "( t = w -> ( ( Q ` ( %s +o t ) ) = ( Z ` t ) <-> ( Q ` ( %s +o w ) ) = ( Z ` w ) ) )" % (fJ, fJ))],
                                                        "( %s <-> %s )" % (SHT, SHW))], SHW)
    # GI undoes GG at every field
    GIA = "A. k e. %s %s" % (fJ, GIGb("k"))

    def pk(ck):
        return kasm.apply(p, ck, "kontgif", KONTGIF_H, KONTGIF_C, {})
    gia = ral_intro(p, c, "k", FX, fJ, GIGb, pk)
    # the conversions at a field below fJ
    used = set(c.H.split()) | set(HQ1.split()) | set(GI.split())
    XV = [v_ for v_ in ("x", "a'", "b'", "d'", "f'", "g'", "h'", "l'", "m'", "p'", "t0", "z0") if v_ not in used][0]
    IFI = lambda j: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) ) , ( %s ` %s ) )" % (j, fJ, GI, fJ, j, HQ1, j, HQ1, j)
    IFG = lambda j: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( Q ` %s ) ) , ( Q ` %s ) )" % (j, fJ, GG, fJ, j, j, j)
    IFR = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( Z ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, CG1, u, u, fJ)
    CI = CVI(fJ, HQ1)
    assert CI == "( i e. _om |-> %s )" % IFI("i") and CG1 == "( i1 e. _om |-> %s )" % IFG("i1") and HQ1 == "( u1 e. _om |-> %s )" % IFR("u1")
    AGb = lambda x: "( %s ` %s ) = ( Q ` %s )" % (CI, x, x)

    def px(cx):
        ch = [c.H, cx.H]
        L = lambda lab, st: up(p, lab, st, ch)
        xF = cx.get("%s e. %s" % (XV, fJ))
        xO = cx.st("syl2anc", [xF, L(fO, "%s e. _om" % fJ), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (XV, fJ, fJ, XV))], "%s e. _om" % XV)
        KS = "( KSb ` <. %s , suc %s >. )" % (fJ, XV)
        ksb = cx.st("syl2anc", [L(fO, "%s e. _om" % fJ), xF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJ, XV, fJ, KS, fJ, fJ, KS, XV))],
                    "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (KS, fJ, fJ, KS, XV))
        ksF = cx.st("simpld", [ksb], "%s e. %s" % (KS, fJ))
        ksq = cx.st("simprd", [ksb], "( KSb ` <. %s , suc %s >. ) = %s" % (fJ, KS, XV))
        # CI at the field
        v1 = p.st("ifex", [p.st("fvex", [], "( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) ) e. _V" % (GI, fJ, XV, HQ1, XV)), p.st("fvex", [], "( %s ` %s ) e. _V" % (HQ1, XV))], "%s e. _V" % IFI(XV))
        f1 = cx.st("syl", [xO, p.st("fvmpt", [p.st("!cong", [], "( i = %s -> %s = %s )" % (XV, IFI("i"), IFI(XV))), p.st("eqid", [], "%s = %s" % (CI, CI)), v1],
                                         "( %s e. _om -> ( %s ` %s ) = %s )" % (XV, CI, XV, IFI(XV)))], "( %s ` %s ) = %s" % (CI, XV, IFI(XV)))
        AI = "( ( %s ` %s ) ` ( %s ` %s ) )" % (GI, KS, HQ1, XV)
        f2 = cx.st("iftrued", [xF], "%s = %s" % (IFI(XV), AI))
        # HQ at the field
        v2 = p.st("ifex", [p.st("fvex", [], "( %s ` %s ) e. _V" % (CG1, XV)), p.st("fvex", [], "( Z ` ( KSb ` <. %s , %s >. ) ) e. _V" % (XV, fJ))], "%s e. _V" % IFR(XV))
        h1 = cx.st("syl", [xO, p.st("fvmpt", [p.st("!cong", [], "( u1 = %s -> %s = %s )" % (XV, IFR("u1"), IFR(XV))), p.st("eqid", [], "%s = %s" % (HQ1, HQ1)), v2],
                                         "( %s e. _om -> ( %s ` %s ) = %s )" % (XV, HQ1, XV, IFR(XV)))], "( %s ` %s ) = %s" % (HQ1, XV, IFR(XV)))
        h2 = cx.st("iftrued", [xF], "%s = ( %s ` %s )" % (IFR(XV), CG1, XV))
        v3 = p.st("ifex", [p.st("fvex", [], "( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( Q ` %s ) ) e. _V" % (GG, fJ, XV, XV)), p.st("fvex", [], "( Q ` %s ) e. _V" % XV)], "%s e. _V" % IFG(XV))
        h3 = cx.st("syl", [xO, p.st("fvmpt", [p.st("!cong", [], "( i1 = %s -> %s = %s )" % (XV, IFG("i1"), IFG(XV))), p.st("eqid", [], "%s = %s" % (CG1, CG1)), v3],
                                         "( %s e. _om -> ( %s ` %s ) = %s )" % (XV, CG1, XV, IFG(XV)))], "( %s ` %s ) = %s" % (CG1, XV, IFG(XV)))
        AG_ = "( ( %s ` %s ) ` ( Q ` %s ) )" % (GG, KS, XV)
        h4 = cx.st("iftrued", [xF], "%s = %s" % (IFG(XV), AG_))
        hx = cx.st("eqtrd", [cx.st("eqtrd", [cx.st("eqtrd", [h1, h2], "( %s ` %s ) = ( %s ` %s )" % (HQ1, XV, CG1, XV)), h3], "( %s ` %s ) = %s" % (HQ1, XV, IFG(XV))), h4],
                   "( %s ` %s ) = %s" % (HQ1, XV, AG_))
        # GI undoes GG at the field KS , whose value is Q ` XV
        gk = rsp_at(p, cx, "k", KS, fJ, GIGb, L(gia, GIA), ksF)
        qt = cx.st("fveq2d", [ksq], "%s = ( Q ` %s )" % (QT(KS), XV))
        gk2, GK2 = rw(p, cx, gk, GIGb(KS), qt, QT(KS), "( Q ` %s )" % XV)
        assert GK2 == "( ( %s ` %s ) ` %s ) = ( Q ` %s )" % (GI, KS, AG_, XV)
        f3 = cx.st("fveq2d", [hx], "%s = ( ( %s ` %s ) ` %s )" % (AI, GI, KS, AG_))
        return cx.st("eqtrd", [cx.st("eqtrd", [cx.st("eqtrd", [f1, f2], "( %s ` %s ) = %s" % (CI, XV, AI)), f3], "( %s ` %s ) = ( ( %s ` %s ) ` %s )" % (CI, XV, GI, KS, AG_)), gk2], AGb(XV))
    ag = ral_intro(p, c, "x", XV, fJ, AGb, px)
    AG = "A. x e. %s %s" % (fJ, AGb("x"))
    mR = {"V": "Q", "N": fJ, "W": CI, "R": "Z"}
    assert tinst(KRBRB_H[1][1], mR) == AG and tinst(KRBRB_H[1][0], mR) == SHW
    kasm.apply(p, c, "krbrb", tinst(KRBRB_H, mR), tinst(KRBRB_C, mR), {"Q e. %s" % D2: qD, "%s e. _om" % fJ: fO, SHW: shw, AG: ag})
    assert tinst(KRBRB_C, mR) == KONTGI_C and RB(CI, fJ, "Z") == WH(HQ1)
    p.done()


if __name__ == "__main__":
    gen_kontgif()
    gen_kontgi()
    open("k84f.msrc", "w").write("\n".join(kh.L) + "\n")
