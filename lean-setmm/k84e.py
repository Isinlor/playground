#!/usr/bin/env python3
"""Step 4d (k84, fifth part): an original constructor's fields from the
auxiliary constructor's side (v1), toward HC's third part.  At a valuation
` Q ` of the auxiliary constructor ` J ` 's fields (the copy of an original
constructor of declared type ` X ` , per ` CN1 ` , ` CN2 ` ), ` GG ` (` KTo `
at an auxiliary field, the identity elsewhere) sends field ` t ` 's value
into ` X ` 's field ` t ` at the converted earlier values rebased onto ` Z `
(the per-field hypothesis of ` kxtcnvr ` from the auxiliary constructor's
telescope to ` X ` 's, the reverse of ` kontcfa ` / ` kontcfn ` ): kontgfa at
an auxiliary field (the value is a coherent tree of the target former,
` krecdom ` , so ` ktoin ` puts its conversion in the template's value,
which is the field's domain by ` kliftsh ` ), kontgfn elsewhere (` kcvid ` ,
` krbrb ` ); kontgx: the converted and rebased valuation is a valuation of
` X ` 's fields.  Writes k84e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, up, rw, eq_sub
from k13c import rsp_at, ral_intro
from k24a import ROOT
from k40a import TGK
from k40c import G3, g3_at
from k42c import BJ
from k42d import RPJ, fJ, PRs, Mm, dmK, XTh
from k63a import D1, D2, D3, DM_, TAGS
from k64a import KTO, IL, GG, GGb, COND, KF, CVG
from k64b import RB, KIL, XTL, KXTCNVR_H, KXTCNVR_C
from k64c import KLIFTSH_H, KLIFTSH_C
from k65b import AUX, TPk, C3, gg_at, gg_il
from k66b import COt, RF, RXt, Glob, KIC, CEX, PJL0, KTOIN_H, KTOIN_C, HS, HPROP, WTt
from k68b import KRECDOM_H, KRECDOM_C, VNIK
from k69a import VNI, KPFSH_C, KRBSH_C, KRBRB_H, KRBRB_C
from k69b import QT, PFQ, xtsh_l, pj_at
from k69d import KONTO_H
from k70b import KONTC_CTX, CN1, CN2, XQ
del kh.L[:]

FX = "u'"
XH = XTh(fJ, "U")
KONTG_CTX = (KONTO_H, KONTC_CTX[1], "Q e. %s" % XH)
X0Q = lambda t: CVG(t, PFQ(t))
WRG = lambda t: RB(X0Q(t), t, "Z")
KONTGF_C = "( ( %s ` %s ) ` %s ) e. %s" % (GG, FX, QT(FX), KIL(DM_("X", FX), WRG(FX), "U", "S"))
KONTGFA_H = (KONTG_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (X0Q(FX), D2)), AUX(FX)))
KONTGFN_H = (KONTG_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (X0Q(FX), D2)), "-. %s" % AUX(FX)))
KONTGX_C = "%s e. %s" % (RB(CVG(fJ, "Q"), fJ, "Z"), XQ)
assert FX not in set(tstr(KONTG_CTX).split()) and "Q" not in set(tstr(KONTO_H).split())
assert XH == XTL(BJ, fJ, "S", "Z", "U") and TAGS(BJ, fJ) == KPS(BJ, fJ) and TAGS("X", fJ) == KPS("X", fJ)


def common_g(p, c):
    """facts at field FX of the auxiliary constructor, in a context extending KONTG_CTX with FX e. fJ"""
    g = c.get
    sS, sT, sU, sZ, jM, tF = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm), g("%s e. %s" % (FX, fJ))
    fO, bK, kpb = g3_at(p, c, "J", jM, g(G3))
    tO = c.st("syl2anc", [tF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (FX, fJ, fJ, FX))], "%s e. _om" % FX)
    qX = g("Q e. %s" % XH)
    qs = xtsh_l(p, c, BJ, bK, "Z", sZ, fJ, fO, kpb, "S", sS, "U", sU, "Q", qX)
    qD = c.st("simpld", [qs], "Q e. %s" % D2)
    SHT = "A. t e. _om ( Q ` ( %s +o t ) ) = ( Z ` t )" % fJ
    SHW = "A. w e. _om ( Q ` ( %s +o w ) ) = ( Z ` w )" % fJ
    shw = c.st("sylib", [c.st("simprd", [qs], SHT), p.st("cbvralvw", [p.st("!cong", [], "( t = w -> ( ( Q ` ( %s +o t ) ) = ( Z ` t ) <-> ( Q ` ( %s +o w ) ) = ( Z ` w ) ) )" % (fJ, fJ))],
                                                        "( %s <-> %s )" % (SHT, SHW))], SHW)
    mP = {"Z": "Q", "N": fJ, "K": FX, "R": "Z"}
    pf = kasm.apply(p, c, "kpfsh", tinst((("Z e. %s" % D2, "N e. _om"), ("K e. N", "A. w e. _om ( Z ` ( N +o w ) ) = ( R ` w )")), mP), tinst(KPFSH_C, mP),
                    {"Q e. %s" % D2: qD, "%s e. _om" % fJ: fO, "%s e. %s" % (FX, fJ): tF, SHW: shw})
    pfD = c.st("simpld", [pf], "%s e. %s" % (PFQ(FX), D2))
    SHP = "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (PFQ(FX), FX)
    pfs = c.st("simprd", [pf], SHP)
    KX = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_(BJ, FX), PFQ(FX))
    XTF = "( ( S e. %s /\\ Z e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Q e. %s /\\ %s e. %s ) )" % (D1, D2, D3, BJ, fJ, KPS(BJ, fJ), XH, FX, fJ)
    xtf = c.st("3jca", [c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)), c.st("3jca", [bK, fO, kpb], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BJ, fJ, KPS(BJ, fJ))),
                        c.st("jca", [qX, tF], "( Q e. %s /\\ %s e. %s )" % (XH, FX, fJ))], XTF)
    kx = c.st("syl", [xtf, p.st("kxtfld", [], "( %s -> %s e. %s )" % (XTF, QT(FX), KX))], "%s e. %s" % (QT(FX), KX))
    qtl = c.st("syl", [qD, p.st("kfvlw", [], "( Q e. %s -> %s e. LW )" % (D2, QT(FX)))], "%s e. LW" % QT(FX))
    return dict(sS=sS, sT=sT, sU=sU, sZ=sZ, jM=jM, tF=tF, fO=fO, tO=tO, qD=qD, pfD=pfD, pfs=pfs, SHP=SHP, kx=kx, KX=KX, qtl=qtl, bK=bK, kpb=kpb)


def gen_kontgfa():
    p = P("kontgfa", "v1, an original constructor's auxiliary field from the auxiliary constructor's side: ` GG ` sends the field's value, a coherent tree of the target former, to its conversion, a value of the target former's template, in the original constructor's field at the converted earlier values.")
    c0 = Ctx(p, KONTG_CTX)
    G0 = Glob(p, c0)
    c = Ctx(p, (c0.t, KONTGFA_H[1]))
    assert c.H == tstr(KONTGFA_H)
    g = c.get
    ch = [c0.H, c.H]
    cm = common_g(p, c)
    ax = g(AUX(FX))
    tR = c.st("simpld", [ax], "%s e. %s" % (FX, RPJ))
    TG = TGK("D", "J", FX)
    nN = c.st("simprd", [ax], "-. %s e. N" % TG)
    Y = QT(FX)
    # GG at an auxiliary field is KTo
    co = c.st("jca", [tR, c.st("jca", [g("-. %s" % PRs), nN], "( -. %s /\\ -. %s e. N )" % (PRs, TG))], COND(FX))
    gk = c.st("eqtrd", [gg_at(p, c, FX, cm["tO"]), c.st("iftrued", [co], "%s = %s" % (GGb(FX), KF))], "( %s ` %s ) = %s" % (GG, FX, KF))
    kfa = c.st("syl2anc", [cm["qtl"], c.st("a1i", [p.st("fvex", [], "%s e. _V" % KTO(Y))], "%s e. _V" % KTO(Y)),
                           p.st("fvmptg", [p.st("!cong", [], "( w' = %s -> %s = %s )" % (Y, KTO("w'"), KTO(Y))), p.st("eqid", [], "%s = %s" % (KF, KF))],
                                "( ( %s e. LW /\\ %s e. _V ) -> ( %s ` %s ) = %s )" % (Y, KTO(Y), KF, Y, KTO(Y)))], "( %s ` %s ) = %s" % (KF, Y, KTO(Y)))
    vK = c.st("eqtrd", [c.st("fveq1d", [gk], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GG, FX, Y, KF, Y)), kfa], "( ( %s ` %s ) ` %s ) = %s" % (GG, FX, Y, KTO(Y)))
    # the value is a coherent tree of the target former (krecdom at the earlier values)
    TGF = "A. k e. %s %s e. dom ( 1st ` D )" % (RPJ, TGK("D", "J", "k"))
    pj = pj_at(p, c, set(PJL0))
    tgD = rsp_at(p, c, "k", FX, RPJ, lambda k: "%s e. dom ( 1st ` D )" % TGK("D", "J", k), pj[TGF], tR)
    mR = {"K": FX, "H": PFQ(FX)}
    VNIt = tinst(VNIK, mR)
    assert VNIt == "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % TG
    vn = rsp_at(p, c, "e", TG, "dom ( 1st ` D )", lambda e: "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % e, g(VNI), tgD)
    fr = dict(pj)
    fr.update({"%s e. %s" % (FX, RPJ): tR, "%s e. %s" % (PFQ(FX), D2): cm["pfD"], VNIt: vn})
    KRH = tinst(KRECDOM_H, mR)
    miss = kasm.missing(c, KRH, fr)
    assert not miss, [m_[:200] for m_ in miss]
    kr = kasm.apply(p, c, "krecdom", KRH, tinst(KRECDOM_C, mR), fr)
    assert dmK(FX) == DM_(BJ, FX)
    REC = "{ t e. %s | %s = <. %s , (/) >. }" % (COt, RXt(ROOT("t")), TG)
    assert tinst(KRECDOM_C, mR) == "%s = %s" % (cm["KX"], REC)
    qR = c.st("eleqtrd", [cm["kx"], kr], "%s e. %s" % (Y, REC))
    CND = lambda w: "%s = <. %s , (/) >." % (RXt(ROOT(w)), TG)
    er = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (Y, CND("t"), CND(Y)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (Y, REC, Y, COt, CND(Y)))
    both = c.st("sylib", [qR, er], "( %s e. %s /\\ %s )" % (Y, COt, CND(Y)))
    yC = c.st("simpld", [both], "%s e. %s" % (Y, COt))
    rx = c.st("simprd", [both], CND(Y))
    o1 = p.st("op1st", [p.st("fvex", [], "%s e. _V" % TG), p.st("0ex", [], "(/) e. _V")], "( 1st ` <. %s , (/) >. ) = %s" % (TG, TG))
    assert RF(Y) == "( 1st ` %s )" % RXt(ROOT(Y))
    rf = c.st("eqtrd", [c.st("fveq2d", [rx], "%s = ( 1st ` <. %s , (/) >. )" % (RF(Y), TG)), c.st("a1i", [o1], "( 1st ` <. %s , (/) >. ) = %s" % (TG, TG))], "%s = %s" % (RF(Y), TG))
    # its conversion lies in the template's value (ktoin), in LW
    tin = kasm.apply(p, c, "ktoin", KTOIN_H, KTOIN_C, {})
    yS = c.st("sseldd", [tin, yC], "%s e. %s" % (Y, HS))
    hp = c.st("sylib", [yS, p.st("elab", [p.st("fvex", [], "%s e. _V" % Y), p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (Y, HPROP("w"), HPROP(Y)))],
                                  "( %s e. %s <-> %s )" % (Y, HS, HPROP(Y)))], HPROP(Y))
    hp2, H2 = rw(p, c, hp, HPROP(Y), rf, RF(Y), TG)
    assert H2 == "( -. %s e. N -> %s e. %s )" % (TG, KTO(Y), KIC(TG))
    kI = c.st("mpd", [nN, hp2], "%s e. %s" % (KTO(Y), KIC(TG)))
    V3a, V3b = "( D e. _V /\\ S e. _V /\\ T e. _V )", "( Z e. _V /\\ N e. _V /\\ M e. _V )"
    V6 = "( %s /\\ %s )" % (V3a, V3b)
    v6 = c.st("jca", [c.st("3jca", [up(p, G0.vD, "D e. _V", ch), up(p, G0.vS, "S e. _V", ch), up(p, G0.vT, "T e. _V", ch)], V3a),
                      c.st("3jca", [up(p, G0.vZ, "Z e. _V", ch), g("N e. _V"), g("M e. _V")], V3b)], V6)
    tW = c.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), ch), yC], "%s e. %s" % (Y, WTt))
    kL = c.st("syl2anc", [v6, tW, p.st("ktolw", [], "( ( %s /\\ %s e. %s ) -> %s e. LW )" % (V6, Y, WTt, KTO(Y)))], "%s e. LW" % KTO(Y))
    # X 's field: the lifted template, whose value at the rebased earlier values is the template's value
    KL = "( ( KLift ` %s ) ` <. %s , (/) >. )" % (TPk(FX), FX)
    c2 = c.st("mpd", [ax, rsp_at(p, c, "k", FX, fJ, lambda k: "( %s -> %s = ( ( KLift ` %s ) ` <. %s , (/) >. ) )" % (AUX(k), DM_("X", k), TPk(k), k), g(CN2), cm["tF"])],
              "%s = %s" % (DM_("X", FX), KL))
    KXW = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_("X", FX), WRG(FX))
    KLW = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (KL, WRG(FX))
    e2 = c.st("syl", [c2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (DM_("X", FX), KL, KXW, KLW))], "%s = %s" % (KXW, KLW))
    cx = c.st("mpd", [nN, rsp_at(p, c, "e", TG, "dom ( 1st ` D )", lambda e: "( -. %s e. N -> ( C ` %s ) e. KEx )" % (e, e), g(CEX), tgD)], "%s e. KEx" % TPk(FX))
    mB = {"V": X0Q(FX), "R": "Z", "N": FX}
    rbs = kasm.apply(p, c, "krbsh", tinst(("V e. %s" % D2, "R e. %s" % D2, "N e. _om"), mB), tinst(KRBSH_C, mB), {"%s e. _om" % FX: cm["tO"]})
    SHG = "A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w )" % (WRG(FX), FX)
    assert tinst(KRBSH_C, mB).startswith("( %s e. %s /\\ %s /\\ " % (WRG(FX), D2, SHG))
    wD = c.st("simp1d", [rbs], "%s e. %s" % (WRG(FX), D2))
    wsh = c.st("simp2d", [rbs], SHG)
    mL = {"A": TPk(FX), "K": FX, "S": "S", "X": WRG(FX), "U": "U", "Z": "Z"}
    e3 = kasm.apply(p, c, "kliftsh", tinst(KLIFTSH_H, mL), tinst(KLIFTSH_C, mL), {"%s e. KEx" % TPk(FX): cx, "%s e. _om" % FX: cm["tO"], "%s e. %s" % (WRG(FX), D2): wD, SHG: wsh})
    assert tinst(KLIFTSH_C, mL) == "%s = %s" % (KLW, KIC(TG))
    kin = c.st("eleqtrrd", [kI, c.st("eqtrd", [e2, e3], "%s = %s" % (KXW, KIC(TG)))], "%s e. %s" % (KTO(Y), KXW))
    assert KIL(DM_("X", FX), WRG(FX), "U", "S") == "( %s i^i LW )" % KXW
    zin = c.st("elind", [kin, kL], "%s e. %s" % (KTO(Y), KIL(DM_("X", FX), WRG(FX), "U", "S")))
    c.st("eqeltrd", [vK, zin], KONTGF_C)
    p.done()


def gen_kontgfn():
    p = P("kontgfn", "v1, an original constructor's field without a block former from the auxiliary constructor's side: its value, unconverted, lies in the original constructor's field at the converted earlier values.")
    c = Ctx(p, KONTGFN_H)
    g = c.get
    cm = common_g(p, c)
    nax = g("-. %s" % AUX(FX))
    gi = gg_il(p, c, FX, cm["tO"], nax)
    Y = QT(FX)
    vI = c.st("eqtrd", [c.st("fveq1d", [gi], "( ( %s ` %s ) ` %s ) = ( %s ` %s )" % (GG, FX, Y, IL, Y)),
                        c.st("syl", [cm["qtl"], p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (Y, IL, Y, Y))], "( %s ` %s ) = %s" % (IL, Y, Y))],
               "( ( %s ` %s ) ` %s ) = %s" % (GG, FX, Y, Y))
    # the earlier fields are not auxiliary: the converted prefix is the prefix
    IDB = lambda y: "( %s ` %s ) = %s" % (GG, y, IL)
    rv = [v for v in ("r", "a'", "b'", "d'", "f'", "g'", "h'", "l'", "m'", "p'") if v not in set(c.H.split()) and v != FX][0]

    def pr(cr):
        L = lambda lab, st: up(p, lab, st, [c.H, cr.H])
        rt = cr.get("%s e. %s" % (rv, FX))
        rO = cr.st("syl2anc", [rt, L(cm["tO"], "%s e. _om" % FX), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (rv, FX, FX, rv))], "%s e. _om" % rv)
        c3t = rsp_at(p, cr, "k", FX, fJ, lambda k: "A. y e. %s ( %s -> %s )" % (k, AUX("y"), AUX(k)), L(g(C3), C3), L(cm["tF"], "%s e. %s" % (FX, fJ)))
        c3r = rsp_at(p, cr, "y", rv, FX, lambda y: "( %s -> %s )" % (AUX(y), AUX(FX)), c3t, rt)
        nr = cr.st("mtod", [L(nax, "-. %s" % AUX(FX)), c3r], "-. %s" % AUX(rv))
        return gg_il(p, cr, rv, rO, nr)
    ids = ral_intro(p, c, "y", rv, FX, IDB, pr)
    IDH = "A. y e. %s %s" % (FX, IDB("y"))
    cv = c.st("syl3anc", [cm["tO"], cm["pfD"], ids, p.st("kcvid", [], "( ( %s e. _om /\\ %s e. %s /\\ %s ) -> %s = %s )" % (FX, PFQ(FX), D2, IDH, X0Q(FX), PFQ(FX)))],
              "%s = %s" % (X0Q(FX), PFQ(FX)))
    wr0, WR0 = eq_sub(p, c, cv, X0Q(FX), PFQ(FX), WRG(FX))
    RBP = RB(PFQ(FX), FX, "Z")
    assert WR0 == RBP
    # rebasing the prefix onto its own shift gives the prefix
    AG = "A. x e. %s ( %s ` x ) = ( %s ` x )" % (FX, PFQ(FX), PFQ(FX))
    ag = c.st("a1i", [p.st("rgenw", [p.st("eqid", [], "( %s ` x ) = ( %s ` x )" % (PFQ(FX), PFQ(FX)))], AG)], AG)
    mR = {"V": PFQ(FX), "N": FX, "W": PFQ(FX), "R": "Z"}
    assert tinst(KRBRB_H[1][1], mR) == AG and tinst(KRBRB_H[1][0], mR) == cm["SHP"]
    rb = kasm.apply(p, c, "krbrb", tinst(KRBRB_H, mR), tinst(KRBRB_C, mR), {"%s e. %s" % (PFQ(FX), D2): cm["pfD"], "%s e. _om" % FX: cm["tO"], cm["SHP"]: cm["pfs"], AG: ag})
    assert tinst(KRBRB_C, mR) == "%s = %s" % (RBP, PFQ(FX))
    wp = c.st("eqtrd", [wr0, rb], "%s = %s" % (WRG(FX), PFQ(FX)))
    c1 = c.st("mpd", [nax, rsp_at(p, c, "k", FX, fJ, lambda k: "( -. %s -> %s = %s )" % (AUX(k), DM_("X", k), DM_(BJ, k)), g(CN1), cm["tF"])], "%s = %s" % (DM_("X", FX), DM_(BJ, FX)))
    KXW = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_("X", FX), WRG(FX))
    KW = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_(BJ, FX), WRG(FX))
    KB = cm["KX"]
    assert KB == "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_(BJ, FX), PFQ(FX))
    e1 = c.st("syl", [c1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (DM_("X", FX), DM_(BJ, FX), KXW, KW))], "%s = %s" % (KXW, KW))
    e2 = c.st("syl", [wp, p.st("!cong", [], "( %s = %s -> %s = %s )" % (WRG(FX), PFQ(FX), KW, KB))], "%s = %s" % (KW, KB))
    qw = c.st("eleqtrrd", [cm["kx"], c.st("eqtrd", [e1, e2], "%s = %s" % (KXW, KB))], "%s e. %s" % (Y, KXW))
    qi = c.st("elind", [qw, cm["qtl"]], "%s e. %s" % (Y, KIL(DM_("X", FX), WRG(FX), "U", "S")))
    c.st("eqeltrd", [vI, qi], KONTGF_C)
    p.done()


def gen_kontgx():
    p = P("kontgx", "v1: a valuation of the fields of an auxiliary constructor copying an original one, converted by ` GG ` and rebased onto ` Z ` , is a valuation of the original constructor's declared type's fields.")
    c = Ctx(p, KONTG_CTX)
    g = c.get
    fO, bK, kpb = g3_at(p, c, "J", g("J e. %s" % Mm), g(G3))
    mC = {"S": "S", "L": "S", "R": "Z", "Q": "Z", "T": "U", "U": "U", "E": "X", "F": BJ, "N": fJ, "Z": "Q", "G": GG}
    HYPRi = tinst(KXTCNVR_H[2][1], mC)
    BODY = lambda k: tinst(HYPRi[len("A. k e. %s " % fJ):], {"k": k})
    assert HYPRi == "A. k e. %s %s" % (fJ, BODY("k"))
    assert BODY(FX) == "( %s e. %s -> %s )" % (X0Q(FX), D2, KONTGF_C)

    def pt(ct):
        cd = Ctx(p, (ct.t, "%s e. %s" % (X0Q(FX), D2)))
        ca = Ctx(p, (cd.t, AUX(FX)))
        cn = Ctx(p, (cd.t, "-. %s" % AUX(FX)))
        ra = kasm.apply(p, ca, "kontgfa", KONTGFA_H, KONTGF_C, {})
        rn = kasm.apply(p, cn, "kontgfn", KONTGFN_H, KONTGF_C, {})
        r = p.st("pm2.61dan", [ra, rn], "( %s -> %s )" % (cd.H, KONTGF_C))
        return p.st("ex", [r], "( %s -> ( %s e. %s -> %s ) )" % (ct.H, X0Q(FX), D2, KONTGF_C))
    hyr = ral_intro(p, c, "k", FX, fJ, BODY, pt)
    kx = kasm.apply(p, c, "kxtcnvr", tinst(KXTCNVR_H, mC), tinst(KXTCNVR_C, mC),
                    {"%s e. KEx" % BJ: bK, KPS(BJ, fJ): kpb, "%s e. _om" % fJ: fO, HYPRi: hyr})
    assert tinst(KXTCNVR_C, mC) == KONTGX_C
    p.done()


if __name__ == "__main__":
    gen_kontgfa()
    gen_kontgfn()
    gen_kontgx()
    open("k84e.msrc", "w").write("\n".join(kh.L) + "\n")
