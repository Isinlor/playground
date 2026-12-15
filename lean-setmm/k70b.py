#!/usr/bin/env python3
"""Step 4d (k70, second part): one field of an original constructor (v1).
An original constructor ` J ` of the nested block has the declared type ` X `
whose field ` t ` is the auxiliary constructor's field when that is not
auxiliary (` CN1 ` ) and the lifted template of the target former otherwise
(` CN2 ` ).  At a valuation ` Q ` of ` X ` 's fields, the preimage map ` GI `
of k69b sends field ` t ` 's value into the auxiliary constructor's field at
the converted earlier values rebased onto ` Z ` (the per-field hypothesis of
` kxtcnvr ` from ` X ` 's telescope to the auxiliary constructor's):
kontcfa at an auxiliary field (the value lies in the target's template value
by ` kliftsh ` , so ` konto ` and ` konpre ` give its preimage, a coherent tree
of the target former, in the field's domain by ` krecdom ` , ` kmrx0 ` ),
kontcfn elsewhere (` kcvid ` , ` krbrb ` ).  Writes k70b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, up, trep, rw, eq_sub
from k13c import rsp_at, ral_intro
from k24a import KXT, ROOT
from k40a import TGK, MRX
from k40c import G3, g3_at
from k42c import BJ
from k42d import RPJ, fJ, PRs, Mm, dmK
import k42n
from k57a import leaves_of
from k63a import CV, D1, D2, D3, DM_
from k64a import KTO, IL
from k64b import RB, KIL
from k64c import KLIFTSH_H, KLIFTSH_C
from k65b import AUX, TPk, C3
from k66b import NL, COt, RF, RXt, Glob, KIC, CEX, PJL0
from k68b import KRECDOM_H, KRECDOM_C, VNIK
from k69a import VNI, KMRX0_H, KMRX0_C, KONPRE_H, KONPRE_C, KPFSH_C, KRBRB_H, KRBRB_C, PHI
from k69b import GI, GIb, PI, CVI, PFQ, WRQ, QT, PRE, FX, GIT, KONTOF_C, gi_at, gi_il, xtsh_l, tree_lw, pj_at
from k69d import KONTO_H, EU
from k69e import KONTOF
del kh.L[:]

V1J = NL[0]
assert V1J == "A. k e. %s ( KNy ` ( 1st ` ( 2nd ` ( ( KBd ` ( ( KBd ` ( 1st ` ( 2nd ` ( ( 2nd ` ( 2nd ` D ) ) ` J ) ) ) ) ` ( 1st ` ( 1st ` ( 2nd ` D ) ) ) ) ) ` k ) ) ) ) = (/)" % RPJ
assert C3 in NL
XQ = KXT("X", fJ, "S", "Z", "U")
CN1 = "A. k e. %s ( -. %s -> %s = %s )" % (fJ, AUX("k"), DM_("X", "k"), DM_(BJ, "k"))
CN2 = "A. k e. %s ( %s -> %s = ( ( KLift ` %s ) ` <. k , (/) >. ) )" % (fJ, AUX("k"), DM_("X", "k"), TPk("k"))
KONTC_CTX = (KONTO_H, (("J e. %s" % Mm, V1J, C3), ("X e. KEx", KPS("X", fJ)), (CN1, CN2)), "Q e. %s" % XQ)
KONTCFA_H = (KONTC_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (CVI(FX, PFQ(FX)), D2)), AUX(FX)))
KONTCFN_H = (KONTC_CTX, (("%s e. %s" % (FX, fJ), "%s e. %s" % (CVI(FX, PFQ(FX)), D2)), "-. %s" % AUX(FX)))
assert FX not in set(tstr(KONTC_CTX).split()) and "X" not in set(tstr(KONTO_H).split())


def common(p, c):
    """facts at field FX of X , in a context extending KONTC_CTX with FX e. fJ"""
    g = c.get
    sS, sT, sU, sZ, jM, tF = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm), g("%s e. %s" % (FX, fJ))
    fO = g3_at(p, c, "J", jM, g(G3))[0]
    tO = c.st("syl2anc", [tF, fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (FX, fJ, fJ, FX))], "%s e. _om" % FX)
    xK, kpx, qX = g("X e. KEx"), g(KPS("X", fJ)), g("Q e. %s" % XQ)
    qs = xtsh_l(p, c, "X", xK, "Z", sZ, fJ, fO, kpx, "S", sS, "U", sU, "Q", qX)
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
    KX = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_("X", FX), PFQ(FX))
    XTF = "( ( S e. %s /\\ Z e. %s /\\ U e. %s ) /\\ ( X e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Q e. %s /\\ %s e. %s ) )" % (D1, D2, D3, fJ, KPS("X", fJ), XQ, FX, fJ)
    xtf = c.st("3jca", [c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)), c.st("3jca", [xK, fO, kpx], "( X e. KEx /\\ %s e. _om /\\ %s )" % (fJ, KPS("X", fJ))),
                        c.st("jca", [qX, tF], "( Q e. %s /\\ %s e. %s )" % (XQ, FX, fJ))], XTF)
    kx = c.st("syl", [xtf, p.st("kxtfld", [], "( %s -> %s e. %s )" % (XTF, QT(FX), KX))], "%s e. %s" % (QT(FX), KX))
    qtl = c.st("syl", [qD, p.st("kfvlw", [], "( Q e. %s -> %s e. LW )" % (D2, QT(FX)))], "%s e. LW" % QT(FX))
    return dict(sS=sS, sT=sT, sU=sU, sZ=sZ, jM=jM, tF=tF, fO=fO, tO=tO, qD=qD, pfD=pfD, pfs=pfs, SHP=SHP, kx=kx, KX=KX, qtl=qtl)


def gen_kontcfa():
    p = P("kontcfa", "v1, an original constructor's auxiliary field: ` GI ` sends the field's value, a value of the target former's template, to a coherent tree of the target former in the auxiliary constructor's field.")
    c0 = Ctx(p, KONTC_CTX)
    G0 = Glob(p, c0)
    c = Ctx(p, (c0.t, KONTCFA_H[1]))
    assert c.H == tstr(KONTCFA_H)
    g = c.get
    cm = common(p, c)
    ax = g(AUX(FX))
    tR = c.st("simpld", [ax], "%s e. %s" % (FX, RPJ))
    TG = TGK("D", "J", FX)
    nN = c.st("simprd", [ax], "-. %s e. N" % TG)
    # the value lies in the target former's template value at Z
    c2 = c.st("mpd", [ax, rsp_at(p, c, "k", FX, fJ, lambda k: "( %s -> %s = ( ( KLift ` %s ) ` <. %s , (/) >. ) )" % (AUX(k), DM_("X", k), TPk(k), k), g(CN2), cm["tF"])],
              "%s = ( ( KLift ` %s ) ` <. %s , (/) >. )" % (DM_("X", FX), TPk(FX), FX))
    KL = "( ( KLift ` %s ) ` <. %s , (/) >. )" % (TPk(FX), FX)
    KI2 = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (KL, PFQ(FX))
    e2 = c.st("syl", [c2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (DM_("X", FX), KL, cm["KX"], KI2))], "%s = %s" % (cm["KX"], KI2))
    TGF = "A. k e. %s %s e. dom ( 1st ` D )" % (RPJ, TGK("D", "J", "k"))
    pj = pj_at(p, c, set(PJL0))
    tgD = rsp_at(p, c, "k", FX, RPJ, lambda k: "%s e. dom ( 1st ` D )" % TGK("D", "J", k), pj[TGF], tR)
    cx = c.st("mpd", [nN, rsp_at(p, c, "e", TG, "dom ( 1st ` D )", lambda e: "( -. %s e. N -> ( C ` %s ) e. KEx )" % (e, e), g(CEX), tgD)], "%s e. KEx" % TPk(FX))
    mL = {"A": TPk(FX), "K": FX, "S": "S", "X": PFQ(FX), "U": "U", "Z": "Z"}
    e3 = kasm.apply(p, c, "kliftsh", tinst(KLIFTSH_H, mL), tinst(KLIFTSH_C, mL), {"%s e. KEx" % TPk(FX): cx, "%s e. _om" % FX: cm["tO"], "%s e. %s" % (PFQ(FX), D2): cm["pfD"], cm["SHP"]: cm["pfs"]})
    assert tinst(KLIFTSH_C, mL) == "%s = %s" % (KI2, KIC(TG))
    qk = c.st("eleqtrd", [cm["kx"], c.st("eqtrd", [e2, e3], "%s = %s" % (cm["KX"], KIC(TG)))], "%s e. %s" % (QT(FX), KIC(TG)))
    # KTo onto gives its preimage
    ko = kasm.apply(p, c, "konto", KONTO_H, KONTOF[len("( %s -> " % tstr(KONTO_H)):-2], {})
    PRB = lambda y: PRE(y)
    pq = c.st("syl", [ko, p.st("spcv", [p.st("fvex", [], "%s e. _V" % QT(FX)), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (EU, QT(FX), PRB(EU), PRB(QT(FX))))],
                               "( A. %s %s -> %s )" % (EU, PRB(EU), PRB(QT(FX))))], PRB(QT(FX)))
    PB = lambda x: "( ( -. %s e. N /\\ %s e. %s ) -> E. v e. %s ( %s = %s /\\ %s = %s ) )" % (x, QT(FX), KIC(x), COt, RF("v"), x, KTO("v"), QT(FX))
    EXV = "E. v e. %s ( %s = %s /\\ %s = %s )" % (COt, RF("v"), TG, KTO("v"), QT(FX))
    ex = c.st("mpd", [c.st("jca", [nN, qk], "( -. %s e. N /\\ %s e. %s )" % (TG, QT(FX), KIC(TG))), rsp_at(p, c, "x", TG, "dom ( 1st ` D )", PB, pq, tgD)], EXV)
    mK = {"B": TG, "P": QT(FX)}
    kp = kasm.apply(p, c, "konpre", tinst(KONPRE_H, mK), tinst(KONPRE_C, mK), {"-. %s e. N" % TG: nN, EXV: ex})
    RIw = lambda w: "( iota_ t' e. %s ( %s = %s /\\ %s = %s ) )" % (COt, RF("t'"), TG, KTO("t'"), w)
    PIV = RIw(QT(FX))
    BODYc = lambda w: "( %s e. %s /\\ ( %s = %s /\\ %s = %s ) )" % (w, COt, RF(w), TG, KTO(w), QT(FX))
    assert tinst(KONPRE_C, mK) == BODYc(PIV)
    g1 = c.st("eqtrd", [gi_at(p, c, FX, cm["tO"]), c.st("iftrued", [ax], "%s = %s" % (GIb(FX), PI(FX)))], "( %s ` %s ) = %s" % (GI, FX, PI(FX)))
    g2 = c.st("syl", [cm["qtl"], p.st("fvmpt", [p.st("!cong", [], "( z' = %s -> %s = %s )" % (QT(FX), RIw("z'"), PIV)), p.st("eqid", [], "%s = %s" % (PI(FX), PI(FX))), p.st("riotaex", [], "%s e. _V" % PIV)],
                                      "( %s e. LW -> ( %s ` %s ) = %s )" % (QT(FX), PI(FX), QT(FX), PIV))], "( %s ` %s ) = %s" % (PI(FX), QT(FX), PIV))
    gv = c.st("eqtrd", [c.st("fveq1d", [g1], "%s = ( %s ` %s )" % (GIT(FX), PI(FX), QT(FX))), g2], "%s = %s" % (GIT(FX), PIV))
    qa = c.st("mpbird", [kp, c.st("syl", [gv, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (GIT(FX), PIV, BODYc(GIT(FX)), BODYc(PIV)))], "( %s <-> %s )" % (BODYc(GIT(FX)), BODYc(PIV)))], BODYc(GIT(FX)))
    PT = GIT(FX)
    pC = c.st("simpld", [qa], "%s e. %s" % (PT, COt))
    prf = c.st("simprld", [qa], "%s = %s" % (RF(PT), TG))
    # the root's index value
    sS, sT, sZ = cm["sS"], cm["sT"], cm["sZ"]
    pV = p.st("fvex", [], "%s e. _V" % PT)
    rV = p.st("uniex", [p.st("imaex", [pV], "( %s \" { (/) } ) e. _V" % PT)], "%s e. _V" % ROOT(PT))
    RX1 = "( 1st ` %s )" % RXt(ROOT(PT))
    mX = {"A": ROOT(PT)}
    fx = {"S e. _V": c.st("elexd", [sS], "S e. _V"), "T e. _V": c.st("elexd", [sT], "T e. _V"), "Z e. _V": c.st("elexd", [sZ], "Z e. _V"),
          "%s e. _V" % ROOT(PT): c.st("a1i", [rV], "%s e. _V" % ROOT(PT)), "%s e. dom ( 1st ` D )" % RX1: c.st("eqeltrd", [prf, tgD], "%s e. dom ( 1st ` D )" % RX1)}
    assert tinst(MRX("D", "S", "T", "Z", "A"), mX) == RXt(ROOT(PT)) and RX1 == RF(PT)
    r0 = kasm.apply(p, c, "kmrx0", tinst(KMRX0_H, mX), tinst(KMRX0_C, mX), fx)
    r1 = c.st("eqtrd", [r0, c.st("syl", [prf, p.st("!cong", [], "( %s = %s -> <. %s , (/) >. = <. %s , (/) >. )" % (RX1, TG, RX1, TG))], "<. %s , (/) >. = <. %s , (/) >." % (RX1, TG))],
               "%s = <. %s , (/) >." % (RXt(ROOT(PT)), TG))
    # krecdom at the converted, rebased earlier values
    from k69a import KRBSH_C
    mB = {"V": CVI(FX, PFQ(FX)), "R": "Z", "N": FX}
    rbs = kasm.apply(p, c, "krbsh", tinst(("V e. %s" % D2, "R e. %s" % D2, "N e. _om"), mB), tinst(KRBSH_C, mB), {"%s e. _om" % FX: cm["tO"]})
    wD = c.st("simp1d", [rbs], "%s e. %s" % (WRQ(FX), D2))
    mR = {"K": FX, "H": WRQ(FX)}
    VNIt = tinst(VNIK, mR)
    assert VNIt == "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % TG
    vn = rsp_at(p, c, "e", TG, "dom ( 1st ` D )", lambda e: "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % e, g(VNI), tgD)
    fr = dict(pj)
    fr.update({"%s e. %s" % (FX, RPJ): tR, "%s e. %s" % (WRQ(FX), D2): wD, VNIt: vn})
    KRH = tinst(KRECDOM_H, mR)
    miss = kasm.missing(c, KRH, fr)
    assert not miss, [m_[:200] for m_ in miss]
    kr = kasm.apply(p, c, "krecdom", KRH, tinst(KRECDOM_C, mR), fr)
    assert dmK(FX) == DM_(BJ, FX)
    KDM = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_(BJ, FX), WRQ(FX))
    REC = "{ t e. %s | %s = <. %s , (/) >. }" % (COt, RXt(ROOT("t")), TG)
    assert tinst(KRECDOM_C, mR) == "%s = %s" % (KDM, REC)
    CND = lambda w: "%s = <. %s , (/) >." % (RXt(ROOT(w)), TG)
    er = p.st("elrab", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (PT, CND("t"), CND(PT)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (PT, REC, PT, COt, CND(PT)))
    pR = c.st("mpbird", [c.st("jca", [pC, r1], "( %s e. %s /\\ %s )" % (PT, COt, CND(PT))), c.st("a1i", [er], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (PT, REC, PT, COt, CND(PT)))],
              "%s e. %s" % (PT, REC))
    pK = c.st("eleqtrrd", [pR, kr], "%s e. %s" % (PT, KDM))
    c.st("elind", [pK, tree_lw(p, c, G0, [c0.H, c.H], pC, PT)], KONTOF_C)
    p.done()


def gen_kontcfn():
    p = P("kontcfn", "v1, an original constructor's field without a block former: its value, unconverted, lies in the auxiliary constructor's field at the converted earlier values.")
    c = Ctx(p, KONTCFN_H)
    g = c.get
    cm = common(p, c)
    nax = g("-. %s" % AUX(FX))
    gi = gi_il(p, c, FX, cm["tO"], nax)
    vI = c.st("eqtrd", [c.st("fveq1d", [gi], "%s = ( %s ` %s )" % (GIT(FX), IL, QT(FX))),
                        c.st("syl", [cm["qtl"], p.st("fvresi", [], "( %s e. LW -> ( %s ` %s ) = %s )" % (QT(FX), IL, QT(FX), QT(FX)))], "( %s ` %s ) = %s" % (IL, QT(FX), QT(FX)))],
               "%s = %s" % (GIT(FX), QT(FX)))
    # the earlier fields are not auxiliary: the converted prefix is the prefix
    IDB = lambda y: "( %s ` %s ) = %s" % (GI, y, IL)
    rv = [v for v in ("r", "a'", "b'", "d'", "f'", "g'", "h'", "l'", "m'", "p'") if v not in set(c.H.split()) and v != FX][0]

    def pr(cr):
        L = lambda lab, st: up(p, lab, st, [c.H, cr.H])
        rt = cr.get("%s e. %s" % (rv, FX))
        rO = cr.st("syl2anc", [rt, L(cm["tO"], "%s e. _om" % FX), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (rv, FX, FX, rv))], "%s e. _om" % rv)
        c3t = rsp_at(p, cr, "k", FX, fJ, lambda k: "A. y e. %s ( %s -> %s )" % (k, AUX("y"), AUX(k)), L(g(C3), C3), L(cm["tF"], "%s e. %s" % (FX, fJ)))
        c3r = rsp_at(p, cr, "y", rv, FX, lambda y: "( %s -> %s )" % (AUX(y), AUX(FX)), c3t, rt)
        nr = cr.st("mtod", [L(nax, "-. %s" % AUX(FX)), c3r], "-. %s" % AUX(rv))
        return gi_il(p, cr, rv, rO, nr)
    ids = ral_intro(p, c, "y", rv, FX, IDB, pr)
    IDH = "A. y e. %s %s" % (FX, IDB("y"))
    cv = c.st("syl3anc", [cm["tO"], cm["pfD"], ids, p.st("kcvid", [], "( ( %s e. _om /\\ %s e. %s /\\ %s ) -> %s = %s )" % (FX, PFQ(FX), D2, IDH, CVI(FX, PFQ(FX)), PFQ(FX)))],
              "%s = %s" % (CVI(FX, PFQ(FX)), PFQ(FX)))
    wr0, WR0 = eq_sub(p, c, cv, CVI(FX, PFQ(FX)), PFQ(FX), WRQ(FX))
    RBP = RB(PFQ(FX), FX, "Z")
    assert WR0 == RBP
    # rebasing the prefix onto its own shift gives the prefix
    AG = "A. x e. %s ( %s ` x ) = ( %s ` x )" % (FX, PFQ(FX), PFQ(FX))
    ag = c.st("a1i", [p.st("rgenw", [p.st("eqid", [], "( %s ` x ) = ( %s ` x )" % (PFQ(FX), PFQ(FX)))], AG)], AG)
    mR = {"V": PFQ(FX), "N": FX, "W": PFQ(FX), "R": "Z"}
    assert tinst(KRBRB_H[1][1], mR) == AG and tinst(KRBRB_H[1][0], mR) == cm["SHP"]
    rb = kasm.apply(p, c, "krbrb", tinst(KRBRB_H, mR), tinst(KRBRB_C, mR), {"%s e. %s" % (PFQ(FX), D2): cm["pfD"], "%s e. _om" % FX: cm["tO"], cm["SHP"]: cm["pfs"], AG: ag})
    assert tinst(KRBRB_C, mR) == "%s = %s" % (RBP, PFQ(FX))
    wp = c.st("eqtrd", [wr0, rb], "%s = %s" % (WRQ(FX), PFQ(FX)))
    c1 = c.st("mpd", [nax, rsp_at(p, c, "k", FX, fJ, lambda k: "( -. %s -> %s = %s )" % (AUX(k), DM_("X", k), DM_(BJ, k)), g(CN1), cm["tF"])], "%s = %s" % (DM_("X", FX), DM_(BJ, FX)))
    KW = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_(BJ, FX), WRQ(FX))
    KB = "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (DM_(BJ, FX), PFQ(FX))
    e1 = c.st("syl", [c1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (DM_("X", FX), DM_(BJ, FX), cm["KX"], KB))], "%s = %s" % (cm["KX"], KB))
    e2 = c.st("syl", [wp, p.st("!cong", [], "( %s = %s -> %s = %s )" % (WRQ(FX), PFQ(FX), KW, KB))], "%s = %s" % (KW, KB))
    qw = c.st("eleqtrrd", [c.st("eleqtrd", [cm["kx"], e1], "%s e. %s" % (QT(FX), KB)), e2], "%s e. %s" % (QT(FX), KW))
    qi = c.st("elind", [qw, cm["qtl"]], "%s e. %s" % (QT(FX), KIL(DM_(BJ, FX), WRQ(FX), "U", "S")))
    c.st("eqeltrd", [vI, qi], KONTOF_C)
    p.done()


if __name__ == "__main__":
    gen_kontcfa()
    gen_kontcfn()
    open("k70b.msrc", "w").write("\n".join(kh.L) + "\n")
