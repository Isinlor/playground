#!/usr/bin/env python3
"""Step 4c, M5 (k44, the iota rules of a mutual block, first part): the
values of the type, the left side and the right side of rule ` J ` of a
mutual block ( ` kmryval ` , ` kmrlval ` , ` kmrhval ` ) with the bound
variables of the level lists and of the formers' names primed and the
chains of the motives and of the minor premises written with the maps
` MTF ` and ` MNRF ` of k41g.  The chains' renamings are standalone lemmas
( ` kmrsqn ` , ` kmrsqm ` : k41g's ` kmrtrp ` steps; ` kmrsqng ` ,
` kmrsqmg ` : ` kmrtrg ` 's ).  Writes k44a.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import trep
from k16a import RC
import k39tpl as M
import k41h as H
from k41h import B0, PIN, NF
from k41g import cong_rep, MTk, MNR, MTF, MNRF

U1o, U2o = "( i e. _om |-> <. 4o , i >. )", "( i e. _om |-> <. 4o , suc i >. )"
U1p, U2p = "( i' e. _om |-> <. 4o , i' >. )", "( i' e. _om |-> <. 4o , suc i' >. )"
I_ = lambda o: "( 1st ` ( ( 1st ` D ) ` %s ) )" % o
NSo, NSp = "( o e. %s |-> %s )" % (NF, I_("o")), "( p1 e. %s |-> %s )" % (NF, I_("p1"))
ivu = ("n", "e", "w", "q")
ivp = ("n'", "e'", "w'", "q1")
OB0 = RC("y", "k", PIN(H.MNRk("k", ivu)))
MP0 = "( k e. _om , y e. _V |-> %s )" % OB0
SO0 = "seqom ( %s , %s )" % (MP0, B0)
OB1 = RC("y'", "k'", PIN(MNR("k'")))
MP1 = "( k' e. _om , y' e. _V |-> %s )" % OB1
SO1 = "seqom ( %s , %s )" % (MP1, B0)
OBm = RC("y", "k", PIN(MTk("k")))
MPm = "( k e. _om , y e. _V |-> %s )" % OBm
SM0 = "seqom ( %s , %s )" % (MPm, B0)
OBm1 = trep(trep(OBm, "k", "k'"), "y", "y'")
MPm1 = "( k' e. _om , y' e. _V |-> %s )" % OBm1
SM1 = "seqom ( %s , %s )" % (MPm1, B0)
SOG = lambda F: "seqom ( ( k' e. _om , y' e. _V |-> %s ) , %s )" % (RC("y'", "k'", "<. 5o , <. ( %s ` k' ) , %s >. >." % (F, B0)), B0)
SOg, SMg = SOG(MNRF), SOG(MTF)


def gen_kmrsqn():
    p = P("kmrsqn", "The chain of the minor premises of ` df-kmrt ` with its bound variables renamed.")
    bn = H.STEPF("k", "e", "w", "n", "q")
    bm = H.STEPF("k", "e", "w", "n'", "q")
    bp = H.STEPF("k", "e", "w", "n'", "q1")
    BKk = H.BK("k", "e", "( 1st ` w )")
    F5 = lambda v: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (BKk, v)
    RABn, RABp = "{ n e. _om | -. %s }" % F5("n"), "{ n' e. _om | -. %s }" % F5("n'")
    cb = p.st("cbvrabv", [p.st("!cong", [], "( n = n' -> ( -. %s <-> -. %s ) )" % (F5("n"), F5("n'")))], "%s = %s" % (RABn, RABp))
    be1 = p.st("ax-mp", [cb, p.st("!cong", [], "( %s = %s -> %s = %s )" % (RABn, RABp, bn, bm))], "%s = %s" % (bn, bm))
    Bm = "( ( KBd ` %s ) ` %s )" % (BKk, H.NPI(BKk, "n'"))
    F3 = lambda v: "( 1st ` ( %s KSp %s ) ) = 3o" % (Bm, v)
    NAq, NAp = "{ q e. _om | -. %s }" % F3("q"), "{ q1 e. _om | -. %s }" % F3("q1")
    cb2 = p.st("cbvrabv", [p.st("!cong", [], "( q = q1 -> ( -. %s <-> -. %s ) )" % (F3("q"), F3("q1")))], "%s = %s" % (NAq, NAp))
    be2 = p.st("ax-mp", [cb2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (NAq, NAp, bm, bp))], "%s = %s" % (bm, bp))
    be = p.st("eqtri", [be1, be2], "%s = %s" % (bn, bp))
    m1 = p.st("mpoeq3ia", [p.st("a1i", [be], "( ( e e. _om /\\ w e. _V ) -> %s = %s )" % (bn, bp))], "%s = %s" % (H.MPF("k", "n", "e", "w", "q"), H.MPF("k", "n'", "e", "w", "q1")))
    b1 = H.STEPF("k", "e'", "w", "n'", "q1")
    m2 = p.st("cbvmpov", [p.st("!cong", [], "( e = e' -> %s = %s )" % (bp, b1)), p.st("!cong", [], "( w = w' -> %s = %s )" % (b1, H.STEPF("k", "e'", "w'", "n'", "q1")))],
              "%s = %s" % (H.MPF("k", "n'", "e", "w", "q1"), H.MPF("k", *ivp)))
    mm = p.st("eqtri", [m1, m2], "%s = %s" % (H.MPF("k", *ivu), H.MPF("k", *ivp)))
    S0 = H.S0
    sq = p.st("mp2an", [mm, p.st("eqid", [], "%s = %s" % (S0, S0)),
                        p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (H.MPF("k", *ivu), H.MPF("k", *ivp), S0, S0, H.SEQF("k", ivu), H.SEQF("k", ivp)))],
              "%s = %s" % (H.SEQF("k", ivu), H.SEQF("k", ivp)))
    OB0p = RC("y", "k", PIN(H.MNRk("k", ivp)))
    assert trep(OB0, H.SEQF("k", ivu), H.SEQF("k", ivp)) == OB0p
    ob = p.st("ax-mp", [sq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (H.SEQF("k", ivu), H.SEQF("k", ivp), OB0, OB0p))], "%s = %s" % (OB0, OB0p))
    MP0p = "( k e. _om , y e. _V |-> %s )" % OB0p
    OB1k = trep(OB0p, "k", "k'")
    assert trep(OB1k, "y", "y'") == OB1
    o1 = p.st("mpoeq3ia", [p.st("a1i", [ob], "( ( k e. _om /\\ y e. _V ) -> %s = %s )" % (OB0, OB0p))], "%s = %s" % (MP0, MP0p))
    o2 = p.st("cbvmpov", [p.st("!cong", [], "( k = k' -> %s = %s )" % (OB0p, OB1k)), p.st("!cong", [], "( y = y' -> %s = %s )" % (OB1k, OB1))], "%s = %s" % (MP0p, MP1))
    om = p.st("eqtri", [o1, o2], "%s = %s" % (MP0, MP1))
    p.st("mp2an", [om, p.st("eqid", [], "%s = %s" % (B0, B0)), p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (MP0, MP1, B0, B0, SO0, SO1))], "%s = %s" % (SO0, SO1))
    p.done()


def gen_kmrsqm():
    p = P("kmrsqm", "The chain of the motives of ` df-kmrt ` with its bound variables renamed.")
    OBmk = trep(OBm, "k", "k'")
    om2 = p.st("cbvmpov", [p.st("!cong", [], "( k = k' -> %s = %s )" % (OBm, OBmk)), p.st("!cong", [], "( y = y' -> %s = %s )" % (OBmk, OBm1))], "%s = %s" % (MPm, MPm1))
    p.st("mp2an", [om2, p.st("eqid", [], "%s = %s" % (B0, B0)), p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (MPm, MPm1, B0, B0, SM0, SM1))], "%s = %s" % (SM0, SM1))
    p.done()


def gen_kmrsqg(name, F, var, body, S1):
    p = P(name, "The renamed chain of ` df-kmrt ` written with the map %s of k41g." % ("` MNRF ` of the minor premises" if F == MNRF else "` MTF ` of the motive types"))
    OBp = RC("y'", "k'", PIN(body("k'")))
    OBg = RC("y'", "k'", "<. 5o , <. ( %s ` k' ) , %s >. >." % (F, B0))
    h = p.st("!cong", [], "( %s = k' -> %s = %s )" % (var, body(var), body("k'")))
    fv = p.st("fvmpt", [h, p.st("eqid", [], "%s = %s" % (F, F)), p.st("fvex", [], "%s e. _V" % body("k'"))], "( k' e. _om -> ( %s ` k' ) = %s )" % (F, body("k'")))
    c = Ctx(p, ("k' e. _om", "y' e. _V"))
    e1 = c.st("syl", [c.get("k' e. _om"), fv], "( %s ` k' ) = %s" % (F, body("k'")))
    e2 = c.st("syl", [e1, p.st("!cong", [], "( ( %s ` k' ) = %s -> %s = %s )" % (F, body("k'"), OBg, OBp))], "%s = %s" % (OBg, OBp))
    MPg, MPp = "( k' e. _om , y' e. _V |-> %s )" % OBg, "( k' e. _om , y' e. _V |-> %s )" % OBp
    m = p.st("mpoeq3ia", [e2], "%s = %s" % (MPg, MPp))
    SOgx = "seqom ( %s , %s )" % (MPg, B0)
    assert "seqom ( %s , %s )" % (MPp, B0) == S1
    p.st("mp2an", [m, p.st("eqid", [], "%s = %s" % (B0, B0)), p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (MPg, MPp, B0, B0, SOgx, S1))], "%s = %s" % (SOgx, S1))
    p.done()


def ren(p, T):
    """closed: |- T = T' with the level lists and the formers' names primed and the chains written with MNRF and MTF"""
    e1 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , i >. = <. 4o , i' >. )")], "%s = %s" % (U1o, U1p))
    e2 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , suc i >. = <. 4o , suc i' >. )")], "%s = %s" % (U2o, U2p))
    e3 = p.st("cbvmptv", [p.st("!cong", [], "( o = p1 -> %s = %s )" % (I_("o"), I_("p1")))], "%s = %s" % (NSo, NSp))
    e4 = p.st("kmrsqn", [], "%s = %s" % (SO0, SO1))
    e5 = p.st("kmrsqm", [], "%s = %s" % (SM0, SM1))
    e6 = p.st("eqcomi", [p.st("kmrsqng", [], "%s = %s" % (SOg, SO1))], "%s = %s" % (SO1, SOg))
    e7 = p.st("eqcomi", [p.st("kmrsqmg", [], "%s = %s" % (SMg, SM1))], "%s = %s" % (SM1, SMg))
    lab, cur = None, T
    for e, X, Y in ((e1, U1o, U1p), (e2, U2o, U2p), (e3, NSo, NSp), (e4, SO0, SO1), (e5, SM0, SM1), (e6, SO1, SOg), (e7, SM1, SMg)):
        r, nx = cong_rep(p, e, X, Y, cur)
        lab = r if lab is None else p.st("eqtri", [lab, r], "%s = %s" % (T, nx))
        cur = nx
    return lab, cur


def _target(node, r=True):
    s = node.pr()
    if r:
        s = trep(s, "r", "R")
    s = trep(trep(s, "d", "D"), "j", "J")
    for X, Y in ((U1o, U1p), (U2o, U2p), (NSo, NSp), (SO0, SO1), (SM0, SM1), (SO1, SOg), (SM1, SMg)):
        s = s.replace(X, Y)
    return s


RLm, RHm, RYm = _target(M.RLM), _target(M.RHM), _target(M.RYM, r=False)
for _t in (RLm, RHm, RYm):
    assert SOg in _t and SMg in _t and NSp in _t and U1o not in _t


def gen_kmryval():
    p = P("kmryval", "The value of the type of rule ` J ` of a mutual block.")
    X = M.RYM.pr()
    XD = trep(X, "d", "D")
    XJ = trep(XD, "j", "J")
    ov = p.st("ovmpo", [p.st("!cong", [], "( d = D -> %s = %s )" % (X, XD)), p.st("!cong", [], "( j = J -> %s = %s )" % (XD, XJ)), p.st("df-kmry", [], M.DF_KMRY),
                        p.st("fvex", [], "%s e. _V" % XJ)], "( ( D e. _V /\\ J e. _om ) -> ( D KMry J ) = %s )" % XJ)
    rn, TP = ren(p, XJ)
    assert TP == RYm, "ry"
    p.st("eqtrdi", [ov, rn], "( ( D e. _V /\\ J e. _om ) -> ( D KMry J ) = %s )" % RYm)
    p.done()


def gen_rval(name, opn, df, DF, node, target):
    p = P(name, "The value of the %s side of rule ` J ` of a mutual block with the recursors named ` R ` ." % ("left" if opn == "KMrl" else "right"))
    c = Ctx(p, ("R e. _V", "D e. _V", "J e. _om"))
    X = node.pr()
    MT = "( j e. _om |-> %s )" % X
    MR = trep(MT, "r", "R")
    MD = trep(MR, "d", "D")
    ov = p.st("ovmpo", [p.st("!cong", [], "( r = R -> %s = %s )" % (MT, MR)), p.st("!cong", [], "( d = D -> %s = %s )" % (MR, MD)), p.st(df, [], DF),
                        p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % MD)], "( ( R e. _V /\\ D e. _V ) -> ( R %s D ) = %s )" % (opn, MD))
    o1 = c.st("syl2anc", [c.get("R e. _V"), c.get("D e. _V"), ov], "( R %s D ) = %s" % (opn, MD))
    BDd = MD[len("( j e. _om |-> "):-2]
    BJ = trep(BDd, "j", "J")
    f1 = c.st("syl", [c.get("J e. _om"), p.st("fvmpt", [p.st("!cong", [], "( j = J -> %s = %s )" % (BDd, BJ)), p.st("eqid", [], "%s = %s" % (MD, MD)), p.st("fvex", [], "%s e. _V" % BJ)],
                                              "( J e. _om -> ( %s ` J ) = %s )" % (MD, BJ))], "( %s ` J ) = %s" % (MD, BJ))
    o2 = c.st("eqtrd", [c.st("fveq1d", [o1], "( ( R %s D ) ` J ) = ( %s ` J )" % (opn, MD)), f1], "( ( R %s D ) ` J ) = %s" % (opn, BJ))
    rn, TP = ren(p, BJ)
    assert TP == target, name
    c.st("eqtrdi", [o2, rn], "( ( R %s D ) ` J ) = %s" % (opn, target))
    p.done()


if __name__ == "__main__":
    gen_kmrsqn()
    gen_kmrsqm()
    gen_kmrsqg("kmrsqng", MNRF, "a'", MNR, SO1)
    gen_kmrsqg("kmrsqmg", MTF, "c'", MTk, SM1)
    gen_kmryval()
    gen_rval("kmrlval", "KMrl", "df-kmrl", M.DF_KMRL, M.RLM, RLm)
    gen_rval("kmrhval", "KMrh", "df-kmrh", M.DF_KMRH, M.RHM, RHm)
    open("k44a.msrc", "w").write("\n".join(kh.L) + "\n")
