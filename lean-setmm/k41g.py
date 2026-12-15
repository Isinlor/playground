#!/usr/bin/env python3
"""Step 4c, M4 (k41, seventh part): the recursor type of former ` E ` of a
mutual block with its bound variables renamed ( kmrtrp , the analogue of
k27f's krtrp: ` i ` , ` k ` , ` y ` , ` e ` , ` w ` , ` n ` primed, the
name's application count ` q ` to ` q1 ` and the formers' index ` o ` to
` p1 ` ), and as the recursor type with motive types ` ( H ` e ) ` and minor
premises ` ( G ` k ) ` at the maps of the motive types and minor premises of
` df-kmrt ` ( kmrtrg ).  Writes k41g.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import trep
from k16a import RC
import k12tpl as T
import k39tpl as M
import k41h as H
from k41h import B0, PIN, NF
from k41f import RTGm

RTMd = M.RTM.pr()
assert RTMd.split().count("t") == 8
R0 = trep(trep(RTMd, "d", "D"), "t", "E")
RT1 = trep(H.tpr(M.RTM), "t", "E")
MTk = lambda x: trep(H.tpr(M.MT(T.V("KK"))), "KK", x)
MNR = lambda x: H.MNRk(x)
MTF = "( c' e. _om |-> %s )" % MTk("c'")
MNRF = "( a' e. _om |-> %s )" % MNR("a'")
RTG2 = trep(trep(RTGm, "H", MTF), "G", MNRF)


def cong_rep(p, lab_eq, X, Y, whole):
    """from |- X = Y and the whole term containing X, |- whole = whole [ X := Y ]"""
    new = trep(whole, X, Y)
    assert new != whole
    return p.st("ax-mp", [lab_eq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (X, Y, whole, new))], "%s = %s" % (whole, new)), new


def gen_kmrtrp():
    p = P("kmrtrp", "The recursor type of former ` E ` of a mutual block with its bound variables renamed.")
    dk = p.st("df-kmrt", [], M.DF_KMRT)
    Rd = trep(RTMd, "d", "D")
    h1 = p.st("!cong", [], "( d = D -> %s = %s )" % (RTMd, Rd))
    h2 = p.st("!cong", [], "( t = E -> %s = %s )" % (Rd, R0))
    f1 = p.st("ovmpo", [h1, h2, dk, p.st("fvex", [], "%s e. _V" % R0)], "( ( D e. _V /\\ E e. _om ) -> ( D KMrt E ) = %s )" % R0)
    chain = []
    cur = R0
    # the level lists
    U1o, U2o = "( i e. _om |-> <. 4o , i >. )", "( i e. _om |-> <. 4o , suc i >. )"
    U1p, U2p = "( i' e. _om |-> <. 4o , i' >. )", "( i' e. _om |-> <. 4o , suc i' >. )"
    e1 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , i >. = <. 4o , i' >. )")], "%s = %s" % (U1o, U1p))
    e2 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , suc i >. = <. 4o , suc i' >. )")], "%s = %s" % (U2o, U2p))
    for lab, X, Y in ((e1, U1o, U1p), (e2, U2o, U2p)):
        r, cur = cong_rep(p, lab, X, Y, cur)
        chain.append(r)
    # the names of the formers
    I_ = lambda o: "( 1st ` ( ( 1st ` D ) ` %s ) )" % o
    NSo, NSp = "( o e. %s |-> %s )" % (NF, I_("o")), "( p1 e. %s |-> %s )" % (NF, I_("p1"))
    e3 = p.st("cbvmptv", [p.st("!cong", [], "( o = p1 -> %s = %s )" % (I_("o"), I_("p1")))], "%s = %s" % (NSo, NSp))
    r, cur = cong_rep(p, e3, NSo, NSp, cur)
    chain.append(r)
    # the chain of induction hypotheses inside each minor premise
    ivu = ("n", "e", "w", "q")
    ivp = ("n'", "e'", "w'", "q1")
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
    OB0 = RC("y", "k", PIN(H.MNRk("k", ivu)))
    OB0p = RC("y", "k", PIN(H.MNRk("k", ivp)))
    assert trep(OB0, H.SEQF("k", ivu), H.SEQF("k", ivp)) == OB0p
    ob = p.st("ax-mp", [sq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (H.SEQF("k", ivu), H.SEQF("k", ivp), OB0, OB0p))], "%s = %s" % (OB0, OB0p))
    MP0 = "( k e. _om , y e. _V |-> %s )" % OB0
    MP0p = "( k e. _om , y e. _V |-> %s )" % OB0p
    OB1k = trep(OB0p, "k", "k'")
    OB1 = trep(OB1k, "y", "y'")
    assert OB1 == RC("y'", "k'", PIN(MNR("k'")))
    MP1 = "( k' e. _om , y' e. _V |-> %s )" % OB1
    o1 = p.st("mpoeq3ia", [p.st("a1i", [ob], "( ( k e. _om /\\ y e. _V ) -> %s = %s )" % (OB0, OB0p))], "%s = %s" % (MP0, MP0p))
    o2 = p.st("cbvmpov", [p.st("!cong", [], "( k = k' -> %s = %s )" % (OB0p, OB1k)), p.st("!cong", [], "( y = y' -> %s = %s )" % (OB1k, OB1))], "%s = %s" % (MP0p, MP1))
    om = p.st("eqtri", [o1, o2], "%s = %s" % (MP0, MP1))
    SO0, SO1 = "seqom ( %s , %s )" % (MP0, B0), "seqom ( %s , %s )" % (MP1, B0)
    sqo = p.st("mp2an", [om, p.st("eqid", [], "%s = %s" % (B0, B0)), p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (MP0, MP1, B0, B0, SO0, SO1))], "%s = %s" % (SO0, SO1))
    assert SO0 in cur, "minor chain"
    r, cur = cong_rep(p, sqo, SO0, SO1, cur)
    chain.append(r)
    # the chain of motives
    OBm = RC("y", "k", PIN(MTk("k")))
    OBmk = trep(OBm, "k", "k'")
    OBm1 = trep(OBmk, "y", "y'")
    MPm, MPm1 = "( k e. _om , y e. _V |-> %s )" % OBm, "( k' e. _om , y' e. _V |-> %s )" % OBm1
    om2 = p.st("cbvmpov", [p.st("!cong", [], "( k = k' -> %s = %s )" % (OBm, OBmk)), p.st("!cong", [], "( y = y' -> %s = %s )" % (OBmk, OBm1))], "%s = %s" % (MPm, MPm1))
    SM0, SM1 = "seqom ( %s , %s )" % (MPm, B0), "seqom ( %s , %s )" % (MPm1, B0)
    sqm = p.st("mp2an", [om2, p.st("eqid", [], "%s = %s" % (B0, B0)), p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (MPm, MPm1, B0, B0, SM0, SM1))], "%s = %s" % (SM0, SM1))
    assert SM0 in cur, "motive chain"
    r, cur = cong_rep(p, sqm, SM0, SM1, cur)
    chain.append(r)
    assert cur == RT1, "rt1"
    # compose
    eqs = [R0]
    w = R0
    for X, Y in ((U1o, U1p), (U2o, U2p), (NSo, NSp), (SO0, SO1), (SM0, SM1)):
        w = trep(w, X, Y)
        eqs.append(w)
    acc = chain[0]
    for k in range(1, len(chain)):
        acc = p.st("eqtri", [acc, chain[k]], "%s = %s" % (R0, eqs[k + 1]))
    p.st("eqtrdi", [f1, acc], "( ( D e. _V /\\ E e. _om ) -> ( D KMrt E ) = %s )" % RT1)
    p.done()


def gen_kmrtrg():
    p = P("kmrtrg", "The recursor type of former ` E ` of a mutual block is the recursor type with motive types ` ( H ` e ) ` and minor premises "
          "` ( G ` k ) ` at the maps of the motive types and minor premises of ` df-kmrt ` .")
    cur = RTG2
    for F, var, body in ((MNRF, "a'", MNR), (MTF, "c'", MTk)):
        OBp = RC("y'", "k'", PIN(body("k'")))
        OBg = RC("y'", "k'", "<. 5o , <. ( %s ` k' ) , %s >. >." % (F, B0))
        h = p.st("!cong", [], "( %s = k' -> %s = %s )" % (var, body(var), body("k'")))
        fv = p.st("fvmpt", [h, p.st("eqid", [], "%s = %s" % (F, F)), p.st("fvex", [], "%s e. _V" % body("k'"))], "( k' e. _om -> ( %s ` k' ) = %s )" % (F, body("k'")))
        c = Ctx(p, ("k' e. _om", "y' e. _V"))
        e1 = c.st("syl", [c.get("k' e. _om"), fv], "( %s ` k' ) = %s" % (F, body("k'")))
        e2 = c.st("syl", [e1, p.st("!cong", [], "( ( %s ` k' ) = %s -> %s = %s )" % (F, body("k'"), OBg, OBp))], "%s = %s" % (OBg, OBp))
        MPg, MPp = "( k' e. _om , y' e. _V |-> %s )" % OBg, "( k' e. _om , y' e. _V |-> %s )" % OBp
        m = p.st("mpoeq3ia", [e2], "%s = %s" % (MPg, MPp))
        SOg, SOp = "seqom ( %s , %s )" % (MPg, B0), "seqom ( %s , %s )" % (MPp, B0)
        sq = p.st("mp2an", [m, p.st("eqid", [], "%s = %s" % (B0, B0)), p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (MPg, MPp, B0, B0, SOg, SOp))], "%s = %s" % (SOg, SOp))
        assert SOg in cur
        new = trep(cur, SOg, SOp)
        r = p.st("ax-mp", [sq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SOg, SOp, cur, new))], "%s = %s" % (cur, new))
        if cur == RTG2:
            acc = r
        else:
            acc = p.st("eqtri", [acc, r], "%s = %s" % (RTG2, new))
        cur = new
    assert cur == RT1, "rtg"
    p.st("eqtr4di", [p.st("kmrtrp", [], "( ( D e. _V /\\ E e. _om ) -> ( D KMrt E ) = %s )" % RT1), acc], "( ( D e. _V /\\ E e. _om ) -> ( D KMrt E ) = %s )" % RTG2)
    p.done()


if __name__ == "__main__":
    gen_kmrtrp()
    gen_kmrtrg()
    open("k41g.msrc", "w").write("\n".join(kh.L) + "\n")
