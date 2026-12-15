#!/usr/bin/env python3
"""v2 (k92, eighth part): blanking the converted fields.  At a tree of an
auxiliary constructor ` J ` copying the constructor ` O ` of a Step 4b
block ` E ` , when the fields of ` J ` whose target is ` J ` 's own former
are the recursive positions of ` O ` and both have ` fJ ` fields: blanking
the recursive positions of ` O ` (k24's ` ZR ` ) in the valuation converted
by the family ` GQ ` (k92f: every auxiliary child by ` Q ` ) and rebased
onto ` R ` gives the valuation converted by ` GW ` (k92c: the
container's recursion sent to ` (/) ` ) rebased onto ` R ` ( kzrw ).
Writes k92h.msrc."""
import kh
from kh import P, D2
from kind import Ctx
from k13b import up
from k15b import dpr
from k24a import ZR, RP
from k42d import RPJ, fJ
from k64b import RB
from k92a import SELF
from k92c import SC, C0, KF, IL, IFC, GGb as GWb, GG as GW, CVG as CVW
from k92f import GQ, GQb, CVQ, gq_at
del kh.L[:]

fO = dpr("E")["f"]("O")
RPEO = RP("E", "O")
SELFJ = SELF("D", "J")
KZRW_H = (("%s e. _om" % fJ, "%s = %s" % (fO, fJ)), ("%s = %s" % (SELFJ, RPEO), "V e. %s" % D2))
LHS = ZR("E", "O", RB(CVQ(fJ, "V"), fJ, "R"))
KZRW = "%s = %s" % (LHS, RB(CVW(fJ, "V"), fJ, "R"))
for _v in ("v", "u", "i", "k'", "w'"):
    assert _v not in set(fO.split()) | set(SELFJ.split()) | set(RPEO.split())
assert SELFJ == "{ k e. %s | %s }" % (RPJ, SC("k").split(" /\\ ", 1)[1][:-2]), SELFJ


def gw_at(p, c, x, xO):
    """( c.H -> ( GW ` x ) = GWb ( x ) )"""
    ilv = p.st("ax-mp", [p.st("lwex", [], "LW e. _V"), p.st("resiexg", [], "( LW e. _V -> %s e. _V )" % IL)], "%s e. _V" % IL)
    gkv = p.st("ifex", [kh.mptex(p, C0), p.st("ifex", [kh.mptex(p, KF), ilv], "%s e. _V" % IFC(x))], "%s e. _V" % GWb(x))
    return c.st("syl", [xO, p.st("fvmpt", [p.st("!cong", [], "( k' = %s -> %s = %s )" % (x, GWb("k'"), GWb(x))), p.st("eqid", [], "%s = %s" % (GW, GW)), gkv],
                                 "( %s e. _om -> ( %s ` %s ) = %s )" % (x, GW, x, GWb(x)))], "( %s ` %s ) = %s" % (GW, x, GWb(x)))


def cv_at(p, c, CVF, G, vO):
    """( c.H -> ( CVF ` v ) = if ( v e. fJ , ( ( G ` KSb ) ` ( V ` v ) ) , ( V ` v ) ) )"""
    B = lambda i: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( V ` %s ) ) , ( V ` %s ) )" % (i, fJ, G, fJ, i, i, i)
    assert CVF == "( i e. _om |-> %s )" % B("i")
    bv = p.st("ifex", [p.st("fvex", [], "( ( %s ` ( KSb ` <. %s , suc v >. ) ) ` ( V ` v ) ) e. _V" % (G, fJ)), p.st("fvex", [], "( V ` v ) e. _V")], "%s e. _V" % B("v"))
    return c.st("syl", [vO, p.st("fvmpt", [p.st("!cong", [], "( i = v -> %s = %s )" % (B("i"), B("v"))), p.st("eqid", [], "%s = %s" % (CVF, CVF)), bv],
                                 "( v e. _om -> ( %s ` v ) = %s )" % (CVF, B("v")))], "( %s ` v ) = %s" % (CVF, B("v")))


def rb_at(p, c, CVF, vO):
    """( c.H -> ( RB ( CVF , fJ , R ) ` v ) = if ( v e. fJ , ( CVF ` v ) , ( R ` ( KSb ` <. v , fJ >. ) ) ) )"""
    F = RB(CVF, fJ, "R")
    B = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( R ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, CVF, u, u, fJ)
    assert F == "( u e. _om |-> %s )" % B("u")
    bv = p.st("ifex", [p.st("fvex", [], "( %s ` v ) e. _V" % CVF), p.st("fvex", [], "( R ` ( KSb ` <. v , %s >. ) ) e. _V" % fJ)], "%s e. _V" % B("v"))
    return c.st("syl", [vO, p.st("fvmpt", [p.st("!cong", [], "( u = v -> %s = %s )" % (B("u"), B("v"))), p.st("eqid", [], "%s = %s" % (F, F)), bv],
                                 "( v e. _om -> ( %s ` v ) = %s )" % (F, B("v")))], "( %s ` v ) = %s" % (F, B("v")))


def gen_kzrw():
    p = P("kzrw", "v2: blanking the container's recursive positions in the valuation of an auxiliary constructor's fields converted with every auxiliary child converted, rebased, gives the valuation converted with the container's recursion sent to ` (/) ` , rebased.")
    c = Ctx(p, KZRW_H)
    g = c.get
    fOm, foj, sfe, vD = g("%s e. _om" % fJ), g("%s = %s" % (fO, fJ)), g("%s = %s" % (SELFJ, RPEO)), g("V e. %s" % D2)
    vf = c.st("syl", [vD, p.st("elmapi", [], "( V e. %s -> V : _om --> LW )" % D2)], "V : _om --> LW")
    c2 = Ctx(p, (c.t, "v e. _om"))
    ch2 = [c.H, c2.H]
    vO = c2.get("v e. _om")
    FQ, FW = RB(CVQ(fJ, "V"), fJ, "R"), RB(CVW(fJ, "V"), fJ, "R")
    K_ = "( KSb ` <. %s , suc v >. )" % fJ
    KO_ = "( KSb ` <. %s , suc v >. )" % fO
    RBv = "( R ` ( KSb ` <. v , %s >. ) )" % fJ
    ZC = "( v e. %s /\\ %s e. %s )" % (fO, KO_, RPEO)
    LB_ = "if ( %s , (/) , ( %s ` v ) )" % (ZC, FQ)
    RB_ = "if ( v e. %s , ( %s ` v ) , %s )" % (fJ, CVW(fJ, "V"), RBv)
    assert LHS == "( v e. _om |-> %s )" % LB_
    rq = rb_at(p, c2, CVQ(fJ, "V"), vO)
    rw_ = rb_at(p, c2, CVW(fJ, "V"), vO)
    GOAL = "%s = ( %s ` v )" % (LB_, FW)
    # v in fJ
    ca = Ctx(p, (c2.t, "v e. %s" % fJ))
    cha = ch2 + [ca.H]
    La = lambda lab, st: up(p, lab, st, cha)
    La2 = lambda lab, st: up(p, lab, st, [c2.H, ca.H])
    vF = ca.get("v e. %s" % fJ)
    sb = ca.st("syl2anc", [La(fOm, "%s e. _om" % fJ), vF, p.st("ksbreg", [], "( ( %s e. _om /\\ v e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = v ) )" % (fJ, fJ, K_, fJ, fJ, K_))],
               "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = v )" % (K_, fJ, fJ, K_))
    kF = ca.st("simpld", [sb], "%s e. %s" % (K_, fJ))
    kO = ca.st("syl2anc", [kF, La(fOm, "%s e. _om" % fJ), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (K_, fJ, fJ, K_))], "%s e. _om" % K_)
    CQv = "( ( %s ` %s ) ` ( V ` v ) )" % (GQ, K_)
    CWv = "( ( %s ` %s ) ` ( V ` v ) )" % (GW, K_)
    cq = ca.st("eqtrd", [La2(cv_at(p, c2, CVQ(fJ, "V"), GQ, vO), "( %s ` v ) = if ( v e. %s , %s , ( V ` v ) )" % (CVQ(fJ, "V"), fJ, CQv)),
                         ca.st("iftrued", [vF], "if ( v e. %s , %s , ( V ` v ) ) = %s" % (fJ, CQv, CQv))], "( %s ` v ) = %s" % (CVQ(fJ, "V"), CQv))
    cw = ca.st("eqtrd", [La2(cv_at(p, c2, CVW(fJ, "V"), GW, vO), "( %s ` v ) = if ( v e. %s , %s , ( V ` v ) )" % (CVW(fJ, "V"), fJ, CWv)),
                         ca.st("iftrued", [vF], "if ( v e. %s , %s , ( V ` v ) ) = %s" % (fJ, CWv, CWv))], "( %s ` v ) = %s" % (CVW(fJ, "V"), CWv))
    fqa = ca.st("eqtrd", [La2(rq, "( %s ` v ) = if ( v e. %s , ( %s ` v ) , %s )" % (FQ, fJ, CVQ(fJ, "V"), RBv)),
                          ca.st("iftrued", [vF], "if ( v e. %s , ( %s ` v ) , %s ) = ( %s ` v )" % (fJ, CVQ(fJ, "V"), RBv, CVQ(fJ, "V")))], "( %s ` v ) = ( %s ` v )" % (FQ, CVQ(fJ, "V")))
    fwa = ca.st("eqtrd", [La2(rw_, "( %s ` v ) = %s" % (FW, RB_)), ca.st("iftrued", [vF], "%s = ( %s ` v )" % (RB_, CVW(fJ, "V")))], "( %s ` v ) = ( %s ` v )" % (FW, CVW(fJ, "V")))
    kk = ca.st("syl", [La(foj, "%s = %s" % (fO, fJ)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (fO, fJ, KO_, K_))], "%s = %s" % (KO_, K_))
    vfo = ca.st("eleqtrrd", [vF, La(foj, "%s = %s" % (fO, fJ))], "v e. %s" % fO)
    # the recursive position test of O and J's own former test agree at K_
    SCk = SC(K_)
    elr = p.st("elrab", [p.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (K_, SC("k").split(" /\\ ", 1)[1][:-2], SCk.split(" /\\ ", 1)[1][:-2]))],
               "( %s e. %s <-> %s )" % (K_, SELFJ, SCk))
    sfr = ca.st("bitr3id", [elr, ca.st("eleq2d", [La(sfe, "%s = %s" % (SELFJ, RPEO))], "( %s e. %s <-> %s e. %s )" % (K_, SELFJ, K_, RPEO))], "( %s <-> %s e. %s )" % (SCk, K_, RPEO))
    # K_ a recursive position of O
    caa = Ctx(p, (ca.t, "%s e. %s" % (K_, RPEO)))
    chaa = cha + [caa.H]
    Laa = lambda lab, st: up(p, lab, st, chaa)
    Laa3 = lambda lab, st: up(p, lab, st, [ca.H, caa.H])
    kR = caa.get("%s e. %s" % (K_, RPEO))
    zc = caa.st("jca", [Laa3(vfo, "v e. %s" % fO), caa.st("eqeltrd", [Laa3(kk, "%s = %s" % (KO_, K_)), kR], "%s e. %s" % (KO_, RPEO))], ZC)
    l0 = caa.st("iftrued", [zc], "%s = (/)" % LB_)
    sck = caa.st("mpbird", [kR, Laa3(sfr, "( %s <-> %s e. %s )" % (SCk, K_, RPEO))], SCk)
    gw0 = caa.st("eqtrd", [up(p, gw_at(p, ca, K_, kO), "( %s ` %s ) = %s" % (GW, K_, GWb(K_)), [ca.H, caa.H]), caa.st("iftrued", [sck], "%s = %s" % (GWb(K_), C0))], "( %s ` %s ) = %s" % (GW, K_, C0))
    vl = caa.st("ffvelcdmd", [Laa(vf, "V : _om --> LW"), up(p, vO, "v e. _om", [c2.H, ca.H, caa.H])], "( V ` v ) e. LW")
    c0v = caa.st("syl", [vl, p.st("fvmpt", [p.st("!cong", [], "( w' = ( V ` v ) -> (/) = (/) )"), p.st("eqid", [], "%s = %s" % (C0, C0)), p.st("0ex", [], "(/) e. _V")],
                                  "( ( V ` v ) e. LW -> ( %s ` ( V ` v ) ) = (/) )" % C0)], "( %s ` ( V ` v ) ) = (/)" % C0)
    cw0 = caa.st("eqtrd", [caa.st("fveq1d", [gw0], "%s = ( %s ` ( V ` v ) )" % (CWv, C0)), c0v], "%s = (/)" % CWv)
    r0 = caa.st("eqtrd", [caa.st("eqtrd", [Laa3(fwa, "( %s ` v ) = ( %s ` v )" % (FW, CVW(fJ, "V"))), Laa3(cw, "( %s ` v ) = %s" % (CVW(fJ, "V"), CWv))], "( %s ` v ) = %s" % (FW, CWv)), cw0], "( %s ` v ) = (/)" % FW)
    ra_a = caa.st("eqtr4d", [l0, r0], GOAL)
    # K_ not a recursive position of O
    can = Ctx(p, (ca.t, "-. %s e. %s" % (K_, RPEO)))
    Lan = lambda lab, st: up(p, lab, st, [ca.H, can.H])
    nkR = can.get("-. %s e. %s" % (K_, RPEO))
    nzc = can.st("intnand", [can.st("mtbird", [nkR, can.st("eleq1d", [Lan(kk, "%s = %s" % (KO_, K_))], "( %s e. %s <-> %s e. %s )" % (KO_, RPEO, K_, RPEO))], "-. %s e. %s" % (KO_, RPEO))], "-. %s" % ZC)
    l1 = can.st("iffalsed", [nzc], "%s = ( %s ` v )" % (LB_, FQ))
    nsc = can.st("mtbird", [nkR, Lan(sfr, "( %s <-> %s e. %s )" % (SCk, K_, RPEO))], "-. %s" % SCk)
    gwq = can.st("eqtrd", [up(p, gw_at(p, ca, K_, kO), "( %s ` %s ) = %s" % (GW, K_, GWb(K_)), [ca.H, can.H]), can.st("iffalsed", [nsc], "%s = %s" % (GWb(K_), IFC(K_)))], "( %s ` %s ) = %s" % (GW, K_, IFC(K_)))
    assert GQb(K_) == IFC(K_)
    gwgq = can.st("eqtr4d", [gwq, up(p, gq_at(p, ca, K_, kO), "( %s ` %s ) = %s" % (GQ, K_, GQb(K_)), [ca.H, can.H])], "( %s ` %s ) = ( %s ` %s )" % (GW, K_, GQ, K_))
    cwq = can.st("fveq1d", [gwgq], "%s = %s" % (CWv, CQv))
    lq = can.st("eqtrd", [can.st("eqtrd", [l1, Lan(fqa, "( %s ` v ) = ( %s ` v )" % (FQ, CVQ(fJ, "V")))], "%s = ( %s ` v )" % (LB_, CVQ(fJ, "V"))), Lan(cq, "( %s ` v ) = %s" % (CVQ(fJ, "V"), CQv))], "%s = %s" % (LB_, CQv))
    rq_ = can.st("eqtrd", [Lan(fwa, "( %s ` v ) = ( %s ` v )" % (FW, CVW(fJ, "V"))), Lan(cw, "( %s ` v ) = %s" % (CVW(fJ, "V"), CWv))], "( %s ` v ) = %s" % (FW, CWv))
    ra_n = can.st("eqtr4d", [lq, can.st("eqtrd", [rq_, cwq], "( %s ` v ) = %s" % (FW, CQv))], GOAL)
    ra = p.st("pm2.61dan", [ra_a, ra_n], "( %s -> %s )" % (ca.H, GOAL))
    # v not in fJ
    cn = Ctx(p, (c2.t, "-. v e. %s" % fJ))
    chn = ch2 + [cn.H]
    Ln = lambda lab, st: up(p, lab, st, chn)
    Ln2 = lambda lab, st: up(p, lab, st, [c2.H, cn.H])
    nvF = cn.get("-. v e. %s" % fJ)
    nvo = cn.st("mtbird", [nvF, cn.st("eleq2d", [Ln(foj, "%s = %s" % (fO, fJ))], "( v e. %s <-> v e. %s )" % (fO, fJ))], "-. v e. %s" % fO)
    nzn = cn.st("intnanrd", [nvo], "-. %s" % ZC)
    l2 = cn.st("iffalsed", [nzn], "%s = ( %s ` v )" % (LB_, FQ))
    fqn = cn.st("eqtrd", [Ln2(rq, "( %s ` v ) = if ( v e. %s , ( %s ` v ) , %s )" % (FQ, fJ, CVQ(fJ, "V"), RBv)),
                          cn.st("iffalsed", [nvF], "if ( v e. %s , ( %s ` v ) , %s ) = %s" % (fJ, CVQ(fJ, "V"), RBv, RBv))], "( %s ` v ) = %s" % (FQ, RBv))
    fwn = cn.st("eqtrd", [Ln2(rw_, "( %s ` v ) = %s" % (FW, RB_)), cn.st("iffalsed", [nvF], "%s = %s" % (RB_, RBv))], "( %s ` v ) = %s" % (FW, RBv))
    rn = cn.st("eqtr4d", [cn.st("eqtrd", [l2, fqn], "%s = %s" % (LB_, RBv)), fwn], GOAL)
    pt = p.st("pm2.61dan", [ra, rn], "( %s -> %s )" % (c2.H, GOAL))
    BW = lambda u: "( %s ` %s )" % (FW, u)
    m = p.st("mpteq2dva", [pt], "( %s -> %s = ( v e. _om |-> %s ) )" % (c.H, LHS, BW("v")))
    FWB = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( R ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, CVW(fJ, "V"), u, u, fJ)
    assert FW == "( u e. _om |-> %s )" % FWB("u")
    # ( v e. _om |-> ( FW ` v ) ) = FW : FW is a function on _om
    fn = p.st("mptfng", [p.st("eqid", [], "%s = %s" % (FW, FW))], "( A. u e. _om %s e. _V <-> %s Fn _om )" % (FWB("u"), FW))
    allv = p.st("rgenw", [p.st("ifex", [p.st("fvex", [], "( %s ` u ) e. _V" % CVW(fJ, "V")), p.st("fvex", [], "( R ` ( KSb ` <. u , %s >. ) ) e. _V" % fJ)], "%s e. _V" % FWB("u"))],
                "A. u e. _om %s e. _V" % FWB("u"))
    ffn = p.st("mpbi", [allv, fn], "%s Fn _om" % FW)
    fe = p.st("mpbi", [ffn, p.st("dffn5", [], "( %s Fn _om <-> %s = ( v e. _om |-> %s ) )" % (FW, FW, BW("v")))], "%s = ( v e. _om |-> %s )" % (FW, BW("v")))
    c.st("eqtr4d", [m, c.st("a1i", [fe], "%s = ( v e. _om |-> %s )" % (FW, BW("v")))], KZRW)
    p.done()


if __name__ == "__main__":
    gen_kzrw()
    open("k92h.msrc", "w").write("\n".join(kh.L) + "\n")
