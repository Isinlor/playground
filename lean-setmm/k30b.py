#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), second part: the
values of the left side, the right side and the type of rule ` J `
( ` krlrval ` , ` krhrval ` , ` kryrval ` ), whose telescope has the minor
premises of ` df-krtr ` as the map ` MNRF ` of k27f ( ` kseqrg ` : the chain
of ` df-krtr ` printed with ` D ` is ` SEQFG ` at ` G = MNRF ` ), and the
shape of such a telescope for minor premises given by a map ` G `
( ` ktelg ` : k17a's ` ktel ` run with the chain of k27f's ` krtgsh ` ).
Writes k30b.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D3, KPS, trep, rw, up
from k16a import BD, DM, RC
import k16b
from k16b import Pp, Qq, Mm, A1p, MTp, IDXp, Cs, Fs, Ks, US1, US2
import k23tpl as TR
import k27h as H
import k27f
from k27f import RTG, SEQFG, SQG, CHG, PITG, GM, GG, HDG_t, KRTGSH_C, MNRF, MNR, PINR, B0
import k17a

U1o, U2o = "( i e. _om |-> <. 4o , i >. )", "( i e. _om |-> <. 4o , suc i >. )"
TB = lambda x: trep(x, "G", MNRF)


def seq_names():
    ivu, ivp = ("n", "e", "w"), ("n'", "e'", "w'")
    OB0 = RC("y", "k", "<. 5o , <. %s , %s >. >." % (H.MNRk("k", ivu), B0))
    MP0 = "( k e. _om , y e. _V |-> %s )" % OB0
    SO0 = "seqom ( %s , %s )" % (MP0, B0)
    OBg = RC("y'", "k'", "<. 5o , <. ( %s ` k' ) , %s >. >." % (MNRF, B0))
    SOg = "seqom ( ( k' e. _om , y' e. _V |-> %s ) , %s )" % (OBg, B0)
    assert SOg == TB(SEQFG)
    return SO0, SOg


SO0, SOg = seq_names()


def gen_kseqrg():
    """the steps of k27f's krtrp and krtrg on the chain alone"""
    p = P("kseqrg", "The chain of the minor premises of ` df-krtr ` printed with the declaration ` D ` is the chain of a recursor type whose minor premises are given by the map ` MNRF ` .")
    ivu, ivp = ("n", "e", "w"), ("n'", "e'", "w'")
    bn, bnp = H.STEPF("k", "e", "w", "n"), H.STEPF("k", "e", "w", "n'")
    BKk = H.BK("k", "e", "( 1st ` w )")
    F5 = lambda v: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (BKk, v)
    RABn, RABp = "{ n e. _om | -. %s }" % F5("n"), "{ n' e. _om | -. %s }" % F5("n'")
    cb = p.st("cbvrabv", [p.st("!cong", [], "( n = n' -> ( -. %s <-> -. %s ) )" % (F5("n"), F5("n'")))], "%s = %s" % (RABn, RABp))
    be = p.st("ax-mp", [cb, p.st("!cong", [], "( %s = %s -> %s = %s )" % (RABn, RABp, bn, bnp))], "%s = %s" % (bn, bnp))
    m1 = p.st("mpoeq3ia", [p.st("a1i", [be], "( ( e e. _om /\\ w e. _V ) -> %s = %s )" % (bn, bnp))], "%s = %s" % (H.MPF("k", "n", "e", "w"), H.MPF("k", "n'", "e", "w")))
    b1 = H.STEPF("k", "e'", "w", "n'")
    m2 = p.st("cbvmpov", [p.st("!cong", [], "( e = e' -> %s = %s )" % (bnp, b1)), p.st("!cong", [], "( w = w' -> %s = %s )" % (b1, H.STEPF("k", "e'", "w'", "n'")))],
              "%s = %s" % (H.MPF("k", "n'", "e", "w"), H.MPF("k", *ivp)))
    mm = p.st("eqtri", [m1, m2], "%s = %s" % (H.MPF("k", *ivu), H.MPF("k", *ivp)))
    S0 = H.S0
    sq = p.st("mp2an", [mm, p.st("eqid", [], "%s = %s" % (S0, S0)),
                        p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (H.MPF("k", *ivu), H.MPF("k", *ivp), S0, S0, H.SEQF("k", ivu), H.SEQF("k", ivp)))],
              "%s = %s" % (H.SEQF("k", ivu), H.SEQF("k", ivp)))
    OB0 = RC("y", "k", "<. 5o , <. %s , %s >. >." % (H.MNRk("k", ivu), B0))
    OB0p = RC("y", "k", "<. 5o , <. %s , %s >. >." % (H.MNRk("k", ivp), B0))
    ob = p.st("ax-mp", [sq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (H.SEQF("k", ivu), H.SEQF("k", ivp), OB0, OB0p))], "%s = %s" % (OB0, OB0p))
    MP0 = "( k e. _om , y e. _V |-> %s )" % OB0
    MP0p = "( k e. _om , y e. _V |-> %s )" % OB0p
    OB1 = trep(trep(OB0p, "k", "k'"), "y", "y'")
    OB1k = trep(OB0p, "k", "k'")
    MP1 = "( k' e. _om , y' e. _V |-> %s )" % OB1
    o1 = p.st("mpoeq3ia", [p.st("a1i", [ob], "( ( k e. _om /\\ y e. _V ) -> %s = %s )" % (OB0, OB0p))], "%s = %s" % (MP0, MP0p))
    o2 = p.st("cbvmpov", [p.st("!cong", [], "( k = k' -> %s = %s )" % (OB0p, OB1k)), p.st("!cong", [], "( y = y' -> %s = %s )" % (OB1k, OB1))], "%s = %s" % (MP0p, MP1))
    om = p.st("eqtri", [o1, o2], "%s = %s" % (MP0, MP1))
    SO1 = "seqom ( %s , %s )" % (MP1, B0)
    assert SO0 == "seqom ( %s , %s )" % (MP0, B0)
    sqo = p.st("mp2an", [om, p.st("eqid", [], "%s = %s" % (B0, B0)), p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (MP0, MP1, B0, B0, SO0, SO1))], "%s = %s" % (SO0, SO1))
    # krtrg's step: the map MNRF
    OBp = RC("y'", "k'", PINR("k'"))
    assert OBp == OB1
    OBg = RC("y'", "k'", "<. 5o , <. ( %s ` k' ) , %s >. >." % (MNRF, B0))
    h = p.st("!cong", [], "( a' = k' -> %s = %s )" % (MNR("a'"), MNR("k'")))
    fv = p.st("fvmpt", [h, p.st("eqid", [], "%s = %s" % (MNRF, MNRF)), p.st("fvex", [], "%s e. _V" % MNR("k'"))], "( k' e. _om -> ( %s ` k' ) = %s )" % (MNRF, MNR("k'")))
    c = Ctx(p, ("k' e. _om", "y' e. _V"))
    e1 = c.st("syl", [c.get("k' e. _om"), fv], "( %s ` k' ) = %s" % (MNRF, MNR("k'")))
    e2 = c.st("syl", [e1, p.st("!cong", [], "( ( %s ` k' ) = %s -> %s = %s )" % (MNRF, MNR("k'"), OBg, OBp))], "%s = %s" % (OBg, OBp))
    MPg = "( k' e. _om , y' e. _V |-> %s )" % OBg
    m = p.st("mpoeq3ia", [e2], "%s = %s" % (MPg, MP1))
    sg = p.st("mp2an", [m, p.st("eqid", [], "%s = %s" % (B0, B0)), p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (MPg, MP1, B0, B0, SOg, SO1))], "%s = %s" % (SOg, SO1))
    p.st("eqtr4i", [sqo, sg], "%s = %s" % (SO0, SOg))
    p.done()


def renames(p, T):
    """closed: T = T' with the level lists primed and the chain SO0 replaced by SOg"""
    e1 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , i >. = <. 4o , i' >. )")], "%s = %s" % (U1o, US1))
    e2 = p.st("cbvmptv", [p.st("!cong", [], "( i = i' -> <. 4o , suc i >. = <. 4o , suc i' >. )")], "%s = %s" % (U2o, US2))
    lab, cur = None, T
    for o, n, e in ((U1o, US1, e1), (U2o, US2, e2), (SO0, SOg, "kseqrg")):
        nx = trep(cur, o, n)
        assert nx != cur, o[:40]
        el = e if e != "kseqrg" else p.st("kseqrg", [], "%s = %s" % (SO0, SOg))
        r = p.st("ax-mp", [el, p.st("!cong", [], "( %s = %s -> %s = %s )" % (o, n, cur, nx))], "%s = %s" % (cur, nx))
        lab = r if lab is None else p.st("eqtri", [lab, r], "%s = %s" % (T, nx))
        cur = nx
    return lab, cur


# ------------------------------------------------------------------ the rule terms with the chain SOg
fJ = Fs("J")
NL = k17a.NL
SPM = k17a.SPM
LFJ = k17a.LFJ
X3 = k17a.X3
TELG = lambda Y: RC(A1p, Pp, "<. 5o , <. %s , %s >. >." % (MTp, RC(SQG(Mm), Mm, X3(Y))))
TELR = lambda Y: TB(TELG(Y))


def _printed(node, **subs):
    s = node.pr()
    for a, b in subs.items():
        s = trep(s, a, b)
    return s


def _ren_terms():
    RLd = trep(trep(trep(TR.RLR.pr(), "r", "R"), "d", "D"), "j", "J")
    return RLd


def gen_krlrval():
    p = P("krlrval", "The value of the left side of rule ` J ` of the recursor with induction hypotheses named ` R ` .")
    c = Ctx(p, ("R e. _V", "D e. _V", "J e. _om"))
    X = TR.RLR.pr()
    MT = "( j e. _om |-> %s )" % X
    MR = trep(MT, "r", "R")
    MD = trep(MR, "d", "D")
    ov = p.st("ovmpo", [p.st("!cong", [], "( r = R -> %s = %s )" % (MT, MR)), p.st("!cong", [], "( d = D -> %s = %s )" % (MR, MD)), p.st("df-krlr", [], TR.DF_KRLR),
                        p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % MD)], "( ( R e. _V /\\ D e. _V ) -> ( R KRlr D ) = %s )" % MD)
    o1 = c.st("syl2anc", [c.get("R e. _V"), c.get("D e. _V"), ov], "( R KRlr D ) = %s" % MD)
    BDd = MD[len("( j e. _om |-> "):-2]
    BJ = trep(BDd, "j", "J")
    f1 = c.st("syl", [c.get("J e. _om"), p.st("fvmpt", [p.st("!cong", [], "( j = J -> %s = %s )" % (BDd, BJ)), p.st("eqid", [], "%s = %s" % (MD, MD)), p.st("fvex", [], "%s e. _V" % BJ)],
                                              "( J e. _om -> ( %s ` J ) = %s )" % (MD, BJ))], "( %s ` J ) = %s" % (MD, BJ))
    o2 = c.st("eqtrd", [c.st("fveq1d", [o1], "( ( R KRlr D ) ` J ) = ( %s ` J )" % MD), f1], "( ( R KRlr D ) ` J ) = %s" % BJ)
    rn, TP = renames(p, BJ)
    assert TP == RLr, "rl"
    c.st("eqtrdi", [o2, rn], "( ( R KRlr D ) ` J ) = %s" % RLr)
    p.done()


def gen_krhrval():
    p = P("krhrval", "The value of the right side of rule ` J ` of the recursor with induction hypotheses named ` R ` .")
    c = Ctx(p, ("R e. _V", "D e. _V", "J e. _om"))
    X = TR.RHR.pr()
    MT = "( j e. _om |-> %s )" % X
    MR = trep(MT, "r", "R")
    MD = trep(MR, "d", "D")
    ov = p.st("ovmpo", [p.st("!cong", [], "( r = R -> %s = %s )" % (MT, MR)), p.st("!cong", [], "( d = D -> %s = %s )" % (MR, MD)), p.st("df-krhr", [], TR.DF_KRHR),
                        p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % MD)], "( ( R e. _V /\\ D e. _V ) -> ( R KRhr D ) = %s )" % MD)
    o1 = c.st("syl2anc", [c.get("R e. _V"), c.get("D e. _V"), ov], "( R KRhr D ) = %s" % MD)
    BDd = MD[len("( j e. _om |-> "):-2]
    BJ = trep(BDd, "j", "J")
    f1 = c.st("syl", [c.get("J e. _om"), p.st("fvmpt", [p.st("!cong", [], "( j = J -> %s = %s )" % (BDd, BJ)), p.st("eqid", [], "%s = %s" % (MD, MD)), p.st("fvex", [], "%s e. _V" % BJ)],
                                              "( J e. _om -> ( %s ` J ) = %s )" % (MD, BJ))], "( %s ` J ) = %s" % (MD, BJ))
    o2 = c.st("eqtrd", [c.st("fveq1d", [o1], "( ( R KRhr D ) ` J ) = ( %s ` J )" % MD), f1], "( ( R KRhr D ) ` J ) = %s" % BJ)
    rn, TP = renames(p, BJ)
    assert TP == RHr, "rh"
    c.st("eqtrdi", [o2, rn], "( ( R KRhr D ) ` J ) = %s" % RHr)
    p.done()


def gen_kryrval():
    p = P("kryrval", "The value of the type of rule ` J ` of the recursor with induction hypotheses.")
    X = TR.RYR.pr()
    XD = trep(X, "d", "D")
    XJ = trep(XD, "j", "J")
    ov = p.st("ovmpo", [p.st("!cong", [], "( d = D -> %s = %s )" % (X, XD)), p.st("!cong", [], "( j = J -> %s = %s )" % (XD, XJ)), p.st("df-kryr", [], TR.DF_KRYR),
                        p.st("fvex", [], "%s e. _V" % XJ)], "( ( D e. _V /\\ J e. _om ) -> ( D KRyr J ) = %s )" % XJ)
    rn, TP = renames(p, XJ)
    assert TP == RYr, "ry"
    p.st("eqtrdi", [ov, rn], "( ( D e. _V /\\ J e. _om ) -> ( D KRyr J ) = %s )" % RYr)
    p.done()


def _target(node, r=True):
    s = node.pr()
    if r:
        s = trep(s, "r", "R")
    s = trep(trep(s, "d", "D"), "j", "J")
    for o, n in ((U1o, US1), (U2o, US2), (SO0, SOg)):
        s = trep(s, o, n)
    return s


RLr = _target(TR.RLR)
RHr = _target(TR.RHR)
RYr = _target(TR.RYR, r=False)
LBr, YBr = k17a.LBt("R"), k17a.YBt
assert RLr == "( ( KPl ` %s ) ` %s )" % (TELR(LBr), NL), "rl form"
assert RYr == TELR(YBr), "ry form"
assert RHr.startswith("( ( KPl ` %s" % TELR("@").split("@")[0]) and RHr.endswith(" ) ` %s )" % NL)
XRr = RHr[len("( ( KPl ` "):-len(" ) ` %s )" % NL)]
XRr = XRr[len(TELR("@").split("@")[0]):-len(TELR("@").split("@")[1])]
assert RHr == "( ( KPl ` %s ) ` %s )" % (TELR(XRr), NL), "rh form"


# ------------------------------------------------------------------ ktelg (k17a's ktel with the chain of krtgsh)
GC = k16b.GC
KTELG_H = (HDG_t, (GC, ("J e. %s" % Mm, "Y e. KEx")))
TL1g = "( %s = %s /\\ %s e. KEx /\\ %s )" % (TELG("Y"), RC(RTG, SPM, X3("Y")), X3("Y"), KPS(X3("Y"), fJ))
TL2g = "( %s e. KEx /\\ %s /\\ %s = Y )" % (TELG("Y"), KPS(TELG("Y"), NL), BD(TELG("Y"), NL))
TL3g = "( A. k e. %s %s = %s /\\ %s = %s /\\ A. k e. %s %s = %s )" % (SPM, DM(TELG("Y"), "k"), DM(RTG, "k"), BD(TELG("Y"), SPM), X3("Y"), fJ, DM(X3("Y"), "k"), DM(LFJ, "k"))
TLOUTg = "( %s /\\ %s /\\ %s )" % (TL1g, TL2g, TL3g)


def gen_ktelg():
    src = inspect.getsource(k17a.rtsh_at) + "\n" + inspect.getsource(k17a.gen_ktel)
    # the shape facts from krtgsh (hypothesis HDG_t) instead of krtsh (HD_t)
    src = src.replace('p.st("krtsh", [], "( %s -> %s )" % (tstr(HD_t), RO))', 'p.st("krtgsh", [], "( %s -> %s )" % (tstr(HDG_t), RO))')
    src = src.replace("ro = c.st(\"syl\", [c.get(tstr(HD_t)),", "ro = c.st(\"syl\", [c.get(tstr(HDG_t)),")
    # the minor premises are expressions by GG , the chain by kseqg
    a = src.index("    def mnk(c2):")
    b = src.index("    allmn = ral_intro(")
    e = src.index("\n", b)
    src = src[:a] + "    allmn = c.get(GG)\n" + src[e + 1:]
    src = src.replace('p.st("kseq", [], "( ( %s e. _om /\\\\ A. k e. %s %s e. KEx ) -> %s )" % (Mm, Mm, MNk("k"), SQO))',
                      'p.st("kseqg", [], "( ( %s e. _om /\\\\ %s ) -> %s )" % (Mm, GG, SQO))')
    src = src.replace('P("ktel", "The telescope of rule ` J ` of the recursor:', 'P("ktelg", "The telescope of rule ` J ` of a recursor with minor premises ` ( G ` k ) ` :')
    assert 'p.st("krtgsh"' in src and 'p.st("kseqg"' in src and 'P("ktelg"' in src and "def mnk" not in src
    ns = dict(vars(k17a))
    ns.update(RTp=RTG, PIT=PITG, CH=CHG, SQ=SQG, MNk=GM, TEL=TELG, KTEL_H=KTELG_H, TL1=TL1g, TL2=TL2g, TL3=TL3g, TLOUT=TLOUTg, GG=GG, HDG_t=HDG_t, P=P)
    exec(src, ns)
    ns["gen_ktel"]()


if __name__ == "__main__":
    gen_kseqrg()
    gen_krlrval()
    gen_krhrval()
    gen_kryrval()
    gen_ktelg()
    open("k30b.msrc", "w").write("\n".join(kh.L) + "\n")
