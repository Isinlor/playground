#!/usr/bin/env python3
"""Step 4d (k72, second part): kcvseq, conversions that read the converted
earlier values.  ` kxtcnvr ` converts binder ` b ` of a valuation by
` ( G ` b ) ` ; when that conversion is ` ( F ` b ) ` at the converted and
rebased earlier values (the minor premises of a restored recursor are
transported over the converted motives), the converted and rebased prefix
after ` k ` binders is the recursion ` CVS ` that conses each converted
value in turn.  So ` G ` may be defined from ` CVS ` without referring to
itself.  Writes k72b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import up
from k13c import rsp_at
from k63a import CV, D1, D2, D3
from k63b import PF
from k64b import RB, WR
del kh.L[:]

XZ = lambda b: "( Z ` ( KSb ` <. N , suc %s >. ) )" % b
STEP = "( b' e. _om , a' e. _V |-> ( a' KCons ( ( F ` b' ) ` <. a' , %s >. ) ) )" % XZ("b'")
CVSq = "seqom ( %s , Q )" % STEP
CVS = lambda k: "( %s ` %s )" % (CVSq, k)
HG = "A. b e. N A. y e. LW ( ( G ` b ) ` y ) = ( ( F ` b ) ` <. %s , y >. )" % CVS("b")
HL = "A. b e. N A. a e. %s A. y e. LW ( ( F ` b ) ` <. a , y >. ) e. LW" % D2
KCVSEQ_H = (("N e. _om", "Q e. %s" % D2, "Z e. %s" % D2), (HG, HL))
CLm = lambda m: "( %s = %s /\\ %s e. %s /\\ %s e. %s )" % (WR(m), CVS(m), CV(m, PF(m)), D2, CVS(m), D2)
KCVSEQ_C = "A. k e. suc N %s" % CLm("k")


def gen_kcvseq():
    p = P("kcvseq", "When the conversion of binder ` b ` is ` ( F ` b ) ` at the converted and rebased earlier values, the converted and rebased prefixes are the recursion that conses the converted values.")
    H = tstr(KCVSEQ_H)
    PSI = lambda m: "( %s -> ( %s C_ N -> %s ) )" % (H, m, CLm(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI("m"), PSI(v))) for v in ("(/)", "j", "suc j", "k")]
    seqd = p.st("eqid", [], "%s = %s" % (CVSq, CVSq))
    # base
    cb = Ctx(p, (KCVSEQ_H, "(/) C_ N"))
    sN, sQ, sZ = cb.get("N e. _om"), cb.get("Q e. %s" % D2), cb.get("Z e. %s" % D2)
    w0 = cb.st("syl", [sQ, p.st("krb0", [], "( Q e. %s -> %s = Q )" % (D2, WR("(/)")))], "%s = Q" % WR("(/)"))
    s0 = cb.st("syl", [sQ, p.st("seqom0g", [seqd], "( Q e. %s -> %s = Q )" % (D2, CVS("(/)")))], "%s = Q" % CVS("(/)"))
    e0 = cb.st("eqtr4d", [w0, s0], "%s = %s" % (WR("(/)"), CVS("(/)")))
    IF0 = "if ( i e. (/) , ( ( G ` ( KSb ` <. (/) , suc i >. ) ) ` ( %s ` i ) ) , ( %s ` i ) )" % (PF("(/)"), PF("(/)"))
    if0 = p.st("ax-mp", [p.st("noel", [], "-. i e. (/)"), p.st("iffalse", [], "( -. i e. (/) -> %s = ( %s ` i ) )" % (IF0, PF("(/)")))], "%s = ( %s ` i )" % (IF0, PF("(/)")))
    cv1 = p.st("mpteq2ia", [p.st("a1i", [if0], "( i e. _om -> %s = ( %s ` i ) )" % (IF0, PF("(/)")))], "%s = ( i e. _om |-> ( %s ` i ) )" % (CV("(/)", PF("(/)")), PF("(/)")))
    KS0 = "( KSb ` <. N , (/) >. )"
    k0 = cb.st("syl", [sN, p.st("ksb0", [], "( N e. _om -> %s = N )" % KS0)], "%s = N" % KS0)
    ksO = cb.st("eqeltrd", [k0, sN], "%s e. _om" % KS0)
    PW = "( w e. _om |-> ( Z ` ( %s +o w ) ) )" % KS0
    pwD = cb.st("syl2anc", [sZ, ksO, p.st("kshncl", [], "( ( Z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, KS0, PW, D2))], "%s e. %s" % (PW, D2))
    cbw = p.st("cbvmptv", [p.st("!cong", [], "( v = w -> ( Z ` ( %s +o v ) ) = ( Z ` ( %s +o w ) ) )" % (KS0, KS0))], "%s = %s" % (PF("(/)"), PW))
    pfD = cb.st("eqeltrd", [cb.st("a1i", [cbw], "%s = %s" % (PF("(/)"), PW)), pwD], "%s e. %s" % (PF("(/)"), D2))
    pfn = cb.st("ffnd", [cb.st("syl", [pfD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (PF("(/)"), D2, PF("(/)")))], "%s : _om --> LW" % PF("(/)"))], "%s Fn _om" % PF("(/)"))
    pf5 = cb.st("sylib", [pfn, p.st("dffn5", [], "( %s Fn _om <-> %s = ( i e. _om |-> ( %s ` i ) ) )" % (PF("(/)"), PF("(/)"), PF("(/)")))], "%s = ( i e. _om |-> ( %s ` i ) )" % (PF("(/)"), PF("(/)")))
    cv0 = cb.st("eqtr4d", [cb.st("a1i", [cv1], "%s = ( i e. _om |-> ( %s ` i ) )" % (CV("(/)", PF("(/)")), PF("(/)"))), pf5], "%s = %s" % (CV("(/)", PF("(/)")), PF("(/)")))
    cd0 = cb.st("eqeltrd", [cv0, pfD], "%s e. %s" % (CV("(/)", PF("(/)")), D2))
    sd0 = cb.st("eqeltrd", [s0, sQ], "%s e. %s" % (CVS("(/)"), D2))
    base = p.st("ex", [cb.st("3jca", [e0, cd0, sd0], CLm("(/)"))], PSI("(/)"))
    # step
    cs = Ctx(p, ((("j e. _om", PSI("j")), KCVSEQ_H), "suc j C_ N"))
    g = cs.get
    jo, sj = g("j e. _om"), g("suc j C_ N")
    sN, sQ, sZ = g("N e. _om"), g("Q e. %s" % D2), g("Z e. %s" % D2)
    jn = cs.st("syl", [sj, p.st("ax-mp", [p.st("vex", [], "j e. _V"), p.st("sucssel", [], "( j e. _V -> ( suc j C_ N -> j e. N ) )")], "( suc j C_ N -> j e. N )")], "j e. N")
    jsub = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "j C_ suc j")], "j C_ suc j"), sj], "j C_ N")
    ih = cs.st("mpd", [jsub, cs.st("mpd", [g(tstr(KCVSEQ_H)), g(PSI("j"))], "( j C_ N -> %s )" % CLm("j"))], CLm("j"))
    ihw = cs.st("simp1d", [ih], "%s = %s" % (WR("j"), CVS("j")))
    ihc = cs.st("simp2d", [ih], "%s e. %s" % (CV("j", PF("j")), D2))
    ihs = cs.st("simp3d", [ih], "%s e. %s" % (CVS("j"), D2))
    X = XZ("j")
    ksj = cs.st("syl2anc", [sN, jn, p.st("ksbreg", [], "( ( N e. _om /\\ j e. N ) -> ( ( KSb ` <. N , suc j >. ) e. N /\\ ( KSb ` <. N , suc ( KSb ` <. N , suc j >. ) >. ) = j ) )")],
                "( ( KSb ` <. N , suc j >. ) e. N /\\ ( KSb ` <. N , suc ( KSb ` <. N , suc j >. ) >. ) = j )")
    ksO = cs.st("syl2anc", [cs.st("simpld", [ksj], "( KSb ` <. N , suc j >. ) e. N"), sN, p.st("elnn", [], "( ( ( KSb ` <. N , suc j >. ) e. N /\\ N e. _om ) -> ( KSb ` <. N , suc j >. ) e. _om )")],
                "( KSb ` <. N , suc j >. ) e. _om")
    xL = cs.st("ffvelcdmd", [cs.st("syl", [sZ, p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW"), ksO], "%s e. LW" % X)
    FX = "( ( F ` j ) ` <. %s , %s >. )" % (CVS("j"), X)
    GX = "( ( G ` j ) ` %s )" % X
    HLb = lambda b, a, y: "( ( F ` %s ) ` <. %s , %s >. ) e. LW" % (b, a, y)
    fl = cs.st("mpd", [cs.st("3jca", [jn, ihs, xL], "( j e. N /\\ %s e. %s /\\ %s e. LW )" % (CVS("j"), D2, X)),
                       cs.st("syl5com", [g(HL), p.st("rspc3v", [p.st("!cong", [], "( b = j -> ( %s <-> %s ) )" % (HLb("b", "a", "y"), HLb("j", "a", "y"))),
                                                           p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (CVS("j"), HLb("j", "a", "y"), HLb("j", CVS("j"), "y"))),
                                                           p.st("!cong", [], "( y = %s -> ( %s <-> %s ) )" % (X, HLb("j", CVS("j"), "y"), HLb("j", CVS("j"), X)))],
                                                    "( ( j e. N /\\ %s e. %s /\\ %s e. LW ) -> ( %s -> %s ) )" % (CVS("j"), D2, X, HL, HLb("j", CVS("j"), X)))],
                             "( ( j e. N /\\ %s e. %s /\\ %s e. LW ) -> %s )" % (CVS("j"), D2, X, HLb("j", CVS("j"), X)))], "%s e. LW" % FX)
    HGb = lambda b, y: "( ( G ` %s ) ` %s ) = ( ( F ` %s ) ` <. %s , %s >. )" % (b, y, b, CVS(b), y)
    gx = cs.st("mpd", [cs.st("jca", [jn, xL], "( j e. N /\\ %s e. LW )" % X),
                       cs.st("syl5com", [g(HG), p.st("rspc2v", [p.st("!cong", [], "( b = j -> ( %s <-> %s ) )" % (HGb("b", "y"), HGb("j", "y"))), p.st("!cong", [], "( y = %s -> ( %s <-> %s ) )" % (X, HGb("j", "y"), HGb("j", X)))],
                                                    "( ( j e. N /\\ %s e. LW ) -> ( %s -> %s ) )" % (X, HG, HGb("j", X)))], "( ( j e. N /\\ %s e. LW ) -> %s )" % (X, HGb("j", X)))], HGb("j", X))
    gxl = cs.st("eqeltrd", [gx, fl], "%s e. LW" % GX)
    # the converted prefix
    ps = cs.st("syl2anc", [sN, jn, p.st("kpfsuc", [], "( ( N e. _om /\\ j e. N ) -> %s = ( %s KCons %s ) )" % (PF("suc j"), PF("j"), X))], "%s = ( %s KCons %s )" % (PF("suc j"), PF("j"), X))
    PK = "( %s KCons %s )" % (PF("j"), X)
    kc = cs.st("syl3anc", [jo, cs.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % PF("j"))], "%s e. _V" % PF("j")), cs.st("a1i", [p.st("fvex", [], "%s e. _V" % X)], "%s e. _V" % X),
                           p.st("kcvcons", [], "( ( j e. _om /\\ %s e. _V /\\ %s e. _V ) -> %s = ( %s KCons %s ) )" % (PF("j"), X, CV("suc j", PK), CV("j", PF("j")), GX))],
               "%s = ( %s KCons %s )" % (CV("suc j", PK), CV("j", PF("j")), GX))
    ce = cs.st("eqtrd", [cs.st("syl", [ps, p.st("!cong", [], "( %s = %s -> %s = %s )" % (PF("suc j"), PK, CV("suc j", PF("suc j")), CV("suc j", PK)))], "%s = %s" % (CV("suc j", PF("suc j")), CV("suc j", PK))), kc],
               "%s = ( %s KCons %s )" % (CV("suc j", PF("suc j")), CV("j", PF("j")), GX))
    CJ = CV("j", PF("j"))
    GK = "( %s KCons %s )" % (CJ, GX)
    cd = cs.st("eqeltrd", [ce, cs.st("syl2anc", [ihc, gxl, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (CJ, D2, GX, GK, D2))], "%s e. %s" % (GK, D2))],
               "%s e. %s" % (CV("suc j", PF("suc j")), D2))
    rbc = cs.st("syl22anc", [ihc, gxl, jo, sQ, p.st("krbcons", [], "( ( ( %s e. %s /\\ %s e. LW ) /\\ ( j e. _om /\\ Q e. %s ) ) -> %s = ( %s KCons %s ) )" % (CJ, D2, GX, D2, RB(GK, "suc j", "Q"), WR("j"), GX))],
                "%s = ( %s KCons %s )" % (RB(GK, "suc j", "Q"), WR("j"), GX))
    we = cs.st("eqtrd", [cs.st("syl", [ce, p.st("!cong", [], "( %s = %s -> %s = %s )" % (CV("suc j", PF("suc j")), GK, WR("suc j"), RB(GK, "suc j", "Q")))], "%s = %s" % (WR("suc j"), RB(GK, "suc j", "Q"))), rbc],
               "%s = ( %s KCons %s )" % (WR("suc j"), WR("j"), GX))
    # the recursion
    STj = "( %s KCons %s )" % (CVS("j"), FX)
    ss = cs.st("syl", [jo, p.st("seqomsuc", [seqd], "( j e. _om -> %s = ( j %s %s ) )" % (CVS("suc j"), STEP, CVS("j")))], "%s = ( j %s %s )" % (CVS("suc j"), STEP, CVS("j")))
    STEP2 = "( d' e. _om , e' e. _V |-> ( e' KCons ( ( F ` d' ) ` <. e' , %s >. ) ) )" % XZ("d'")
    cbs = p.st("cbvmpov", [p.st("!cong", [], "( b' = d' -> ( a' KCons ( ( F ` b' ) ` <. a' , %s >. ) ) = ( a' KCons ( ( F ` d' ) ` <. a' , %s >. ) ) )" % (XZ("b'"), XZ("d'"))),
                           p.st("!cong", [], "( a' = e' -> ( a' KCons ( ( F ` d' ) ` <. a' , %s >. ) ) = ( e' KCons ( ( F ` d' ) ` <. e' , %s >. ) ) )" % (XZ("d'"), XZ("d'")))], "%s = %s" % (STEP, STEP2))
    R1 = "( e' KCons ( ( F ` j ) ` <. e' , %s >. ) )" % X
    ov0 = p.st("ovmpog", [p.st("!cong", [], "( d' = j -> ( e' KCons ( ( F ` d' ) ` <. e' , %s >. ) ) = %s )" % (XZ("d'"), R1)),
                          p.st("!cong", [], "( e' = %s -> %s = %s )" % (CVS("j"), R1, STj)), p.st("eqid", [], "%s = %s" % (STEP2, STEP2))],
               "( ( j e. _om /\\ %s e. _V /\\ %s e. _V ) -> ( j %s %s ) = %s )" % (CVS("j"), STj, STEP2, CVS("j"), STj))
    ov1 = cs.st("syl3anc", [jo, cs.st("a1i", [p.st("fvex", [], "%s e. _V" % CVS("j"))], "%s e. _V" % CVS("j")), cs.st("a1i", [p.st("ovex", [], "%s e. _V" % STj)], "%s e. _V" % STj), ov0],
                "( j %s %s ) = %s" % (STEP2, CVS("j"), STj))
    ov2 = cs.st("eqtrd", [cs.st("a1i", [p.st("oveqi", [cbs], "( j %s %s ) = ( j %s %s )" % (STEP, CVS("j"), STEP2, CVS("j")))], "( j %s %s ) = ( j %s %s )" % (STEP, CVS("j"), STEP2, CVS("j"))), ov1],
                "( j %s %s ) = %s" % (STEP, CVS("j"), STj))
    sse = cs.st("eqtrd", [ss, ov2], "%s = %s" % (CVS("suc j"), STj))
    gk2 = cs.st("eqtrd", [cs.st("oveq1d", [ihw], "( %s KCons %s ) = ( %s KCons %s )" % (WR("j"), GX, CVS("j"), GX)), cs.st("oveq2d", [gx], "( %s KCons %s ) = %s" % (CVS("j"), GX, STj))],
                "( %s KCons %s ) = %s" % (WR("j"), GX, STj))
    e1 = cs.st("eqtr4d", [cs.st("eqtrd", [we, gk2], "%s = %s" % (WR("suc j"), STj)), sse], "%s = %s" % (WR("suc j"), CVS("suc j")))
    sd = cs.st("eqeltrd", [sse, cs.st("syl2anc", [ihs, fl, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (CVS("j"), D2, FX, STj, D2))], "%s e. %s" % (STj, D2))], "%s e. %s" % (CVS("suc j"), D2))
    stp = cs.st("3jca", [e1, cd, sd], CLm("suc j"))
    s1 = p.st("ex", [stp], "( %s -> ( suc j C_ N -> %s ) )" % (tstr((("j e. _om", PSI("j")), KCVSEQ_H)), CLm("suc j")))
    s2 = p.st("ex", [s1], "( ( j e. _om /\\ %s ) -> %s )" % (PSI("j"), PSI("suc j")))
    s3 = p.st("ex", [s2], "( j e. _om -> ( %s -> %s ) )" % (PSI("j"), PSI("suc j")))
    fin = p.st("finds", f + [base, s3], "( k e. _om -> %s )" % PSI("k"))
    cf = Ctx(p, (KCVSEQ_H, "k e. suc N"))
    sN = cf.get("N e. _om")
    ko = cf.st("syl2anc", [cf.get("k e. suc N"), cf.st("syl", [sN, p.st("peano2", [], "( N e. _om -> suc N e. _om )")], "suc N e. _om"),
                           p.st("elnn", [], "( ( k e. suc N /\\ suc N e. _om ) -> k e. _om )")], "k e. _om")
    kon = cf.st("syl", [ko, p.st("nnon", [], "( k e. _om -> k e. On )")], "k e. On")
    non = cf.st("syl", [sN, p.st("nnon", [], "( N e. _om -> N e. On )")], "N e. On")
    kN = cf.st("mpbird", [cf.get("k e. suc N"), cf.st("syl2anc", [kon, non, p.st("onsssuc", [], "( ( k e. On /\\ N e. On ) -> ( k C_ N <-> k e. suc N ) )")], "( k C_ N <-> k e. suc N )")], "k C_ N")
    cl = cf.st("mpd", [kN, cf.st("mpd", [cf.get(tstr(KCVSEQ_H)), cf.st("syl", [ko, fin], PSI("k"))], "( k C_ N -> %s )" % CLm("k"))], CLm("k"))
    p.st("ralrimiva", [cl], "( %s -> %s )" % (tstr(KCVSEQ_H), KCVSEQ_C))
    p.done()


if __name__ == "__main__":
    gen_kcvseq()
    open("k72b.msrc", "w").write("\n".join(kh.L) + "\n")
