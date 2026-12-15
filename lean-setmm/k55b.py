#!/usr/bin/env python3
"""Step 4e (k55, second part): the telescope of the eta entry's seqom is
k14's KTy.  ketsq: after ` M ` steps, the first component of the state is
the constructor's type with its first ` P + M ` binders instantiated by the
parameters (as bound variables under ` s ` ) and the first ` M `
projections ( GQ ), so k14's kity0 describes its binder domains.  Writes
k55b.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import trep, up
import k54tpl as E
import k54a
del kh.L[:]


def T(x):
    return trep(trep(trep(x, "d", "D"), "r", "R"), "w", "W")


WD = k54a.WD
MP, IN, _ = k54a.seq_span(T(E.SEQ.pr()))
SQ = lambda m: "( seqom ( %s , %s ) ` %s )" % (MP, IN, m)
C, Pd, NFD = T(E.C_.pr()), T(E.P_.pr()), T(E.NF.pr())
STEPt = T(E.STEP.pr())
assert MP == "( k' e. _om , y' e. _V |-> %s )" % STEPt
PROJt = T(E.PROJ(E.V("k'"), E.V("t'")).pr())
PRJ = lambda kk, Tt: trep(trep(PROJt, "k'", kk), "t'", Tt)
assert trep(STEPt, "y'", "Y") == "<. ( ( KInst ` ( 2nd ` ( 2nd ` ( 1st ` Y ) ) ) ) ` <. %s , (/) >. ) , <. 3o , <. ( 2nd ` Y ) , %s >. >. >." % (
    PRJ("k'", "( 1st ` Y )"), PRJ("k'", "( 1st ` Y )"))
GPb = lambda j: "<. (/) , ( KSb ` <. %s , %s >. ) >." % (Pd, j)
GP = "( j' e. _om |-> %s )" % GPb("j'")
assert IN.startswith("<. ( <. %s , %s >. KTy %s ) , " % (C, GP, Pd))
SUBP = lambda j: "( KSb ` <. %s , %s >. )" % (j, Pd)
GQb = lambda a: "if ( %s e. %s , %s , %s )" % (a, Pd, GPb(a), PRJ(SUBP(a), "( 1st ` %s )" % SQ(SUBP(a))))
GQ = "( a' e. _om |-> %s )" % GQb("a'")
XQ = "<. %s , %s >." % (C, GQ)
HC_t = (("D e. _V", "R e. _V", "W e. %s" % WD), "%s e. _om" % Pd)
HC = "( ( D e. _V /\\ R e. _V /\\ W e. %s ) /\\ %s e. _om )" % (WD, Pd)
EQ = lambda m: "( 1st ` %s ) = ( %s KTy ( %s +o %s ) )" % (SQ(m), XQ, Pd, m)
PH = lambda m: "( %s -> %s )" % (HC, EQ(m))


def gen_ketsq():
    p = P("ketsq", "The telescope of the eta entry's ` seqom ` after ` M ` steps is the constructor's type with its first ` P + M ` binders instantiated by the parameters and the projections ( k14's ` KTy ` ).")
    g = lambda c, x: c.get(x)
    # base
    c = Ctx(p, HC_t)
    sP = g(c, "%s e. _om" % Pd)
    INV = "%s e. _V" % IN
    s0 = c.st("a1i", [p.st("ax-mp", [p.st("opex", [], INV), p.st("seqom0g", [p.st("eqid", [], "seqom ( %s , %s ) = seqom ( %s , %s )" % (MP, IN, MP, IN))], "( %s -> %s = %s )" % (INV, SQ("(/)"), IN))], "%s = %s" % (SQ("(/)"), IN))],
              "%s = %s" % (SQ("(/)"), IN))
    T0 = "( <. %s , %s >. KTy %s )" % (C, GP, Pd)
    APP0 = IN[len("<. %s , " % T0):-3]
    f0 = c.st("eqtrd", [c.st("fveq2d", [s0], "( 1st ` %s ) = ( 1st ` %s )" % (SQ("(/)"), IN)),
                        c.st("a1i", [p.st("op1st", [p.st("ovex", [], "%s e. _V" % T0), p.st("fvex", [], "%s e. _V" % APP0)], "( 1st ` %s ) = %s" % (IN, T0))], "( 1st ` %s ) = %s" % (IN, T0))],
               "( 1st ` %s ) = %s" % (SQ("(/)"), T0))
    # ktyagree at K = P
    XP = "<. %s , %s >." % (C, GP)
    c1 = lambda X: c.st("a1i", [p.st("op1st", [p.st("fvex", [], "%s e. _V" % C), p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % X[len("<. %s , " % C):-3])], "( 1st ` %s ) = %s" % (X, C))],
                        "( 1st ` %s ) = %s" % (X, C))
    e1 = c.st("eqtr4d", [c1(XP), c1(XQ)], "( 1st ` %s ) = ( 1st ` %s )" % (XP, XQ))
    c2v = lambda X, F: c.st("a1i", [p.st("op2nd", [p.st("fvex", [], "%s e. _V" % C), p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % F)], "( 2nd ` %s ) = %s" % (X, F))],
                            "( 2nd ` %s ) = %s" % (X, F))
    ck = Ctx(p, (c.t, "k e. %s" % Pd))
    chk = [c.H, ck.H]
    kP = ck.get("k e. %s" % Pd)
    kO = ck.st("syl2anc", [up(p, sP, "%s e. _om" % Pd, chk), kP, p.st("elnn", [], "( ( k e. %s /\\ %s e. _om ) -> k e. _om )" % (Pd, Pd))], "k e. _om")
    vP = ck.st("fveq1d", [up(p, c2v(XP, GP), "( 2nd ` %s ) = %s" % (XP, GP), chk)], "( ( 2nd ` %s ) ` k ) = ( %s ` k )" % (XP, GP))
    vQ = ck.st("fveq1d", [up(p, c2v(XQ, GQ), "( 2nd ` %s ) = %s" % (XQ, GQ), chk)], "( ( 2nd ` %s ) ` k ) = ( %s ` k )" % (XQ, GQ))
    fP = ck.st("syl", [kO, p.st("fvmpt", [p.st("!cong", [], "( j' = k -> %s = %s )" % (GPb("j'"), GPb("k"))), p.st("eqid", [], "%s = %s" % (GP, GP)), p.st("opex", [], "%s e. _V" % GPb("k"))],
                                         "( k e. _om -> ( %s ` k ) = %s )" % (GP, GPb("k")))], "( %s ` k ) = %s" % (GP, GPb("k")))
    fQ = ck.st("syl", [kO, p.st("fvmpt", [p.st("!cong", [], "( a' = k -> %s = %s )" % (GQb("a'"), GQb("k"))), p.st("eqid", [], "%s = %s" % (GQ, GQ)), p.st("ifex", [p.st("opex", [], "%s e. _V" % GPb("k")), p.st("opex", [], "%s e. _V" % PRJ(SUBP("k"), "( 1st ` %s )" % SQ(SUBP("k"))))], "%s e. _V" % GQb("k"))],
                                         "( k e. _om -> ( %s ` k ) = %s )" % (GQ, GQb("k")))], "( %s ` k ) = %s" % (GQ, GQb("k")))
    it = ck.st("syl", [kP, p.st("iftrue", [], "( k e. %s -> %s = %s )" % (Pd, GQb("k"), GPb("k")))], "%s = %s" % (GQb("k"), GPb("k")))
    ag = ck.st("3eqtr4rd", [ck.st("eqtrd", [fQ, it], "( %s ` k ) = %s" % (GQ, GPb("k"))), vQ, ck.st("eqtrd", [vP, fP], "( ( 2nd ` %s ) ` k ) = %s" % (XP, GPb("k")))],
               "( ( 2nd ` %s ) ` k ) = ( ( 2nd ` %s ) ` k )" % (XP, XQ))
    AGR = "A. k e. %s ( ( 2nd ` %s ) ` k ) = ( ( 2nd ` %s ) ` k )" % (Pd, XP, XQ)
    agr = p.st("ralrimiva", [ag], "( %s -> %s )" % (c.H, AGR))
    HA = "( ( %s e. _V /\\ %s e. _V ) /\\ ( %s e. _om /\\ ( 1st ` %s ) = ( 1st ` %s ) /\\ %s ) )" % (XP, XQ, Pd, XP, XQ, AGR)
    ha = c.st("jca", [c.st("a1i", [p.st("pm3.2i", [p.st("opex", [], "%s e. _V" % XP), p.st("opex", [], "%s e. _V" % XQ)], "( %s e. _V /\\ %s e. _V )" % (XP, XQ))], "( %s e. _V /\\ %s e. _V )" % (XP, XQ)),
                      c.st("3jca", [sP, e1, agr], "( %s e. _om /\\ ( 1st ` %s ) = ( 1st ` %s ) /\\ %s )" % (Pd, XP, XQ, AGR))], HA)
    ka = c.st("syl", [ha, p.st("ktyagree", [], "( %s -> ( %s KTy %s ) = ( %s KTy %s ) )" % (HA, XP, Pd, XQ, Pd))], "( %s KTy %s ) = ( %s KTy %s )" % (XP, Pd, XQ, Pd))
    a0 = c.st("syl", [sP, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Pd, Pd, Pd))], "( %s +o (/) ) = %s" % (Pd, Pd))
    ka2 = c.st("eqtr4d", [ka, c.st("oveq2d", [a0], "( %s KTy ( %s +o (/) ) ) = ( %s KTy %s )" % (XQ, Pd, XQ, Pd))], "( %s KTy %s ) = ( %s KTy ( %s +o (/) ) )" % (XP, Pd, XQ, Pd))
    b0 = c.st("eqtrd", [f0, ka2], EQ("(/)"))
    assert c.H == HC
    # step
    cs = Ctx(p, (("n e. _om", PH("n")), HC_t))
    chs = [cs.H]
    sn = cs.get("n e. _om")
    sPs = cs.get("%s e. _om" % Pd)
    ih = cs.st("mpd", [cs.get(HC), cs.get(PH("n"))], EQ("n"))
    TN = "( 1st ` %s )" % SQ("n")
    PJ = PRJ("n", TN)
    STn = "<. ( ( KInst ` ( 2nd ` ( 2nd ` %s ) ) ) ` <. %s , (/) >. ) , <. 3o , <. ( 2nd ` %s ) , %s >. >. >." % (TN, PJ, SQ("n"), PJ)
    assert trep(trep(STEPt, "k'", "n"), "y'", SQ("n")) == STn
    sqs = cs.st("syl", [sn, p.st("seqomsuc", [p.st("eqid", [], "seqom ( %s , %s ) = seqom ( %s , %s )" % (MP, IN, MP, IN))], "( n e. _om -> %s = ( n %s %s ) )" % (SQ("suc n"), MP, SQ("n")))],
                "%s = ( n %s %s )" % (SQ("suc n"), MP, SQ("n")))
    STa = trep(STEPt, "k'", "a")
    STb = trep(STa, "y'", "b")
    G2 = "( a e. _om , b e. _V |-> %s )" % STb
    cbg = p.st("cbvmpov", [p.st("!cong", [], "( k' = a -> %s = %s )" % (STEPt, STa)), p.st("!cong", [], "( y' = b -> %s = %s )" % (STa, STb))], "%s = %s" % (MP, G2))
    ov1 = cs.st("a1i", [p.st("oveqi", [cbg], "( n %s %s ) = ( n %s %s )" % (MP, SQ("n"), G2, SQ("n")))], "( n %s %s ) = ( n %s %s )" % (MP, SQ("n"), G2, SQ("n")))
    S1 = trep(STb, "a", "n")
    assert trep(S1, "b", SQ("n")) == STn
    ov2 = cs.st("syl2anc", [sn, cs.st("a1i", [p.st("fvex", [], "%s e. _V" % SQ("n"))], "%s e. _V" % SQ("n")),
                            p.st("ovmpo", [p.st("!cong", [], "( a = n -> %s = %s )" % (STb, S1)), p.st("!cong", [], "( b = %s -> %s = %s )" % (SQ("n"), S1, STn)),
                                           p.st("eqid", [], "%s = %s" % (G2, G2)), p.st("opex", [], "%s e. _V" % STn)],
                                 "( ( n e. _om /\\ %s e. _V ) -> ( n %s %s ) = %s )" % (SQ("n"), G2, SQ("n"), STn))], "( n %s %s ) = %s" % (G2, SQ("n"), STn))
    ov = cs.st("eqtrd", [ov1, ov2], "( n %s %s ) = %s" % (MP, SQ("n"), STn))
    A2 = "( ( KInst ` ( 2nd ` ( 2nd ` %s ) ) ) ` <. %s , (/) >. )" % (TN, PJ)
    B2 = "<. 3o , <. ( 2nd ` %s ) , %s >. >." % (SQ("n"), PJ)
    o1 = cs.st("a1i", [p.st("op1st", [p.st("fvex", [], "%s e. _V" % A2), p.st("opex", [], "%s e. _V" % B2)], "( 1st ` %s ) = %s" % (STn, A2))], "( 1st ` %s ) = %s" % (STn, A2))
    t1 = cs.st("eqtrd", [cs.st("fveq2d", [cs.st("eqtrd", [sqs, ov], "%s = %s" % (SQ("suc n"), STn))], "( 1st ` %s ) = ( 1st ` %s )" % (SQ("suc n"), STn)), o1],
               "( 1st ` %s ) = %s" % (SQ("suc n"), A2))
    # GQ at P + n is the n-th projection
    PN = "( %s +o n )" % Pd
    pnO = cs.st("syl2anc", [sPs, sn, p.st("nnacl", [], "( ( %s e. _om /\\ n e. _om ) -> %s e. _om )" % (Pd, PN))], "%s e. _om" % PN)
    fq = cs.st("syl", [pnO, p.st("fvmpt", [p.st("!cong", [], "( a' = %s -> %s = %s )" % (PN, GQb("a'"), GQb(PN))), p.st("eqid", [], "%s = %s" % (GQ, GQ)),
                                           p.st("ifex", [p.st("opex", [], "%s e. _V" % GPb(PN)), p.st("opex", [], "%s e. _V" % PRJ(SUBP(PN), "( 1st ` %s )" % SQ(SUBP(PN))))], "%s e. _V" % GQb(PN))],
                                 "( %s e. _om -> ( %s ` %s ) = %s )" % (PN, GQ, PN, GQb(PN)))], "( %s ` %s ) = %s" % (GQ, PN, GQb(PN)))
    ssw = cs.st("syl2anc", [sPs, sn, p.st("nnaword1", [], "( ( %s e. _om /\\ n e. _om ) -> %s C_ %s )" % (Pd, Pd, PN))], "%s C_ %s" % (Pd, PN))
    onP = cs.st("syl", [sPs, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Pd, Pd))], "%s e. On" % Pd)
    onN = cs.st("syl", [pnO, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (PN, PN))], "%s e. On" % PN)
    tri = cs.st("syl2anc", [onP, onN, p.st("ontri1", [], "( ( %s e. On /\\ %s e. On ) -> ( %s C_ %s <-> -. %s e. %s ) )" % (Pd, PN, Pd, PN, PN, Pd))], "( %s C_ %s <-> -. %s e. %s )" % (Pd, PN, PN, Pd))
    nin = cs.st("mpbid", [ssw, tri], "-. %s e. %s" % (PN, Pd))
    PJ2 = PRJ(SUBP(PN), "( 1st ` %s )" % SQ(SUBP(PN)))
    iff = cs.st("syl", [nin, p.st("iffalse", [], "( -. %s e. %s -> %s = %s )" % (PN, Pd, GQb(PN), PJ2))], "%s = %s" % (GQb(PN), PJ2))
    sb = cs.st("syl2anc", [sPs, sn, p.st("ksbadd", [], "( ( %s e. _om /\\ n e. _om ) -> %s = n )" % (Pd, SUBP(PN)))], "%s = n" % SUBP(PN))
    pj3 = cs.st("syl", [sb, p.st("!cong", [], "( %s = n -> %s = %s )" % (SUBP(PN), PJ2, PJ))], "%s = %s" % (PJ2, PJ))
    gqv = cs.st("eqtrd", [cs.st("eqtrd", [fq, iff], "( %s ` %s ) = %s" % (GQ, PN, PJ2)), pj3], "( %s ` %s ) = %s" % (GQ, PN, PJ))
    # ktysuc at P + n
    o2 = cs.st("a1i", [p.st("op2nd", [p.st("fvex", [], "%s e. _V" % C), p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % GQ)], "( 2nd ` %s ) = %s" % (XQ, GQ))], "( 2nd ` %s ) = %s" % (XQ, GQ))
    g2 = cs.st("eqtrd", [cs.st("fveq1d", [o2], "( ( 2nd ` %s ) ` %s ) = ( %s ` %s )" % (XQ, PN, GQ, PN)), gqv], "( ( 2nd ` %s ) ` %s ) = %s" % (XQ, PN, PJ))
    KTPN = "( %s KTy %s )" % (XQ, PN)
    ST2 = lambda a, b: "( ( KInst ` ( 2nd ` ( 2nd ` %s ) ) ) ` <. %s , (/) >. )" % (a, b)
    kx = cs.st("a1i", [p.st("opex", [], "%s e. _V" % XQ)], "%s e. _V" % XQ)
    ks = cs.st("syl2anc", [kx, pnO, p.st("ktysuc", [], "( ( %s e. _V /\\ %s e. _om ) -> ( %s KTy suc %s ) = %s )" % (XQ, PN, XQ, PN, ST2(KTPN, "( ( 2nd ` %s ) ` %s )" % (XQ, PN))))],
               "( %s KTy suc %s ) = %s" % (XQ, PN, ST2(KTPN, "( ( 2nd ` %s ) ` %s )" % (XQ, PN))))
    MIDs = ST2(KTPN, PJ)
    r1 = cs.st("syl", [g2, p.st("!cong", [], "( ( ( 2nd ` %s ) ` %s ) = %s -> %s = %s )" % (XQ, PN, PJ, ST2(KTPN, "( ( 2nd ` %s ) ` %s )" % (XQ, PN)), MIDs))],
               "%s = %s" % (ST2(KTPN, "( ( 2nd ` %s ) ` %s )" % (XQ, PN)), MIDs))
    r2 = cs.st("syl", [cs.st("eqcomd", [ih], "%s = %s" % (KTPN, TN)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (KTPN, TN, MIDs, A2))], "%s = %s" % (MIDs, A2))
    ksA = cs.st("eqtrd", [cs.st("eqtrd", [ks, r1], "( %s KTy suc %s ) = %s" % (XQ, PN, MIDs)), r2], "( %s KTy suc %s ) = %s" % (XQ, PN, A2))
    ns = cs.st("syl2anc", [sPs, sn, p.st("nnasuc", [], "( ( %s e. _om /\\ n e. _om ) -> ( %s +o suc n ) = suc %s )" % (Pd, Pd, PN))], "( %s +o suc n ) = suc %s" % (Pd, PN))
    kn = cs.st("oveq2d", [ns], "( %s KTy ( %s +o suc n ) ) = ( %s KTy suc %s )" % (XQ, Pd, XQ, PN))
    st = cs.st("eqtr4d", [t1, cs.st("eqtrd", [kn, ksA], "( %s KTy ( %s +o suc n ) ) = %s" % (XQ, Pd, A2))], EQ("suc n"))
    s1 = p.st("ex", [st], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s2 = p.st("ex", [s1], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "M")]
    fin = p.st("finds", f + [b0, s2], "( M e. _om -> %s )" % PH("M"))
    cf = Ctx(p, (HC_t, "M e. _om"))
    cf.st("mpd", [cf.get(HC), cf.st("syl", [cf.get("M e. _om"), fin], PH("M"))], EQ("M"))
    p.done()


if __name__ == "__main__":
    gen_ketsq()
    open("k55b.msrc", "w").write("\n".join(kh.L) + "\n")
