#!/usr/bin/env python3
"""Step 4a (k14, valuations with prepended values): ` ( KPv ` <. R , <. t , m >. >. ) `
is ` R ` with ` ( t ` 0 ) ` , ... , ` ( t ` ( m - 1 ) ) ` prepended, the last
on top: defined by ` KPv(R, t, m + 1) = KPv(R KCons t(0), t shifted, m) `
(kppsuc) and also ` KPv(R, t, m + 1) = KPv(R, t, m) KCons t(m) ` (kppsnoc).
Writes k14c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, W, KI, KPS, trep, rw, eq_sub, up, vexl
from k13c import AW, SHv, TInd, opg, rewrite, ral_intro, rsp_at

DD = "( %s X. %s )" % (D2, D2)
SHz = "( v e. _om |-> ( ( 2nd ` z ) ` suc v ) )"
PFS = "( g e. _V |-> ( z e. %s |-> ( g ` <. ( ( 1st ` z ) KCons ( ( 2nd ` z ) ` (/) ) ) , %s >. ) ) )" % (DD, SHz)
PINIT = "( z e. %s |-> ( 1st ` z ) )" % DD
PREC = "rec ( %s , %s )" % (PFS, PINIT)
KPVDEF = """$c KPv $.
$( Extend class notation with prepending values to a valuation. $)
ckpv $a class KPv $.
${
  $d g v x z $.
  $( Define ` ( KPv ` <. r , <. t , m >. >. ) ` , the valuation ` r ` with
     ` ( t ` 0 ) ` , ... , ` ( t ` ( m - 1 ) ) ` prepended, the last one at
     position ` 0 ` . $)
  df-kpv $a |- KPv = ( x e. _V |-> ( ( %s ` ( 2nd ` ( 2nd ` x ) ) ) ` <. ( 1st ` x ) , ( 1st ` ( 2nd ` x ) ) >. ) ) $.
$}
""" % PREC


def KPV(R, t, m):
    return "( KPv ` <. %s , <. %s , %s >. >. )" % (R, t, m)


def ddmem(p, c, R, Rl, t, tl):
    return c.st("opelxpd", [Rl, tl], "<. %s , %s >. e. %s" % (R, t, DD))


def gen_kpv():
    kh.L.extend(KPVDEF.split("\n"))
    p = P("kppval", "The value of ` KPv ` at a triple.")
    c = Ctx(p, ("R e. _V", "Z e. _V", "M e. _om"))
    X = "<. R , <. Z , M >. >."
    body = lambda x: "( ( %s ` ( 2nd ` ( 2nd ` %s ) ) ) ` <. ( 1st ` %s ) , ( 1st ` ( 2nd ` %s ) ) >. )" % (PREC, x, x, x)
    cg = p.st("!cong", [], "( x = %s -> %s = %s )" % (X, body("x"), body(X)))
    df = p.st("df-kpv", [], "KPv = ( x e. _V |-> %s )" % body("x"))
    e = p.st("fvmpt", [cg, df, p.st("fvex", [], "%s e. _V" % body(X))], "( %s e. _V -> ( KPv ` %s ) = %s )" % (X, X, body(X)))
    e2 = c.st("a1i", [p.st("ax-mp", [p.st("opex", [], "%s e. _V" % X), e], "( KPv ` %s ) = %s" % (X, body(X)))], "( KPv ` %s ) = %s" % (X, body(X)))
    sR, st, sM = c.get("R e. _V"), c.get("Z e. _V"), c.get("M e. _om")
    nr = c.st("a1i", [p.st("opex", [], "<. Z , M >. e. _V")], "<. Z , M >. e. _V")
    rules = [("( 2nd ` %s )" % X, "<. Z , M >.", opg(p, c, 2, "R", "<. Z , M >.", sR, nr, "_V", "_V")),
             ("( 1st ` %s )" % X, "R", opg(p, c, 1, "R", "<. Z , M >.", sR, nr, "_V", "_V")),
             ("( 1st ` <. Z , M >. )", "Z", opg(p, c, 1, "Z", "M", st, sM, "_V", "_om")),
             ("( 2nd ` <. Z , M >. )", "M", opg(p, c, 2, "Z", "M", st, sM, "_V", "_om"))]
    cur, curt = rewrite(p, c, e2, "( KPv ` %s )" % X, body(X), rules)
    assert curt == "( ( %s ` M ) ` <. R , Z >. )" % PREC, curt
    p.done()
    # kpv0
    p = P("kpp0", "Prepending no values.")
    c = Ctx(p, ("R e. %s" % D2, "Z e. %s" % D2))
    sR, st = c.get("R e. %s" % D2), c.get("Z e. %s" % D2)
    z = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    a = c.st("syl3anc", [c.st("elexd", [sR], "R e. _V"), c.st("elexd", [st], "Z e. _V"), z,
                         p.st("kppval", [], "( ( R e. _V /\\ Z e. _V /\\ (/) e. _om ) -> %s = ( ( %s ` (/) ) ` <. R , Z >. ) )" % (KPV("R", "Z", "(/)"), PREC))],
             "%s = ( ( %s ` (/) ) ` <. R , Z >. )" % (KPV("R", "Z", "(/)"), PREC))
    dx = p.st("xpex", [p.st("ovex", [], "%s e. _V" % D2), p.st("ovex", [], "%s e. _V" % D2)], "%s e. _V" % DD)
    r0 = p.st("rdg0", [p.st("mptex", [dx], "%s e. _V" % PINIT)], "( %s ` (/) ) = %s" % (PREC, PINIT))
    b = c.st("a1i", [p.st("fveq1i", [r0], "( ( %s ` (/) ) ` <. R , Z >. ) = ( %s ` <. R , Z >. )" % (PREC, PINIT))], "( ( %s ` (/) ) ` <. R , Z >. ) = ( %s ` <. R , Z >. )" % (PREC, PINIT))
    dm = ddmem(p, c, "R", sR, "Z", st)
    f = c.st("syl", [dm, p.st("fvmpt", [p.st("!cong", [], "( z = <. R , Z >. -> ( 1st ` z ) = ( 1st ` <. R , Z >. ) )"), p.st("eqid", [], "%s = %s" % (PINIT, PINIT)),
                                        p.st("fvex", [], "( 1st ` <. R , Z >. ) e. _V")], "( <. R , Z >. e. %s -> ( %s ` <. R , Z >. ) = ( 1st ` <. R , Z >. ) )" % (DD, PINIT))],
             "( %s ` <. R , Z >. ) = ( 1st ` <. R , Z >. )" % PINIT)
    o = opg(p, c, 1, "R", "Z", sR, st, D2, D2)
    c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [a, b], "%s = ( %s ` <. R , Z >. )" % (KPV("R", "Z", "(/)"), PINIT)), f], "%s = ( 1st ` <. R , Z >. )" % KPV("R", "Z", "(/)")), o],
         "%s = R" % KPV("R", "Z", "(/)"))
    p.done()
    # kpvsuc
    p = P("kppsuc", "Prepending ` m + 1 ` values: the first goes just above ` R ` .")
    c = Ctx(p, ("R e. %s" % D2, "Z e. %s" % D2, "M e. _om"))
    sR, st, sM = c.get("R e. %s" % D2), c.get("Z e. %s" % D2), c.get("M e. _om")
    sn = c.st("syl", [sM, p.st("peano2", [], "( M e. _om -> suc M e. _om )")], "suc M e. _om")
    a = c.st("syl3anc", [c.st("elexd", [sR], "R e. _V"), c.st("elexd", [st], "Z e. _V"), sn,
                         p.st("kppval", [], "( ( R e. _V /\\ Z e. _V /\\ suc M e. _om ) -> %s = ( ( %s ` suc M ) ` <. R , Z >. ) )" % (KPV("R", "Z", "suc M"), PREC))],
             "%s = ( ( %s ` suc M ) ` <. R , Z >. )" % (KPV("R", "Z", "suc M"), PREC))
    G = "( %s ` M )" % PREC
    rs = c.st("syl", [c.st("syl", [sM, p.st("nnon", [], "( M e. _om -> M e. On )")], "M e. On"), p.st("rdgsuc", [], "( M e. On -> ( %s ` suc M ) = ( %s ` %s ) )" % (PREC, PFS, G))],
              "( %s ` suc M ) = ( %s ` %s )" % (PREC, PFS, G))
    XW = lambda w: "<. ( ( 1st ` %s ) KCons ( ( 2nd ` %s ) ` (/) ) ) , ( v e. _om |-> ( ( 2nd ` %s ) ` suc v ) ) >." % (w, w, w)
    STEPH = lambda h: "( w e. %s |-> ( %s ` %s ) )" % (DD, h, XW("w"))
    i1 = p.st("cbvmptv", [p.st("!cong", [], "( z = w -> ( g ` %s ) = ( g ` %s ) )" % (XW("z"), XW("w")))], "( z e. %s |-> ( g ` %s ) ) = %s" % (DD, XW("z"), STEPH("g")))
    i2 = p.st("mpteq2i", [i1], "%s = ( g e. _V |-> %s )" % (PFS, STEPH("g")))
    i3 = p.st("cbvmptv", [p.st("!cong", [], "( g = h -> %s = %s )" % (STEPH("g"), STEPH("h")))], "( g e. _V |-> %s ) = ( h e. _V |-> %s )" % (STEPH("g"), STEPH("h")))
    i4 = p.st("eqtri", [i2, i3], "%s = ( h e. _V |-> %s )" % (PFS, STEPH("h")))
    dx = p.st("xpex", [p.st("ovex", [], "%s e. _V" % D2), p.st("ovex", [], "%s e. _V" % D2)], "%s e. _V" % DD)
    fs = p.st("fvmpt", [p.st("!cong", [], "( h = %s -> %s = %s )" % (G, STEPH("h"), STEPH(G))), i4, p.st("mptex", [dx], "%s e. _V" % STEPH(G))],
              "( %s e. _V -> ( %s ` %s ) = %s )" % (G, PFS, G, STEPH(G)))
    fs2 = c.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % G), fs], "( %s ` %s ) = %s" % (PFS, G, STEPH(G)))], "( %s ` %s ) = %s" % (PFS, G, STEPH(G)))
    a1 = c.st("fveq1d", [c.st("eqtrd", [rs, fs2], "( %s ` suc M ) = %s" % (PREC, STEPH(G)))], "( ( %s ` suc M ) ` <. R , Z >. ) = ( %s ` <. R , Z >. )" % (PREC, STEPH(G)))
    dm = ddmem(p, c, "R", sR, "Z", st)
    VL = "( %s ` %s )" % (G, XW("<. R , Z >."))
    fm = c.st("syl2anc", [dm, c.st("a1i", [p.st("fvex", [], "%s e. _V" % VL)], "%s e. _V" % VL),
                          p.st("fvmptg", [p.st("!cong", [], "( w = <. R , Z >. -> ( %s ` %s ) = %s )" % (G, XW("w"), VL)), p.st("eqid", [], "%s = %s" % (STEPH(G), STEPH(G)))],
                               "( ( <. R , Z >. e. %s /\\ %s e. _V ) -> ( %s ` <. R , Z >. ) = %s )" % (DD, VL, STEPH(G), VL))], "( %s ` <. R , Z >. ) = %s" % (STEPH(G), VL))
    rules = [("( 1st ` <. R , Z >. )", "R", opg(p, c, 1, "R", "Z", sR, st, D2, D2)), ("( 2nd ` <. R , Z >. )", "Z", opg(p, c, 2, "R", "Z", sR, st, D2, D2))]
    fm2, fmt = rewrite(p, c, fm, "( %s ` <. R , Z >. )" % STEPH(G), VL, rules)
    R1, T1 = "( R KCons ( Z ` (/) ) )", SHv("Z")
    assert fmt == "( %s ` <. %s , %s >. )" % (G, R1, T1), fmt
    kv = c.st("syl3anc", [c.st("a1i", [p.st("ovex", [], "%s e. _V" % R1)], "%s e. _V" % R1), c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % T1)], "%s e. _V" % T1), sM,
                          p.st("kppval", [], "( ( %s e. _V /\\ %s e. _V /\\ M e. _om ) -> %s = %s )" % (R1, T1, KPV(R1, T1, "M"), fmt))], "%s = %s" % (KPV(R1, T1, "M"), fmt))
    t = c.st("eqtrd", [c.st("eqtrd", [a, a1], "%s = ( %s ` <. R , Z >. )" % (KPV("R", "Z", "suc M"), STEPH(G))), fm2], "%s = %s" % (KPV("R", "Z", "suc M"), fmt))
    c.st("eqtr4d", [t, kv], "%s = %s" % (KPV("R", "Z", "suc M"), KPV(R1, T1, "M")))
    p.done()


def pvsuc(p, c, R, Rl, t, tl, M, Ml):
    R1, T1 = "( %s KCons ( %s ` (/) ) )" % (R, t), SHv(t)
    return c.st("syl3anc", [Rl, tl, Ml, p.st("kppsuc", [], "( ( %s e. %s /\\ %s e. %s /\\ %s e. _om ) -> %s = %s )" % (R, D2, t, D2, M, KPV(R, t, "suc %s" % M), KPV(R1, T1, M)))],
                "%s = %s" % (KPV(R, t, "suc %s" % M), KPV(R1, T1, M))), R1, T1


def pv0(p, c, R, Rl, t, tl):
    return c.st("syl2anc", [Rl, tl, p.st("kpp0", [], "( ( %s e. %s /\\ %s e. %s ) -> %s = %s )" % (R, D2, t, D2, KPV(R, t, "(/)"), R))], "%s = %s" % (KPV(R, t, "(/)"), R))


def shifted(p, c, R, Rl, t, tl):
    """labels: ( R KCons ( t ` (/) ) ) e. D2 , SHv(t) e. D2"""
    ft = c.st("syl", [tl, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (t, D2, t))], "%s : _om --> LW" % t)
    t0 = c.st("ffvelcdmd", [ft, c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( %s ` (/) ) e. LW" % t)
    r1 = c.st("syl2anc", [Rl, t0, p.st("kconscl", [], "( ( %s e. %s /\\ ( %s ` (/) ) e. LW ) -> ( %s KCons ( %s ` (/) ) ) e. %s )" % (R, D2, t, R, t, D2))], "( %s KCons ( %s ` (/) ) ) e. %s" % (R, t, D2))
    s1 = c.st("syl", [tl, p.st("kushcl", [], "( %s e. %s -> %s e. %s )" % (t, D2, SHv(t), D2))], "%s e. %s" % (SHv(t), D2))
    return r1, s1, t0


def gen_kpvcl():
    p = P("kppcl", "Prepending values gives a valuation.")
    concl = lambda a, b, m: "%s e. %s" % (KPV(a, b, m), D2)
    ti = TInd(p, None, lambda a, b, m: None, concl, vs=("a", "b"), ivs=("c", "d"), doms=(D2, D2))
    c = ti.base_ctx()
    sa, sb = c.get("a e. %s" % D2), c.get("b e. %s" % D2)
    b2 = ti.base_close(c.st("eqeltrd", [pv0(p, c, "a", sa, "b", sb), sa], concl("a", "b", "(/)")))
    c = ti.step_ctx()
    sa, sb, sN = c.get("a e. %s" % D2), c.get("b e. %s" % D2), c.get("n e. _om")
    e, R1, T1 = pvsuc(p, c, "a", sa, "b", sb, "n", sN)
    r1, s1, _ = shifted(p, c, "a", sa, "b", sb)
    ALLb = ti.ALL("n", "c", "d")
    r2s = p.st("rspc2v", [p.st("!cong", [], "( c = %s -> ( %s <-> %s ) )" % (R1, concl("c", "d", "n"), concl(R1, "d", "n"))),
                          p.st("!cong", [], "( d = %s -> ( %s <-> %s ) )" % (T1, concl(R1, "d", "n"), concl(R1, T1, "n")))],
               "( ( %s e. %s /\\ %s e. %s ) -> ( %s -> %s ) )" % (R1, D2, T1, D2, ALLb, concl(R1, T1, "n")))
    ih = c.st("sylc", [c.st("jca", [r1, s1], "( %s e. %s /\\ %s e. %s )" % (R1, D2, T1, D2)), c.get(ti.PH("n", "c", "d")), r2s], concl(R1, T1, "n"))
    fin = ti.finish(b2, ti.step_close(c.st("eqeltrd", [e, ih], concl("a", "b", "suc n"))), "M")
    c = Ctx(p, ("R e. %s" % D2, "Z e. %s" % D2, "M e. _om"))
    al = c.st("syl", [c.get("M e. _om"), fin], ti.PH("M"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = R -> ( %s <-> %s ) )" % (concl("a", "b", "M"), concl("R", "b", "M"))),
                          p.st("!cong", [], "( b = Z -> ( %s <-> %s ) )" % (concl("R", "b", "M"), concl("R", "Z", "M")))],
               "( ( R e. %s /\\ Z e. %s ) -> ( %s -> %s ) )" % (D2, D2, ti.PH("M"), concl("R", "Z", "M")))
    c.st("sylc", [c.st("jca", [c.get("R e. %s" % D2), c.get("Z e. %s" % D2)], "( R e. %s /\\ Z e. %s )" % (D2, D2)), al, r2s], concl("R", "Z", "M"))
    p.done()


def pvcl(p, c, R, Rl, t, tl, M, Ml):
    return c.st("syl3anc", [Rl, tl, Ml, p.st("kppcl", [], "( ( %s e. %s /\\ %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (R, D2, t, D2, M, KPV(R, t, M), D2))], "%s e. %s" % (KPV(R, t, M), D2))


def gen_kpvsnoc():
    p = P("kppsnoc", "Prepending ` m + 1 ` values: the last one goes on top.")
    concl = lambda a, b, m: "%s = ( %s KCons ( %s ` %s ) )" % (KPV(a, b, "suc %s" % m), KPV(a, b, m), b, m)
    ti = TInd(p, None, lambda a, b, m: None, concl, vs=("a", "b"), ivs=("c", "d"), doms=(D2, D2))
    c = ti.base_ctx()
    sa, sb = c.get("a e. %s" % D2), c.get("b e. %s" % D2)
    z = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    e, R1, T1 = pvsuc(p, c, "a", sa, "b", sb, "(/)", z)
    r1, s1, _ = shifted(p, c, "a", sa, "b", sb)
    e2 = c.st("eqtrd", [e, pv0(p, c, R1, r1, T1, s1)], "%s = %s" % (KPV("a", "b", "suc (/)"), R1))
    e3 = c.st("oveq1d", [c.st("eqcomd", [pv0(p, c, "a", sa, "b", sb)], "a = %s" % KPV("a", "b", "(/)"))], "( a KCons ( b ` (/) ) ) = ( %s KCons ( b ` (/) ) )" % KPV("a", "b", "(/)"))
    b2 = ti.base_close(c.st("eqtrd", [e2, e3], concl("a", "b", "(/)")))
    c = ti.step_ctx()
    sa, sb, sN = c.get("a e. %s" % D2), c.get("b e. %s" % D2), c.get("n e. _om")
    sn = c.st("syl", [sN, p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
    e, R1, T1 = pvsuc(p, c, "a", sa, "b", sb, "suc n", sn)
    r1, s1, _ = shifted(p, c, "a", sa, "b", sb)
    ALLb = ti.ALL("n", "c", "d")
    r2s = p.st("rspc2v", [p.st("!cong", [], "( c = %s -> ( %s <-> %s ) )" % (R1, concl("c", "d", "n"), concl(R1, "d", "n"))),
                          p.st("!cong", [], "( d = %s -> ( %s <-> %s ) )" % (T1, concl(R1, "d", "n"), concl(R1, T1, "n")))],
               "( ( %s e. %s /\\ %s e. %s ) -> ( %s -> %s ) )" % (R1, D2, T1, D2, ALLb, concl(R1, T1, "n")))
    ih = c.st("sylc", [c.st("jca", [r1, s1], "( %s e. %s /\\ %s e. %s )" % (R1, D2, T1, D2)), c.get(ti.PH("n", "c", "d")), r2s], concl(R1, T1, "n"))
    shn = c.st("syl", [sN, p.st("fvmpt", [p.st("!cong", [], "( v = n -> ( b ` suc v ) = ( b ` suc n ) )"), p.st("eqid", [], "%s = %s" % (T1, T1)), p.st("fvex", [], "( b ` suc n ) e. _V")],
                                  "( n e. _om -> ( %s ` n ) = ( b ` suc n ) )" % T1)], "( %s ` n ) = ( b ` suc n )" % T1)
    ih2, ih2t = rw(p, c, ih, concl(R1, T1, "n"), shn, "( %s ` n )" % T1, "( b ` suc n )")
    e4, _, _ = pvsuc(p, c, "a", sa, "b", sb, "n", sN)
    e5 = c.st("oveq1d", [e4], "( %s KCons ( b ` suc n ) ) = ( %s KCons ( b ` suc n ) )" % (KPV("a", "b", "suc n"), KPV(R1, T1, "n")))
    st = c.st("eqtr4d", [c.st("eqtrd", [e, ih2], "%s = ( %s KCons ( b ` suc n ) )" % (KPV("a", "b", "suc suc n"), KPV(R1, T1, "n"))), e5], concl("a", "b", "suc n"))
    fin = ti.finish(b2, ti.step_close(st), "M")
    c = Ctx(p, ("R e. %s" % D2, "Z e. %s" % D2, "M e. _om"))
    al = c.st("syl", [c.get("M e. _om"), fin], ti.PH("M"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = R -> ( %s <-> %s ) )" % (concl("a", "b", "M"), concl("R", "b", "M"))),
                          p.st("!cong", [], "( b = Z -> ( %s <-> %s ) )" % (concl("R", "b", "M"), concl("R", "Z", "M")))],
               "( ( R e. %s /\\ Z e. %s ) -> ( %s -> %s ) )" % (D2, D2, ti.PH("M"), concl("R", "Z", "M")))
    c.st("sylc", [c.st("jca", [c.get("R e. %s" % D2), c.get("Z e. %s" % D2)], "( R e. %s /\\ Z e. %s )" % (D2, D2)), al, r2s], concl("R", "Z", "M"))
    p.done()


def gen_kppdrop():
    p = P("kppdrop", "Below the prepended values a valuation with prepended values is the original one.")
    concl = lambda a, b, m: "( z e. _om |-> ( %s ` ( %s +o z ) ) ) = %s" % (KPV(a, b, m), m, a)
    ti = TInd(p, None, lambda a, b, m: None, concl, vs=("a", "b"), ivs=("c", "d"), doms=(D2, D2))
    c = ti.base_ctx()
    sa, sb = c.get("a e. %s" % D2), c.get("b e. %s" % D2)
    p0 = pv0(p, c, "a", sa, "b", sb)
    c2 = Ctx(p, (c.t, "z e. _om"))
    e1 = c2.st("fveq1d", [up(p, p0, "%s = a" % KPV("a", "b", "(/)"), [c.H, c2.H])], "( %s ` ( (/) +o z ) ) = ( a ` ( (/) +o z ) )" % KPV("a", "b", "(/)"))
    e2 = c2.st("fveq2d", [c2.st("syl", [c2.get("z e. _om"), p.st("nna0r", [], "( z e. _om -> ( (/) +o z ) = z )")], "( (/) +o z ) = z")], "( a ` ( (/) +o z ) ) = ( a ` z )")
    m1 = p.st("mpteq2dva", [c2.st("eqtrd", [e1, e2], "( %s ` ( (/) +o z ) ) = ( a ` z )" % KPV("a", "b", "(/)"))], "( %s -> ( z e. _om |-> ( %s ` ( (/) +o z ) ) ) = ( z e. _om |-> ( a ` z ) ) )" % (c.H, KPV("a", "b", "(/)")))
    fa = c.st("syl", [sa, p.st("elmapi", [], "( a e. %s -> a : _om --> LW )" % D2)], "a : _om --> LW")
    m2 = c.st("feqmptd", [fa], "a = ( z e. _om |-> ( a ` z ) )")
    b2 = ti.base_close(c.st("eqtr4d", [m1, m2], concl("a", "b", "(/)")))
    c = ti.step_ctx()
    sa, sb, sN = c.get("a e. %s" % D2), c.get("b e. %s" % D2), c.get("n e. _om")
    e, R1, T1 = pvsuc(p, c, "a", sa, "b", sb, "n", sN)
    r1, s1, t0 = shifted(p, c, "a", sa, "b", sb)
    ALLb = ti.ALL("n", "c", "d")
    r2s = p.st("rspc2v", [p.st("!cong", [], "( c = %s -> ( %s <-> %s ) )" % (R1, concl("c", "d", "n"), concl(R1, "d", "n"))),
                          p.st("!cong", [], "( d = %s -> ( %s <-> %s ) )" % (T1, concl(R1, "d", "n"), concl(R1, T1, "n")))],
               "( ( %s e. %s /\\ %s e. %s ) -> ( %s -> %s ) )" % (R1, D2, T1, D2, ALLb, concl(R1, T1, "n")))
    ih = c.st("sylc", [c.st("jca", [r1, s1], "( %s e. %s /\\ %s e. %s )" % (R1, D2, T1, D2)), c.get(ti.PH("n", "c", "d")), r2s], concl(R1, T1, "n"))
    c2 = Ctx(p, (c.t, "w e. _om"))
    ch2 = [c.H, c2.H]
    wo = c2.get("w e. _om")
    sw = c2.st("syl", [wo, p.st("peano2", [], "( w e. _om -> suc w e. _om )")], "suc w e. _om")
    f1 = c2.st("fveq1d", [up(p, e, "%s = %s" % (KPV("a", "b", "suc n"), KPV(R1, T1, "n")), ch2)], "( %s ` ( suc n +o w ) ) = ( %s ` ( suc n +o w ) )" % (KPV("a", "b", "suc n"), KPV(R1, T1, "n")))
    ad = c2.st("syl2anc", [up(p, sN, "n e. _om", ch2), wo, p.st("nnsucadd", [], "( ( n e. _om /\\ w e. _om ) -> ( suc n +o w ) = ( n +o suc w ) )")], "( suc n +o w ) = ( n +o suc w )")
    f2 = c2.st("fveq2d", [ad], "( %s ` ( suc n +o w ) ) = ( %s ` ( n +o suc w ) )" % (KPV(R1, T1, "n"), KPV(R1, T1, "n")))
    MP = "( z e. _om |-> ( %s ` ( n +o z ) ) )" % KPV(R1, T1, "n")
    f3 = c2.st("syl", [sw, p.st("fvmpt", [p.st("!cong", [], "( z = suc w -> ( %s ` ( n +o z ) ) = ( %s ` ( n +o suc w ) ) )" % (KPV(R1, T1, "n"), KPV(R1, T1, "n"))), p.st("eqid", [], "%s = %s" % (MP, MP)),
                                         p.st("fvex", [], "( %s ` ( n +o suc w ) ) e. _V" % KPV(R1, T1, "n"))], "( suc w e. _om -> ( %s ` suc w ) = ( %s ` ( n +o suc w ) ) )" % (MP, KPV(R1, T1, "n")))],
               "( %s ` suc w ) = ( %s ` ( n +o suc w ) )" % (MP, KPV(R1, T1, "n")))
    f4 = c2.st("fveq1d", [up(p, ih, concl(R1, T1, "n"), ch2)], "( %s ` suc w ) = ( %s ` suc w )" % (MP, R1))
    f5 = c2.st("syl3anc", [c2.st("a1i", [vexl(p, "a")], "a e. _V"), c2.st("a1i", [p.st("fvex", [], "( b ` (/) ) e. _V")], "( b ` (/) ) e. _V"), wo,
                           p.st("kconsvs", [], "( ( a e. _V /\\ ( b ` (/) ) e. _V /\\ w e. _om ) -> ( %s ` suc w ) = ( a ` w ) )" % R1)], "( %s ` suc w ) = ( a ` w )" % R1)
    g1 = c2.st("eqtr3d", [f3, f4], "( %s ` ( n +o suc w ) ) = ( %s ` suc w )" % (KPV(R1, T1, "n"), R1))
    g2 = c2.st("eqtrd", [g1, f5], "( %s ` ( n +o suc w ) ) = ( a ` w )" % KPV(R1, T1, "n"))
    g3 = c2.st("eqtrd", [c2.st("eqtrd", [f1, f2], "( %s ` ( suc n +o w ) ) = ( %s ` ( n +o suc w ) )" % (KPV("a", "b", "suc n"), KPV(R1, T1, "n"))), g2],
               "( %s ` ( suc n +o w ) ) = ( a ` w )" % KPV("a", "b", "suc n"))
    m1 = p.st("mpteq2dva", [g3], "( %s -> ( w e. _om |-> ( %s ` ( suc n +o w ) ) ) = ( w e. _om |-> ( a ` w ) ) )" % (c.H, KPV("a", "b", "suc n")))
    fa = c.st("syl", [sa, p.st("elmapi", [], "( a e. %s -> a : _om --> LW )" % D2)], "a : _om --> LW")
    m2 = c.st("feqmptd", [fa], "a = ( w e. _om |-> ( a ` w ) )")
    m3 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( z = w -> ( %s ` ( suc n +o z ) ) = ( %s ` ( suc n +o w ) ) )" % (KPV("a", "b", "suc n"), KPV("a", "b", "suc n")))],
                           "( z e. _om |-> ( %s ` ( suc n +o z ) ) ) = ( w e. _om |-> ( %s ` ( suc n +o w ) ) )" % (KPV("a", "b", "suc n"), KPV("a", "b", "suc n")))],
              "( z e. _om |-> ( %s ` ( suc n +o z ) ) ) = ( w e. _om |-> ( %s ` ( suc n +o w ) ) )" % (KPV("a", "b", "suc n"), KPV("a", "b", "suc n")))
    st = c.st("eqtr4d", [c.st("eqtrd", [m3, m1], "( z e. _om |-> ( %s ` ( suc n +o z ) ) ) = ( w e. _om |-> ( a ` w ) )" % KPV("a", "b", "suc n")), m2], concl("a", "b", "suc n"))
    fin = ti.finish(b2, ti.step_close(st), "M")
    c = Ctx(p, ("R e. %s" % D2, "Z e. %s" % D2, "M e. _om"))
    al = c.st("syl", [c.get("M e. _om"), fin], ti.PH("M"))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = R -> ( %s <-> %s ) )" % (concl("a", "b", "M"), concl("R", "b", "M"))),
                          p.st("!cong", [], "( b = Z -> ( %s <-> %s ) )" % (concl("R", "b", "M"), concl("R", "Z", "M")))],
               "( ( R e. %s /\\ Z e. %s ) -> ( %s -> %s ) )" % (D2, D2, ti.PH("M"), concl("R", "Z", "M")))
    c.st("sylc", [c.st("jca", [c.get("R e. %s" % D2), c.get("Z e. %s" % D2)], "( R e. %s /\\ Z e. %s )" % (D2, D2)), al, r2s], concl("R", "Z", "M"))
    p.done()


def ppdrop_at(p, c, R, Rl, Zt, Zl, M, Ml, U, Ul):
    """( H -> ( KPV(R,Z,M) ` ( M +o U ) ) = ( R ` U ) )"""
    MP = "( z e. _om |-> ( %s ` ( %s +o z ) ) )" % (KPV(R, Zt, M), M)
    d = c.st("syl3anc", [Rl, Zl, Ml, p.st("kppdrop", [], "( ( %s e. %s /\\ %s e. %s /\\ %s e. _om ) -> %s = %s )" % (R, D2, Zt, D2, M, MP, R))], "%s = %s" % (MP, R))
    f = c.st("syl", [Ul, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> ( %s ` ( %s +o z ) ) = ( %s ` ( %s +o %s ) ) )" % (U, KPV(R, Zt, M), M, KPV(R, Zt, M), M, U)),
                                        p.st("eqid", [], "%s = %s" % (MP, MP)), p.st("fvex", [], "( %s ` ( %s +o %s ) ) e. _V" % (KPV(R, Zt, M), M, U))],
                                 "( %s e. _om -> ( %s ` %s ) = ( %s ` ( %s +o %s ) ) )" % (U, MP, U, KPV(R, Zt, M), M, U))], "( %s ` %s ) = ( %s ` ( %s +o %s ) )" % (MP, U, KPV(R, Zt, M), M, U))
    return c.st("eqtr3d", [f, c.st("fveq1d", [d], "( %s ` %s ) = ( %s ` %s )" % (MP, U, R, U))], "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (KPV(R, Zt, M), M, U, R, U))


def gen_kpplow():
    p = P("kpplow", "The prepended values do not depend on the valuation below them.")
    H_t = ("R e. %s" % D2, "Y e. %s" % D2, "Z e. %s" % D2)
    H = tstr(H_t)
    g = lambda o, m: "( %s ` %s ) = ( %s ` %s )" % (KPV("R", "Z", m), o, KPV("Y", "Z", m), o)
    PH = lambda m: "( %s -> A. o e. %s %s )" % (H, m, g("o", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "M")]
    base = p.st("a1i", [p.st("ral0", [], "A. o e. (/) %s" % g("o", "(/)"))], PH("(/)"))
    c = Ctx(p, (("n e. _om", PH("n")), H_t))
    sN = c.get("n e. _om")
    ih = c.st("mpd", [c.get(H), c.get(PH("n"))], "A. o e. n %s" % g("o", "n"))
    sn1 = lambda B: c.st("syl3anc", [c.get("%s e. %s" % (B, D2)), c.get("Z e. %s" % D2), sN, p.st("kppsnoc", [], "( ( %s e. %s /\\ Z e. %s /\\ n e. _om ) -> %s = ( %s KCons ( Z ` n ) ) )" % (B, D2, D2, KPV(B, "Z", "suc n"), KPV(B, "Z", "n")))],
                         "%s = ( %s KCons ( Z ` n ) )" % (KPV(B, "Z", "suc n"), KPV(B, "Z", "n")))
    sR, sY = sn1("R"), sn1("Y")

    def pj(c2):
        ch2 = [c.H, c2.H]
        jn = c2.get("j e. suc n")
        sn = c2.st("syl", [up(p, sN, "n e. _om", ch2), p.st("peano2", [], "( n e. _om -> suc n e. _om )")], "suc n e. _om")
        jo = c2.st("syl2anc", [jn, sn, p.st("elnn", [], "( ( j e. suc n /\\ suc n e. _om ) -> j e. _om )")], "j e. _om")
        V = lambda B, o: "( ( %s KCons ( Z ` n ) ) ` %s )" % (KPV(B, "Z", "n"), o)
        # case j = (/)
        k0 = lambda B: c2.st("syl2anc", [c2.st("a1i", [p.st("fvex", [], "%s e. _V" % KPV(B, "Z", "n"))], "%s e. _V" % KPV(B, "Z", "n")), c2.st("a1i", [p.st("fvex", [], "( Z ` n ) e. _V")], "( Z ` n ) e. _V"),
                                         p.st("kconsv0", [], "( ( %s e. _V /\\ ( Z ` n ) e. _V ) -> %s = ( Z ` n ) )" % (KPV(B, "Z", "n"), V(B, "(/)")))], "%s = ( Z ` n )" % V(B, "(/)"))
        e0 = c2.st("eqtr4d", [k0("R"), k0("Y")], "%s = %s" % (V("R", "(/)"), V("Y", "(/)")))
        ch0 = lambda B: up(p, {"R": sR, "Y": sY}[B], "%s = ( %s KCons ( Z ` n ) )" % (KPV(B, "Z", "suc n"), KPV(B, "Z", "n")), ch2)
        g0 = c2.st("eqtr4d", [c2.st("eqtrd", [c2.st("fveq1d", [ch0("R")], "( %s ` (/) ) = %s" % (KPV("R", "Z", "suc n"), V("R", "(/)"))), e0], "( %s ` (/) ) = %s" % (KPV("R", "Z", "suc n"), V("Y", "(/)"))),
                              c2.st("fveq1d", [ch0("Y")], "( %s ` (/) ) = %s" % (KPV("Y", "Z", "suc n"), V("Y", "(/)")))], g("(/)", "suc n"))
        # case j =/= (/)
        c3 = Ctx(p, (c2.t, "j =/= (/)"))
        ch3 = ch2 + [c3.H]
        ex = c3.st("syl2anc", [up(p, jo, "j e. _om", [c2.H, c3.H]), c3.get("j =/= (/)"), p.st("nnsuc", [], "( ( j e. _om /\\ j =/= (/) ) -> E. i e. _om j = suc i )")], "E. i e. _om j = suc i")
        c3b = Ctx(p, (c3.t, "i e. _om"))
        c4 = Ctx(p, (c3b.t, "j = suc i"))
        ch4 = ch3 + [c3b.H, c4.H]
        io = c4.get("i e. _om")
        js = c4.get("j = suc i")
        sj = c4.st("eqeltrrd", [js, up(p, jn, "j e. suc n", [c2.H, c3.H, c3b.H, c4.H])], "suc i e. suc n")
        inn = c4.st("mpbird", [sj, c4.st("syl", [c4.st("syl", [up(p, sN, "n e. _om", ch4), p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n"),
                                                  p.st("ordsucelsuc", [], "( Ord n -> ( i e. n <-> suc i e. suc n ) )")], "( i e. n <-> suc i e. suc n )")], "i e. n")
        gi = rsp_at(p, c4, "o", "i", "n", lambda o: g(o, "n"), up(p, ih, "A. o e. n %s" % g("o", "n"), ch4), inn)
        ks = lambda B: c4.st("syl3anc", [c4.st("a1i", [p.st("fvex", [], "%s e. _V" % KPV(B, "Z", "n"))], "%s e. _V" % KPV(B, "Z", "n")), c4.st("a1i", [p.st("fvex", [], "( Z ` n ) e. _V")], "( Z ` n ) e. _V"), io,
                                         p.st("kconsvs", [], "( ( %s e. _V /\\ ( Z ` n ) e. _V /\\ i e. _om ) -> %s = ( %s ` i ) )" % (KPV(B, "Z", "n"), V(B, "suc i"), KPV(B, "Z", "n")))],
                             "%s = ( %s ` i )" % (V(B, "suc i"), KPV(B, "Z", "n")))
        chs = lambda B: up(p, {"R": sR, "Y": sY}[B], "%s = ( %s KCons ( Z ` n ) )" % (KPV(B, "Z", "suc n"), KPV(B, "Z", "n")), ch4)
        l = c4.st("eqtrd", [c4.st("fveq1d", [chs("R")], "( %s ` suc i ) = %s" % (KPV("R", "Z", "suc n"), V("R", "suc i"))), ks("R")], "( %s ` suc i ) = ( %s ` i )" % (KPV("R", "Z", "suc n"), KPV("R", "Z", "n")))
        r = c4.st("eqtrd", [c4.st("fveq1d", [chs("Y")], "( %s ` suc i ) = %s" % (KPV("Y", "Z", "suc n"), V("Y", "suc i"))), ks("Y")], "( %s ` suc i ) = ( %s ` i )" % (KPV("Y", "Z", "suc n"), KPV("Y", "Z", "n")))
        gs = c4.st("eqtr4d", [c4.st("eqtrd", [l, gi], "( %s ` suc i ) = ( %s ` i )" % (KPV("R", "Z", "suc n"), KPV("Y", "Z", "n"))), r], g("suc i", "suc n"))
        gj, _ = rw(p, c4, gs, g("suc i", "suc n"), c4.st("eqcomd", [js], "suc i = j"), "suc i", "j")
        r1 = p.st("rexlimdva", [p.st("ex", [gj], "( ( %s /\\ i e. _om ) -> ( j = suc i -> %s ) )" % (c3.H, g("j", "suc n")))], "( %s -> ( E. i e. _om j = suc i -> %s ) )" % (c3.H, g("j", "suc n")))
        g1 = c3.st("mpd", [ex, r1], g("j", "suc n"))
        return p.st("pm2.61ne", [p.st("!cong", [], "( j = (/) -> ( %s <-> %s ) )" % (g("j", "suc n"), g("(/)", "suc n"))), g1, g0], "( %s -> %s )" % (c2.H, g("j", "suc n")))
    res = ral_intro(p, c, "o", "j", "suc n", lambda o: g(o, "suc n"), pj)
    st = p.st("ex", [p.st("ex", [res], "( ( n e. _om /\\ %s ) -> ( %s -> A. o e. suc n %s ) )" % (PH("n"), H, g("o", "suc n")))], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( M e. _om -> %s )" % PH("M"))
    c = Ctx(p, (H_t, "M e. _om"))
    c.st("mpd", [c.get(H), c.st("syl", [c.get("M e. _om"), fin], PH("M"))], "A. o e. M %s" % g("o", "M"))
    p.done()


INS = lambda R, K, X: "( v e. _om |-> if ( v e. %s , ( %s ` v ) , if ( v = %s , %s , ( %s ` U. v ) ) ) )" % (K, R, K, X, R)


def gen_kinspp():
    p = P("kinspp", "Inserting a value just below ` M ` prepended values is prepending them to the valuation extended by that value.")
    H_t = (("R e. %s" % D2, "Z e. %s" % D2), ("M e. _om", "X e. LW"))
    c = Ctx(p, H_t)
    sR, sZ, sM, sX = c.get("R e. %s" % D2), c.get("Z e. %s" % D2), c.get("M e. _om"), c.get("X e. LW")
    RX = "( R KCons X )"
    rx = c.st("syl2anc", [sR, sX, p.st("kconscl", [], "( ( R e. %s /\\ X e. LW ) -> %s e. %s )" % (D2, RX, D2))], "%s e. %s" % (RX, D2))
    RHS = KPV(RX, "Z", "M")
    rc = pvcl(p, c, RX, rx, "Z", sZ, "M", sM)
    fr = c.st("syl", [rc, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (RHS, D2, RHS))], "%s : _om --> LW" % RHS)
    eta = c.st("feqmptd", [fr], "%s = ( v e. _om |-> ( %s ` v ) )" % (RHS, RHS))
    rho = KPV("R", "Z", "M")
    BODY = "if ( v e. M , ( %s ` v ) , if ( v = M , X , ( %s ` U. v ) ) )" % (rho, rho)
    c2 = Ctx(p, (c.t, "v e. _om"))
    ch2 = [c.H, c2.H]
    vo = c2.get("v e. _om")
    L = lambda lab, st: up(p, lab, st, ch2)
    # case v e. M
    c3 = Ctx(p, (c2.t, "v e. M"))
    ch3 = ch2 + [c3.H]
    a1 = p.st("iftrue", [], "( v e. M -> %s = ( %s ` v ) )" % (BODY, rho))
    a2 = c3.st("syl", [c3.get("v e. M"), a1], "%s = ( %s ` v )" % (BODY, rho))
    lw = c3.st("syl2anc", [c3.st("3jca", [c3.get("R e. %s" % D2), up(p, rx, "%s e. %s" % (RX, D2), ch3), c3.get("Z e. %s" % D2)], "( R e. %s /\\ %s e. %s /\\ Z e. %s )" % (D2, RX, D2, D2)),
                           c3.get("M e. _om"), p.st("kpplow", [], "( ( ( R e. %s /\\ %s e. %s /\\ Z e. %s ) /\\ M e. _om ) -> A. o e. M ( %s ` o ) = ( %s ` o ) )" % (D2, RX, D2, D2, rho, RHS))],
               "A. o e. M ( %s ` o ) = ( %s ` o )" % (rho, RHS))
    a3 = rsp_at(p, c3, "o", "v", "M", lambda o: "( %s ` %s ) = ( %s ` %s )" % (rho, o, RHS, o), lw, c3.get("v e. M"))
    caseA = c3.st("eqtrd", [a2, a3], "%s = ( %s ` v )" % (BODY, RHS))
    # case -. v e. M
    c4 = Ctx(p, (c2.t, "-. v e. M"))
    ch4 = ch2 + [c4.H]
    BODY2 = "if ( v = M , X , ( %s ` U. v ) )" % rho
    b1 = c4.st("syl", [c4.get("-. v e. M"), p.st("iffalse", [], "( -. v e. M -> %s = %s )" % (BODY, BODY2))], "%s = %s" % (BODY, BODY2))
    #   v = M
    c5 = Ctx(p, (c4.t, "v = M"))
    ch5 = ch4 + [c5.H]
    d1 = c5.st("syl", [c5.get("v = M"), p.st("iftrue", [], "( v = M -> %s = X )" % BODY2)], "%s = X" % BODY2)
    z = c5.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    dd = ppdrop_at(p, c5, RX, up(p, rx, "%s e. %s" % (RX, D2), ch5), "Z", c5.get("Z e. %s" % D2), "M", c5.get("M e. _om"), "(/)", z)
    k0 = c5.st("syl2anc", [c5.st("elexd", [c5.get("R e. %s" % D2)], "R e. _V"), c5.st("elexd", [c5.get("X e. LW")], "X e. _V"), p.st("kconsv0", [], "( ( R e. _V /\\ X e. _V ) -> ( %s ` (/) ) = X )" % RX)],
               "( %s ` (/) ) = X" % RX)
    n0 = c5.st("syl", [c5.get("M e. _om"), p.st("nna0", [], "( M e. _om -> ( M +o (/) ) = M )")], "( M +o (/) ) = M")
    d2, d2t = rw(p, c5, dd, "( %s ` ( M +o (/) ) ) = ( %s ` (/) )" % (RHS, RX), n0, "( M +o (/) )", "M")
    d3 = c5.st("eqtrd", [d2, k0], "( %s ` M ) = X" % RHS)
    d4 = c5.st("fveq2d", [c5.get("v = M")], "( %s ` v ) = ( %s ` M )" % (RHS, RHS))
    caseB1 = c5.st("eqtr4d", [d1, c5.st("eqtrd", [d4, d3], "( %s ` v ) = X" % RHS)], "%s = ( %s ` v )" % (BODY2, RHS))
    #   v =/= M
    c6 = Ctx(p, (c4.t, "-. v = M"))
    ch6 = ch4 + [c6.H]
    e1 = c6.st("syl", [c6.get("-. v = M"), p.st("iffalse", [], "( -. v = M -> %s = ( %s ` U. v ) )" % (BODY2, rho))], "%s = ( %s ` U. v )" % (BODY2, rho))
    om = c6.st("syl", [c6.get("M e. _om"), p.st("nnord", [], "( M e. _om -> Ord M )")], "Ord M")
    ov = c6.st("syl", [c6.get("v e. _om"), p.st("nnord", [], "( v e. _om -> Ord v )")], "Ord v")
    ms = c6.st("mpbird", [c6.get("-. v e. M"), c6.st("syl2anc", [om, ov, p.st("ordtri1", [], "( ( Ord M /\\ Ord v ) -> ( M C_ v <-> -. v e. M ) )")], "( M C_ v <-> -. v e. M )")], "M C_ v")
    mo = c6.st("mpbid", [ms, c6.st("syl2anc", [om, ov, p.st("ordsseleq", [], "( ( Ord M /\\ Ord v ) -> ( M C_ v <-> ( M e. v \\/ M = v ) ) )")], "( M C_ v <-> ( M e. v \\/ M = v ) )")], "( M e. v \\/ M = v )")
    nm = c6.st("syl", [c6.get("-. v = M"), p.st("con3i", [p.st("eqcoms", [p.st("id", [], "( v = M -> v = M )")], "( M = v -> v = M )")], "( -. v = M -> -. M = v )")], "-. M = v")
    me = c6.st("syl", [nm, p.st("orel2", [], "( -. M = v -> ( ( M e. v \\/ M = v ) -> M e. v ) )")], "( ( M e. v \\/ M = v ) -> M e. v )")
    me2 = c6.st("mpd", [mo, me], "M e. v")
    sm = c6.st("mpd", [me2, c6.st("syl", [ov, p.st("ordsucss", [], "( Ord v -> ( M e. v -> suc M C_ v ) )")], "( M e. v -> suc M C_ v )")], "suc M C_ v")
    smo = c6.st("syl", [c6.get("M e. _om"), p.st("peano2", [], "( M e. _om -> suc M e. _om )")], "suc M e. _om")
    ex = c6.st("mpbid", [sm, c6.st("syl2anc", [smo, c6.get("v e. _om"), p.st("nnawordex", [], "( ( suc M e. _om /\\ v e. _om ) -> ( suc M C_ v <-> E. u e. _om ( suc M +o u ) = v ) )")],
                                   "( suc M C_ v <-> E. u e. _om ( suc M +o u ) = v )")], "E. u e. _om ( suc M +o u ) = v")
    c7 = Ctx(p, (c6.t, "u e. _om"))
    c8 = Ctx(p, (c7.t, "( suc M +o u ) = v"))
    ch8 = ch6 + [c7.H, c8.H]
    uo = c8.get("u e. _om")
    eq = c8.get("( suc M +o u ) = v")
    sM8 = c8.get("M e. _om")
    v1 = c8.st("eqtr3d", [eq, c8.st("syl2anc", [sM8, uo, p.st("nnsucadd2", [], "( ( M e. _om /\\ u e. _om ) -> ( suc M +o u ) = suc ( M +o u ) )")], "( suc M +o u ) = suc ( M +o u )")], "v = suc ( M +o u )")
    mu = c8.st("syl2anc", [sM8, uo, p.st("nnacl", [], "( ( M e. _om /\\ u e. _om ) -> ( M +o u ) e. _om )")], "( M +o u ) e. _om")
    un = c8.st("eqtrd", [c8.st("unieqd", [v1], "U. v = U. suc ( M +o u )"), c8.st("syl", [mu, p.st("kuunisuc", [], "( ( M +o u ) e. _om -> U. suc ( M +o u ) = ( M +o u ) )")], "U. suc ( M +o u ) = ( M +o u )")], "U. v = ( M +o u )")
    l1 = c8.st("fveq2d", [un], "( %s ` U. v ) = ( %s ` ( M +o u ) )" % (rho, rho))
    l2 = ppdrop_at(p, c8, "R", c8.get("R e. %s" % D2), "Z", c8.get("Z e. %s" % D2), "M", sM8, "u", uo)
    LL = c8.st("eqtrd", [c8.st("eqtrd", [up(p, e1, "%s = ( %s ` U. v )" % (BODY2, rho), [c6.H, c7.H, c8.H]), l1], "%s = ( %s ` ( M +o u ) )" % (BODY2, rho)), l2], "%s = ( R ` u )" % BODY2)
    su = c8.st("syl", [uo, p.st("peano2", [], "( u e. _om -> suc u e. _om )")], "suc u e. _om")
    v2 = c8.st("eqtr4d", [v1, c8.st("syl2anc", [sM8, uo, p.st("nnasuc", [], "( ( M e. _om /\\ u e. _om ) -> ( M +o suc u ) = suc ( M +o u ) )")], "( M +o suc u ) = suc ( M +o u )")], "v = ( M +o suc u )")
    r1 = c8.st("fveq2d", [v2], "( %s ` v ) = ( %s ` ( M +o suc u ) )" % (RHS, RHS))
    r2 = ppdrop_at(p, c8, RX, up(p, rx, "%s e. %s" % (RX, D2), ch8), "Z", c8.get("Z e. %s" % D2), "M", sM8, "suc u", su)
    r3 = c8.st("syl3anc", [c8.st("elexd", [c8.get("R e. %s" % D2)], "R e. _V"), c8.st("elexd", [c8.get("X e. LW")], "X e. _V"), uo, p.st("kconsvs", [], "( ( R e. _V /\\ X e. _V /\\ u e. _om ) -> ( %s ` suc u ) = ( R ` u ) )" % RX)],
               "( %s ` suc u ) = ( R ` u )" % RX)
    RR = c8.st("eqtrd", [c8.st("eqtrd", [r1, r2], "( %s ` v ) = ( %s ` suc u )" % (RHS, RX)), r3], "( %s ` v ) = ( R ` u )" % RHS)
    g8 = c8.st("eqtr4d", [LL, RR], "%s = ( %s ` v )" % (BODY2, RHS))
    rl = p.st("rexlimdva", [p.st("ex", [g8], "( %s -> ( ( suc M +o u ) = v -> %s = ( %s ` v ) ) )" % (c7.H, BODY2, RHS))], "( %s -> ( E. u e. _om ( suc M +o u ) = v -> %s = ( %s ` v ) ) )" % (c6.H, BODY2, RHS))
    caseB2 = c6.st("mpd", [ex, rl], "%s = ( %s ` v )" % (BODY2, RHS))
    cB = p.st("pm2.61dan", [caseB1, caseB2], "( %s -> %s = ( %s ` v ) )" % (c4.H, BODY2, RHS))
    caseB = c4.st("eqtrd", [b1, cB], "%s = ( %s ` v )" % (BODY, RHS))
    cv = p.st("pm2.61dan", [caseA, caseB], "( %s -> %s = ( %s ` v ) )" % (c2.H, BODY, RHS))
    m = p.st("mpteq2dva", [cv], "( %s -> %s = ( v e. _om |-> ( %s ` v ) ) )" % (c.H, INS(rho, "M", "X"), RHS))
    c.st("eqtr4d", [m, eta], "%s = %s" % (INS(rho, "M", "X"), RHS))
    p.done()


if __name__ == "__main__":
    gen_kpv()
    gen_kpvcl()
    gen_kpvsnoc()
    gen_kppdrop()
    gen_kpplow()
    gen_kinspp()
    open("k14c.msrc", "w").write("\n".join(kh.L) + "\n")
