#!/usr/bin/env python3
"""Step 4e (k57, sixteenth part): closedness lemmas for the structure's
new types and entries.  kclty: k14's instantiated type ` ( <. A , G >. KTy J ) `
of a closed telescope, with arguments closed below ` I ` , is closed below
` I ` ; kcltyd: so is its first binder domain, an expression.  kclmk: the
spine of the eta entry, an expression closed below ` I ` applied to the
projections applied to the parameters and ` s ` , is closed below ` I `
when ` I ` contains ` P + 1 ` .  Writes k57p.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD
from k16b import Pp, US1, KLO
from k17c import us1_klo
from k18a import node_split, cl_eq, CLv
import k14e
import k20d
import k20e
import k57a
import k57k
from k57k import SQ, APP, sq_suc, ind_step_ctx, finish_ind
from k57g import PJs
from kasm import apply, build, tinst, tsub
del kh.L[:]

KT = lambda J: "( <. A , G >. KTy %s )" % J
XKT = lambda J: "( 1st ` ( 2nd ` %s ) )" % KT(J)
BTH = (("A e. KEx", CL("A", "(/)")), ("N e. _om", KPS("A", "N")))
GTH = (("G e. _V", "A. k e. N ( G ` k ) e. KEx"), ("I e. _om", "A. k e. N %s" % CL("( G ` k )", "I")))
KCLTY_H = (BTH, GTH, ("J e. _om", "J C_ N"))
KCLTY = CL(KT("J"), "I")
Z0, Z3 = k20d.Z0, k20e.Z3


def ty_shape(p, c, J, Jl, Jsub, JN):
    """kity0 at a dummy valuation: ( H -> KT(J) e. KEx ) and ( H -> ( 1st ` KT(J) ) = 5o ) from J e. _om , J C_ N , J e. N (the context holds BTH and G's facts)"""
    M = {"S": Z0, "R": R0, "T": Z3, "Q": R0, "J": J}
    HK = tinst(k14e.H_t, M)
    CLM = tsub(k14e.CLAIM("J"), M)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    facts = {"%s e. %s" % (Z0, D1): c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1)), "%s e. %s" % (R0, D2): r0,
             "%s e. %s" % (Z3, D3): c.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3))}
    hk = build(p, c, HK, facts)
    k = c.st("sylc", [Jl, hk, p.st("kity0", [], "( %s e. _om -> ( %s -> %s ) )" % (J, tstr(HK), CLM))], CLM)
    CON = CLM.split(" -> ", 1)[1][:-2]
    con = c.st("mpd", [Jsub, k], CON)
    tyK = c.st("simpld", [con], "%s e. KEx" % KT(J))
    ALL = tsub(k14e.ALL("J"), M)
    al = c.st("simprd", [con], ALL)
    BOD = lambda mm, zz: tsub("( ( J +o %s ) e. N -> ( %s /\\ %s ) )" % (mm, k14e.P1("J", mm), k14e.P2("J", mm, zz)), M)
    assert ALL == "A. m e. _om A. z e. %s %s" % (D2, BOD("m", "z")), ALL
    r2 = p.st("rspc2v", [p.st("!cong", [], "( m = (/) -> ( %s <-> %s ) )" % (BOD("m", "z"), BOD("(/)", "z"))), p.st("!cong", [], "( z = %s -> ( %s <-> %s ) )" % (R0, BOD("(/)", "z"), BOD("(/)", R0)))],
               "( ( (/) e. _om /\\ %s e. %s ) -> ( %s -> %s ) )" % (R0, D2, ALL, BOD("(/)", R0)))
    b0 = c.st("sylc", [c.st("jca", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), r0], "( (/) e. _om /\\ %s e. %s )" % (R0, D2)), al, r2], BOD("(/)", R0))
    j0 = c.st("syl", [Jl, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (J, J, J))], "( %s +o (/) ) = %s" % (J, J))
    jn0 = c.st("eqeltrd", [j0, JN], "( %s +o (/) ) e. N" % J)
    P1 = tsub(k14e.P1("J", "(/)"), M)
    pp = c.st("mpd", [jn0, b0], "( %s /\\ %s )" % (P1, tsub(k14e.P2("J", "(/)", R0), M)))
    p1 = c.st("simpld", [pp], P1)
    a3 = c.st("syl", [tyK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (KT(J), BD(KT(J), "(/)"), KT(J)))], "%s = %s" % (BD(KT(J), "(/)"), KT(J)))
    top, tst = rw(p, c, p1, P1, a3, BD(KT(J), "(/)"), KT(J))
    assert tst == "( 1st ` %s ) = 5o" % KT(J), tst
    return tyK, top


def pi_parts(p, c, X, xK, top):
    """from X e. KEx and ( 1st ` X ) = 5o : ( X = PIW , A e. KEx , B e. KEx ) for A , B its domain and body"""
    A_, B_ = "( 1st ` ( 2nd ` %s ) )" % X, "( 2nd ` ( 2nd ` %s ) )" % X
    PIW = "<. 5o , <. %s , %s >. >." % (A_, B_)
    k5 = c.st("mpd", [top, c.st("syl", [xK, p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (X, X, X, PIW, A_, B_))],
                                "( ( 1st ` %s ) = 5o -> ( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) ) )" % (X, X, PIW, A_, B_))], "( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (X, PIW, A_, B_))
    ab = c.st("simprd", [k5], "( %s e. KEx /\\ %s e. KEx )" % (A_, B_))
    return c.st("simpld", [k5], "%s = %s" % (X, PIW)), c.st("simpld", [ab], "%s e. KEx" % A_), c.st("simprd", [ab], "%s e. KEx" % B_), A_, B_, PIW


def pi_cl(p, c, X, xK, top, I, Il, clX):
    """( CL(A, I) , CL(B, suc I) ) for the domain and body of a Pi X closed below I"""
    eq, aK, bK, A_, B_, PIW = pi_parts(p, c, X, xK, top)
    cp = c.st("mpbid", [clX, cl_eq(p, c, eq, X, PIW, I)], CL(PIW, I))
    ns = node_split(p, c, "5o", A_, B_, I, Il, p.st("fvex", [], "%s e. _V" % A_), p.st("fvex", [], "%s e. _V" % B_))
    both = c.st("mpbid", [cp, ns], "( %s /\\ %s )" % (CL(A_, I), CL(B_, "suc %s" % I)))
    return c.st("simpld", [both], CL(A_, I)), c.st("simprd", [both], CL(B_, "suc %s" % I)), aK, bK, A_, B_


def gen_kclty():
    p = P("kclty", "Instantiating the first ` J ` binders of a closed telescope by arguments closed below ` I ` gives a type closed below ` I ` .")
    BH = (BTH, GTH)
    PH = lambda m: "( %s -> ( %s C_ N -> %s ) )" % (tstr(BH), m, CL(KT(m), "I"))
    c = Ctx(p, BH)
    g = c.get
    aK, clA, sI = g("A e. KEx"), g(CL("A", "(/)")), g("I e. _om")
    k0 = c.st("syl2anc", [c.st("elexd", [aK], "A e. _V"), g("G e. _V"), p.st("kty0p", [], "( ( A e. _V /\\ G e. _V ) -> %s = A )" % KT("(/)"))], "%s = A" % KT("(/)"))
    mo = c.st("syl3anc", [aK, c.st("jca", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), sI], "( (/) e. _om /\\ I e. _om )"),
                          c.st("jca", [c.st("a1i", [p.st("0ss", [], "(/) C_ I")], "(/) C_ I"), clA], "( (/) C_ I /\\ %s )" % CL("A", "(/)")),
                          p.st("kclmono", [], "( ( A e. KEx /\\ ( (/) e. _om /\\ I e. _om ) /\\ ( (/) C_ I /\\ %s ) ) -> %s )" % (CL("A", "(/)"), CL("A", "I")))], CL("A", "I"))
    b0 = c.st("mpbird", [mo, cl_eq(p, c, k0, KT("(/)"), "A", "I")], CL(KT("(/)"), "I"))
    c1, c2, c3, sn, nN, nsN, ih = ind_step_ctx(p, PH, BH, "N")
    g3 = c3.get
    tyK, top = ty_shape(p, c3, "n", sn, nsN, nN)
    clA_, clB, dK, bK, A_, B_ = pi_cl(p, c3, KT("n"), tyK, top, "I", g3("I e. _om"), ih)
    gK = rsp_at(p, c3, "k", "n", "N", lambda k: "( G ` %s ) e. KEx" % k, g3("A. k e. N ( G ` k ) e. KEx"), nN)
    gC = rsp_at(p, c3, "k", "n", "N", lambda k: CL("( G ` %s )" % k, "I"), g3("A. k e. N %s" % CL("( G ` k )", "I")), nN)
    i0 = c3.st("syl", [g3("I e. _om"), p.st("nna0", [], "( I e. _om -> ( I +o (/) ) = I )")], "( I +o (/) ) = I")
    clB2, clB2t = rw(p, c3, clB, CL(B_, "suc I"), c3.st("eqcomd", [i0], "I = ( I +o (/) )"), "I", "( I +o (/) )")
    INS = "( ( KInst ` %s ) ` <. ( G ` n ) , (/) >. )" % B_
    HI = "( ( %s e. KEx /\\ ( G ` n ) e. KEx ) /\\ ( I e. _om /\\ (/) e. _om ) /\\ ( %s /\\ %s ) )" % (B_, clB2t, CL("( G ` n )", "I"))
    ki = c3.st("syl3anc", [c3.st("jca", [bK, gK], "( %s e. KEx /\\ ( G ` n ) e. KEx )" % B_), c3.st("jca", [g3("I e. _om"), c3.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( I e. _om /\\ (/) e. _om )"),
                           c3.st("jca", [clB2, gC], "( %s /\\ %s )" % (clB2t, CL("( G ` n )", "I"))), p.st("kclinst", [], "( %s -> %s )" % (HI, CL(INS, "( I +o (/) )")))], CL(INS, "( I +o (/) )"))
    ki2, _ = rw(p, c3, ki, CL(INS, "( I +o (/) )"), i0, "( I +o (/) )", "I")
    ts = c3.st("syl2anc", [c3.st("jca", [c3.st("elexd", [g3("A e. KEx")], "A e. _V"), g3("G e. _V")], "( A e. _V /\\ G e. _V )"), sn,
                           p.st("ktysucp", [], "( ( ( A e. _V /\\ G e. _V ) /\\ n e. _om ) -> %s = %s )" % (KT("suc n"), INS))], "%s = %s" % (KT("suc n"), INS))
    st = c3.st("mpbird", [ki2, cl_eq(p, c3, ts, KT("suc n"), INS, "I")], CL(KT("suc n"), "I"))
    # finish by finds at J
    PHs = PH("suc n")
    s1 = p.st("ex", [st], "( %s -> ( suc n C_ N -> %s ) )" % (c2.H, CL(KT("suc n"), "I")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PHs))
    s3 = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PHs))
    b = p.st("a1d", [b0], PH("(/)"))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "J")]
    fn = p.st("finds", f + [b, s3], "( J e. _om -> %s )" % PH("J"))
    cf = Ctx(p, KCLTY_H)
    bh = build(p, cf, BH, {})
    r = cf.st("mpd", [bh, cf.st("syl", [cf.get("J e. _om"), fn], PH("J"))], "( J C_ N -> %s )" % KCLTY)
    cf.st("mpd", [cf.get("J C_ N"), r], KCLTY)
    p.done()


KCLTYD_H = (BTH, GTH, ("J e. _om", "J e. N"))
KCLTYD = "( %s e. KEx /\\ %s )" % (XKT("J"), CL(XKT("J"), "I"))


def gen_kcltyd():
    p = P("kcltyd", "The first binder domain of a closed telescope with its first ` J ` binders instantiated by arguments closed below ` I ` is an expression closed below ` I ` .")
    c = Ctx(p, KCLTYD_H)
    g = c.get
    jN = g("J e. N")
    jss = c.st("syl2anc", [c.st("syl", [g("N e. _om"), p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), jN, p.st("ordelss", [], "( ( Ord N /\\ J e. N ) -> J C_ N )")], "J C_ N")
    cl = apply(p, c, "kclty", KCLTY_H, KCLTY, {"J C_ N": jss})
    tyK, top = ty_shape(p, c, "J", g("J e. _om"), jss, jN)
    clA_, clB, aK, bK, A_, B_ = pi_cl(p, c, KT("J"), tyK, top, "I", g("I e. _om"), cl)
    assert A_ == XKT("J")
    c.st("jca", [aK, clA_], KCLTYD)
    p.done()


KCLMK_H = (("A e. KEx", "%s e. _om" % Pp, "M e. _om"), ("A. j e. M ( N ` j ) e. _om", "I e. _om"), (CL("A", "I"), "suc %s C_ I" % Pp))
KCLMK = CL(SQ("A", "M"), "I")


def gen_kclmk():
    p = P("kclmk", "An expression closed below ` I ` applied to the projections applied to the parameters and a bound variable is closed below ` I ` when ` I ` contains ` P + 1 ` .")
    BH = KCLMK_H
    PH = lambda m: "( %s -> ( %s C_ M -> %s ) )" % (tstr(BH), m, CL(SQ("A", m), "I"))
    c = Ctx(p, BH)
    g = c.get
    clA = g(CL("A", "I"))
    av = c.st("elexd", [g("A e. KEx")], "A e. _V")
    b0 = c.st("mpbird", [clA, cl_eq(p, c, k57k.sq0(p, c, "A", av), SQ("A", "(/)"), "A", "I")], CL(SQ("A", "(/)"), "I"))
    c1, c2, c3, sn, nN, nsN, ih = ind_step_ctx(p, PH, BH, "M")
    g3 = c3.get
    sI = g3("I e. _om")
    X, Y = SQ("A", "n"), PJs("n")
    nm = rsp_at(p, c3, "j", "n", "M", lambda j: "( N ` %s ) e. _om" % j, g3("A. j e. M ( N ` j ) e. _om"), nN)
    PC = "<. 2o , <. ( N ` n ) , %s >. >." % US1
    pcK = c3.st("syl2anc", [nm, c3.st("a1i", [us1_klo(p)], "%s e. %s" % (US1, KLO)), p.st("kexco", [], "( ( ( N ` n ) e. _om /\\ %s e. %s ) -> %s e. KEx )" % (US1, KLO, PC))], "%s e. KEx" % PC)
    sp = c3.st("syl", [g3("%s e. _om" % Pp), p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Pp, Pp))], "suc %s e. _om" % Pp)
    pcC = c3.st("syl", [sI, p.st("kclcv", [p.st("fvex", [], "( N ` n ) e. _V"), p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % US1)], "( I e. _om -> %s )" % CL(PC, "I"))], CL(PC, "I"))
    s0 = c3.st("syl", [sp, p.st("nna0r", [], "( suc %s e. _om -> ( (/) +o suc %s ) = suc %s )" % (Pp, Pp, Pp))], "( (/) +o suc %s ) = suc %s" % (Pp, Pp))
    sss = c3.st("eqsstrd", [s0, g3("suc %s C_ I" % Pp)], "( (/) +o suc %s ) C_ I" % Pp)
    HB = "( ( %s e. KEx /\\ suc %s e. _om /\\ (/) e. _om ) /\\ ( I e. _om /\\ %s /\\ ( (/) +o suc %s ) C_ I ) )" % (PC, Pp, CL(PC, "I"), Pp)
    pjC = c3.st("syl2anc", [c3.st("3jca", [pcK, sp, c3.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( %s e. KEx /\\ suc %s e. _om /\\ (/) e. _om )" % (PC, Pp)),
                            c3.st("3jca", [sI, pcC, sss], "( I e. _om /\\ %s /\\ ( (/) +o suc %s ) C_ I )" % (CL(PC, "I"), Pp)), p.st("kclba", [], "( %s -> %s )" % (HB, CL(Y, "I")))], CL(Y, "I"))
    ns = node_split(p, c3, "3o", X, Y, "I", sI, p.st("fvex", [], "%s e. _V" % X), p.st("fvex", [], "%s e. _V" % Y))
    ap = c3.st("mpbird", [c3.st("jca", [ih, pjC], "( %s /\\ %s )" % (CL(X, "I"), CL(Y, "I"))), ns], CL(APP(X, Y), "I"))
    st = c3.st("mpbird", [ap, cl_eq(p, c3, sq_suc(p, c3, "A", "n", sn), SQ("A", "suc n"), APP(X, Y), "I")], CL(SQ("A", "suc n"), "I"))
    finish_ind(p, PH, BH, "M", b0, c1, c2, c3, st, KCLMK_H)
    p.done()


if __name__ == "__main__":
    gen_kclty()
    gen_kcltyd()
    gen_kclmk()
    open("k57p.msrc", "w").write("\n".join(kh.L) + "\n")
