#!/usr/bin/env python3
"""Step 4d (k71, second part): the semantics of the restoration with no
parameters.  With ` N = (/) ` , ` KRst ` replaces each constant named in
` dom M ` by its template at the constant's levels and is structural
elsewhere; when the templates are closed expressions, the restored
expression's value at the constant values ` T ` is the original
expression's value at ` T ` updated at ` dom M ` by the templates' values
( krstsem ; the updated constant values lie in ` D3 ` by krstmd ).  So the
restored recursors' types and rules are evaluated as the auxiliary block's
terms at the updated constant values.  Writes k71b.msrc."""
import kh
from kh import P
from kind import Ctx, Ind, tstr, node
from k13b import D1, D2, D3, OMM, LV, tag_of, vexl, up
from k13c import rsp_at
from k61c import tag_ne, texl
del kh.L[:]

DQ = "~P ( _om X. LW )"
R0 = "( _om X. { (/) } )"
KQ = "<. (/) , M >."
TR = lambda x: "( ( KRst ` %s ) ` %s )" % (x, KQ)
KIv = lambda e, s, f, t: "( ( KI ` %s ) ` <. %s , <. %s , %s >. >. )" % (e, s, f, t)
FSo = lambda o: "( s e. %s |-> %s )" % (D1, KIv("( M ` %s )" % o, "s", R0, "T"))
IFo = lambda o: "if ( %s e. dom M , %s , ( T ` %s ) )" % (o, FSo(o), o)
TT = "( o e. _om |-> %s )" % IFo("o")
TM = "A. k e. dom M ( M ` k ) e. KEx"
TC = "A. k e. dom M ( ( KCl ` ( M ` k ) ) ` (/) ) = 1o"
LD = "( LW ^m %s )" % D1
KRSTMD_H = (TM, "T e. %s" % D3)
KRSTMD_C = "%s e. %s" % (TT, D3)
KA = (("M e. %s" % DQ, TM, TC), ("T e. %s" % D3, "S e. %s" % D1))
PH = lambda w: "A. f e. %s %s = %s" % (D2, KIv(TR(w), "S", "f", "T"), KIv(w, "S", "f", TT))
KRSTSEM_H = (KA, ("A e. KEx", "R e. %s" % D2))
KRSTSEM_C = "%s = %s" % (KIv(TR("A"), "S", "R", "T"), KIv("A", "S", "R", TT))
LVj = "( j e. _om |-> ( ( KEv ` ( u ` j ) ) ` S ) )"
LVn = "( n e. _om |-> ( ( KEv ` ( u ` n ) ) ` S ) )"


def gen_krstmd():
    p = P("krstmd", "Constant values updated at the names of ` dom M ` by the values of the templates ` ( M ` o ) ` (at the valuation ` ( _om X. { (/) } ) ` ) are constant values.")
    c = Ctx(p, KRSTMD_H)
    tD = c.get("T e. %s" % D3)
    co = Ctx(p, (c.t, "o e. _om"))
    ci = Ctx(p, (co.t, "o e. dom M"))
    mk = rsp_at(p, ci, "k", "o", "dom M", lambda o: "( M ` %s ) e. KEx" % o, ci.get(TM), ci.get("o e. dom M"))
    cs = Ctx(p, (ci.t, "s e. %s" % D1))
    lw = cs.st("syl2anc", [up(p, mk, "( M ` o ) e. KEx", [ci.H, cs.H]),
                           cs.st("3jca", [cs.get("s e. %s" % D1), cs.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), cs.get("T e. %s" % D3)],
                                 "( s e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)),
                           p.st("kilw", [], "( ( ( M ` o ) e. KEx /\\ ( s e. %s /\\ %s e. %s /\\ T e. %s ) ) -> %s e. LW )" % (D1, R0, D2, D3, KIv("( M ` o )", "s", R0, "T")))],
                  "%s e. LW" % KIv("( M ` o )", "s", R0, "T"))
    fm = p.st("fmptd", [lw, p.st("eqid", [], "%s = %s" % (FSo("o"), FSo("o")))], "( %s -> %s : %s --> LW )" % (ci.H, FSo("o"), D1))
    em = p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D1, FSo("o"), LD, FSo("o"), D1))
    em2 = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D1), em], "( %s e. %s <-> %s : %s --> LW )" % (FSo("o"), LD, FSo("o"), D1))
    i1 = ci.st("mpbird", [fm, ci.st("a1i", [em2], "( %s e. %s <-> %s : %s --> LW )" % (FSo("o"), LD, FSo("o"), D1))], "%s e. %s" % (FSo("o"), LD))
    cn = Ctx(p, (co.t, "-. o e. dom M"))
    tf = cn.st("syl", [cn.get("T e. %s" % D3), p.st("elmapi", [], "( T e. %s -> T : _om --> %s )" % (D3, LD))], "T : _om --> %s" % LD)
    i2 = cn.st("ffvelcdmd", [tf, cn.get("o e. _om")], "( T ` o ) e. %s" % LD)
    ic = p.st("ifclda", [i1, i2], "( %s -> %s e. %s )" % (co.H, IFo("o"), LD))
    ft = p.st("fmptd", [ic, p.st("eqid", [], "%s = %s" % (TT, TT))], "( %s -> %s : _om --> %s )" % (c.H, TT, LD))
    e3 = p.st("elmapg", [], "( ( %s e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> %s ) )" % (LD, TT, D3, TT, LD))
    e4 = p.st("mp2an", [p.st("ovex", [], "%s e. _V" % LD), p.st("omex", [], "_om e. _V"), e3], "( %s e. %s <-> %s : _om --> %s )" % (TT, D3, TT, LD))
    c.st("mpbird", [ft, c.st("a1i", [e4], "( %s e. %s <-> %s : _om --> %s )" % (TT, D3, TT, LD))], KRSTMD_C)
    p.done()


def krstap0(a, b):
    """the statement of krstap at N = (/)"""
    w = "<. 3o , <. %s , %s >. >." % (a, b)
    S3 = "<. 3o , <. %s , %s >. >." % (TR(a), TR(b))
    FULL = "( A. i e. (/) ( 1st ` ( %s KSp i ) ) = 3o /\\ ( 1st ` ( %s KSp (/) ) ) = 2o /\\ ( 1st ` ( 2nd ` ( %s KSp (/) ) ) ) e. dom M )" % (w, w, w)
    MI = ("( seqom ( ( i e. _om , y e. _V |-> ( ( KInst ` y ) ` <. ( 2nd ` ( 2nd ` ( %s KSp i ) ) ) , (/) >. ) ) , "
          "( ( KInsL ` ( M ` ( 1st ` ( 2nd ` ( %s KSp (/) ) ) ) ) ) ` ( 2nd ` ( 2nd ` ( %s KSp (/) ) ) ) ) ) ` (/) )") % (S3, w, w)
    return FULL, MI, S3


def gen_krstsem():
    NQ = "( (/) e. _om /\\ M e. %s )" % DQ

    def case(p, c, w, hs):
        t = tag_of(w)
        nq = c.st("jca", [c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), c.get("M e. %s" % DQ)], NQ)
        tm = c.st("syl2anc", [c.get(TM), c.get("T e. %s" % D3), p.st("krstmd", [], "( ( %s /\\ T e. %s ) -> %s )" % (TM, D3, KRSTMD_C))], KRSTMD_C)
        PHg = lambda x: "A. g e. %s %s = %s" % (D2, KIv(TR(x), "S", "g", "T"), KIv(x, "S", "g", TT))
        IHb = lambda x, v: "%s = %s" % (KIv(TR(x), "S", v, "T"), KIv(x, "S", v, TT))
        sS, tD, fD = c.get("S e. %s" % D1), c.get("T e. %s" % D3), c.get("f e. %s" % D2)
        ttD = tm
        V3 = lambda tt: "( S e. %s /\\ f e. %s /\\ %s e. %s )" % (D1, D2, tt, D3)
        v3t = c.st("3jca", [sS, fD, tD], V3("T"))
        v3u = c.st("3jca", [sS, fD, ttD], V3(TT))
        LHS, RHS = KIv(TR(w), "S", "f", "T"), KIv(w, "S", "f", TT)

        def ki_eq(lab, X):
            """from ( c.H -> TR(w) = X ) to ( c.H -> LHS = KI ( X ) at T )"""
            return c.st("fveq1d", [c.st("fveq2d", [lab], "( KI ` %s ) = ( KI ` %s )" % (TR(w), X))], "%s = %s" % (LHS, KIv(X, "S", "f", "T")))

        if t in ("(/)", "1o"):
            lem, R = ("kibt", "( f ` i )") if t == "(/)" else ("kist", "( LSort ` ( ( KEv ` l ) ` S ) )")
            e0 = c.st("syl", [nq, p.st("krst%sp" % ("b" if t == "(/)" else "s"), hs, "( %s -> %s = %s )" % (NQ, TR(w), w))], "%s = %s" % (TR(w), w))
            l1 = ki_eq(e0, w)
            l2 = c.st("syl", [v3t, p.st(lem, hs, "( %s -> %s = %s )" % (V3("T"), KIv(w, "S", "f", "T"), R))], "%s = %s" % (KIv(w, "S", "f", "T"), R))
            l3 = c.st("syl", [v3u, p.st(lem, hs, "( %s -> %s = %s )" % (V3(TT), RHS, R))], "%s = %s" % (RHS, R))
            e = c.st("eqtr4d", [c.st("eqtrd", [l1, l2], "%s = %s" % (LHS, R)), l3], "%s = %s" % (LHS, RHS))
            return e
        if t == "2o":
            CND = "( c e. dom M /\\ (/) = (/) )"
            IL = "( ( KInsL ` ( M ` c ) ) ` u )"
            IFR = "if ( %s , %s , %s )" % (CND, IL, w)
            kr = c.st("syl", [nq, p.st("krstcp", hs, "( %s -> %s = %s )" % (NQ, TR(w), IFR))], "%s = %s" % (TR(w), IFR))
            cT = lambda tt: "( ( %s ` c ) ` %s )" % (tt, LVn)
            k2 = c.st("syl", [v3u, p.st("kict", hs, "( %s -> %s = %s )" % (V3(TT), RHS, cT(TT)))], "%s = %s" % (RHS, cT(TT)))
            co_ = c.get("c e. _om")
            TTc = c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (TT, TT)),
                                    p.st("!cong", [], "( o = c -> %s = %s )" % (IFo("o"), IFo("c"))), co_,
                                    c.st("a1i", [p.st("ifex", [p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % FSo("c")), p.st("fvex", [], "( T ` c ) e. _V")], "%s e. _V" % IFo("c"))], "%s e. _V" % IFo("c"))],
                          "( %s ` c ) = %s" % (TT, IFo("c")))
            # the constant is restored
            c3 = Ctx(p, (c.t, "c e. dom M"))
            ch3 = [c.H, c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            cdm = c3.get("c e. dom M")
            cnd = c3.st("jca", [cdm, c3.st("a1i", [p.st("eqid", [], "(/) = (/)")], "(/) = (/)")], CND)
            e1 = c3.st("eqtrd", [L3(kr, "%s = %s" % (TR(w), IFR)), c3.st("iftrued", [cnd], "%s = %s" % (IFR, IL))], "%s = %s" % (TR(w), IL))
            g1 = c3.st("fveq1d", [c3.st("fveq2d", [e1], "( KI ` %s ) = ( KI ` %s )" % (TR(w), IL))], "%s = %s" % (LHS, KIv(IL, "S", "f", "T")))
            mk = rsp_at(p, c3, "k", "c", "dom M", lambda o: "( M ` %s ) e. KEx" % o, c3.get(TM), cdm)
            mc = rsp_at(p, c3, "k", "c", "dom M", lambda o: "( ( KCl ` ( M ` %s ) ) ` (/) ) = 1o" % o, c3.get(TC), cdm)
            uO = c3.get("u e. %s" % OMM)
            KIL = KIv("( M ` c )", LVj, "f", "T")
            g2 = c3.st("syl3anc", [mk, uO, L3(v3t, V3("T")),
                                   p.st("kiinsl", [], "( ( ( M ` c ) e. KEx /\\ u e. %s /\\ %s ) -> %s = %s )" % (OMM, V3("T"), KIv(IL, "S", "f", "T"), KIL))], "%s = %s" % (KIv(IL, "S", "f", "T"), KIL))
            lvD = c3.st("syl2anc", [c3.get("S e. %s" % D1), uO, p.st("kusucl", [], "( ( S e. %s /\\ u e. %s ) -> %s e. %s )" % (D1, OMM, LVj, D1))], "%s e. %s" % (LVj, D1))
            r0 = c3.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
            KCL = "( ( ( ( M ` c ) e. KEx /\\ %s e. %s /\\ T e. %s ) /\\ ( (/) e. _om /\\ f e. %s /\\ %s e. %s ) /\\ ( ( ( KCl ` ( M ` c ) ) ` (/) ) = 1o /\\ A. o e. (/) ( f ` o ) = ( %s ` o ) ) ) -> %s = %s )" % (
                LVj, D1, D3, D2, R0, D2, R0, KIL, KIv("( M ` c )", LVj, R0, "T"))
            g3 = c3.st("syl3anc", [c3.st("3jca", [mk, lvD, c3.get("T e. %s" % D3)], "( ( M ` c ) e. KEx /\\ %s e. %s /\\ T e. %s )" % (LVj, D1, D3)),
                                   c3.st("3jca", [c3.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), c3.get("f e. %s" % D2), r0], "( (/) e. _om /\\ f e. %s /\\ %s e. %s )" % (D2, R0, D2)),
                                   c3.st("jca", [mc, c3.st("a1i", [p.st("ral0", [], "A. o e. (/) ( f ` o ) = ( %s ` o )" % R0)], "A. o e. (/) ( f ` o ) = ( %s ` o )" % R0)],
                                         "( ( ( KCl ` ( M ` c ) ) ` (/) ) = 1o /\\ A. o e. (/) ( f ` o ) = ( %s ` o ) )" % R0),
                                   p.st("kiclo", [], KCL)], "%s = %s" % (KIL, KIv("( M ` c )", LVj, R0, "T")))
            # the right side: the updated value at c
            ttc = c3.st("eqtrd", [L3(TTc, "( %s ` c ) = %s" % (TT, IFo("c"))), c3.st("iftrued", [cdm], "%s = %s" % (IFo("c"), FSo("c")))], "( %s ` c ) = %s" % (TT, FSo("c")))
            lvjn = p.st("cbvmptv", [p.st("!cong", [], "( n = j -> ( ( KEv ` ( u ` n ) ) ` S ) = ( ( KEv ` ( u ` j ) ) ` S ) )")], "%s = %s" % (LVn, LVj))
            h1 = c3.st("fveq12d", [ttc, c3.st("a1i", [lvjn], "%s = %s" % (LVn, LVj))], "%s = ( %s ` %s )" % (cT(TT), FSo("c"), LVj))
            h2 = c3.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (FSo("c"), FSo("c"))),
                                   p.st("!cong", [], "( s = %s -> %s = %s )" % (LVj, KIv("( M ` c )", "s", R0, "T"), KIv("( M ` c )", LVj, R0, "T"))), lvD,
                                   c3.st("a1i", [p.st("fvex", [], "%s e. _V" % KIv("( M ` c )", LVj, R0, "T"))], "%s e. _V" % KIv("( M ` c )", LVj, R0, "T"))],
                         "( %s ` %s ) = %s" % (FSo("c"), LVj, KIv("( M ` c )", LVj, R0, "T")))
            rr = c3.st("eqtrd", [L3(k2, "%s = %s" % (RHS, cT(TT))), c3.st("eqtrd", [h1, h2], "%s = %s" % (cT(TT), KIv("( M ` c )", LVj, R0, "T")))], "%s = %s" % (RHS, KIv("( M ` c )", LVj, R0, "T")))
            e3 = c3.st("eqtr4d", [c3.st("3eqtrd", [g1, g2, g3], "%s = %s" % (LHS, KIv("( M ` c )", LVj, R0, "T"))), rr], "%s = %s" % (LHS, RHS))
            # the constant is kept
            c4 = Ctx(p, (c.t, "-. c e. dom M"))
            ch4 = [c.H, c4.H]
            L4 = lambda lab, st: up(p, lab, st, ch4)
            ncnd = c4.st("intnanrd", [c4.get("-. c e. dom M")], "-. %s" % CND)
            f1 = c4.st("eqtrd", [L4(kr, "%s = %s" % (TR(w), IFR)), c4.st("iffalsed", [ncnd], "%s = %s" % (IFR, w))], "%s = %s" % (TR(w), w))
            f2 = c4.st("fveq1d", [c4.st("fveq2d", [f1], "( KI ` %s ) = ( KI ` %s )" % (TR(w), w))], "%s = %s" % (LHS, KIv(w, "S", "f", "T")))
            f3 = c4.st("syl", [L4(v3t, V3("T")), p.st("kict", hs, "( %s -> %s = %s )" % (V3("T"), KIv(w, "S", "f", "T"), cT("T")))], "%s = %s" % (KIv(w, "S", "f", "T"), cT("T")))
            ttn = c4.st("eqtrd", [L4(TTc, "( %s ` c ) = %s" % (TT, IFo("c"))), c4.st("iffalsed", [c4.get("-. c e. dom M")], "%s = ( T ` c )" % IFo("c"))], "( %s ` c ) = ( T ` c )" % TT)
            f4 = c4.st("fveq1d", [ttn], "%s = %s" % (cT(TT), cT("T")))
            f5 = c4.st("eqtr4d", [c4.st("eqtrd", [f2, f3], "%s = %s" % (LHS, cT("T"))), c4.st("eqtrd", [L4(k2, "%s = %s" % (RHS, cT(TT))), f4], "%s = %s" % (RHS, cT("T")))], "%s = %s" % (LHS, RHS))
            e = p.st("pm2.61dan", [e3, f5], "( %s -> %s = %s )" % (c.H, LHS, RHS))
            return e
        # binary nodes
        S3 = "<. %s , <. %s , %s >. >." % (t, TR("a"), TR("b"))
        if t == "3o":
            FULL, MI, S3b = krstap0("a", "b")
            assert S3b == S3
            IFR = "if ( %s , %s , %s )" % (FULL, MI, S3)
            kr = c.st("syl", [nq, p.st("krstap", hs, "( %s -> %s = %s )" % (NQ, TR(w), IFR))], "%s = %s" % (TR(w), IFR))
            sp = p.st("eqtri", [p.st("fveq2i", [p.st("ksp0", [p.st("opex", [], "%s e. _V" % w)], "( %s KSp (/) ) = %s" % (w, w))], "( 1st ` ( %s KSp (/) ) ) = ( 1st ` %s )" % (w, w)),
                                p.st("op1st", [texl(p, "3o"), p.st("opex", [], "<. a , b >. e. _V")], "( 1st ` %s ) = 3o" % w)], "( 1st ` ( %s KSp (/) ) ) = 3o" % w)
            n2 = p.st("neii", [p.st("eqnetri", [sp, tag_ne(p, "3o", "2o")], "( 1st ` ( %s KSp (/) ) ) =/= 2o" % w)], "-. ( 1st ` ( %s KSp (/) ) ) = 2o" % w)
            nf = p.st("mto", [n2, p.st("simp2", [], "( %s -> ( 1st ` ( %s KSp (/) ) ) = 2o )" % (FULL, w))], "-. %s" % FULL)
            e0 = c.st("eqtrd", [kr, c.st("a1i", [p.st("ax-mp", [nf, p.st("iffalse", [], "( -. %s -> %s = %s )" % (FULL, IFR, S3))], "%s = %s" % (IFR, S3))], "%s = %s" % (IFR, S3))], "%s = %s" % (TR(w), S3))
        else:
            e0 = c.st("syl", [nq, p.st("krst%sp" % ("l" if t == "4o" else "f"), hs, "( %s -> %s = %s )" % (NQ, TR(w), S3))], "%s = %s" % (TR(w), S3))
        l1 = ki_eq(e0, S3)
        ha = rsp_at(p, c, "g", "f", D2, lambda v: IHb("a", v), c.get(PHg("a")), fD)
        vTa, vTb = p.st("fvex", [], "%s e. _V" % TR("a")), p.st("fvex", [], "%s e. _V" % TR("b"))
        va, vb = vexl(p, "a"), vexl(p, "b")
        if t == "3o":
            hb = rsp_at(p, c, "g", "f", D2, lambda v: IHb("b", v), c.get(PHg("b")), fD)
            R = lambda x, y, tt: "( %s \" { %s } )" % (KIv(x, "S", "f", tt), KIv(y, "S", "f", tt))
            a1 = c.st("syl", [v3t, p.st("kiat", [vTa, vTb], "( %s -> %s = %s )" % (V3("T"), KIv(S3, "S", "f", "T"), R(TR("a"), TR("b"), "T")))], "%s = %s" % (KIv(S3, "S", "f", "T"), R(TR("a"), TR("b"), "T")))
            a2 = c.st("imaeq12d", [ha, c.st("sneqd", [hb], "{ %s } = { %s }" % (KIv(TR("b"), "S", "f", "T"), KIv("b", "S", "f", TT)))], "%s = %s" % (R(TR("a"), TR("b"), "T"), R("a", "b", TT)))
            a3 = c.st("syl", [v3u, p.st("kiat", [va, vb], "( %s -> %s = %s )" % (V3(TT), RHS, R("a", "b", TT)))], "%s = %s" % (RHS, R("a", "b", TT)))
            e = c.st("eqtr4d", [c.st("3eqtrd", [l1, a1, a2], "%s = %s" % (LHS, R("a", "b", TT))), a3], "%s = %s" % (LHS, RHS))
            return e
        B = "LamL" if t == "4o" else "PiL"
        lem = "kilt" if t == "4o" else "kift"
        DT = "( %s i^i LW )" % KIv(TR("a"), "S", "f", "T")
        DU = "( %s i^i LW )" % KIv("a", "S", "f", TT)
        BD_ = lambda x, tt: KIv(x, "S", "( f KCons y )", tt)
        cy = Ctx(p, (c.t, "y e. %s" % DT))
        y2 = cy.st("elin2d", [cy.get("y e. %s" % DT)], "y e. LW")
        fk = cy.st("syl2anc", [cy.get("f e. %s" % D2), y2, p.st("kconscl", [], "( ( f e. %s /\\ y e. LW ) -> ( f KCons y ) e. %s )" % (D2, D2))], "( f KCons y ) e. %s" % D2)
        hb = rsp_at(p, cy, "g", "( f KCons y )", D2, lambda v: IHb("b", v), up(p, c.get(PHg("b")), PHg("b"), [c.H, cy.H]), fk)
        LT = "%s y e. %s %s" % (B, DT, BD_(TR("b"), "T"))
        LTU = "%s y e. %s %s" % (B, DT, BD_("b", TT))
        LU = "%s y e. %s %s" % (B, DU, BD_("b", TT))
        m1 = p.st("lameq2dva" if t == "4o" else "pileq2dva", [hb], "( %s -> %s = %s )" % (c.H, LT, LTU))
        m2 = c.st("lameq12d" if t == "4o" else "pileq12d", [c.st("ineq1d", [ha], "%s = %s" % (DT, DU)), c.st("eqidd", [], "%s = %s" % (BD_("b", TT), BD_("b", TT)))], "%s = %s" % (LTU, LU))
        a1 = c.st("syl", [v3t, p.st(lem, [vTa, vTb], "( %s -> %s = %s )" % (V3("T"), KIv(S3, "S", "f", "T"), LT))], "%s = %s" % (KIv(S3, "S", "f", "T"), LT))
        a3 = c.st("syl", [v3u, p.st(lem, [va, vb], "( %s -> %s = %s )" % (V3(TT), RHS, LU))], "%s = %s" % (RHS, LU))
        e = c.st("eqtr4d", [c.st("3eqtrd", [l1, c.st("eqtrd", [a1, m1], "%s = %s" % (KIv(S3, "S", "f", "T"), LTU)), m2], "%s = %s" % (LHS, LU)), a3], "%s = %s" % (LHS, RHS))
        return e

    p = P("krstsem", "With no parameters, the value of a restored expression at constant values ` T ` is the value of the expression at ` T ` updated at the names of ` dom M ` by their closed templates' values.")
    BODY = lambda w, vals: "%s = %s" % (KIv(TR(w), "S", vals["f"], "T"), KIv(w, "S", vals["f"], TT))
    ind = Ind(p, tstr(KA), [("f", D2)], BODY, ren={"f": "g"})
    out = {}
    for key, w, vs, srt in (("bv", "<. (/) , i >.", ["i"], "i e. _om"), ("so", "<. 1o , l >.", ["l"], "l e. %s" % LV),
                            ("co", "<. 2o , <. c , u >. >.", ["c", "u"], ("c e. _om", "u e. %s" % OMM))):
        c = Ctx(p, ((KA, srt), "f e. %s" % D2))
        out[key] = ind.close_leaf("( %s /\\ %s )" % (tstr(KA), tstr(srt)), case(p, c, w, [vexl(p, v) for v in vs]), w)
    c = Ctx(p, ((KA, (("a e. KEx", ind.PH("a", True)), ("b e. KEx", ind.PH("b", True)))), "f e. %s" % D2))
    labs = {op: case(p, c, node(op, "a", "b"), [vexl(p, "a"), vexl(p, "b")]) for op in ("app", "lam", "pi")}
    r = ind.run(out["bv"], out["so"], out["co"], ind.finish_bin(labs))
    c = Ctx(p, KRSTSEM_H)
    al = c.st("syl2anc", [c.get(tstr(KA)), c.get("A e. KEx"), r], PH("A"))
    rsp_at(p, c, "f", "R", D2, lambda v: "%s = %s" % (KIv(TR("A"), "S", v, "T"), KIv("A", "S", v, TT)), al, c.get("R e. %s" % D2))
    p.done()


if __name__ == "__main__":
    gen_krstmd()
    gen_krstsem()
    open("k71b.msrc", "w").write("\n".join(kh.L) + "\n")
