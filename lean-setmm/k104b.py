#!/usr/bin/env python3
"""v3 (k104, second part): the semantics of the restoration with one
parameter.  With ` N = 1o ` , ` KRst ` replaces an application ` c x ` of a
template name ` c ` (` c e. dom M ` ) by the template at the head's levels
instantiated at ` x ` .  When ` KPo ` (k104a) says that every such
occurrence is applied to the parameter's bound variable at its depth ` d `
with the levels ` L ` , and the valuation ` f ` 's shift by ` d ` is reached
through the parameter's binder of ` X ` (at the levels ` L ` ), the restored
expression's value at the constant values ` T ` is the expression's value
at ` T ` updated at the names of ` dom M ` by the curried templates
(krstsem1; ` KCu ` over the first binder of ` X ` , applied by ` kcuapp ` ;
the template, closed below ` 1o ` , sees only the parameter's value,
` kiclo ` ).  krstmd1: the updated constant values are constant values.
With two or more parameters ` df-krst ` needs the simultaneous
substitution (DESIGN4d.md).  Writes k104b.msrc."""
import kh
from kh import P
from kind import Ctx, Ind, tstr, node
from k13b import D1, D2, D3, FD, OMM, LV, KPS, vexl, up, eq_sub, tag_of
from k13c import rsp_at
from k24a import KXT
from k16d import kcuapp_inst, CUl
from k61c import texl
from k71b import DQ, R0, KIv, TM, LD
from k104a import DQ3
del kh.L[:]

KQ1 = "<. 1o , M >."
TR1 = lambda x: "( ( KRst ` %s ) ` %s )" % (x, KQ1)
FCo = lambda o, s: "( h e. %s |-> %s )" % (D2, KIv("( M ` %s )" % o, s, "h", "T"))
CU = lambda o, s: "( ( KCu ` X ) ` <. 1o , <. %s , <. %s , <. %s , T >. >. >. >. )" % (FCo(o, s), s, R0)
FSo1 = lambda o: "( s e. %s |-> %s )" % (D1, CU(o, "s"))
IFo1 = lambda o: "if ( %s e. dom M , %s , ( T ` %s ) )" % (o, FSo1(o), o)
TT1 = "( o e. _om |-> %s )" % IFo1("o")
TC1 = "A. k e. dom M ( ( KCl ` ( M ` k ) ) ` 1o ) = 1o"
LVL = "( j e. _om |-> ( ( KEv ` ( L ` j ) ) ` S ) )"
LVn = "( n e. _om |-> ( ( KEv ` ( L ` n ) ) ` S ) )"
QL = "<. dom M , L >."
KPq = lambda d: "<. %s , <. 1o , %s >. >." % (d, QL)
KPO = lambda x, d: "( ( KPo ` %s ) ` %s )" % (x, KPq(d))
SHF = lambda f, d: "( v e. _om |-> ( %s ` ( %s +o v ) ) )" % (f, d)
XT1 = KXT("X", "1o", LVL, R0, "T")
TYP = lambda f, d: "%s e. %s" % (SHF(f, d), XT1)
KPX = KPS("X", "1o")
KRSTMD1_H = ((TM, "T e. %s" % D3), ("X e. KEx", KPX))
KRSTMD1_C = "%s e. %s" % (TT1, D3)
KA1 = (("M e. %s" % DQ, TM, TC1), ("T e. %s" % D3, "S e. %s" % D1), ("X e. KEx", KPX, "L e. %s" % OMM))
KRSTSEM1_H = (KA1, ("A e. KEx", "D e. _om", "R e. %s" % D2))
KRSTSEM1_C = "( ( %s = 1o /\\ %s ) -> %s = %s )" % (KPO("A", "D"), TYP("R", "D"), KIv(TR1("A"), "S", "R", "T"), KIv("A", "S", "R", TT1))


def cu_lw(p, c, o, mk, s, sl):
    """( c.H -> CU ( o , s ) e. LW ) from mk : ( c.H -> ( M ` o ) e. KEx ) and sl : ( c.H -> s e. D1 ) , with T e. D3 , X e. KEx , KPX in c"""
    tD, xK, kpx = c.get("T e. %s" % D3), c.get("X e. KEx"), c.get(KPX)
    ch = Ctx(p, (c.t, "h e. %s" % D2))
    L = lambda lab, st: up(p, lab, st, [c.H, ch.H])
    lw = ch.st("syl2anc", [L(mk, "( M ` %s ) e. KEx" % o), ch.st("3jca", [L(sl, "%s e. %s" % (s, D1)), ch.get("h e. %s" % D2), L(tD, "T e. %s" % D3)], "( %s e. %s /\\ h e. %s /\\ T e. %s )" % (s, D1, D2, D3)),
                           p.st("kilw", [], "( ( ( M ` %s ) e. KEx /\\ ( %s e. %s /\\ h e. %s /\\ T e. %s ) ) -> %s e. LW )" % (o, s, D1, D2, D3, KIv("( M ` %s )" % o, s, "h", "T")))],
                   "%s e. LW" % KIv("( M ` %s )" % o, s, "h", "T"))
    fm = p.st("fmptd", [lw, p.st("eqid", [], "%s = %s" % (FCo(o, s), FCo(o, s)))], "( %s -> %s : %s --> LW )" % (c.H, FCo(o, s), D2))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                        p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FCo(o, s), FD, FCo(o, s), D2))], "( %s e. %s <-> %s : %s --> LW )" % (FCo(o, s), FD, FCo(o, s), D2))
    fD = c.st("mpbird", [fm, c.st("a1i", [em], "( %s e. %s <-> %s : %s --> LW )" % (FCo(o, s), FD, FCo(o, s), D2))], "%s e. %s" % (FCo(o, s), FD))
    KCB = lambda e, r: "( %s -> ( ( KCu ` %s ) ` <. 1o , <. %s , <. %s , <. %s , T >. >. >. >. ) e. LW )" % (KPS(e, "1o"), e, FCo(o, s), s, r)
    k = p.st("kculw", [], "( 1o e. _om -> ( ( ( %s e. %s /\\ T e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (s, D1, D3, FCo(o, s), FD, D2, KCB("e", "r")))
    one = c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
    k1 = c.st("sylc", [one, c.st("jca", [c.st("jca", [sl, tD], "( %s e. %s /\\ T e. %s )" % (s, D1, D3)), fD], "( ( %s e. %s /\\ T e. %s ) /\\ %s e. %s )" % (s, D1, D3, FCo(o, s), FD)), k],
              "A. e e. KEx A. r e. %s %s" % (D2, KCB("e", "r")))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    k2 = c.st("sylc", [c.st("jca", [xK, r0], "( X e. KEx /\\ %s e. %s )" % (R0, D2)), k1,
                       p.st("rspc2v", [p.st("!cong", [], "( e = X -> ( %s <-> %s ) )" % (KCB("e", "r"), KCB("X", "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R0, KCB("X", "r"), KCB("X", R0)))],
                            "( ( X e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (R0, D2, D2, KCB("e", "r"), KCB("X", R0)))], KCB("X", R0))
    return c.st("mpd", [kpx, k2], "%s e. LW" % CU(o, s)), fD


def gen_krstmd1():
    p = P("krstmd1", "Constant values updated at the names of ` dom M ` by the templates curried over the first binder of ` X ` are constant values.")
    c = Ctx(p, KRSTMD1_H)
    co = Ctx(p, (c.t, "o e. _om"))
    ci = Ctx(p, (co.t, "o e. dom M"))
    mk = rsp_at(p, ci, "k", "o", "dom M", lambda o: "( M ` %s ) e. KEx" % o, ci.get(TM), ci.get("o e. dom M"))
    cs = Ctx(p, (ci.t, "s e. %s" % D1))
    lw = cu_lw(p, cs, "o", up(p, mk, "( M ` o ) e. KEx", [ci.H, cs.H]), "s", cs.get("s e. %s" % D1))[0]
    fm = p.st("fmptd", [lw, p.st("eqid", [], "%s = %s" % (FSo1("o"), FSo1("o")))], "( %s -> %s : %s --> LW )" % (ci.H, FSo1("o"), D1))
    em = p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D1, FSo1("o"), LD, FSo1("o"), D1))
    em2 = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D1), em], "( %s e. %s <-> %s : %s --> LW )" % (FSo1("o"), LD, FSo1("o"), D1))
    i1 = ci.st("mpbird", [fm, ci.st("a1i", [em2], "( %s e. %s <-> %s : %s --> LW )" % (FSo1("o"), LD, FSo1("o"), D1))], "%s e. %s" % (FSo1("o"), LD))
    cn = Ctx(p, (co.t, "-. o e. dom M"))
    tf = cn.st("syl", [cn.get("T e. %s" % D3), p.st("elmapi", [], "( T e. %s -> T : _om --> %s )" % (D3, LD))], "T : _om --> %s" % LD)
    i2 = cn.st("ffvelcdmd", [tf, cn.get("o e. _om")], "( T ` o ) e. %s" % LD)
    ic = p.st("ifclda", [i1, i2], "( %s -> %s e. %s )" % (co.H, IFo1("o"), LD))
    ft = p.st("fmptd", [ic, p.st("eqid", [], "%s = %s" % (TT1, TT1))], "( %s -> %s : _om --> %s )" % (c.H, TT1, LD))
    e3 = p.st("elmapg", [], "( ( %s e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> %s ) )" % (LD, TT1, D3, TT1, LD))
    e4 = p.st("mp2an", [p.st("ovex", [], "%s e. _V" % LD), p.st("omex", [], "_om e. _V"), e3], "( %s e. %s <-> %s : _om --> %s )" % (TT1, D3, TT1, LD))
    c.st("mpbird", [ft, c.st("a1i", [e4], "( %s e. %s <-> %s : _om --> %s )" % (TT1, D3, TT1, LD))], KRSTMD1_C)
    p.done()


FCA = "( h e. %s |-> %s )" % (D2, KIv("A", "S", "h", "T"))
KFCOFD_H = ("A e. KEx", "S e. %s" % D1, "T e. %s" % D3)
KFCOFD_C = "%s e. %s" % (FCA, FD)


def gen_kfcofd():
    p = P("kfcofd", "The values of an expression at the valuations, as a function of the valuation, are a function from valuations to ` LW ` .")
    c = Ctx(p, KFCOFD_H)
    ch = Ctx(p, (c.t, "h e. %s" % D2))
    lw = ch.st("syl2anc", [ch.get("A e. KEx"), ch.st("3jca", [ch.get("S e. %s" % D1), ch.get("h e. %s" % D2), ch.get("T e. %s" % D3)], "( S e. %s /\\ h e. %s /\\ T e. %s )" % (D1, D2, D3)),
                           p.st("kilw", [], "( ( A e. KEx /\\ ( S e. %s /\\ h e. %s /\\ T e. %s ) ) -> %s e. LW )" % (D1, D2, D3, KIv("A", "S", "h", "T")))], "%s e. LW" % KIv("A", "S", "h", "T"))
    fm = p.st("fmptd", [lw, p.st("eqid", [], "%s = %s" % (FCA, FCA))], "( %s -> %s : %s --> LW )" % (c.H, FCA, D2))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                        p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FCA, FD, FCA, D2))], "( %s e. %s <-> %s : %s --> LW )" % (FCA, FD, FCA, D2))
    c.st("mpbird", [fm, c.st("a1i", [em], "( %s e. %s <-> %s : %s --> LW )" % (FCA, FD, FCA, D2))], KFCOFD_C)
    p.done()


KSHFC_H = ("F e. %s" % D2, "Y e. LW", "D e. _om")
KSHFC_C = "%s = %s" % (SHF("( F KCons Y )", "suc D"), SHF("F", "D"))


def gen_kshfcons():
    p = P("kshfcons", "A valuation extended by one value, shifted by one more, is the valuation's shift.")
    c = Ctx(p, KSHFC_H)
    cw = Ctx(p, (c.t, "v e. _om"))
    g = cw.get
    wO, dw = g("v e. _om"), g("D e. _om")
    GY = "( F KCons Y )"
    sdw = cw.st("syl", [dw, p.st("peano2", [], "( D e. _om -> suc D e. _om )")], "suc D e. _om")
    s1 = cw.st("syl2anc", [sdw, wO, p.st("nnacom", [], "( ( suc D e. _om /\\ v e. _om ) -> ( suc D +o v ) = ( v +o suc D ) )")], "( suc D +o v ) = ( v +o suc D )")
    s2 = cw.st("syl2anc", [wO, dw, p.st("nnasuc", [], "( ( v e. _om /\\ D e. _om ) -> ( v +o suc D ) = suc ( v +o D ) )")], "( v +o suc D ) = suc ( v +o D )")
    s3 = cw.st("suceqd", [cw.st("syl2anc", [wO, dw, p.st("nnacom", [], "( ( v e. _om /\\ D e. _om ) -> ( v +o D ) = ( D +o v ) )")], "( v +o D ) = ( D +o v )")], "suc ( v +o D ) = suc ( D +o v )")
    sw = cw.st("3eqtrd", [s1, s2, s3], "( suc D +o v ) = suc ( D +o v )")
    dwO = cw.st("syl2anc", [dw, wO, p.st("nnacl", [], "( ( D e. _om /\\ v e. _om ) -> ( D +o v ) e. _om )")], "( D +o v ) e. _om")
    kv = cw.st("syl3anc", [g("F e. %s" % D2), g("Y e. LW"), dwO, p.st("kconsvs", [], "( ( F e. %s /\\ Y e. LW /\\ ( D +o v ) e. _om ) -> ( %s ` suc ( D +o v ) ) = ( F ` ( D +o v ) ) )" % (D2, GY))],
               "( %s ` suc ( D +o v ) ) = ( F ` ( D +o v ) )" % GY)
    pw = cw.st("eqtrd", [cw.st("fveq2d", [sw], "( %s ` ( suc D +o v ) ) = ( %s ` suc ( D +o v ) )" % (GY, GY)), kv], "( %s ` ( suc D +o v ) ) = ( F ` ( D +o v ) )" % GY)
    p.st("mpteq2dva", [pw], "( %s -> %s )" % (c.H, KSHFC_C))
    p.done()


NQ1 = "( 1o e. _om /\\ M e. %s )" % DQ
QLD = "%s e. %s" % (QL, DQ3)
AW1 = lambda v, q: "( KAw ` <. %s , <. 1o , %s >. >. )" % (v, q)
V3 = lambda tt: "( S e. %s /\\ f e. %s /\\ %s e. %s )" % (D1, D2, tt, D3)
ANT = lambda w: "( %s = 1o /\\ %s )" % (KPO(w, "d"), TYP("f", "d"))
EQ = lambda w: "%s = %s" % (KIv(TR1(w), "S", "f", "T"), KIv(w, "S", "f", TT1))


def krstap1(a, b):
    """the statement pieces of krstap at N = 1o"""
    w = node("app", a, b)
    S3 = "<. 3o , <. %s , %s >. >." % (TR1(a), TR1(b))
    SPN = "( %s KSp 1o )" % w
    FULL = "( A. i e. 1o ( 1st ` ( %s KSp i ) ) = 3o /\\ ( 1st ` %s ) = 2o /\\ ( 1st ` ( 2nd ` %s ) ) e. dom M )" % (w, SPN, SPN)
    START = "( ( KInsL ` ( M ` ( 1st ` ( 2nd ` %s ) ) ) ) ` ( 2nd ` ( 2nd ` %s ) ) )" % (SPN, SPN)
    FF = "( i e. _om , y e. _V |-> ( ( KInst ` y ) ` <. ( 2nd ` ( 2nd ` ( %s KSp i ) ) ) , (/) >. ) )" % S3
    MI = "( seqom ( %s , %s ) ` 1o )" % (FF, START)
    return w, S3, SPN, FULL, START, FF, MI


def facts(p, c):
    """common facts in a context with KA1 , d e. _om , f e. D2"""
    g = c.get
    F = {}
    F["one"] = c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
    F["nq"] = c.st("jca", [F["one"], g("M e. %s" % DQ)], NQ1)
    F["tm"] = c.st("syl", [c.st("jca", [c.st("jca", [g(TM), g("T e. %s" % D3)], "( %s /\\ T e. %s )" % (TM, D3)), c.st("jca", [g("X e. KEx"), g(KPX)], "( X e. KEx /\\ %s )" % KPX)],
                                    tstr(KRSTMD1_H)), p.st("krstmd1", [], "( %s -> %s )" % (tstr(KRSTMD1_H), KRSTMD1_C))], KRSTMD1_C)
    F["v3t"] = c.st("3jca", [g("S e. %s" % D1), g("f e. %s" % D2), g("T e. %s" % D3)], V3("T"))
    F["v3u"] = c.st("3jca", [g("S e. %s" % D1), g("f e. %s" % D2), F["tm"]], V3(TT1))
    mV = c.st("elexd", [g("M e. %s" % DQ)], "M e. _V")
    dmv = c.st("syl", [mV, p.st("dmexg", [], "( M e. _V -> dom M e. _V )")], "dom M e. _V")
    lV = c.st("elexd", [g("L e. %s" % OMM)], "L e. _V")
    F["q1"] = c.st("syl2anc", [dmv, lV, p.st("op1stg", [], "( ( dom M e. _V /\\ L e. _V ) -> ( 1st ` %s ) = dom M )" % QL)], "( 1st ` %s ) = dom M" % QL)
    F["q2"] = c.st("syl2anc", [dmv, lV, p.st("op2ndg", [], "( ( dom M e. _V /\\ L e. _V ) -> ( 2nd ` %s ) = L )" % QL)], "( 2nd ` %s ) = L" % QL)
    mss = c.st("syl", [g("M e. %s" % DQ), p.st("elpwi", [], "( M e. %s -> M C_ ( _om X. LW ) )" % DQ)], "M C_ ( _om X. LW )")
    dss = c.st("sstrd", [c.st("syl", [mss, p.st("dmss", [], "( M C_ ( _om X. LW ) -> dom M C_ dom ( _om X. LW ) )")], "dom M C_ dom ( _om X. LW )"),
                         c.st("a1i", [p.st("dmxpss", [], "dom ( _om X. LW ) C_ _om")], "dom ( _om X. LW ) C_ _om")], "dom M C_ _om")
    epw = p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("elpw2g", [], "( _om e. _V -> ( dom M e. ~P _om <-> dom M C_ _om ) )")], "( dom M e. ~P _om <-> dom M C_ _om )")
    dpw = c.st("sylibr", [dss, epw], "dom M e. ~P _om")
    F["qd"] = c.st("syl2anc", [dpw, g("L e. %s" % OMM), p.st("opelxpi", [], "( ( dom M e. ~P _om /\\ L e. %s ) -> %s e. %s )" % (OMM, QL, DQ3))], QLD)
    F["kpq"] = c.st("3jca", [g("d e. _om"), F["one"], F["qd"]], "( d e. _om /\\ 1o e. _om /\\ %s )" % QLD)
    return F


def kpo_at(p, c, F, w, lab, hs, raw):
    """( c.H -> KPO ( w , d ) = X ) from the recursion equation lab ( raw : its right side at Q = QL ) , with ( 1st ` QL ) , ( 2nd ` QL ) simplified"""
    e0 = c.st("syl", [F["kpq"], p.st(lab, hs, "( ( d e. _om /\\ 1o e. _om /\\ %s ) -> %s = %s )" % (QLD, KPO(w, "d"), raw))], "%s = %s" % (KPO(w, "d"), raw))
    cur, out = raw, e0
    for key, a, b in (("q1", "( 1st ` %s )" % QL, "dom M"), ("q2", "( 2nd ` %s )" % QL, "L")):
        if a in cur:
            nxt = cur.replace(a, b)
            e = c.st("syl", [F[key], p.st("!cong", [], "( %s = %s -> %s = %s )" % (a, b, cur, nxt))], "%s = %s" % (cur, nxt))
            out = c.st("eqtrd", [out, e], "%s = %s" % (KPO(w, "d"), nxt))
            cur = nxt
    return out, cur


def if1(p, c, lab, X, A):
    """( c.H -> A ) from lab : ( c.H -> X = 1o ) with X = if ( A , 1o , (/) )"""
    assert X == "if ( %s , 1o , (/) )" % A
    cn = Ctx(p, (c.t, "-. %s" % A))
    e = cn.st("eqtr3d", [up(p, lab, "%s = 1o" % X, [c.H, cn.H]), cn.st("iffalsed", [cn.get("-. %s" % A)], "%s = (/)" % X)], "1o = (/)")
    ex = p.st("ex", [e], "( %s -> ( -. %s -> 1o = (/) ) )" % (c.H, A))
    n10 = c.st("a1i", [p.st("neii", [p.st("1n0", [], "1o =/= (/)")], "-. 1o = (/)")], "-. 1o = (/)")
    return c.st("mt3d", [n10, ex], A)


def leaf(p, c, w, hs):
    """( c.H -> ( ANT ( w ) -> EQ ( w ) ) ) for a leaf"""
    t = tag_of(w)
    F = facts(p, c)
    LHS, RHS = KIv(TR1(w), "S", "f", "T"), KIv(w, "S", "f", TT1)
    if t in ("(/)", "1o"):
        lem, R = ("kibt", "( f ` i )") if t == "(/)" else ("kist", "( LSort ` ( ( KEv ` l ) ` S ) )")
        e0 = c.st("syl", [F["nq"], p.st("krst%sp" % ("b" if t == "(/)" else "s"), hs, "( %s -> %s = %s )" % (NQ1, TR1(w), w))], "%s = %s" % (TR1(w), w))
        l1 = c.st("fveq1d", [c.st("fveq2d", [e0], "( KI ` %s ) = ( KI ` %s )" % (TR1(w), w))], "%s = %s" % (LHS, KIv(w, "S", "f", "T")))
        l2 = c.st("syl", [F["v3t"], p.st(lem, hs, "( %s -> %s = %s )" % (V3("T"), KIv(w, "S", "f", "T"), R))], "%s = %s" % (KIv(w, "S", "f", "T"), R))
        l3 = c.st("syl", [F["v3u"], p.st(lem, hs, "( %s -> %s = %s )" % (V3(TT1), RHS, R))], "%s = %s" % (RHS, R))
        e = c.st("eqtr4d", [c.st("eqtrd", [l1, l2], "%s = %s" % (LHS, R)), l3], EQ(w))
        return c.st("a1d", [e], "( %s -> %s )" % (ANT(w), EQ(w)))
    assert t == "2o"
    CND = "( c e. dom M /\\ 1o = (/) )"
    IL = "( ( KInsL ` ( M ` c ) ) ` u )"
    IFR = "if ( %s , %s , %s )" % (CND, IL, w)
    kr = c.st("syl", [F["nq"], p.st("krstcp", hs, "( %s -> %s = %s )" % (NQ1, TR1(w), IFR))], "%s = %s" % (TR1(w), IFR))
    n10 = p.st("neii", [p.st("1n0", [], "1o =/= (/)")], "-. 1o = (/)")
    ncnd = p.st("intnan", [n10], "-. %s" % CND)
    e0 = c.st("eqtrd", [kr, c.st("a1i", [p.st("ax-mp", [ncnd, p.st("iffalse", [], "( -. %s -> %s = %s )" % (CND, IFR, w))], "%s = %s" % (IFR, w))], "%s = %s" % (IFR, w))], "%s = %s" % (TR1(w), w))
    # a template name: KPo excludes it
    c3 = Ctx(p, (c.t, "c e. dom M"))
    KPC = "if ( c e. ( 1st ` %s ) , if ( ( 1o = (/) /\\ u = ( 2nd ` %s ) ) , 1o , (/) ) , 1o )" % (QL, QL)
    F3 = facts(p, c3)
    kp, KP = kpo_at(p, c3, F3, w, "kpoct", hs, KPC)
    IN = "if ( ( 1o = (/) /\\ u = L ) , 1o , (/) )"
    assert KP == "if ( c e. dom M , %s , 1o )" % IN
    k1 = c3.st("eqtrd", [kp, c3.st("iftrued", [c3.get("c e. dom M")], "%s = %s" % (KP, IN))], "%s = %s" % (KPO(w, "d"), IN))
    k2 = c3.st("eqtrd", [k1, c3.st("a1i", [p.st("ax-mp", [p.st("intnanr", [n10], "-. ( 1o = (/) /\\ u = L )"), p.st("iffalse", [], "( -. ( 1o = (/) /\\ u = L ) -> %s = (/) )" % IN)], "%s = (/)" % IN)], "%s = (/)" % IN)],
                 "%s = (/)" % KPO(w, "d"))
    ca = Ctx(p, (c3.t, (KPO(w, "d") + " = 1o", TYP("f", "d"))))
    contra = ca.st("eqtr3d", [ca.get(KPO(w, "d") + " = 1o"), up(p, k2, "%s = (/)" % KPO(w, "d"), [c3.H, ca.H])], "1o = (/)")
    r3 = ca.st("pm2.21dd", [contra, ca.st("a1i", [n10], "-. 1o = (/)")], EQ(w))
    r3 = p.st("ex", [r3], "( %s -> ( %s -> %s ) )" % (c3.H, ANT(w), EQ(w)))
    # another name: T is not updated there
    c4 = Ctx(p, (c.t, "-. c e. dom M"))
    F4 = facts(p, c4)
    L4 = lambda lab, st: up(p, lab, st, [c.H, c4.H])
    LVnc = "( n e. _om |-> ( ( KEv ` ( u ` n ) ) ` S ) )"
    cT = lambda tt: "( ( %s ` c ) ` %s )" % (tt, LVnc)
    f2 = c4.st("fveq1d", [c4.st("fveq2d", [L4(e0, "%s = %s" % (TR1(w), w))], "( KI ` %s ) = ( KI ` %s )" % (TR1(w), w))], "%s = %s" % (LHS, KIv(w, "S", "f", "T")))
    f3 = c4.st("syl", [F4["v3t"], p.st("kict", hs, "( %s -> %s = %s )" % (V3("T"), KIv(w, "S", "f", "T"), cT("T")))], "%s = %s" % (KIv(w, "S", "f", "T"), cT("T")))
    k2u = c4.st("syl", [F4["v3u"], p.st("kict", hs, "( %s -> %s = %s )" % (V3(TT1), RHS, cT(TT1)))], "%s = %s" % (RHS, cT(TT1)))
    TTc = c4.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (TT1, TT1)), p.st("!cong", [], "( o = c -> %s = %s )" % (IFo1("o"), IFo1("c"))), c4.get("c e. _om"),
                            c4.st("a1i", [p.st("ifex", [p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % FSo1("c")), p.st("fvex", [], "( T ` c ) e. _V")], "%s e. _V" % IFo1("c"))], "%s e. _V" % IFo1("c"))],
                  "( %s ` c ) = %s" % (TT1, IFo1("c")))
    ttn = c4.st("eqtrd", [TTc, c4.st("iffalsed", [c4.get("-. c e. dom M")], "%s = ( T ` c )" % IFo1("c"))], "( %s ` c ) = ( T ` c )" % TT1)
    f4 = c4.st("fveq1d", [ttn], "%s = %s" % (cT(TT1), cT("T")))
    f5 = c4.st("eqtr4d", [c4.st("eqtrd", [f2, f3], "%s = %s" % (LHS, cT("T"))), c4.st("eqtrd", [k2u, f4], "%s = %s" % (RHS, cT("T")))], EQ(w))
    r4 = c4.st("a1d", [f5], "( %s -> %s )" % (ANT(w), EQ(w)))
    return p.st("pm2.61dan", [r3, r4], "( %s -> ( %s -> %s ) )" % (c.H, ANT(w), EQ(w)))


def binary(p, c, ind, op):
    """( c.H -> ( ANT ( w ) -> EQ ( w ) ) ) for a node , c the binary leaf context"""
    g = c.get
    F = facts(p, c)
    hs = [vexl(p, "a"), vexl(p, "b")]
    w = node(op, "a", "b")
    LHS, RHS = KIv(TR1(w), "S", "f", "T"), KIv(w, "S", "f", TT1)
    ca = Ctx(p, (c.t, (KPO(w, "d") + " = 1o", TYP("f", "d"))))
    La = lambda lab, st: up(p, lab, st, [c.H, ca.H])
    typ = ca.get(TYP("f", "d"))
    kp1 = ca.get(KPO(w, "d") + " = 1o")
    dO, fD = ca.get("d e. _om"), ca.get("f e. %s" % D2)
    if op == "app":
        w_, S3, SPN, FULL, START, FF, MI = krstap1("a", "b")
        IFR = "if ( %s , %s , %s )" % (FULL, MI, S3)
        kr = c.st("syl", [F["nq"], p.st("krstap", hs, "( %s -> %s = %s )" % (NQ1, TR1(w), IFR))], "%s = %s" % (TR1(w), IFR))
        ARGS0 = "( A. i e. 1o ( %s KAg i ) = <. (/) , ( d +o i ) >. /\\ ( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` %s ) )" % (w, SPN, QL)
        FULL0 = FULL.replace("dom M", "( 1st ` %s )" % QL)
        BOTH = "if ( ( %s = 1o /\\ %s = 1o ) , 1o , (/) )" % (KPO("a", "d"), KPO("b", "d"))
        RAW = "if ( %s , if ( %s , 1o , (/) ) , %s )" % (FULL0, ARGS0, BOTH)
        kp, KP = kpo_at(p, c, F, w, "kpoat", hs, RAW)
        ARGS = ARGS0.replace("( 2nd ` %s )" % QL, "L")
        assert KP == "if ( %s , if ( %s , 1o , (/) ) , %s )" % (FULL, ARGS, BOTH), KP[:200]
        # the matching spine
        cf = Ctx(p, (ca.t, FULL))
        Lf = lambda lab, st: up(p, lab, st, [ca.H, cf.H])
        ful = cf.get(FULL)
        kpf = cf.st("eqtrd", [Lf(La(kp, "%s = %s" % (KPO(w, "d"), KP)), "%s = %s" % (KPO(w, "d"), KP)), cf.st("iftrued", [ful], "%s = if ( %s , 1o , (/) )" % (KP, ARGS))],
                    "%s = if ( %s , 1o , (/) )" % (KPO(w, "d"), ARGS))
        args = if1(p, cf, cf.st("eqtr3d", [kpf, Lf(kp1, "%s = 1o" % KPO(w, "d"))], "if ( %s , 1o , (/) ) = 1o" % ARGS), "if ( %s , 1o , (/) )" % ARGS, ARGS)
        A0 = "A. i e. 1o ( %s KAg i ) = <. (/) , ( d +o i ) >." % w
        ag0 = rsp_at(p, cf, "i", "(/)", "1o", lambda i: "( %s KAg %s ) = <. (/) , ( d +o %s ) >." % (w, i, i), cf.st("simpld", [args], A0), cf.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"))
        lev = cf.st("simprd", [args], "( 2nd ` ( 2nd ` %s ) ) = L" % SPN)
        # the spine after one argument is a , the last argument b
        W2 = "( 1st ` ( 2nd ` %s ) )" % w
        s1 = p.st("oveq2i", [p.st("df-1o", [], "1o = suc (/)")], "%s = ( %s KSp suc (/) )" % (SPN, w))
        s2 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kspsuc", [p.st("opex", [], "%s e. _V" % w)], "( (/) e. _om -> ( %s KSp suc (/) ) = ( %s KSp (/) ) )" % (w, W2))], "( %s KSp suc (/) ) = ( %s KSp (/) )" % (w, W2))
        o2 = p.st("op2nd", [texl(p, "3o"), p.st("opex", [], "<. a , b >. e. _V")], "( 2nd ` %s ) = <. a , b >." % w)
        o1 = p.st("eqtri", [p.st("fveq2i", [o2], "%s = ( 1st ` <. a , b >. )" % W2), p.st("op1st", hs, "( 1st ` <. a , b >. ) = a")], "%s = a" % W2)
        s3 = p.st("oveq1i", [o1], "( %s KSp (/) ) = ( a KSp (/) )" % W2)
        spa = p.st("eqtri", [p.st("3eqtri", [s1, s2, s3], "%s = ( a KSp (/) )" % SPN), p.st("ksp0", [vexl(p, "a")], "( a KSp (/) ) = a")], "%s = a" % SPN)
        kg = p.st("ax-mp", [p.st("pm3.2i", [p.st("opex", [], "%s e. _V" % w), p.st("peano1", [], "(/) e. _om")], "( %s e. _V /\\ (/) e. _om )" % w),
                            p.st("kagval", [], "( ( %s e. _V /\\ (/) e. _om ) -> ( %s KAg (/) ) = ( 2nd ` ( 2nd ` ( %s KSp (/) ) ) ) )" % (w, w, w))], "( %s KAg (/) ) = ( 2nd ` ( 2nd ` ( %s KSp (/) ) ) )" % (w, w))
        kg2 = p.st("eqtri", [kg, p.st("eqtri", [p.st("fveq2i", [p.st("fveq2i", [p.st("ksp0", [p.st("opex", [], "%s e. _V" % w)], "( %s KSp (/) ) = %s" % (w, w))], "( 2nd ` ( %s KSp (/) ) ) = ( 2nd ` %s )" % (w, w))],
                                                       "( 2nd ` ( 2nd ` ( %s KSp (/) ) ) ) = ( 2nd ` ( 2nd ` %s ) )" % (w, w)),
                                               p.st("eqtri", [p.st("fveq2i", [o2], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. a , b >. )" % w), p.st("op2nd", hs, "( 2nd ` <. a , b >. ) = b")], "( 2nd ` ( 2nd ` %s ) ) = b" % w)],
                                        "( 2nd ` ( 2nd ` ( %s KSp (/) ) ) ) = b" % w)], "( %s KAg (/) ) = b" % w)
        BV = "<. (/) , d >."
        b0 = cf.st("eqtr3d", [cf.st("a1i", [kg2], "( %s KAg (/) ) = b" % w), ag0], "b = <. (/) , ( d +o (/) ) >.")
        b1 = cf.st("eqtrd", [b0, cf.st("opeq2d", [cf.st("syl", [up(p, dO, "d e. _om", [ca.H, cf.H]), p.st("nna0", [], "( d e. _om -> ( d +o (/) ) = d )")], "( d +o (/) ) = d")], "<. (/) , ( d +o (/) ) >. = %s" % BV)],
                   "b = %s" % BV)
        C0, U0 = "( 1st ` ( 2nd ` a ) )", "( 2nd ` ( 2nd ` a ) )"
        sp1 = cf.st("a1i", [spa], "%s = a" % SPN)
        a2o = cf.st("eqtr3d", [cf.st("fveq2d", [sp1], "( 1st ` %s ) = ( 1st ` a )" % SPN), cf.st("simp2d", [ful], "( 1st ` %s ) = 2o" % SPN)], "( 1st ` a ) = 2o")
        X1, X2 = "( 1st ` ( 2nd ` %s ) )" % SPN, "( 2nd ` ( 2nd ` %s ) )" % SPN
        n2 = cf.st("fveq2d", [sp1], "( 2nd ` %s ) = ( 2nd ` a )" % SPN)
        x1 = cf.st("fveq2d", [n2], "%s = %s" % (X1, C0))
        x2 = cf.st("fveq2d", [n2], "%s = %s" % (X2, U0))
        cdm = cf.st("eqeltrrd", [x1, cf.st("simp3d", [ful], "%s e. dom M" % X1)], "%s e. dom M" % C0)
        u0 = cf.st("eqtr3d", [x2, lev], "%s = L" % U0)
        aK = cf.get("a e. KEx")
        AU = "<. 2o , <. %s , %s >. >." % (C0, U0)
        kx = cf.st("mpd", [a2o, cf.st("syl", [aK, p.st("kex2", [], "( a e. KEx -> ( ( 1st ` a ) = 2o -> ( a = %s /\\ %s e. _om ) ) )" % (AU, C0))], "( ( 1st ` a ) = 2o -> ( a = %s /\\ %s e. _om ) )" % (AU, C0))],
                   "( a = %s /\\ %s e. _om )" % (AU, C0))
        c0O = cf.st("simprd", [kx], "%s e. _om" % C0)
        aeq = cf.st("simpld", [kx], "a = %s" % AU)
        Lcf = lambda lab, st: up(p, lab, st, [c.H, ca.H, cf.H])
        dOf, sS = up(p, dO, "d e. _om", [ca.H, cf.H]), Lcf(g("S e. %s" % D1), "S e. %s" % D1)
        fDf = up(p, fD, "f e. %s" % D2, [ca.H, cf.H])
        tD, lO = Lcf(g("T e. %s" % D3), "T e. %s" % D3), Lcf(g("L e. %s" % OMM), "L e. %s" % OMM)
        # the restored spine: the template at L instantiated at the parameter's variable
        G = "seqom ( %s , %s )" % (FF, START)
        INS0 = "( ( KInst ` %s ) ` <. ( 2nd ` ( 2nd ` ( %s KSp (/) ) ) ) , (/) >. )" % (START, S3)
        RF = lambda i, y: "( ( KInst ` %s ) ` <. ( 2nd ` ( 2nd ` ( %s KSp %s ) ) ) , (/) >. )" % (y, S3, i)
        gq = p.st("eqid", [], "%s = %s" % (G, G))
        g1 = p.st("fveq2i", [p.st("df-1o", [], "1o = suc (/)")], "( %s ` 1o ) = ( %s ` suc (/) )" % (G, G))
        g2 = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("seqomsuc", [gq], "( (/) e. _om -> ( %s ` suc (/) ) = ( (/) %s ( %s ` (/) ) ) )" % (G, FF, G))],
                  "( %s ` suc (/) ) = ( (/) %s ( %s ` (/) ) )" % (G, FF, G))
        g3 = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % START), p.st("seqom0g", [gq], "( %s e. _V -> ( %s ` (/) ) = %s )" % (START, G, START))], "( %s ` (/) ) = %s" % (G, START))
        g4 = p.st("oveq2i", [g3], "( (/) %s ( %s ` (/) ) ) = ( (/) %s %s )" % (FF, G, FF, START))
        g5 = p.st("mp3an", [p.st("peano1", [], "(/) e. _om"), p.st("fvex", [], "%s e. _V" % START), p.st("fvex", [], "%s e. _V" % INS0),
                            p.st("ovmpog", [p.st("!cong", [], "( i = (/) -> %s = %s )" % (RF("i", "y"), RF("(/)", "y"))), p.st("!cong", [], "( y = %s -> %s = %s )" % (START, RF("(/)", "y"), INS0)),
                                            p.st("eqid", [], "%s = %s" % (FF, FF))],
                                 "( ( (/) e. _om /\\ %s e. _V /\\ %s e. _V ) -> ( (/) %s %s ) = %s )" % (START, INS0, FF, START, INS0))], "( (/) %s %s ) = %s" % (FF, START, INS0))
        mi = p.st("eqtri", [p.st("3eqtri", [g1, g2, g4], "%s = ( (/) %s %s )" % (MI, FF, START)), g5], "%s = %s" % (MI, INS0))
        t0 = cf.st("eqtrd", [Lcf(kr, "%s = %s" % (TR1(w), IFR)), cf.st("iftrued", [ful], "%s = %s" % (IFR, MI))], "%s = %s" % (TR1(w), MI))
        t1 = cf.st("eqtrd", [t0, cf.st("a1i", [mi], "%s = %s" % (MI, INS0))], "%s = %s" % (TR1(w), INS0))
        e1, T1 = eq_sub(p, cf, cf.st("a1i", [p.st("ksp0", [p.st("opex", [], "%s e. _V" % S3)], "( %s KSp (/) ) = %s" % (S3, S3))], "( %s KSp (/) ) = %s" % (S3, S3)), "( %s KSp (/) )" % S3, S3, INS0)
        vTa, vTb = p.st("fvex", [], "%s e. _V" % TR1("a")), p.st("fvex", [], "%s e. _V" % TR1("b"))
        o2s = p.st("op2nd", [texl(p, "3o"), p.st("opex", [], "<. %s , %s >. e. _V" % (TR1("a"), TR1("b")))], "( 2nd ` %s ) = <. %s , %s >." % (S3, TR1("a"), TR1("b")))
        o22 = p.st("eqtri", [p.st("fveq2i", [o2s], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. %s , %s >. )" % (S3, TR1("a"), TR1("b"))), p.st("op2nd", [vTa, vTb], "( 2nd ` <. %s , %s >. ) = %s" % (TR1("a"), TR1("b"), TR1("b")))],
                    "( 2nd ` ( 2nd ` %s ) ) = %s" % (S3, TR1("b")))
        e2, T2 = eq_sub(p, cf, cf.st("a1i", [o22], "( 2nd ` ( 2nd ` %s ) ) = %s" % (S3, TR1("b"))), "( 2nd ` ( 2nd ` %s ) )" % S3, TR1("b"), T1)
        trb = cf.st("eqtrd", [cf.st("fveq1d", [cf.st("fveq2d", [b1], "( KRst ` b ) = ( KRst ` %s )" % BV)], "%s = %s" % (TR1("b"), TR1(BV))),
                              Lcf(c.st("syl", [F["nq"], p.st("krstbp", [vexl(p, "d")], "( %s -> %s = %s )" % (NQ1, TR1(BV), BV))], "%s = %s" % (TR1(BV), BV)), "%s = %s" % (TR1(BV), BV))],
                    "%s = %s" % (TR1("b"), BV))
        e3, T3 = eq_sub(p, cf, trb, TR1("b"), BV, T2)
        e4, T4 = eq_sub(p, cf, x1, X1, C0, T3)
        e5, T5 = eq_sub(p, cf, lev, X2, "L", T4)
        IL0 = "( ( KInsL ` ( M ` %s ) ) ` L )" % C0
        INS = "( ( KInst ` %s ) ` <. %s , (/) >. )" % (IL0, BV)
        assert T5 == INS, T5[:300]
        tr = cf.st("eqtrd", [t1, cf.st("eqtrd", [cf.st("eqtrd", [cf.st("eqtrd", [cf.st("eqtrd", [e1, e2], "%s = %s" % (INS0, T2)), e3], "%s = %s" % (INS0, T3)), e4], "%s = %s" % (INS0, T4)), e5],
                                               "%s = %s" % (INS0, INS))], "%s = %s" % (TR1(w), INS))
        # its value
        mc = rsp_at(p, cf, "k", C0, "dom M", lambda k: "( M ` %s ) e. KEx" % k, Lcf(g(TM), TM), cdm)
        ilK = cf.st("syl2anc", [mc, lO, p.st("kinslex", [], "( ( ( M ` %s ) e. KEx /\\ L e. %s ) -> %s e. KEx )" % (C0, OMM, IL0))], "%s e. KEx" % IL0)
        bvK = cf.st("syl", [dOf, p.st("kexbv", [], "( d e. _om -> %s e. KEx )" % BV)], "%s e. KEx" % BV)
        V3c = "( S e. %s /\\ f e. %s /\\ T e. %s )" % (D1, D2, D3)
        v3c = Lcf(F["v3t"], V3c)
        KB = KIv(BV, "S", "f", "T")
        k1 = cf.st("syl3anc", [ilK, bvK, v3c, p.st("kiinst0", [], "( ( %s e. KEx /\\ %s e. KEx /\\ %s ) -> %s = %s )" % (IL0, BV, V3c, KIv(INS, "S", "f", "T"), KIv(IL0, "S", "( f KCons %s )" % KB, "T")))],
                   "%s = %s" % (KIv(INS, "S", "f", "T"), KIv(IL0, "S", "( f KCons %s )" % KB, "T")))
        kb = cf.st("syl", [v3c, p.st("kibt", [vexl(p, "d")], "( %s -> %s = ( f ` d ) )" % (V3c, KB))], "%s = ( f ` d )" % KB)
        GV = "( f KCons ( f ` d ) )"
        k2, K2 = eq_sub(p, cf, kb, KB, "( f ` d )", KIv(IL0, "S", "( f KCons %s )" % KB, "T"))
        assert K2 == KIv(IL0, "S", GV, "T")
        ff = cf.st("syl", [fDf, p.st("elmapi", [], "( f e. %s -> f : _om --> LW )" % D2)], "f : _om --> LW")
        fdl = cf.st("ffvelcdmd", [ff, dOf], "( f ` d ) e. LW")
        gD = cf.st("syl2anc", [fDf, fdl, p.st("kconscl", [], "( ( f e. %s /\\ ( f ` d ) e. LW ) -> %s e. %s )" % (D2, GV, D2))], "%s e. %s" % (GV, D2))
        V3g = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, GV, D2, D3)
        MC = "( M ` %s )" % C0
        k3 = cf.st("syl3anc", [mc, lO, cf.st("3jca", [sS, gD, tD], V3g),
                               p.st("kiinsl", [], "( ( %s e. KEx /\\ L e. %s /\\ %s ) -> %s = %s )" % (MC, OMM, V3g, KIv(IL0, "S", GV, "T"), KIv(MC, LVL, GV, "T")))],
                   "%s = %s" % (KIv(IL0, "S", GV, "T"), KIv(MC, LVL, GV, "T")))
        q = SHF("f", "d")
        lvD = cf.st("syl2anc", [sS, lO, p.st("kusucl", [], "( ( S e. %s /\\ L e. %s ) -> %s e. %s )" % (D1, OMM, LVL, D1))], "%s e. %s" % (LVL, D1))
        QW = "( w e. _om |-> ( f ` ( d +o w ) ) )"
        qW = cf.st("syl2anc", [fDf, dOf, p.st("kshncl", [], "( ( f e. %s /\\ d e. _om ) -> %s e. %s )" % (D2, QW, D2))], "%s e. %s" % (QW, D2))
        qD = cf.st("eqeltrrid", [p.st("cbvmptv", [p.st("!cong", [], "( w = v -> ( f ` ( d +o w ) ) = ( f ` ( d +o v ) ) )")], "%s = %s" % (QW, q)), qW], "%s e. %s" % (q, D2))
        q0a = cf.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("fvmpt", [p.st("!cong", [], "( v = (/) -> ( f ` ( d +o v ) ) = ( f ` ( d +o (/) ) ) )"), p.st("eqid", [], "%s = %s" % (q, q)),
                                                                                         p.st("fvex", [], "( f ` ( d +o (/) ) ) e. _V")], "( (/) e. _om -> ( %s ` (/) ) = ( f ` ( d +o (/) ) ) )" % q)],
                                       "( %s ` (/) ) = ( f ` ( d +o (/) ) )" % q)], "( %s ` (/) ) = ( f ` ( d +o (/) ) )" % q)
        q0 = cf.st("eqtrd", [q0a, cf.st("fveq2d", [cf.st("syl", [dOf, p.st("nna0", [], "( d e. _om -> ( d +o (/) ) = d )")], "( d +o (/) ) = d")], "( f ` ( d +o (/) ) ) = ( f ` d )")], "( %s ` (/) ) = ( f ` d )" % q)
        PHI = lambda o: "( %s ` %s ) = ( %s ` %s )" % (GV, o, q, o)
        g0 = cf.st("syl2anc", [fDf, fdl, p.st("kconsv0", [], "( ( f e. %s /\\ ( f ` d ) e. LW ) -> ( %s ` (/) ) = ( f ` d ) )" % (D2, GV))], "( %s ` (/) ) = ( f ` d )" % GV)
        ph0 = cf.st("eqtr4d", [g0, q0], PHI("(/)"))
        rs = p.st("bitri", [p.st("raleqi", [p.st("df1o2", [], "1o = { (/) }")], "( A. o e. 1o %s <-> A. o e. { (/) } %s )" % (PHI("o"), PHI("o"))),
                            p.st("ralsn", [p.st("0ex", [], "(/) e. _V"), p.st("!cong", [], "( o = (/) -> ( %s <-> %s ) )" % (PHI("o"), PHI("(/)")))], "( A. o e. { (/) } %s <-> %s )" % (PHI("o"), PHI("(/)")))],
                   "( A. o e. 1o %s <-> %s )" % (PHI("o"), PHI("(/)")))
        agr = cf.st("mpbird", [ph0, cf.st("a1i", [rs], "( A. o e. 1o %s <-> %s )" % (PHI("o"), PHI("(/)")))], "A. o e. 1o %s" % PHI("o"))
        mcl = rsp_at(p, cf, "k", C0, "dom M", lambda k: "( ( KCl ` ( M ` %s ) ) ` 1o ) = 1o" % k, Lcf(g(TC1), TC1), cdm)
        KCL = "( ( ( %s e. KEx /\\ %s e. %s /\\ T e. %s ) /\\ ( 1o e. _om /\\ %s e. %s /\\ %s e. %s ) /\\ ( ( ( KCl ` %s ) ` 1o ) = 1o /\\ A. o e. 1o %s ) ) -> %s = %s )" % (
            MC, LVL, D1, D3, GV, D2, q, D2, MC, PHI("o"), KIv(MC, LVL, GV, "T"), KIv(MC, LVL, q, "T"))
        oneF = Lcf(F["one"], "1o e. _om")
        k4 = cf.st("syl3anc", [cf.st("3jca", [mc, lvD, tD], "( %s e. KEx /\\ %s e. %s /\\ T e. %s )" % (MC, LVL, D1, D3)), cf.st("3jca", [oneF, gD, qD], "( 1o e. _om /\\ %s e. %s /\\ %s e. %s )" % (GV, D2, q, D2)),
                               cf.st("jca", [mcl, agr], "( ( ( KCl ` %s ) ` 1o ) = 1o /\\ A. o e. 1o %s )" % (MC, PHI("o"))), p.st("kiclo", [], KCL)], "%s = %s" % (KIv(MC, LVL, GV, "T"), KIv(MC, LVL, q, "T")))
        # the other side: the curried template applied to the parameter's value
        CUc = CU(C0, LVL)
        FC = FCo(C0, LVL)
        fcD = cf.st("syl3anc", [mc, lvD, tD, p.st("kfcofd", [], "( ( %s e. KEx /\\ %s e. %s /\\ T e. %s ) -> %s e. %s )" % (MC, LVL, D1, D3, FC, FD))], "%s e. %s" % (FC, FD))
        fq = cf.st("syl", [qD, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> %s = %s )" % (q, KIv(MC, LVL, "h", "T"), KIv(MC, LVL, q, "T"))), p.st("eqid", [], "%s = %s" % (FC, FC)),
                                              p.st("fvex", [], "%s e. _V" % KIv(MC, LVL, q, "T"))], "( %s e. %s -> ( %s ` %s ) = %s )" % (q, D2, FC, q, KIv(MC, LVL, q, "T")))],
                   "( %s ` %s ) = %s" % (FC, q, KIv(MC, LVL, q, "T")))
        r0 = cf.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
        ty = up(p, typ, TYP("f", "d"), [ca.H, cf.H])
        kca = kcuapp_inst(p, cf, "X", Lcf(g("X e. KEx"), "X e. KEx"), "1o", oneF, FC, fcD, R0, r0, Lcf(g(KPX), KPX), q, ty, LVL, lvD, "T", tD)
        assert CUl("X", "1o", FC, R0, LVL, "T") == CUc
        IM = "( %s \" { ( %s ` (/) ) } )" % (CUc, q)
        cuV = p.st("fvex", [], "%s e. _V" % CUc)
        o1q = p.st("opeq1i", [p.st("df-1o", [], "1o = suc (/)")], "<. 1o , %s >. = <. suc (/) , %s >." % (q, q))
        o2q = p.st("opeq2i", [o1q], "<. %s , <. 1o , %s >. >. = <. %s , <. suc (/) , %s >. >." % (CUc, q, CUc, q))
        ka1 = p.st("fveq2i", [o2q], "%s = ( KAw ` <. %s , <. suc (/) , %s >. >. )" % (AW1(CUc, q), CUc, q))
        ka2 = cf.st("syl3anc", [cf.st("a1i", [cuV], "%s e. _V" % CUc), cf.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), qD,
                                p.st("kawsuc", [], "( ( %s e. _V /\\ (/) e. _om /\\ %s e. %s ) -> ( KAw ` <. %s , <. suc (/) , %s >. >. ) = ( KAw ` <. %s , <. (/) , %s >. >. ) )" % (CUc, q, D2, CUc, q, IM, q))],
                    "( KAw ` <. %s , <. suc (/) , %s >. >. ) = ( KAw ` <. %s , <. (/) , %s >. >. )" % (CUc, q, IM, q))
        ka3 = cf.st("sylancr", [p.st("imaex", [cuV], "%s e. _V" % IM), qD, p.st("kaw0", [], "( ( %s e. _V /\\ %s e. %s ) -> ( KAw ` <. %s , <. (/) , %s >. >. ) = %s )" % (IM, q, D2, IM, q, IM))],
                    "( KAw ` <. %s , <. (/) , %s >. >. ) = %s" % (IM, q, IM))
        kaw = cf.st("eqtrd", [cf.st("eqtrd", [cf.st("a1i", [ka1], "%s = ( KAw ` <. %s , <. suc (/) , %s >. >. )" % (AW1(CUc, q), CUc, q)), ka2], "%s = ( KAw ` <. %s , <. (/) , %s >. >. )" % (AW1(CUc, q), IM, q)), ka3],
                    "%s = %s" % (AW1(CUc, q), IM))
        IMd = "( %s \" { ( f ` d ) } )" % CUc
        imd = cf.st("imaeq2d", [cf.st("sneqd", [q0], "{ ( %s ` (/) ) } = { ( f ` d ) }" % q)], "%s = %s" % (IM, IMd))
        lhs = cf.st("eqtrd", [cf.st("fveq1d", [cf.st("fveq2d", [tr], "( KI ` %s ) = ( KI ` %s )" % (TR1(w), INS))], "%s = %s" % (LHS, KIv(INS, "S", "f", "T"))), k1], "%s = %s" % (LHS, KIv(IL0, "S", "( f KCons %s )" % KB, "T")))
        chain = lhs
        for lab_, rhs_ in ((k2, KIv(IL0, "S", GV, "T")), (k3, KIv(MC, LVL, GV, "T")), (k4, KIv(MC, LVL, q, "T")), (cf.st("eqcomd", [fq], "%s = ( %s ` %s )" % (KIv(MC, LVL, q, "T"), FC, q)), "( %s ` %s )" % (FC, q)),
                           (cf.st("eqcomd", [kca], "( %s ` %s ) = %s" % (FC, q, AW1(CUc, q))), AW1(CUc, q)), (kaw, IM), (imd, IMd)):
            chain = cf.st("eqtrd", [chain, lab_], "%s = %s" % (LHS, rhs_))
        # the right side
        v3u = Lcf(F["v3u"], V3(TT1))
        ra = cf.st("syl", [v3u, p.st("kiat", hs, "( %s -> %s = ( %s \" { %s } ) )" % (V3(TT1), RHS, KIv("a", "S", "f", TT1), KIv("b", "S", "f", TT1)))],
                   "%s = ( %s \" { %s } )" % (RHS, KIv("a", "S", "f", TT1), KIv("b", "S", "f", TT1)))
        rb = cf.st("eqtrd", [cf.st("fveq1d", [cf.st("fveq2d", [b1], "( KI ` b ) = ( KI ` %s )" % BV)], "%s = %s" % (KIv("b", "S", "f", TT1), KIv(BV, "S", "f", TT1))),
                             cf.st("syl", [v3u, p.st("kibt", [vexl(p, "d")], "( %s -> %s = ( f ` d ) )" % (V3(TT1), KIv(BV, "S", "f", TT1)))], "%s = ( f ` d )" % KIv(BV, "S", "f", TT1))],
                   "%s = ( f ` d )" % KIv("b", "S", "f", TT1))
        TCc = "( ( %s ` %s ) ` %s )" % (TT1, C0, LVn)
        TCu = "( ( %s ` %s ) ` ( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) ) )" % (TT1, C0, U0)
        ra0 = cf.st("eqtrd", [cf.st("fveq1d", [cf.st("fveq2d", [aeq], "( KI ` a ) = ( KI ` %s )" % AU)], "%s = %s" % (KIv("a", "S", "f", TT1), KIv(AU, "S", "f", TT1))),
                              cf.st("syl", [v3u, p.st("kict", [p.st("fvex", [], "%s e. _V" % C0), p.st("fvex", [], "%s e. _V" % U0)], "( %s -> %s = %s )" % (V3(TT1), KIv(AU, "S", "f", TT1), TCu))], "%s = %s" % (KIv(AU, "S", "f", TT1), TCu))],
                    "%s = %s" % (KIv("a", "S", "f", TT1), TCu))
        eu, TCu2 = eq_sub(p, cf, u0, U0, "L", TCu)
        assert TCu2 == TCc
        ra1 = cf.st("eqtrd", [ra0, eu], "%s = %s" % (KIv("a", "S", "f", TT1), TCc))
        TTc = cf.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (TT1, TT1)), p.st("!cong", [], "( o = %s -> %s = %s )" % (C0, IFo1("o"), IFo1(C0))), c0O,
                                cf.st("a1i", [p.st("ifex", [p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % FSo1(C0)), p.st("fvex", [], "( T ` %s ) e. _V" % C0)], "%s e. _V" % IFo1(C0))], "%s e. _V" % IFo1(C0))],
                      "( %s ` %s ) = %s" % (TT1, C0, IFo1(C0)))
        tc = cf.st("eqtrd", [TTc, cf.st("iftrued", [cdm], "%s = %s" % (IFo1(C0), FSo1(C0)))], "( %s ` %s ) = %s" % (TT1, C0, FSo1(C0)))
        lvn = p.st("cbvmptv", [p.st("!cong", [], "( n = j -> ( ( KEv ` ( L ` n ) ) ` S ) = ( ( KEv ` ( L ` j ) ) ` S ) )")], "%s = %s" % (LVn, LVL))
        tc2 = cf.st("fveq12d", [tc, cf.st("a1i", [lvn], "%s = %s" % (LVn, LVL))], "%s = ( %s ` %s )" % (TCc, FSo1(C0), LVL))
        tc3 = cf.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (FSo1(C0), FSo1(C0))), p.st("!cong", [], "( s = %s -> %s = %s )" % (LVL, CU(C0, "s"), CUc)), lvD, cf.st("a1i", [cuV], "%s e. _V" % CUc)],
                    "( %s ` %s ) = %s" % (FSo1(C0), LVL, CUc))
        rac = cf.st("eqtrd", [cf.st("eqtrd", [ra1, tc2], "%s = ( %s ` %s )" % (KIv("a", "S", "f", TT1), FSo1(C0), LVL)), tc3], "%s = %s" % (KIv("a", "S", "f", TT1), CUc))
        rhs = cf.st("eqtrd", [ra, cf.st("imaeq12d", [rac, cf.st("sneqd", [rb], "{ %s } = { ( f ` d ) }" % KIv("b", "S", "f", TT1))], "( %s \" { %s } ) = %s" % (KIv("a", "S", "f", TT1), KIv("b", "S", "f", TT1), IMd))],
                    "%s = %s" % (RHS, IMd))
        rf = cf.st("eqtr4d", [chain, rhs], EQ(w))
        # another spine: both parts
        cn = Ctx(p, (ca.t, "-. %s" % FULL))
        Ln = lambda lab, st: up(p, lab, st, [c.H, ca.H, cn.H])
        nf = cn.get("-. %s" % FULL)
        kpn = cn.st("eqtrd", [up(p, La(kp, "%s = %s" % (KPO(w, "d"), KP)), "%s = %s" % (KPO(w, "d"), KP), [ca.H, cn.H]), cn.st("iffalsed", [nf], "%s = %s" % (KP, BOTH))], "%s = %s" % (KPO(w, "d"), BOTH))
        CJ2 = "( %s = 1o /\\ %s = 1o )" % (KPO("a", "d"), KPO("b", "d"))
        cj = if1(p, cn, cn.st("eqtr3d", [kpn, up(p, kp1, "%s = 1o" % KPO(w, "d"), [ca.H, cn.H])], "%s = 1o" % BOTH), BOTH, CJ2)
        tyn = up(p, typ, TYP("f", "d"), [ca.H, cn.H])
        mem = [up(p, dO, "d e. _om", [ca.H, cn.H]), up(p, fD, "f e. %s" % D2, [ca.H, cn.H])]
        hab = []
        for x, k in (("a", "simpld"), ("b", "simprd")):
            ih = ind.ih(cn.H, x, {"d": "d", "f": "f"}, mem)
            hab.append(cn.st("mpd", [cn.st("jca", [cn.st(k, [cj], "%s = 1o" % KPO(x, "d")), tyn], ANT(x)), ih], EQ(x)))
        e0 = cn.st("eqtrd", [Ln(kr, "%s = %s" % (TR1(w), IFR)), cn.st("iffalsed", [nf], "%s = %s" % (IFR, S3))], "%s = %s" % (TR1(w), S3))
        R = lambda x, y, tt: "( %s \" { %s } )" % (KIv(x, "S", "f", tt), KIv(y, "S", "f", tt))
        l1 = cn.st("fveq1d", [cn.st("fveq2d", [e0], "( KI ` %s ) = ( KI ` %s )" % (TR1(w), S3))], "%s = %s" % (LHS, KIv(S3, "S", "f", "T")))
        a1 = cn.st("syl", [Ln(F["v3t"], V3("T")), p.st("kiat", [vTa, vTb], "( %s -> %s = %s )" % (V3("T"), KIv(S3, "S", "f", "T"), R(TR1("a"), TR1("b"), "T")))], "%s = %s" % (KIv(S3, "S", "f", "T"), R(TR1("a"), TR1("b"), "T")))
        a2 = cn.st("imaeq12d", [hab[0], cn.st("sneqd", [hab[1]], "{ %s } = { %s }" % (KIv(TR1("b"), "S", "f", "T"), KIv("b", "S", "f", TT1)))], "%s = %s" % (R(TR1("a"), TR1("b"), "T"), R("a", "b", TT1)))
        a3 = cn.st("syl", [Ln(F["v3u"], V3(TT1)), p.st("kiat", hs, "( %s -> %s = %s )" % (V3(TT1), RHS, R("a", "b", TT1)))], "%s = %s" % (RHS, R("a", "b", TT1)))
        rn = cn.st("eqtr4d", [cn.st("3eqtrd", [l1, a1, a2], "%s = %s" % (LHS, R("a", "b", TT1))), a3], EQ(w))
        r = p.st("pm2.61dan", [rf, rn], "( %s -> %s )" % (ca.H, EQ(w)))
        return p.st("ex", [r], "( %s -> ( %s -> %s ) )" % (c.H, ANT(w), EQ(w)))
    # binders
    t = "4o" if op == "lam" else "5o"
    S3 = "<. %s , <. %s , %s >. >." % (t, TR1("a"), TR1("b"))
    e0 = c.st("syl", [F["nq"], p.st("krst%sp" % ("l" if t == "4o" else "f"), hs, "( %s -> %s = %s )" % (NQ1, TR1(w), S3))], "%s = %s" % (TR1(w), S3))
    KB2 = "( ( KPo ` b ) ` %s )" % KPq("suc d")
    CJ2 = "( %s = 1o /\\ %s = 1o )" % (KPO("a", "d"), KB2)
    kp, KP = kpo_at(p, c, F, w, "kpo%st" % ("l" if t == "4o" else "f"), hs, "if ( %s , 1o , (/) )" % CJ2)
    cj = if1(p, ca, ca.st("eqtr3d", [La(kp, "%s = %s" % (KPO(w, "d"), KP)), kp1], "%s = 1o" % KP), KP, CJ2)
    ha = ca.st("mpd", [ca.st("jca", [ca.st("simpld", [cj], "%s = 1o" % KPO("a", "d")), typ], ANT("a")), ind.ih(ca.H, "a", {"d": "d", "f": "f"}, [dO, fD])], EQ("a"))
    B = "LamL" if t == "4o" else "PiL"
    lem = "kilt" if t == "4o" else "kift"
    DT = "( %s i^i LW )" % KIv(TR1("a"), "S", "f", "T")
    DU = "( %s i^i LW )" % KIv("a", "S", "f", TT1)
    GY = "( f KCons y )"
    BD_ = lambda x, tt: KIv(x, "S", GY, tt)
    cy = Ctx(p, (ca.t, "y e. %s" % DT))
    Ly = lambda lab, st: up(p, lab, st, [ca.H, cy.H])
    y2 = cy.st("elin2d", [cy.get("y e. %s" % DT)], "y e. LW")
    fy = Ly(fD, "f e. %s" % D2)
    fk = cy.st("syl2anc", [fy, y2, p.st("kconscl", [], "( ( f e. %s /\\ y e. LW ) -> %s e. %s )" % (D2, GY, D2))], "%s e. %s" % (GY, D2))
    dy = Ly(dO, "d e. _om")
    sdO = cy.st("syl", [dy, p.st("peano2", [], "( d e. _om -> suc d e. _om )")], "suc d e. _om")
    mp = cy.st("syl3anc", [fy, y2, dy, p.st("kshfcons", [], "( ( f e. %s /\\ y e. LW /\\ d e. _om ) -> %s = %s )" % (D2, SHF(GY, "suc d"), SHF("f", "d")))], "%s = %s" % (SHF(GY, "suc d"), SHF("f", "d")))
    ty2 = cy.st("eqeltrd", [mp, Ly(typ, TYP("f", "d"))], TYP(GY, "suc d"))
    kb2 = cy.st("simprd", [Ly(cj, CJ2)], "%s = 1o" % KB2)
    ihb = ind.ih(cy.H, "b", {"d": "suc d", "f": GY}, [sdO, fk])
    hb = cy.st("mpd", [cy.st("jca", [kb2, ty2], "( %s = 1o /\\ %s )" % (KB2, TYP(GY, "suc d"))), ihb], "%s = %s" % (BD_(TR1("b"), "T"), BD_("b", TT1)))
    LT = "%s y e. %s %s" % (B, DT, BD_(TR1("b"), "T"))
    LTU = "%s y e. %s %s" % (B, DT, BD_("b", TT1))
    LU = "%s y e. %s %s" % (B, DU, BD_("b", TT1))
    m1 = p.st("lameq2dva" if t == "4o" else "pileq2dva", [hb], "( %s -> %s = %s )" % (ca.H, LT, LTU))
    m2 = ca.st("lameq12d" if t == "4o" else "pileq12d", [ca.st("ineq1d", [ha], "%s = %s" % (DT, DU)), ca.st("eqidd", [], "%s = %s" % (BD_("b", TT1), BD_("b", TT1)))], "%s = %s" % (LTU, LU))
    vTa, vTb = p.st("fvex", [], "%s e. _V" % TR1("a")), p.st("fvex", [], "%s e. _V" % TR1("b"))
    l1 = ca.st("fveq1d", [ca.st("fveq2d", [La(e0, "%s = %s" % (TR1(w), S3))], "( KI ` %s ) = ( KI ` %s )" % (TR1(w), S3))], "%s = %s" % (LHS, KIv(S3, "S", "f", "T")))
    a1 = ca.st("syl", [La(F["v3t"], V3("T")), p.st(lem, [vTa, vTb], "( %s -> %s = %s )" % (V3("T"), KIv(S3, "S", "f", "T"), LT))], "%s = %s" % (KIv(S3, "S", "f", "T"), LT))
    a3 = ca.st("syl", [La(F["v3u"], V3(TT1)), p.st(lem, hs, "( %s -> %s = %s )" % (V3(TT1), RHS, LU))], "%s = %s" % (RHS, LU))
    e = ca.st("eqtr4d", [ca.st("3eqtrd", [l1, ca.st("eqtrd", [a1, m1], "%s = %s" % (KIv(S3, "S", "f", "T"), LTU)), m2], "%s = %s" % (LHS, LU)), a3], EQ(w))
    return p.st("ex", [e], "( %s -> ( %s -> %s ) )" % (c.H, ANT(w), EQ(w)))


def gen_krstsem1():
    p = P("krstsem1", "With one parameter, the value of a restored expression whose template names occur applied to the parameter's variable is the value of the expression at ` T ` updated at the names of ` dom M ` by the templates curried over the parameter.")
    BODY = lambda w, v: "( ( %s = 1o /\\ %s ) -> %s = %s )" % (KPO(w, v["d"]), TYP(v["f"], v["d"]), KIv(TR1(w), "S", v["f"], "T"), KIv(w, "S", v["f"], TT1))
    ind = Ind(p, tstr(KA1), [("d", "_om"), ("f", D2)], BODY, ren={"d": "d'", "f": "g"})
    out = {}
    for key, w, vs, srt in (("bv", "<. (/) , i >.", ["i"], "i e. _om"), ("so", "<. 1o , l >.", ["l"], "l e. %s" % LV),
                            ("co", "<. 2o , <. c , u >. >.", ["c", "u"], ("c e. _om", "u e. %s" % OMM))):
        c = Ctx(p, ((KA1, srt), ("d e. _om", "f e. %s" % D2)))
        out[key] = ind.close_leaf("( %s /\\ %s )" % (tstr(KA1), tstr(srt)), leaf(p, c, w, [vexl(p, v) for v in vs]), w)
    c = Ctx(p, ((KA1, (("a e. KEx", ind.PH("a", True)), ("b e. KEx", ind.PH("b", True)))), ("d e. _om", "f e. %s" % D2)))
    labs = {op: binary(p, c, ind, op) for op in ("app", "lam", "pi")}
    r = ind.run(out["bv"], out["so"], out["co"], ind.finish_bin(labs))
    c = Ctx(p, KRSTSEM1_H)
    al = c.st("syl2anc", [c.get(tstr(KA1)), c.get("A e. KEx"), r], ind.PH("A"))
    a1 = rsp_at(p, c, "d", "D", "_om", lambda x: "A. f e. %s %s" % (D2, BODY("A", {"d": x, "f": "f"})), al, c.get("D e. _om"))
    rsp_at(p, c, "f", "R", D2, lambda y: BODY("A", {"d": "D", "f": y}), a1, c.get("R e. %s" % D2))
    p.done()


if __name__ == "__main__":
    gen_krstmd1()
    gen_kfcofd()
    gen_kshfcons()
    gen_krstsem1()
    open("k104b.msrc", "w").write("\n".join(kh.L) + "\n")
