#!/usr/bin/env python3
"""Step 4d (k86, third part): the model of the nested environment.  The
environment after a nested step, ` EXTN ` : ` E ` with the original formers
( ` e e. N ` , their types in the auxiliary block ` D ` , level count ` L ` ),
the original constructors ( ` ORC ` , their declared types ` ( C" ` j ) ` ),
the restored recursors of every former (the auxiliary recursor types
restored by ` KRst ` with the templates ` M' ` , level count ` K" ` ) and the
restored iota rules of every constructor.  knx1, knx2: the new constant
entries and the restored rules hold at ` T' ` (from knfent, kncent, knrent,
kniota); knmod: ` T' ` is a model of ` EXTN ` ( ` kmodagr ` for the old
entries, ` T' ` agreeing with the old model ` T ` on the old names through
Step 4c's model ` U ` , then ` kmodx1 ` , ` kmodx2 ` ).  Writes k86c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, up, rw
from k13c import ral_intro, rsp_at
from k16c import KIl
from k20c import ent_eq, subst_goal
import k20b
from k41h import NF, Mm, Ks, Os, Ie, Ae
from k44m import grp
from k48a import RLj, RHj, RYj
from k79y import TRp
from k81c import YNEW
from k82a import ORC
from k82c import DE
from k85h import KIOTA_C
from k86a import KNRENT_C, KNRE, KRTe
from k86b import KNFENT_C, KNFE, KNCENT_C, KNCE, KAGYN_C, AGb
del kh.L[:]

LR = 'K"'
XNF = "ran ( e e. N |-> <. %s , <. L , %s >. >. )" % (Ie("e"), Ae("e"))
XNC = "ran ( j e. %s |-> <. %s , <. L , ( C\" ` j ) >. >. )" % (ORC, Ks("j"))
XNR = "ran ( e e. %s |-> <. ( R ` e ) , <. %s , %s >. >. )" % (NF, LR, TRp(KRTe("e")))
XN1 = "( ( %s u. %s ) u. %s )" % (XNF, XNC, XNR)
XN2 = "ran ( j e. %s |-> <. %s , <. %s , <. %s , %s >. >. >. )" % (Mm, LR, TRp(RLj("j")), TRp(RHj("j")), TRp(RYj("j")))
EXTN = "<. ( ( 1st ` E ) u. %s ) , ( ( 2nd ` E ) u. %s ) >." % (XN1, XN2)
SEMXN1 = tinst(k20b.SEMX1, {"T": "T'", "X": XN1})
SEMXN2 = tinst(k20b.SEMX2, {"T": "T'", "X": XN2})
GN1 = lambda n, y: "A. s e. %s A. f e. %s ( ( T' ` %s ) ` s ) e. %s" % (D1, D2, n, KIl(y, "f", "s", "T'"))
KIt = lambda e: "( ( KI ` %s ) ` <. s , <. f , T' >. >. )" % e
GN2 = lambda a, b, r: "A. s e. %s A. f e. %s ( %s = %s /\\ %s e. %s )" % (D1, D2, KIt(a), KIt(b), KIt(a), KIt(r))
assert KNFE("e") == GN1(Ie("e"), Ae("e")) and KNCE("j") == GN1(Ks("j"), '( C" ` j )') and KNRE("e") == GN1("( R ` e )", TRp(KRTe("e")))
assert SEMXN1 == "A. p e. _om A. q e. _om A. r e. KEx ( <. p , <. q , r >. >. e. %s -> %s )" % (XN1, GN1("p", "r"))


def rn_case(p, ci, ENTv, exE, RN, v, dom, EJ, hyp_fn, hypA, n_fn, y_fn, LL, G, CV, GF):
    """the case ENTv e. RN = ran ( v e. dom |-> EJ(v) ) : the goal G = GF(p, r) from hypA = A. v e. dom hyp_fn(v) (k48a's _rn_case with the goal GF)"""
    cr = Ctx(p, (ci.t, "%s e. %s" % (ENTv, RN)))
    MP = RN[4:]
    el = p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> ( %s e. %s <-> E. %s e. %s %s = %s ) )" % (ENTv, ENTv, RN, v, dom, ENTv, EJ(v)))
    el2 = p.st("ax-mp", [exE, el], "( %s e. %s <-> E. %s e. %s %s = %s )" % (ENTv, RN, v, dom, ENTv, EJ(v)))
    cv = p.st("cbvrexvw", [p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (v, CV, ENTv, EJ(v), ENTv, EJ(CV)))], "( E. %s e. %s %s = %s <-> E. %s e. %s %s = %s )" % (v, dom, ENTv, EJ(v), CV, dom, ENTv, EJ(CV)))
    ex = cr.st("sylib", [cr.st("sylib", [cr.get("%s e. %s" % (ENTv, RN)), el2], "E. %s e. %s %s = %s" % (v, dom, ENTv, EJ(v))), cv], "E. %s e. %s %s = %s" % (CV, dom, ENTv, EJ(CV)))
    cm = Ctx(p, (cr.t, "%s e. %s" % (CV, dom)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENTv, EJ(CV))))
    eqs = ent_eq(p, ce, ce.get("%s = %s" % (ENTv, EJ(CV))), ["p", "q", "r"], [n_fn(CV), LL, y_fn(CV)])
    hc = rsp_at(p, ce, v, CV, dom, hyp_fn, ce.get(hypA), ce.get("%s e. %s" % (CV, dom)))
    g = subst_goal(p, ce, hc, GF, ["p", "r"], [n_fn(CV), y_fn(CV)], [eqs[0], eqs[2]])
    return cr.st("mpd", [ex, p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENTv, EJ(CV), G))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cr.H, CV, dom, ENTv, EJ(CV), G))], G)


KNX1_H = (KNFENT_C, KNCENT_C, KNRENT_C)


def gen_knx1():
    p = P("knx1", "The constant entries of a nested step hold at the new model ` T' ` , from the entries of the original formers, the original constructors and the restored recursors.")
    c = Ctx(p, KNX1_H)
    ENTv = "<. p , <. q , r >. >."
    exE = p.st("opex", [], "%s e. _V" % ENTv)
    CV = "k"
    for t_ in KNX1_H + (XN1,):
        assert CV not in t_.split()
    cq = Ctx(p, (c.t, ("p e. _om", "q e. _om", "r e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. %s" % (ENTv, XN1)))
    G = GN1("p", "r")
    U2 = "( %s u. %s )" % (XNF, XNC)
    un = ci.st("sylib", [ci.get("%s e. %s" % (ENTv, XN1)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENTv, XN1, ENTv, U2, ENTv, XNR))], "( %s e. %s \\/ %s e. %s )" % (ENTv, U2, ENTv, XNR))
    cu = Ctx(p, (ci.t, "%s e. %s" % (ENTv, U2)))
    un2 = cu.st("sylib", [cu.get("%s e. %s" % (ENTv, U2)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENTv, U2, ENTv, XNF, ENTv, XNC))], "( %s e. %s \\/ %s e. %s )" % (ENTv, XNF, ENTv, XNC))
    gF = rn_case(p, cu, ENTv, exE, XNF, "e", "N", lambda e: "<. %s , <. L , %s >. >." % (Ie(e), Ae(e)), KNFE, KNFENT_C, Ie, Ae, "L", G, CV, GN1)
    gC = rn_case(p, cu, ENTv, exE, XNC, "j", ORC, lambda j: "<. %s , <. L , ( C\" ` %s ) >. >." % (Ks(j), j), KNCE, KNCENT_C, Ks, lambda j: '( C" ` %s )' % j, "L", G, CV, GN1)
    gU = cu.st("mpjaod", [p.st("ex", [gF], "( %s -> ( %s e. %s -> %s ) )" % (cu.H, ENTv, XNF, G)), p.st("ex", [gC], "( %s -> ( %s e. %s -> %s ) )" % (cu.H, ENTv, XNC, G)), un2], G)
    gR = rn_case(p, ci, ENTv, exE, XNR, "e", NF, lambda e: "<. ( R ` %s ) , <. %s , %s >. >." % (e, LR, TRp(KRTe(e))), KNRE, KNRENT_C, lambda e: "( R ` %s )" % e, lambda e: TRp(KRTe(e)), LR, G, CV, GN1)
    gi = ci.st("mpjaod", [p.st("ex", [gU], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENTv, U2, G)), p.st("ex", [gR], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENTv, XNR, G)), un], G)
    lab = p.st("ex", [gi], "( %s -> ( %s e. %s -> %s ) )" % (cq.H, ENTv, XN1, G))
    BODY = "( %s e. %s -> %s )" % (ENTv, XN1, G)
    p.st("ralrimivvva", [lab], "( %s -> A. p e. _om A. q e. _om A. r e. KEx %s )" % (c.H, BODY))
    p.done()


RULEb = lambda j: "A. f e. %s ( %s = %s /\\ %s e. %s )" % (D2, KIt(TRp(RLj(j))), KIt(TRp(RHj(j))), KIt(TRp(RLj(j))), KIt(TRp(RYj(j))))
assert KIOTA_C == "A. s e. %s A. k1 e. %s %s" % (D1, Mm, RULEb("k1"))
KNLA = "A. j e. %s A. s e. %s %s" % (Mm, D1, RULEb("j"))
assert SEMXN2 == "A. q e. _om A. a e. KEx A. b e. KEx A. r e. KEx ( <. q , <. a , <. b , r >. >. >. e. %s -> %s )" % (XN2, GN2("a", "b", "r"))


def gen_knx2():
    p = P("knx2", "The restored iota rules of a nested step, as definitional equalities, hold at the new model ` T' ` .")
    c = Ctx(p, KIOTA_C)
    rc = p.st("ralcom", [], "( %s <-> A. k1 e. %s A. s e. %s %s )" % (KIOTA_C, Mm, D1, RULEb("k1")))
    cb = p.st("cbvralvw", [p.st("!cong", [], "( k1 = j -> ( A. s e. %s %s <-> A. s e. %s %s ) )" % (D1, RULEb("k1"), D1, RULEb("j")))], "( A. k1 e. %s A. s e. %s %s <-> %s )" % (Mm, D1, RULEb("k1"), KNLA))
    la = c.st("sylib", [c.st("sylib", [c.get(KIOTA_C), rc], "A. k1 e. %s A. s e. %s %s" % (Mm, D1, RULEb("k1"))), cb], KNLA)
    ENTv = "<. q , <. a , <. b , r >. >. >."
    exE = p.st("opex", [], "%s e. _V" % ENTv)
    CV = "k"
    assert CV not in KIOTA_C.split() and CV not in XN2.split()
    cq3 = Ctx(p, (c.t, ("q e. _om", "a e. KEx", "b e. KEx")))
    cq = Ctx(p, (cq3.t, "r e. KEx"))
    G = GN2("a", "b", "r")
    ci = Ctx(p, (cq.t, "%s e. %s" % (ENTv, XN2)))
    EJ = lambda j: "<. %s , <. %s , <. %s , %s >. >. >." % (LR, TRp(RLj(j)), TRp(RHj(j)), TRp(RYj(j)))
    MP = XN2[4:]
    el = p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MP, MP))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENTv, ENTv, XN2, Mm, ENTv, EJ("j")))
    el2 = p.st("ax-mp", [exE, el], "( %s e. %s <-> E. j e. %s %s = %s )" % (ENTv, XN2, Mm, ENTv, EJ("j")))
    cv = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENTv, EJ("j"), ENTv, EJ(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENTv, EJ("j"), CV, Mm, ENTv, EJ(CV)))
    ex = ci.st("sylib", [ci.st("sylib", [ci.get("%s e. %s" % (ENTv, XN2)), el2], "E. j e. %s %s = %s" % (Mm, ENTv, EJ("j"))), cv], "E. %s e. %s %s = %s" % (CV, Mm, ENTv, EJ(CV)))
    cm = Ctx(p, (ci.t, "%s e. %s" % (CV, Mm)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENTv, EJ(CV))))
    eqs = ent_eq(p, ce, ce.get("%s = %s" % (ENTv, EJ(CV))), ["q", "a", "b", "r"], [LR, TRp(RLj(CV)), TRp(RHj(CV)), TRp(RYj(CV))])
    LB = lambda j: "A. s e. %s %s" % (D1, RULEb(j))
    assert LB(CV) == GN2(TRp(RLj(CV)), TRp(RHj(CV)), TRp(RYj(CV)))
    hl = rsp_at(p, ce, "j", CV, Mm, LB, up(p, la, KNLA, [c.H, cq3.H, cq.H, ci.H, cm.H, ce.H]), ce.get("%s e. %s" % (CV, Mm)))
    g = subst_goal(p, ce, hl, GN2, ["a", "b", "r"], [TRp(RLj(CV)), TRp(RHj(CV)), TRp(RYj(CV))], eqs[1:])
    gi = ci.st("mpd", [ex, p.st("rexlimdva", [p.st("ex", [g], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENTv, EJ(CV), G))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (ci.H, CV, Mm, ENTv, EJ(CV), G))], G)
    lab = p.st("ex", [gi], "( %s -> ( %s e. %s -> %s ) )" % (cq.H, ENTv, XN2, G))
    r1 = p.st("ralrimiva", [lab], "( %s -> A. r e. KEx ( %s e. %s -> %s ) )" % (cq3.H, ENTv, XN2, G))
    p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, SEMXN2))
    p.done()


AGTU = "A. o e. %s ( T ` o ) = ( U ` o )" % DE
KNMOD_H = (("T KMod E", "E e. KScp", "N e. _V"), ("T' e. %s" % D3, AGTU, KAGYN_C), ((KNFENT_C, KNCENT_C, KNRENT_C), KIOTA_C))
KNMOD_C = "T' KMod %s" % EXTN


def gen_knmod():
    p = P("knmod", "The new model of a nested step is a model of the environment extended by the original formers and constructors and the restored recursors and iota rules, "
          "when the entries hold at it and it agrees with the old model on the old names.")
    c = Ctx(p, KNMOD_H)
    g = c.get
    used = set(c.H.split()) | set(KNMOD_C.split())
    OV = [v for v in ("c'", "f'", "g'", "l'", "m'", "u'", "w'", "z'") if v not in used][0]
    # the old entries
    ss = c.st("a1i", [p.st("ssun1", [], "%s C_ %s" % (DE, YNEW))], "%s C_ %s" % (DE, YNEW))

    def po(c2):
        oD = c2.get("%s e. %s" % (OV, DE))
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        tu = rsp_at(p, c2, "o", OV, DE, lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), L(g(AGTU), AGTU), oD)
        oY = c2.st("sseldd", [L(ss, "%s C_ %s" % (DE, YNEW)), oD], "%s e. %s" % (OV, YNEW))
        ut = rsp_at(p, c2, "o", OV, YNEW, AGb, L(g(KAGYN_C), KAGYN_C), oY)
        return c2.st("eqtrd", [tu, ut], "( T ` %s ) = ( T' ` %s )" % (OV, OV))
    AGD = "A. o e. %s ( T ` o ) = ( T' ` o )" % DE
    ag = ral_intro(p, c, "o", OV, DE, lambda o: "( T ` %s ) = ( T' ` %s )" % (o, o), po)
    assert tinst(k20b.KMODAGR_H, {"U": "T'"}) == (("T KMod E", "E e. KScp"), ("T' e. %s" % D3, AGD))
    ua = kasm.apply(p, c, "kmodagr", tinst(k20b.KMODAGR_H, {"U": "T'"}), "T' KMod E", {AGD: ag})
    # the new entries
    sx1 = kasm.apply(p, c, "knx1", KNX1_H, SEMXN1, {})
    sx2 = kasm.apply(p, c, "knx2", KIOTA_C, SEMXN2, {})
    nV = p.st("dmex", [p.st("fvex", [], "( 1st ` D ) e. _V")], "%s e. _V" % NF)
    mV = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` D ) ) e. _V")], "%s e. _V" % Mm)
    oV = p.st("rabex", [mV], "%s e. _V" % ORC)
    rn = lambda X, dV: p.st("rnex", [p.st("mptex", [dV], "%s e. _V" % X[4:])], "%s e. _V" % X)
    mpN = c.st("syl", [g("N e. _V"), p.st("mptexg", [], "( N e. _V -> %s e. _V )" % XNF[4:])], "%s e. _V" % XNF[4:])
    fV = c.st("syl", [mpN, p.st("rnexg", [], "( %s e. _V -> %s e. _V )" % (XNF[4:], XNF))], "%s e. _V" % XNF)
    U2 = "( %s u. %s )" % (XNF, XNC)
    u2V = c.st("unexd", [fV, c.st("a1i", [rn(XNC, oV)], "%s e. _V" % XNC)], "%s e. _V" % U2)
    x1V = c.st("unexd", [u2V, c.st("a1i", [rn(XNR, nV)], "%s e. _V" % XNR)], "%s e. _V" % XN1)
    x2V = rn(XN2, mV)
    EX1u = tsub(k20b.EX1, {"X": XN1})
    H1 = tinst((("T KMod E", "X e. _V"), k20b.SEMX1), {"T": "T'", "X": XN1})
    k1 = kasm.apply(p, c, "kmodx1", H1, "T' KMod %s" % EX1u, {"T' KMod E": ua, "%s e. _V" % XN1: x1V, SEMXN1: sx1})
    H2 = tinst((("T KMod E", "X e. _V"), k20b.SEMX2), {"T": "T'", "E": EX1u, "X": XN2})
    EX2u = tinst(k20b.EX2, {"E": EX1u, "X": XN2})
    k2 = kasm.apply(p, c, "kmodx2", H2, "T' KMod %s" % EX2u, {"T' KMod %s" % EX1u: k1, "%s e. _V" % XN2: c.st("a1i", [x2V], "%s e. _V" % XN2), SEMXN2: sx2})
    A1 = "( ( 1st ` E ) u. %s )" % XN1
    a1V = c.st("unexd", [c.st("a1i", [p.st("fvex", [], "( 1st ` E ) e. _V")], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = c.st("a1i", [p.st("fvex", [], "( 2nd ` E ) e. _V")], "( 2nd ` E ) e. _V")
    o1 = c.st("syl2anc", [a1V, b1V, p.st("op1stg", [], "( ( %s e. _V /\\ ( 2nd ` E ) e. _V ) -> ( 1st ` %s ) = %s )" % (A1, EX1u, A1))], "( 1st ` %s ) = %s" % (EX1u, A1))
    o2 = c.st("syl2anc", [a1V, b1V, p.st("op2ndg", [], "( ( %s e. _V /\\ ( 2nd ` E ) e. _V ) -> ( 2nd ` %s ) = ( 2nd ` E ) )" % (A1, EX1u))], "( 2nd ` %s ) = ( 2nd ` E )" % EX1u)
    st = "T' KMod %s" % EX2u
    r1, st = rw(p, c, k2, st, o1, "( 1st ` %s )" % EX1u, A1)
    r2, st = rw(p, c, r1, st, o2, "( 2nd ` %s )" % EX1u, "( 2nd ` E )")
    assert st == KNMOD_C, st[:300]
    p.done()


if __name__ == "__main__":
    gen_knx1()
    gen_knx2()
    gen_knmod()
    open("k86c.msrc", "w").write("\n".join(kh.L) + "\n")
