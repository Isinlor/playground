#!/usr/bin/env python3
"""Step 4d (k66, second part): ktoin, KTo's into direction over all coherent
trees of the auxiliary block (v1).  Every coherent tree whose root former is
auxiliary converts into its former's template value at ` Z ` : ` kmcoind `
over the class ` HS ` of such trees, with ` ktoin1 ` at each label.  The
block-level hypotheses are k42n's (` kmvrbrec `'s, with the per-constructor
data quantified over ` m ` ); the nested data of an auxiliary former are
quantified over its constructors under ` -. ( Os ` m ) e. N ` , with the
recorded block ` ( W ` e ) ` , level list ` ( V ` e ) ` and argument
` ( R ` e ) ` of each former ` e ` and the constructor indices ` ( M ` m ) ` .
` tree_kto ` (also used by k67) builds ktoin1's context at any label whose
children are coherent trees in ` HS ` .  Writes k66b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k57a import leaves_of
from k13b import D1, D2, D3, up, trep
from k13c import ral_intro, rsp_at
from k24a import ROOT
from k40a import MLB as LB, MBR as BR, MRX as RX, MCX as CX, MWT as WT, MCO as CO, MRXbody, MCXbody, TGK
from k41h import Os
import k40d
from k40c import LBX as LBXc
from k42h import TGF
import k42n
from k42d import HF, RPJ, PRs, Mm
from k64a import V1, KTO, GDEF, BRH, TRH, TREES
from k65b import C4, SDI
from k65c import KTOIN1_H, KTOIN1_C2, KTOV, PFX
from k66a import KBR0_H, KBR0_C
del kh.L[:]

HC = ("S e. %s" % D1, "T e. %s" % D3, "D e. _V")
LBt, BRt, WTt, COt = LB("D", "S", "T", "Z"), BR("D", "S", "T", "Z"), WT("D", "S", "T", "Z"), CO("D", "S", "T", "Z")
RXt = lambda a: RX("D", "S", "T", "Z", a)
CXt = lambda x: CX("D", "S", "T", "Z", x)
KIC = lambda e: "( ( KI ` ( C ` %s ) ) ` <. S , <. Z , U >. >. )" % e
RF = lambda w: "( 1st ` %s )" % RXt(ROOT(w))
HPROP = lambda w: "( -. %s e. N -> %s e. %s )" % (RF(w), KTO(w), KIC(RF(w)))
HS = "{ w | %s }" % HPROP("w")
SDIm = lambda m: "( j e. _om |-> ( ( KEv ` ( ( V ` %s ) ` j ) ) ` S ) )" % Os(m)
SUBm = lambda m: {"J": m, "E": "( W ` %s )" % Os(m), "I": "( V ` %s )" % Os(m), "A": "( R ` %s )" % Os(m), "L": SDIm(m), "O": "( M ` %s )" % m}
OPEN, CLOSE = ("(", "<.", "{", "["), (")", ">.", "}", "]")
BAa = lambda a: "( %s \" { %s } )" % (BRt, a)
LLa = lambda a, g, y: "LamL %s e. %s ( %s ` %s )" % (y, BAa(a), g, y)
CONDa = lambda a, g: "A. b e. %s %s = %s" % (BAa(a), RXt(ROOT("( %s ` b )" % g)), CXt("<. %s , b >." % a))

# the per-constructor leaves of ktoin1's context that do not mention the tree
_PJ = set(k42n.PJL)
# the per-constructor block-level hypotheses that KTo's facts use: k42n's without the minor premises' typing ` MJh ` (KTo does not depend on the recursor's values)
PJL0 = [l for l in k42n.PJL if l != k42n.MJh]
_PA0 = [k42n.PJm(l) for l in PJL0]
assert len(_PA0) == 16 and all("H" not in l.split() for l in _PA0)
PJALL0 = ((tuple(_PA0[0:3]), tuple(_PA0[3:6]), tuple(_PA0[6:9])), (tuple(_PA0[9:11]), tuple(_PA0[11:13])), tuple(_PA0[13:16]))
_FIX = set(["J e. %s" % Mm, "L = %s" % SDI, "( M ` J ) = O", "E e. _V"])
NL = []
for _l in leaves_of(KTOIN1_H):
    _t = set(_l.split())
    if _t & set(["J", "E", "I", "A", "L", "O"]) and not _t & set(["X", "F", "G"]) and _l not in _PJ and _l not in _FIX and _l not in NL:
        NL.append(_l)
NALLm = lambda l: "A. m e. %s ( -. %s e. N -> %s )" % (Mm, Os("m"), tinst(l, SUBm("m")))


def nest(xs):
    """a nested tuple (2-3 per level) holding the strings xs"""
    if len(xs) == 1:
        return xs[0]
    if len(xs) <= 3:
        return tuple(xs)
    k = (len(xs) + 2) // 3
    return tuple(nest(xs[i:i + k]) for i in range(0, len(xs), k))


CEX = "A. e e. dom ( 1st ` D ) ( -. e e. N -> ( C ` e ) e. KEx )"
KTOIN_H = ((k42n.HA0, k42n.HN0), ("Z e. %s" % D2, PJALL0), ((("N e. _V", "M e. _V"), (CEX, "-. %s" % PRs)), nest([NALLm(l) for l in NL])))
KTOIN_C = "%s C_ %s" % (COt, HS)


def top_op(s):
    """the components of the ordered pair written s"""
    t = s.split()
    assert t[0] == "<." and t[-1] == ">."
    d, cut = 0, []
    for i in range(1, len(t) - 1):
        d += (t[i] in OPEN) - (t[i] in CLOSE)
        if t[i] == "," and d == 0:
            cut.append(i)
    assert len(cut) == 1, s[:200]
    return " ".join(t[1:cut[0]]), " ".join(t[cut[0] + 1:-1])


def mpt_dom(s):
    """the domain of the maps-to written s"""
    t = s.split()
    assert t[0] == "(" and t[2] == "e."
    d, cut = 0, []
    for i in range(3, len(t)):
        d += (t[i] in OPEN) - (t[i] in CLOSE)
        if t[i] == "|->" and d == 0:
            cut.append(i)
    assert len(cut) >= 1, s[:200]
    return " ".join(t[3:cut[0]])


def fst_pair(p, c, lab, lhs, pair):
    """from ( c.H -> lhs = pair ) with pair = <. ( F ` x ) , ( i e. ( G ` y ) |-> B ) >. get ( c.H -> ( 1st ` lhs ) = ( F ` x ) )"""
    a1, b1 = top_op(pair)
    av = p.st("fvex", [], "%s e. _V" % a1)
    bv = p.st("mptex", [p.st("fvex", [], "%s e. _V" % mpt_dom(b1))], "%s e. _V" % b1)
    return c.st("eqtrd", [c.st("fveq2d", [lab], "( 1st ` %s ) = ( 1st ` %s )" % (lhs, pair)), c.st("a1i", [p.st("op1st", [av, bv], "( 1st ` %s ) = %s" % (pair, a1))], "( 1st ` %s ) = %s" % (pair, a1))],
                "( 1st ` %s ) = %s" % (lhs, a1))


def fresh(*ss):
    used = set()
    for s in ss:
        used |= set(s.split())
    return [v for v in ("t", "z", "f", "n", "p", "q", "c", "d", "l", "t0", "z0", "d0", "l0") if v not in used]


class Glob:
    """labels in the context c of ktoin's hypotheses"""

    def __init__(self, p, c):
        g = c.get
        self.p, self.c = p, c
        self.sZ = g("Z e. %s" % D2)
        self.H1 = "( ( %s /\\ %s /\\ %s ) /\\ Z e. %s )" % (HC + (D2,))
        self.sH1 = c.st("jca", [c.st("3jca", [g(x) for x in HC], "( %s /\\ %s /\\ %s )" % HC), self.sZ], self.H1)
        self.wtl = kasm.apply(p, c, "kmwtlw", k40d.WTH, "%s e. LW" % WTt, {})
        self.cos = c.st("syl", [self.sH1, p.st("kmcoss", [], "( %s -> %s C_ %s )" % (self.H1, COt, WTt))], "%s C_ %s" % (COt, WTt))
        self.vD = g("D e. _V")
        self.vS, self.vT, self.vZ = c.st("elexd", [g(HC[0])], "S e. _V"), c.st("elexd", [g(HC[1])], "T e. _V"), c.st("elexd", [self.sZ], "Z e. _V")


def child_rf(G0, cx, cv, chv, a, g, cnd, t, bB, aV):
    """in cv (extending cx; chv: the chain of contexts from G0.c to cv, through cx), from cnd : ( cx.H -> CONDa ( a , g ) ) and
    bB : ( cv.H -> <. t , (/) >. e. BAa ( a ) ), aV : |- a e. _V: ( cv.H -> RF ( ( g ` <. t , (/) >. ) ) = TGK ( D , ( 1st ` a ) , t ) )"""
    p = G0.p
    BA = BAa(a)
    BK_ = "<. %s , (/) >." % t
    GB = "( %s ` %s )" % (g, BK_)
    RXCX = lambda b: "%s = %s" % (RXt(ROOT("( %s ` %s )" % (g, b))), CXt("<. %s , %s >." % (a, b)))
    PRB = "<. %s , %s >." % (a, BK_)
    rx = rsp_at(p, cv, "b", BK_, BA, RXCX, up(p, cnd, CONDa(a, g), chv[chv.index(cx.H):]), bB)
    f1 = cv.st("fveq2d", [rx], "%s = ( 1st ` %s )" % (RF(GB), CXt(PRB)))
    CXb = MCXbody("D", "S", "T", "Z", PRB)
    prV = cv.st("a1i", [p.st("opex", [], "%s e. _V" % PRB)], "%s e. _V" % PRB)
    cxv = cv.st("syl2anc", [cv.st("jca", [up(p, G0.vD, "D e. _V", chv), up(p, G0.vS, "S e. _V", chv)], "( D e. _V /\\ S e. _V )"),
                            cv.st("3jca", [up(p, G0.vT, "T e. _V", chv), up(p, G0.vZ, "Z e. _V", chv), prV], "( T e. _V /\\ Z e. _V /\\ %s e. _V )" % PRB),
                            p.st("kmcxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) ) -> %s = %s )" % (PRB, CXt(PRB), CXb))], "%s = %s" % (CXt(PRB), CXb))
    f2 = fst_pair(p, cv, cxv, CXt(PRB), CXb)
    TG0 = top_op(CXb)[0]
    bV = p.st("opex", [], "%s e. _V" % BK_)
    TG1 = TG0.replace("( 1st ` %s )" % PRB, a)
    TG2 = TG1.replace("( 2nd ` %s )" % PRB, BK_)
    TG3 = TG2.replace("( 1st ` %s )" % BK_, t)
    TGt = TGK("D", "( 1st ` %s )" % a, t)
    assert TG3 == TGt, TG3[:300]
    q1 = p.st("op1st", [aV, bV], "( 1st ` %s ) = %s" % (PRB, a))
    q2 = p.st("op2nd", [aV, bV], "( 2nd ` %s ) = %s" % (PRB, BK_))
    q3 = p.st("op1st", [p.st("vex", [], "%s e. _V" % t), p.st("0ex", [], "(/) e. _V")], "( 1st ` %s ) = %s" % (BK_, t))
    e1 = p.st("ax-mp", [q1, p.st("!cong", [], "( ( 1st ` %s ) = %s -> %s = %s )" % (PRB, a, TG0, TG1))], "%s = %s" % (TG0, TG1))
    e2 = p.st("ax-mp", [q2, p.st("!cong", [], "( ( 2nd ` %s ) = %s -> %s = %s )" % (PRB, BK_, TG1, TG2))], "%s = %s" % (TG1, TG2))
    e3 = p.st("ax-mp", [q3, p.st("!cong", [], "( ( 1st ` %s ) = %s -> %s = %s )" % (BK_, t, TG2, TG3))], "%s = %s" % (TG2, TG3))
    e123 = p.st("eqtri", [p.st("eqtri", [e1, e2], "%s = %s" % (TG0, TG2)), e3], "%s = %s" % (TG0, TG3))
    rf = cv.st("eqtrd", [cv.st("eqtrd", [f1, f2], "%s = %s" % (RF(GB), TG0)), cv.st("a1i", [e123], "%s = %s" % (TG0, TGt))], "%s = %s" % (RF(GB), TGt))
    return rf


def tree_kto(G0, cx, chx, a, g, labs, memb):
    """In cx (chx: the chain of contexts from G0.c), at the label a with children g:
    labs: 'aV' a closed label of a e. _V, labels in cx of 'aL' a e. LBt, 'cnd' CONDa(a, g), 'nO' -. Os(( 1st ` a )) e. N, 'tC' ( a LWm LL ) e. COt,
    and 'gco'(cv, v, vB): a label in cv (extending cx) of ( g ` v ) e. COt from vB, of v e. BA;
    memb(cv, v, vB): a label in cv of ( g ` v ) e. HS.
    Returns the label of ( cx.H -> ( KTO(( a LWm LL )) = <. ( M ` J1 ) , ... >. /\\ KTO(( a LWm LL )) e. KIC(O1) ) )
    and that statement, and the facts of ktoin1's context (in y-form, MAP) with MAP."""
    p, c = G0.p, G0.c
    g_ = c.get
    BA = BAa(a)
    LL, LZ = LLa(a, g, "y"), LLa(a, g, "z")
    T0 = "( %s LWm %s )" % (a, LL)
    J1 = "( 1st ` %s )" % a
    O1 = Os(J1)
    GL = "LamL x e. %s %s" % (BA, KTO("( %s \" { x } )" % LL))
    MAP = dict(SUBm(J1), X=a, F=LL, G=GL)
    MAPz = dict(SUBm(J1), X=a, F=LZ, G="LamL x e. %s %s" % (BA, KTO("( %s \" { x } )" % LZ)))
    CONDg = CONDa(a, g)
    aV = labs["aV"]
    BAV = p.st("imaex", [p.st("fvex", [], "%s e. _V" % BRt)], "%s e. _V" % BA)
    LV = p.st("mp2an", [BAV, p.st("rgenw", [p.st("fvex", [], "( %s ` y ) e. _V" % g)], "A. y e. %s ( %s ` y ) e. _V" % (BA, g)),
                        p.st("lamlex", [], "( ( %s e. _V /\\ A. y e. %s ( %s ` y ) e. _V ) -> %s e. _V )" % (BA, BA, g, LL))], "%s e. _V" % LL)
    Ln = lambda lab, st: up(p, lab, st, chx)
    aL, cnd, nO, tC = labs["aL"], labs["cnd"], labs["nO"], labs["tC"]
    # ktoin1 keeps y apart from F: its F binds z
    yz = p.st("cbvlamlv", [p.st("!cong", [], "( y = z -> ( %s ` y ) = ( %s ` z ) )" % (g, g))], "%s = %s" % (LL, LZ))
    # LL is a tree
    fn = p.st("lwmfun", [aV, LV], "( %s \" { 1o } ) = %s" % (T0, LL))
    tW = cx.st("sseldd", [Ln(G0.cos, "%s C_ %s" % (COt, WTt)), tC], "%s e. %s" % (T0, WTt))
    t0L = cx.st("syl2anc", [Ln(G0.wtl, "%s e. LW" % WTt), tW, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (WTt, T0, WTt, T0))], "%s e. LW" % T0)
    imL = cx.st("syl", [t0L, p.st("kuima", [], "( %s e. LW -> ( %s \" { 1o } ) e. LW )" % (T0, T0))], "( %s \" { 1o } ) e. LW" % T0)
    llL = cx.st("eqeltrrd", [cx.st("a1i", [fn], "( %s \" { 1o } ) = %s" % (T0, LL)), imL], "%s e. LW" % LL)
    # the label's constructor and the per-constructor facts
    KLC = "( %s e. %s /\\ ( 2nd ` %s ) e. %s )" % (J1, Mm, a, trep(LBXc("c"), "c", J1))
    kl = cx.st("syl3anc", [cx.st("3jca", [Ln(g_(x), x) for x in HC], "( %s /\\ %s /\\ %s )" % HC), Ln(G0.sZ, "Z e. %s" % D2), aL,
                           p.st("kmlbel", [], "( ( ( S e. %s /\\ T e. %s /\\ D e. _V ) /\\ Z e. %s /\\ %s e. %s ) -> %s )" % (D1, D3, D2, a, LBt, KLC))], KLC)
    jm = cx.st("simpld", [kl], "%s e. %s" % (J1, Mm))
    fx = {"%s e. %s" % (J1, Mm): jm, "%s e. %s" % (a, LBt): aL}
    need = set(leaves_of(tinst(KTOIN1_H, MAP)))
    assert TGF in k42n.PJL and tinst(TGF, {"J": J1}) in need
    for l in [l_ for l_ in PJL0 if tinst(l_, {"J": J1}) in need]:
        fx[tinst(l, {"J": J1})] = rsp_at(p, cx, "m", J1, Mm, lambda m, l=l: tinst(l, {"J": m}), Ln(g_(k42n.PJm(l)), k42n.PJm(l)), jm)
    for l in NL:
        im = rsp_at(p, cx, "m", J1, Mm, lambda m, l=l: "( -. %s e. N -> %s )" % (Os(m), tinst(l, SUBm(m))), Ln(g_(NALLm(l)), NALLm(l)), jm)
        fx[tinst(l, MAP)] = cx.st("mpd", [nO, im], tinst(l, MAP))
    for e in ("%s = %s" % (J1, J1), "%s = %s" % (SDIm(J1), SDIm(J1)), "( M ` %s ) = ( M ` %s )" % (J1, J1), "%s = %s" % (GL, GL)):
        fx[e] = cx.st("a1i", [p.st("eqid", [], e)], e)
    fx["( W ` %s ) e. _V" % O1] = cx.st("a1i", [p.st("fvex", [], "( W ` %s ) e. _V" % O1)], "( W ` %s ) e. _V" % O1)
    assert tinst(GDEF, MAP) == "%s = %s" % (GL, GL) and tinst("L = %s" % SDI, MAP) == "%s = %s" % (SDIm(J1), SDIm(J1))
    fx["%s e. LW" % LL] = llL

    def beta(cv, v, vB):
        """( LL " { v } ) = ( g ` v )"""
        return cv.st("syl", [vB, p.st("lamlbeta", [p.st("!cong", [], "( y = %s -> ( %s ` y ) = ( %s ` %s ) )" % (v, g, g, v))], "( %s e. %s -> ( %s \" { %s } ) = ( %s ` %s ) )" % (v, BA, LL, v, g, v))],
                     "( %s \" { %s } ) = ( %s ` %s )" % (LL, v, g, v))

    g_co = labs["gco"]
    HFi, C4i = tinst(HF, MAP), tinst(C4, MAP)
    v1 = fresh(cx.H, HS, LL, GL, HFi, C4i, tstr(tinst(KTOIN1_H, MAP)), tstr(tinst(KBR0_H, MAP)))[0]
    chv = lambda cv: chx + [cv.H]
    # HF: the branches' trees are coherent with the right root indices
    HFb = HFi[len("A. b e. %s " % BA):]
    assert HFi == "A. b e. %s %s" % (BA, HFb)
    RXCX = lambda b: "%s = %s" % (RXt(ROOT("( %s ` %s )" % (g, b))), CXt("<. %s , %s >." % (a, b)))
    assert CONDg == "A. b e. %s %s" % (BA, RXCX("b"))

    def in_hf(cv):
        vB = cv.get("%s e. %s" % (v1, BA))
        rx = rsp_at(p, cv, "b", v1, BA, RXCX, up(p, cnd, CONDg, [cx.H, cv.H]), vB)
        GC = "( ( %s ` %s ) e. %s /\\ %s )" % (g, v1, COt, RXCX(v1))
        cj = cv.st("jca", [g_co(cv, v1, vB), rx], GC)
        BV = tsub(HFb, {"b": v1})
        bi = cv.st("syl", [beta(cv, v1, vB), p.st("!cong", [], "( ( %s \" { %s } ) = ( %s ` %s ) -> ( %s <-> %s ) )" % (LL, v1, g, v1, BV, GC))], "( %s <-> %s )" % (BV, GC))
        return cv.st("mpbird", [cj, bi], BV)
    fx[HFi] = ral_intro(p, cx, "b", v1, BA, lambda b: tsub(HFb, {"b": b}), in_hf)
    # TRH and PFX: the branches' trees are trees
    TRi = tinst(TRH, MAP)
    assert TRi == "A. b e. %s ( %s \" { b } ) e. %s" % (BA, LL, TREES)

    def g_tr(cv, vB):
        return cv.st("sseldd", [up(p, G0.cos, "%s C_ %s" % (COt, WTt), chv(cv)), g_co(cv, v1, vB)], "( %s ` %s ) e. %s" % (g, v1, TREES))

    def in_tr(cv):
        vB = cv.get("%s e. %s" % (v1, BA))
        return cv.st("eqeltrd", [beta(cv, v1, vB), g_tr(cv, vB)], "( %s \" { %s } ) e. %s" % (LL, v1, TREES))
    fx[TRi] = ral_intro(p, cx, "b", v1, BA, lambda b: "( %s \" { %s } ) e. %s" % (LL, b, TREES), in_tr)
    ga = ral_intro(p, cx, "y", v1, BA, lambda y: "( %s ` %s ) e. %s" % (g, y, TREES), lambda cv: g_tr(cv, cv.get("%s e. %s" % (v1, BA))))
    PFi = tinst(PFX, MAP)
    assert PFi == "%s e. PiL y e. %s %s" % (LL, BA, TREES)
    baV = cx.st("a1i", [p.st("imaex", [p.st("fvex", [], "%s e. _V" % BRt)], "%s e. _V" % BA)], "%s e. _V" % BA)
    fx[PFi] = cx.st("syl2anc", [baV, ga, p.st("lamlpi", [], "( ( %s e. _V /\\ A. y e. %s ( %s ` y ) e. %s ) -> %s )" % (BA, BA, g, TREES, PFi))], PFi)
    # BRH: the recursive fields' branches exist
    BRi = tinst(BRH, MAP)
    RPJ1 = tinst(RPJ, MAP)
    assert BRi == "A. k e. %s <. k , (/) >. e. %s" % (RPJ1, BA)

    def kbr(cv, t, tR):
        Hk = tinst(KBR0_H, dict(MAP, K=t))
        nk = set(leaves_of(Hk))
        fk = dict((k, up(p, v, k, [cx.H, cv.H])) for k, v in fx.items() if k in nk)
        fk["%s e. %s" % (t, RPJ1)] = tR
        miss = kasm.missing(cv, Hk, fk)
        assert not miss, [x[:150] for x in miss]
        return kasm.apply(p, cv, "kbr0k", Hk, tinst(KBR0_C, dict(MAP, K=t)), fk)
    fx[BRi] = ral_intro(p, cx, "k", v1, RPJ1, lambda k: "<. %s , (/) >. e. %s" % (k, BA), lambda cv: kbr(cv, v1, cv.get("%s e. %s" % (v1, RPJ1))))
    # C4: the recursive fields' trees convert into their targets
    C4b = C4i[len("A. k e. %s " % RPJ1):]
    assert C4i == "A. k e. %s %s" % (RPJ1, C4b)
    TGFi = tinst(TGF, {"J": J1})
    TGFb = TGFi[len("A. k e. %s " % RPJ1):]
    assert TGFi == "A. k e. %s %s" % (RPJ1, TGFb)

    def in_c4(cv):
        t = v1
        tR = cv.get("%s e. %s" % (t, RPJ1))
        BK_ = "<. %s , (/) >." % t
        bB = kbr(cv, t, tR)
        lb = beta(cv, BK_, bB)
        GB = "( %s ` %s )" % (g, BK_)
        gh = memb(cv, BK_, bB)
        el = cv.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % GB),
                                          p.st("elabg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (GB, HPROP("w"), HPROP(GB)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (GB, GB, HS, HPROP(GB)))],
                           "( %s e. %s <-> %s )" % (GB, HS, HPROP(GB)))], "( %s e. %s <-> %s )" % (GB, HS, HPROP(GB)))
        hp = cv.st("mpbid", [gh, el], HPROP(GB))
        TGt = TGK("D", J1, t)
        rf = child_rf(G0, cx, cv, chv(cv), a, g, cnd, t, bB, aV)
        HP2 = HPROP(GB).replace(RF(GB), TGt)
        hp2 = cv.st("mpbid", [hp, cv.st("syl", [rf, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (RF(GB), TGt, HPROP(GB), HP2))], "( %s <-> %s )" % (HPROP(GB), HP2))], HP2)
        HP3 = "( -. %s e. N -> %s e. %s )" % (TGt, KTO("( %s \" { %s } )" % (LL, BK_)), KIC(TGt))
        hp3 = cv.st("mpbird", [hp2, cv.st("syl", [lb, p.st("!cong", [], "( ( %s \" { %s } ) = %s -> ( %s <-> %s ) )" % (LL, BK_, GB, HP3, HP2))], "( %s <-> %s )" % (HP3, HP2))], HP3)
        assert tsub(TGFb, {"k": t}) == "%s e. dom ( 1st ` D )" % TGt
        tgD = rsp_at(p, cv, "k", t, RPJ1, lambda k: tsub(TGFb, {"k": k}), up(p, fx[TGFi], TGFi, [cx.H, cv.H]), tR)
        kx = rsp_at(p, cv, "e", TGt, "dom ( 1st ` D )", lambda e: "( -. %s e. N -> ( C ` %s ) e. KEx )" % (e, e), up(p, g_(CEX), CEX, chv(cv)), tgD)
        return cv.st("jcad", [hp3, kx], tsub(C4b, {"k": t}))
    fx[C4i] = ral_intro(p, cx, "k", v1, RPJ1, lambda k: tsub(C4b, {"k": k}), in_c4)
    # ktoin1 in z-form, then back
    fz = {}
    for k, v in fx.items():
        if LL in k:
            kz = k.replace(LL, LZ)
            fz[kz] = cx.st("sylib", [v, p.st("ax-mp", [yz, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (LL, LZ, k, kz))], "( %s <-> %s )" % (k, kz))], kz)
        else:
            fz[k] = v
    Hs = tinst(KTOIN1_H, MAPz)
    miss = kasm.missing(cx, Hs, fz)
    assert not miss, [x[:150] for x in miss]
    KZ = tinst(KTOIN1_C2, MAPz)
    KY = KZ.replace(LZ, LL)
    assert KY == "( %s = %s /\\ %s e. %s )" % (KTO(T0), tinst(KTOV, MAP), KTO(T0), KIC(O1))
    kz_ = kasm.apply(p, cx, "ktoin1", Hs, KZ, fz)
    ky = cx.st("sylibr", [kz_, p.st("ax-mp", [yz, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (LL, LZ, KY, KZ))], "( %s <-> %s )" % (KY, KZ))], KY)
    return ky, KY, fx, MAP


def gen_cbvlamlv():
    p = P("cbvlamlv", "Change the bound variable of a lambda.", hyps=["cbvlamlv.1 |- ( x = y -> B = C )"])
    e = p.st("xpeq12d", [p.st("sneq", [], "( x = y -> { x } = { y } )"), "cbvlamlv.1"], "( x = y -> ( { x } X. B ) = ( { y } X. C ) )")
    iu = p.st("cbviunv", [e], "U_ x e. A ( { x } X. B ) = U_ y e. A ( { y } X. C )")
    p.st("3eqtr4i", [iu, p.st("df-laml", [], "LamL x e. A B = U_ x e. A ( { x } X. B )"), p.st("df-laml", [], "LamL y e. A C = U_ y e. A ( { y } X. C )")], "LamL x e. A B = LamL y e. A C")
    p.done()


def gen_ktoin():
    p = P("ktoin", "v1: every coherent tree of the auxiliary block whose root former is auxiliary converts into its former's template value.")
    c = Ctx(p, KTOIN_H)
    g = c.get
    assert not set(c.H.split()) & set(["a", "g"])
    assert TREES == WTt
    G0 = Glob(p, c)
    BA = BAa("a")
    CI = "( %s i^i %s )" % (COt, HS)
    LL = LLa("a", "g", "y")
    T0 = "( a LWm %s )" % LL
    O1 = Os("( 1st ` a )")
    CONDg = CONDa("a", "g")
    BODY = "( %s -> %s e. %s )" % (CONDg, T0, CI)
    CL = "A. a e. %s A. g e. ( %s ^m %s ) %s" % (LBt, CI, BA, BODY)
    coV = p.st("fvex", [], "%s e. _V" % COt)
    LV = p.st("lwtftex", [p.st("fvex", [], "%s e. _V" % BRt)], "%s e. _V" % LL)
    aV = p.st("vex", [], "a e. _V")
    MSS = "( %s ^m %s ) C_ ( %s ^m %s )" % (CI, BA, COt, BA)
    mss = p.st("mp2an", [coV, p.st("inss1", [], "%s C_ %s" % (CI, COt)), p.st("mapss", [], "( ( %s e. _V /\\ %s C_ %s ) -> %s )" % (COt, CI, COt, MSS))], MSS)
    # membership of the joined tree in HS
    rt = p.st("lwmroot2", [aV, LV], "%s = a" % ROOT(T0))
    HPA = HPROP(T0).replace(ROOT(T0), "a")
    ab = p.st("ax-mp", [rt, p.st("!cong", [], "( %s = a -> ( %s <-> %s ) )" % (ROOT(T0), HPROP(T0), HPA))], "( %s <-> %s )" % (HPROP(T0), HPA))
    elT = p.st("elabg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (T0, HPROP("w"), HPROP(T0)))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (T0, T0, HS, HPROP(T0)))
    elT3 = p.st("bitri", [p.st("ax-mp", [p.st("ovex", [], "%s e. _V" % T0), elT], "( %s e. %s <-> %s )" % (T0, HS, HPROP(T0))), ab], "( %s e. %s <-> %s )" % (T0, HS, HPA))
    RXa = RXt("a")
    RA1 = "( 1st ` %s )" % RXa
    HPO = HPA.replace(RA1, O1)

    def in_a(ca):
        def in_g(cg):
            cc = Ctx(p, (cg.t, CONDg))
            chc = [c.H, ca.H, cg.H, cc.H]
            Lc = lambda lab, st: up(p, lab, st, chc)
            aL = up(p, ca.get("a e. %s" % LBt), "a e. %s" % LBt, [ca.H, cg.H, cc.H])
            gM = up(p, cg.get("g e. ( %s ^m %s )" % (CI, BA)), "g e. ( %s ^m %s )" % (CI, BA), [cg.H, cc.H])
            cnd = cc.get(CONDg)
            gC = cc.st("sseldd", [cc.st("a1i", [mss], MSS), gM], "g e. ( %s ^m %s )" % (COt, BA))
            KH = "( ( %s /\\ %s /\\ %s ) /\\ ( Z e. %s /\\ a e. %s ) /\\ ( g e. ( %s ^m %s ) /\\ %s ) )" % (HC + (D2, LBt, COt, BA, CONDg))
            kh_ = cc.st("3jca", [cc.st("3jca", [Lc(g(x), x) for x in HC], "( %s /\\ %s /\\ %s )" % HC),
                                 cc.st("jca", [Lc(G0.sZ, "Z e. %s" % D2), aL], "( Z e. %s /\\ a e. %s )" % (D2, LBt)),
                                 cc.st("jca", [gC, cnd], "( g e. ( %s ^m %s ) /\\ %s )" % (COt, BA, CONDg))], KH)
            tC = cc.st("syl", [kh_, p.st("kmcocl", [], "( %s -> %s e. %s )" % (KH, T0, COt))], "%s e. %s" % (T0, COt))
            gf = cc.st("elmaprd", [gM], "g : %s --> %s" % (BA, CI))
            # the tree's former: ( 1st ` RX ) = O1
            RXB = MRXbody("D", "S", "T", "Z", "a")
            rxv = cc.st("syl2anc", [cc.st("jca", [Lc(G0.vD, "D e. _V"), Lc(G0.vS, "S e. _V")], "( D e. _V /\\ S e. _V )"),
                                    cc.st("3jca", [Lc(G0.vT, "T e. _V"), Lc(G0.vZ, "Z e. _V"), cc.st("a1i", [aV], "a e. _V")], "( T e. _V /\\ Z e. _V /\\ a e. _V )"),
                                    p.st("kmrxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ a e. _V ) ) -> %s = %s )" % (RXa, RXB))],
                         "%s = %s" % (RXa, RXB))
            rx1 = fst_pair(p, cc, rxv, RXa, RXB)
            assert top_op(RXB)[0] == O1
            # the auxiliary case
            cn = Ctx(p, (cc.t, "-. %s e. N" % O1))
            chn = chc + [cn.H]
            Lcn = lambda lab, st: up(p, lab, st, [cc.H, cn.H])
            gfn = Lcn(gf, "g : %s --> %s" % (BA, CI))

            def gI(cv, v, vB):
                return cv.st("ffvelcdmd", [up(p, gfn, "g : %s --> %s" % (BA, CI), [cn.H, cv.H]), vB], "( g ` %s ) e. %s" % (v, CI))
            labs = {"aV": aV, "aL": Lcn(aL, "a e. %s" % LBt), "cnd": Lcn(cnd, CONDg), "nO": cn.get("-. %s e. N" % O1), "tC": Lcn(tC, "%s e. %s" % (T0, COt)),
                    "gco": lambda cv, v, vB: cv.st("elin1d", [gI(cv, v, vB)], "( g ` %s ) e. %s" % (v, COt))}
            ky, KY, _fx, _map = tree_kto(G0, cn, chn, "a", "g", labs, lambda cv, v, vB: cv.st("elin2d", [gI(cv, v, vB)], "( g ` %s ) e. %s" % (v, HS)))
            kt = cn.st("simprd", [ky], "%s e. %s" % (KTO(T0), KIC(O1)))
            imp = p.st("ex", [kt], "( %s -> %s )" % (cc.H, HPO))
            bi = cc.st("syl", [rx1, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (RA1, O1, HPA, HPO))], "( %s <-> %s )" % (HPA, HPO))
            hpa = cc.st("mpbird", [imp, bi], HPA)
            tH = cc.st("mpbird", [hpa, cc.st("a1i", [elT3], "( %s e. %s <-> %s )" % (T0, HS, HPA))], "%s e. %s" % (T0, HS))
            tI = cc.st("elind", [tC, tH], "%s e. %s" % (T0, CI))
            return p.st("ex", [tI], "( %s -> %s )" % (cg.H, BODY))
        return ral_intro(p, ca, "g", "g", "( %s ^m %s )" % (CI, BA), lambda gg: BODY, in_g)
    cl = ral_intro(p, c, "a", "a", LBt, lambda a: "A. g e. ( %s ^m %s ) %s" % (CI, BA, BODY), in_a)
    c.st("syl2anc", [G0.sH1, cl, p.st("kmcoind", [], "( ( %s /\\ %s ) -> %s C_ %s )" % (G0.H1, CL, COt, HS))], KTOIN_C)
    p.done()


if __name__ == "__main__":
    gen_cbvlamlv()
    gen_ktoin()
    open("k66b.msrc", "w").write("\n".join(kh.L) + "\n")
