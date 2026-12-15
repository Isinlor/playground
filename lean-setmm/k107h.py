#!/usr/bin/env python3
"""v3 (k107, eighth part): the restored iota rule at the restored constant
values.  kex4: an expression whose tag is that of a lambda is one, with its
parts expressions.  krstbl1, krstbf1: with one parameter, a lambda (a
product) whose binder type mentions no template name and whose body
satisfies ` KPo ` at depth ` (/) ` takes, restored, at the tail ` R0 ` and
the constant values ` T ` , the value of the original at ` T ` updated by
the curried templates ` TT1 ` (the binder type is left alone, ` krstid ` ,
and has the same value at ` T ` and ` TT1 ` , ` kinmo ` ; the body's
valuations ` R0 ` extended by a value of the binder type are reached
through the parameter's binder of ` X ` when that binder type has the same
values, ` kxt0r ` , ` kxtcons ` , so ` krstsem1 ` applies).  krmiorstwp
(the v3 copy of k97b): the restored rule ` J ` holds at the new constant
values ` T' ` at every tail, when the restored constant values ` V ` are
` T' ` updated by the curried templates: at the tail ` R0 ` by krstbl1 and
krstbf1 at the rule's sides and type (lambdas and a product over the
parameter), at the other tails because the restored terms are closed
( ` krstcl1 ` , ` kdefcl0 ` ).  Writes k107h.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import cases, tag_of, vexl, up, rw, eq_sub, D1, D2, D3, OMM, KPS
from k13c import ral_intro, rsp_at
from k16a import DM
from k24a import KXT
from k44v import pick
from k61b import tag_ne, texl, ym_pw
from k71b import DQ, R0, KIv, TM
from k79b import KXTCONS_H, KXTCONS_C
from k104b import TR1, TT1, IFo1, FSo1, TC1, NQ1, LVL, KPO, KPX, SHF, TYP, KA1, KRSTMD1_H, KRSTMD1_C, KRSTSEM1_H, KRSTSEM1_C
from k107g import TMo, TCo, KRSTCL1_C, PHC1
import k45e
import k45f
from k107f import KRMIOTRF_H, KRMIOTRF_C, IOFm, WS
del kh.L[:]


# ------------------------------------------------------------------ kex4
def gen_kex4():
    INV = lambda w: "( %s = <. 4o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >. /\\ ( ( 1st ` ( 2nd ` %s ) ) e. KEx /\\ ( 2nd ` ( 2nd ` %s ) ) e. KEx ) )" % (w, w, w, w, w)
    PH = lambda w: "( ( 1st ` %s ) = 4o -> %s )" % (w, INV(w))

    def case(p, c, w, hs):
        t = tag_of(w)
        inner = " ".join(w.split()[3:-1])
        cex = hs[0] if len(hs) == 1 else p.st("opex", [], "%s e. _V" % inner)
        o1 = p.st("op1st", [texl(p, t), cex], "( 1st ` %s ) = %s" % (w, t))
        if t != "4o":
            q = p.st("eqeq1i", [o1], "( ( 1st ` %s ) = 4o <-> %s = 4o )" % (w, t))
            n2 = p.st("mtbir", [p.st("neii", [tag_ne(p, t, "4o")], "-. %s = 4o" % t), q], "-. ( 1st ` %s ) = 4o" % w)
            return c.st("a1i", [p.st("pm2.21i", [n2], PH(w))], PH(w))
        o2 = p.st("op2nd", [texl(p, t), cex], "( 2nd ` %s ) = <. a , b >." % w)
        f3 = p.st("eqtri", [p.st("fveq2i", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. a , b >. )" % w), p.st("op1st", [vexl(p, "a"), vexl(p, "b")], "( 1st ` <. a , b >. ) = a")],
                  "( 1st ` ( 2nd ` %s ) ) = a" % w)
        g3 = p.st("eqtri", [p.st("fveq2i", [o2], "( 2nd ` ( 2nd ` %s ) ) = ( 2nd ` <. a , b >. )" % w), p.st("op2nd", [vexl(p, "a"), vexl(p, "b")], "( 2nd ` <. a , b >. ) = b")],
                  "( 2nd ` ( 2nd ` %s ) ) = b" % w)
        h1 = p.st("opeq12i", [f3, g3], "<. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. = <. a , b >." % (w, w))
        h2 = p.st("opeq2i", [h1], "<. 4o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >. = %s" % (w, w, w))
        ka_ = c.st("a1i", [p.st("eqcomi", [h2], "%s = <. 4o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >." % (w, w, w))],
                   "%s = <. 4o , <. ( 1st ` ( 2nd ` %s ) ) , ( 2nd ` ( 2nd ` %s ) ) >. >." % (w, w, w))
        y1 = c.st("sylibr", [c.get("a e. KEx"), p.st("eleq1i", [f3], "( ( 1st ` ( 2nd ` %s ) ) e. KEx <-> a e. KEx )" % w)], "( 1st ` ( 2nd ` %s ) ) e. KEx" % w)
        y2 = c.st("sylibr", [c.get("b e. KEx"), p.st("eleq1i", [g3], "( ( 2nd ` ( 2nd ` %s ) ) e. KEx <-> b e. KEx )" % w)], "( 2nd ` ( 2nd ` %s ) ) e. KEx" % w)
        z = c.st("jca", [ka_, c.st("jca", [y1, y2], "( ( 1st ` ( 2nd ` %s ) ) e. KEx /\\ ( 2nd ` ( 2nd ` %s ) ) e. KEx )" % (w, w))], INV(w))
        return c.st("a1d", [z], PH(w))
    p, r = cases("kex4", "An expression whose tag is that of a lambda is one, with its parts expressions.", "T.", PH, case)
    p.st("mpan", [p.st("tru", [], "T."), r], "( A e. KEx -> %s )" % PH("A"))
    p.done()


# ------------------------------------------------------------------ krstbl1 , krstbf1
YM = "( _om \\ dom M )"
NMA = "( ( KNm ` A ) ` %s ) = 1o" % YM
KPOB = "%s = 1o" % KPO("B", "(/)")
DMA = "%s = %s" % (KIv("A", "S", R0, "T"), KIv(DM("X", "(/)"), LVL, R0, "T"))
KB1_H = (KA1, ("A e. KEx", "B e. KEx"), (NMA, KPOB, DMA))
EB = lambda t: "<. %s , <. A , B >. >." % t
KB1_C = lambda t: "%s = %s" % (KIv(TR1(EB(t)), "S", R0, "T"), KIv(EB(t), "S", R0, TT1))
KBN = {"4o": "krstbl1", "5o": "krstbf1"}


def gen_krstb1(t):
    name = KBN[t]
    what = "lambda" if t == "4o" else "product"
    p = P(name, "With one parameter, a %s whose binder type mentions no template name and whose body's template names occur applied to the bound variable takes, restored, at the tail ` R0 ` the value of the original at the curried templates, when the binder type has the values of the parameter's binder of ` X ` ." % what,
          hyps=["%s.1 |- A e. _V" % name, "%s.2 |- B e. _V" % name])
    hs = ["%s.1" % name, "%s.2" % name]
    c = Ctx(p, KB1_H)
    g = c.get
    E = EB(t)
    S3 = "<. %s , <. %s , %s >. >." % (t, TR1("A"), TR1("B"))
    one = c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
    mD, aK = g("M e. %s" % DQ), g("A e. KEx")
    nq = c.st("jca", [one, mD], NQ1)
    e0 = c.st("syl", [nq, p.st("krst%sp" % ("l" if t == "4o" else "f"), hs, "( %s -> %s = %s )" % (NQ1, TR1(E), S3))], "%s = %s" % (TR1(E), S3))
    # the binder type is left alone
    KIDH = "( ( 1o e. _om /\\ A e. KEx ) /\\ M e. %s )" % DQ
    PHI = "( %s -> %s = A )" % (NMA, TR1("A"))
    ta = c.st("mpd", [g(NMA), c.st("syl", [c.st("jca", [c.st("jca", [one, aK], "( 1o e. _om /\\ A e. KEx )"), mD], KIDH), p.st("krstid", [], "( %s -> %s )" % (KIDH, PHI))], PHI)], "%s = A" % TR1("A"))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    sS, tD, xK, kpx, lO = g("S e. %s" % D1), g("T e. %s" % D3), g("X e. KEx"), g(KPX), g("L e. %s" % OMM)
    tm = c.st("syl", [c.st("jca", [c.st("jca", [g(TM), tD], "( %s /\\ T e. %s )" % (TM, D3)), c.st("jca", [xK, kpx], "( X e. KEx /\\ %s )" % KPX)], tstr(KRSTMD1_H)),
                      p.st("krstmd1", [], "( %s -> %s )" % (tstr(KRSTMD1_H), KRSTMD1_C))], KRSTMD1_C)
    V3T = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)
    V3U = "( S e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, R0, D2, TT1, D3)
    v3t, v3u = c.st("3jca", [sS, r0, tD], V3T), c.st("3jca", [sS, r0, tm], V3U)
    B_ = "LamL" if t == "4o" else "PiL"
    lem = "kilt" if t == "4o" else "kift"
    DT = "( %s i^i LW )" % KIv(TR1("A"), "S", R0, "T")
    DU = "( %s i^i LW )" % KIv("A", "S", R0, TT1)
    GY = "( %s KCons y )" % R0
    BD_ = lambda x, tt: KIv(x, "S", GY, tt)
    LHS, RHS = KIv(TR1(E), "S", R0, "T"), KIv(E, "S", R0, TT1)
    vTa, vTb = p.st("fvex", [], "%s e. _V" % TR1("A")), p.st("fvex", [], "%s e. _V" % TR1("B"))
    l1 = c.st("fveq1d", [c.st("fveq2d", [e0], "( KI ` %s ) = ( KI ` %s )" % (TR1(E), S3))], "%s = %s" % (LHS, KIv(S3, "S", R0, "T")))
    LT = "%s y e. %s %s" % (B_, DT, BD_(TR1("B"), "T"))
    LTU = "%s y e. %s %s" % (B_, DT, BD_("B", TT1))
    LU = "%s y e. %s %s" % (B_, DU, BD_("B", TT1))
    a1 = c.st("syl", [v3t, p.st(lem, [vTa, vTb], "( %s -> %s = %s )" % (V3T, KIv(S3, "S", R0, "T"), LT))], "%s = %s" % (KIv(S3, "S", R0, "T"), LT))
    a3 = c.st("syl", [v3u, p.st(lem, hs, "( %s -> %s = %s )" % (V3U, RHS, LU))], "%s = %s" % (RHS, LU))
    # the binder type's value at T and at TT1
    da = c.st("fveq1d", [c.st("fveq2d", [ta], "( KI ` %s ) = ( KI ` A )" % TR1("A"))], "%s = %s" % (KIv(TR1("A"), "S", R0, "T"), KIv("A", "S", R0, "T")))
    # kinmo's bound variable o must not occur in the updated values: rename TT1's
    TTq = tinst(TT1, {"o": "q"})
    assert "q" not in TT1.split() and "q" not in c.H.split()
    tq = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( o = q -> %s = %s )" % (IFo1("o"), IFo1("q")))], "%s = %s" % (TT1, TTq))], "%s = %s" % (TT1, TTq))
    tmq = c.st("eqeltrrd", [tq, tm], "%s e. %s" % (TTq, D3))
    ov = pick(set(c.H.split()) | set(TT1.split()) | {"q"})[0]
    AGB = lambda o: "( T ` %s ) = ( %s ` %s )" % (o, TTq, o)

    def pag(c3):
        oy = c3.get("%s e. %s" % (ov, YM))
        oO = c3.st("syl", [oy, p.st("eldifi", [], "( %s e. %s -> %s e. _om )" % (ov, YM, ov))], "%s e. _om" % ov)
        nd = c3.st("syl", [oy, p.st("eldifn", [], "( %s e. %s -> -. %s e. dom M )" % (ov, YM, ov))], "-. %s e. dom M" % ov)
        TTc = c3.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (TTq, TTq)), p.st("!cong", [], "( q = %s -> %s = %s )" % (ov, IFo1("q"), IFo1(ov))), oO,
                                c3.st("a1i", [p.st("ifex", [p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % FSo1(ov)), p.st("fvex", [], "( T ` %s ) e. _V" % ov)], "%s e. _V" % IFo1(ov))], "%s e. _V" % IFo1(ov))],
                      "( %s ` %s ) = %s" % (TTq, ov, IFo1(ov)))
        ttn = c3.st("eqtrd", [TTc, c3.st("iffalsed", [nd], "%s = ( T ` %s )" % (IFo1(ov), ov))], "( %s ` %s ) = ( T ` %s )" % (TTq, ov, ov))
        return c3.st("eqcomd", [ttn], AGB(ov))
    agn = ral_intro(p, c, "o", ov, YM, AGB, pag)
    AGN = "A. o e. %s %s" % (YM, AGB("o"))
    KNMH = "( ( A e. KEx /\\ %s e. ~P _om /\\ %s ) /\\ ( S e. %s /\\ %s e. %s ) /\\ ( ( T e. %s /\\ %s e. %s ) /\\ %s ) )" % (YM, NMA, D1, R0, D2, D3, TTq, D3, AGN)
    kq = c.st("syl3anc", [c.st("3jca", [aK, c.st("a1i", [ym_pw(p)], "%s e. ~P _om" % YM), g(NMA)], "( A e. KEx /\\ %s e. ~P _om /\\ %s )" % (YM, NMA)),
                          c.st("jca", [sS, r0], "( S e. %s /\\ %s e. %s )" % (D1, R0, D2)),
                          c.st("jca", [c.st("jca", [tD, tmq], "( T e. %s /\\ %s e. %s )" % (D3, TTq, D3)), agn], "( ( T e. %s /\\ %s e. %s ) /\\ %s )" % (D3, TTq, D3, AGN)),
                          p.st("kinmo", [], "( %s -> %s = %s )" % (KNMH, KIv("A", "S", R0, "T"), KIv("A", "S", R0, TTq)))], "%s = %s" % (KIv("A", "S", R0, "T"), KIv("A", "S", R0, TTq)))
    o1q = c.st("opeq2d", [c.st("opeq2d", [tq], "<. %s , %s >. = <. %s , %s >." % (R0, TT1, R0, TTq))], "<. S , <. %s , %s >. >. = <. S , <. %s , %s >. >." % (R0, TT1, R0, TTq))
    kin = c.st("eqtr4d", [kq, c.st("fveq2d", [o1q], "%s = %s" % (KIv("A", "S", R0, TT1), KIv("A", "S", R0, TTq)))], "%s = %s" % (KIv("A", "S", R0, "T"), KIv("A", "S", R0, TT1)))
    dtu = c.st("eqtrd", [da, kin], "%s = %s" % (KIv(TR1("A"), "S", R0, "T"), KIv("A", "S", R0, TT1)))
    # the parameter's binder of X: R0 extended by a value of the binder type
    lvD = c.st("syl2anc", [sS, lO, p.st("kusucl", [], "( ( S e. %s /\\ L e. %s ) -> %s e. %s )" % (D1, OMM, LVL, D1))], "%s e. %s" % (LVL, D1))
    X0 = KXT("X", "(/)", LVL, R0, "T")
    x0 = c.st("syl2anc", [c.st("3jca", [lvD, r0, tD], "( %s e. %s /\\ %s e. %s /\\ T e. %s )" % (LVL, D1, R0, D2, D3)), xK,
                          p.st("kxt0r", [], "( ( ( %s e. %s /\\ %s e. %s /\\ T e. %s ) /\\ X e. KEx ) -> %s = { %s } )" % (LVL, D1, R0, D2, D3, X0, R0))], "%s = { %s }" % (X0, R0))
    r0x = c.st("eleqtrrd", [c.st("syl", [r0, p.st("snidg", [], "( %s e. %s -> %s e. { %s } )" % (R0, D2, R0, R0))], "%s e. { %s }" % (R0, R0)), x0], "%s e. %s" % (R0, X0))
    kps, _ = rw(p, c, kpx, KPX, c.st("a1i", [p.st("df-1o", [], "1o = suc (/)")], "1o = suc (/)"), "1o", "suc (/)")
    cy = Ctx(p, (c.t, "y e. %s" % DT))
    Ly = lambda lab, st: up(p, lab, st, [c.H, cy.H])
    yd = cy.get("y e. %s" % DT)
    y2 = cy.st("elin2d", [yd], "y e. LW")
    DX = "( %s i^i LW )" % KIv(DM("X", "(/)"), LVL, R0, "T")
    dx = cy.st("ineq1d", [cy.st("eqtrd", [Ly(da, "%s = %s" % (KIv(TR1("A"), "S", R0, "T"), KIv("A", "S", R0, "T"))), Ly(g(DMA), DMA)], "%s = %s" % (KIv(TR1("A"), "S", R0, "T"), KIv(DM("X", "(/)"), LVL, R0, "T")))],
                "%s = %s" % (DT, DX))
    yX = cy.st("eleqtrd", [yd, dx], "y e. %s" % DX)
    MX = {"S": LVL, "R": R0, "E": "X", "N": "(/)", "G": R0, "Y": "y"}
    XCH, XCC = tinst(KXTCONS_H, MX), tinst(KXTCONS_C, MX)
    xc = kasm.apply(p, cy, "kxtcons", XCH, XCC, {"%s e. %s" % (LVL, D1): Ly(lvD, "%s e. %s" % (LVL, D1)), "%s e. %s" % (R0, D2): Ly(r0, "%s e. %s" % (R0, D2)),
                                                 "(/) e. _om": cy.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), KPS("X", "suc (/)"): Ly(kps, KPS("X", "suc (/)")),
                                                 "%s e. %s" % (R0, X0): Ly(r0x, "%s e. %s" % (R0, X0)), "y e. %s" % DX: yX})
    assert XCC == "%s e. %s" % (GY, KXT("X", "suc (/)", LVL, R0, "T"))
    xt1, _ = rw(p, cy, xc, XCC, cy.st("a1i", [p.st("eqcomi", [p.st("df-1o", [], "1o = suc (/)")], "suc (/) = 1o")], "suc (/) = 1o"), "suc (/)", "1o")
    gD = cy.st("syl2anc", [Ly(r0, "%s e. %s" % (R0, D2)), y2, p.st("kconscl", [], "( ( %s e. %s /\\ y e. LW ) -> %s e. %s )" % (R0, D2, GY, D2))], "%s e. %s" % (GY, D2))
    gfn = cy.st("ffnd", [cy.st("syl", [gD, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (GY, D2, GY))], "%s : _om --> LW" % GY)], "%s Fn _om" % GY)
    GV = "( v e. _om |-> ( %s ` v ) )" % GY
    df5 = cy.st("sylib", [gfn, p.st("dffn5", [], "( %s Fn _om <-> %s = %s )" % (GY, GY, GV))], "%s = %s" % (GY, GV))
    cv = Ctx(p, (cy.t, "v e. _om"))
    n0 = cv.st("fveq2d", [cv.st("syl", [cv.get("v e. _om"), p.st("nna0r", [], "( v e. _om -> ( (/) +o v ) = v )")], "( (/) +o v ) = v")], "( %s ` ( (/) +o v ) ) = ( %s ` v )" % (GY, GY))
    mp = p.st("mpteq2dva", [n0], "( %s -> %s = %s )" % (cy.H, SHF(GY, "(/)"), GV))
    shf = cy.st("eqtr4d", [mp, df5], "%s = %s" % (SHF(GY, "(/)"), GY))
    ty = cy.st("eqeltrd", [shf, xt1], TYP(GY, "(/)"))
    MB = {"A": "B", "D": "(/)", "R": GY}
    SMH, SMC = tinst(KRSTSEM1_H, MB), tinst(KRSTSEM1_C, MB)
    sm = kasm.apply(p, cy, "krstsem1", SMH, SMC, {"(/) e. _om": cy.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), "%s e. %s" % (GY, D2): gD})
    EQB = "%s = %s" % (BD_(TR1("B"), "T"), BD_("B", TT1))
    assert SMC == "( ( %s /\\ %s ) -> %s )" % (KPOB, TYP(GY, "(/)"), EQB)
    hb = cy.st("mpd", [cy.st("jca", [Ly(g(KPOB), KPOB), ty], "( %s /\\ %s )" % (KPOB, TYP(GY, "(/)"))), sm], EQB)
    m1 = p.st("%seq2dva" % ("lam" if t == "4o" else "pil"), [hb], "( %s -> %s = %s )" % (c.H, LT, LTU))
    m2 = c.st("%seq12d" % ("lam" if t == "4o" else "pil"), [c.st("ineq1d", [dtu], "%s = %s" % (DT, DU)), c.st("eqidd", [], "%s = %s" % (BD_("B", TT1), BD_("B", TT1)))], "%s = %s" % (LTU, LU))
    c.st("eqtr4d", [c.st("3eqtrd", [l1, c.st("eqtrd", [a1, m1], "%s = %s" % (KIv(S3, "S", R0, "T"), LTU)), m2], "%s = %s" % (LHS, LU)), a3], KB1_C(t))
    p.done()


# ------------------------------------------------------------------ krmiorstwp
RL_, RH_, RY_ = k45e.RL_, k45f.RH_, k45e.RY_
CLE = k45e.CLE
mR = {"M": "M'", "T": "T'", "X": "O"}
TT1p = tinst(TT1, mR)
TR1p = lambda x: "( ( KRst ` %s ) ` <. 1o , M' >. )" % x
KIt = lambda e, f: KIv(e, "s", f, "T'")
IOR = lambda f: "( %s = %s /\\ %s e. %s )" % (KIt(TR1p(RL_), f), KIt(TR1p(RH_), f), KIt(TR1p(RL_), f), KIt(TR1p(RY_), f))
TAG = {RL_: "4o", RH_: "4o", RY_: "5o"}
Ae = lambda e: "( 1st ` ( 2nd ` %s ) )" % e
Be = lambda e: "( 2nd ` ( 2nd ` %s ) )" % e
ZB, ZV = "z", "m"
YMp = "( _om \\ dom M' )"
KPOp = lambda x, d: tinst(KPO(x, d), {"M": "M'"})
LVLz = lambda z: tinst(LVL, {"S": z})
DMe = lambda e: "A. %s e. %s %s = %s" % (ZB, D1, KIv(Ae(e), ZB, R0, "T'"), KIv(DM("O", "(/)"), LVLz(ZB), R0, "T'"))
BIND = lambda e: (("( 1st ` %s ) = %s" % (e, TAG[e]), "( ( KNm ` %s ) ` %s ) = 1o" % (Ae(e), YMp)), ("%s = 1o" % KPOp(Be(e), "(/)"), DMe(e)))
TMp, TC1p, KPXp = tinst(TM, mR), tinst(TC1, mR), tinst(KPX, mR)
KRMIORSTP_H = (KRMIOTRF_H, (("M' e. %s" % DQ, TMp, TC1p), ("T' e. %s" % D3, "V = %s" % TT1p), ("O e. KEx", KPXp, "L e. %s" % OMM)), tuple(BIND(e) for e in (RL_, RH_, RY_)))
KRMIORSTP_C = "A. f e. %s %s" % (D2, IOR("f"))
for _v in ("M'", "T'", "O", "L", ZB, ZV):
    assert _v not in tstr(KRMIOTRF_H).split() and _v not in KRMIOTRF_C.split()
for _v in ("s", "h", "o", "j", "k", "y"):
    assert _v != ZV


def gen_krmiorstwp():
    p = P("krmiorstwp", "v3: the restored iota rule ` J ` of a nested block with one parameter holds at the new constant values at every tail.")
    c = Ctx(p, KRMIORSTP_H)
    g = c.get
    io = kasm.apply(p, c, "krmiotrfwp", KRMIOTRF_H, KRMIOTRF_C, {})
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    iv = rsp_at(p, c, "f", R0, D2, IOFm, io, r0)
    W0 = lambda e: WS(e, R0)
    v1 = c.st("simpld", [iv], "%s = %s" % (W0(RL_), W0(RH_)))
    v2 = c.st("simprd", [iv], "%s e. %s" % (W0(RL_), W0(RY_)))
    tv = c.st("eqcomd", [g("V = %s" % TT1p)], "%s = V" % TT1p)
    tmo = c.st("sylib", [g(TMp), p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( ( M' ` k ) e. KEx <-> ( M' ` o ) e. KEx ) )")], "( %s <-> %s )" % (TMp, tinst(TMo, mR)))], tinst(TMo, mR))
    TCop = tinst(TCo, mR)
    tco = c.st("sylib", [g(TC1p), p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( ( ( KCl ` ( M' ` k ) ) ` 1o ) = 1o <-> ( ( KCl ` ( M' ` o ) ) ` 1o ) = 1o ) )")], "( %s <-> %s )" % (TC1p, TCop))], TCop)
    one = c.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om")
    mS = {"S": "s"}
    top, clr, trk = {}, {}, {}
    for (lab, e, H_) in (("kmclrl", RL_, k45e.KMCLRL_H), ("kmclrh", RH_, k45f.KMCLRH_H), ("kmclry", RY_, k45e.KMCLR_H)):
        x = kasm.apply(p, c, lab, tinst(H_, mS), CLE(e), {})
        eK, eC = c.st("simpld", [x], "%s e. KEx" % e), c.st("simprd", [x], "( ( KCl ` %s ) ` (/) ) = 1o" % e)
        t = TAG[e]
        A_, B_ = Ae(e), Be(e)
        Ee = "<. %s , <. %s , %s >. >." % (t, A_, B_)
        INV = "( %s = %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (e, Ee, A_, B_)
        kx = c.st("mpd", [g("( 1st ` %s ) = %s" % (e, t)), c.st("syl", [eK, p.st("kex%s" % t[0], [], "( %s e. KEx -> ( ( 1st ` %s ) = %s -> %s ) )" % (e, e, t, INV))], "( ( 1st ` %s ) = %s -> %s )" % (e, t, INV))], INV)
        eq = c.st("simpld", [kx], "%s = %s" % (e, Ee))
        aK = c.st("simpld", [c.st("simprd", [kx], "( %s e. KEx /\\ %s e. KEx )" % (A_, B_))], "%s e. KEx" % A_)
        bK = c.st("simprd", [c.st("simprd", [kx], "( %s e. KEx /\\ %s e. KEx )" % (A_, B_))], "%s e. KEx" % B_)
        # at the tail R0 , at every level valuation
        MG = dict(mR, S=ZV, A=A_, B=B_)
        GH, GC = tinst(KB1_H, MG), tinst(KB1_C(t), MG)
        KZ = lambda z: "%s = %s" % (KIv(TR1p(Ee), z, R0, "T'"), KIv(Ee, z, R0, TT1p))
        assert GC == KZ(ZV)
        DZ = lambda z: "%s = %s" % (KIv(A_, z, R0, "T'"), KIv(DM("O", "(/)"), LVLz(z), R0, "T'"))

        def pz(c3):
            ch3 = [c.H, c3.H]
            L3 = lambda lb, st: up(p, lb, st, ch3)
            dz = rsp_at(p, c3, ZB, ZV, D1, DZ, L3(g(DMe(e)), DMe(e)), c3.get("%s e. %s" % (ZV, D1)))
            h = kasm.build(p, c3, GH, {"%s e. KEx" % A_: L3(aK, "%s e. KEx" % A_), "%s e. KEx" % B_: L3(bK, "%s e. KEx" % B_), DZ(ZV): dz})
            return c3.st("syl", [h, p.st(KBN[t], [p.st("fvex", [], "%s e. _V" % A_), p.st("fvex", [], "%s e. _V" % B_)], "( %s -> %s )" % (tstr(GH), GC))], GC)
        az = ral_intro(p, c, ZV, ZV, D1, KZ, pz)
        k0 = rsp_at(p, c, ZV, "s", D1, KZ, az, g("s e. %s" % D1))
        te = c.st("fveq1d", [c.st("fveq2d", [c.st("fveq1d", [c.st("fveq2d", [eq], "( KRst ` %s ) = ( KRst ` %s )" % (e, Ee))], "%s = %s" % (TR1p(e), TR1p(Ee)))],
                                     "( KI ` %s ) = ( KI ` %s )" % (TR1p(e), TR1p(Ee)))], "%s = %s" % (KIt(TR1p(e), R0), KIt(TR1p(Ee), R0)))
        tf = c.st("fveq1d", [c.st("fveq2d", [eq], "( KI ` %s ) = ( KI ` %s )" % (e, Ee))], "%s = %s" % (KIv(e, "s", R0, TT1p), KIv(Ee, "s", R0, TT1p)))
        k1 = c.st("eqtr4d", [c.st("eqtrd", [te, k0], "%s = %s" % (KIt(TR1p(e), R0), KIv(Ee, "s", R0, TT1p))), tf], "%s = %s" % (KIt(TR1p(e), R0), KIv(e, "s", R0, TT1p)))
        k2, K2 = eq_sub(p, c, tv, TT1p, "V", KIv(e, "s", R0, TT1p))
        assert K2 == W0(e)
        top[e] = c.st("eqtrd", [k1, k2], "%s = %s" % (KIt(TR1p(e), R0), W0(e)))
        # the restored term is closed and an expression
        CLH = ((("M' e. %s" % DQ, tinst(TMo, mR)), TCop), "%s e. KEx" % e)
        PHe = tinst(PHC1("A"), {"A": e, "M": "M'"})
        assert tinst(KRSTCL1_C, {"A": e, "M": "M'"}) == "( %s -> %s )" % (tstr(CLH), PHe)
        kc = kasm.apply(p, c, "krstcl1", CLH, PHe, {tinst(TMo, mR): tmo, TCop: tco, "%s e. KEx" % e: eK})
        CF = lambda x: "( ( ( KCl ` %s ) ` %s ) = 1o -> ( ( KCl ` %s ) ` %s ) = 1o )" % (e, x, TR1p(e), x)
        c0 = rsp_at(p, c, "x", "(/)", "_om", CF, kc, c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"))
        clr[e] = c.st("mpd", [eC, c0], "( ( KCl ` %s ) ` (/) ) = 1o" % TR1p(e))
        trk[e] = kasm.apply(p, c, "krstex", (("1o e. _om", "M' e. %s" % DQ, tinst(TMo, mR)), "%s e. KEx" % e), "%s e. KEx" % TR1p(e), {"1o e. _om": one, tinst(TMo, mR): tmo, "%s e. KEx" % e: eK})
    sS, tD = g("s e. %s" % D1), g("T' e. %s" % D3)
    fv = pick(set(tstr(c.t).split()) | set(KRMIORSTP_C.split()))[0]

    def prove(c2):
        ch = [c.H, c2.H]
        L2 = lambda lb, st: up(p, lb, st, ch)
        fl = c2.get("%s e. %s" % (fv, D2))
        ee = {}
        for e in (RL_, RH_, RY_):
            X_ = TR1p(e)
            HY = "( ( %s e. KEx /\\ s e. %s /\\ T' e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ ( ( KCl ` %s ) ` (/) ) = 1o )" % (X_, D1, D3, fv, D2, R0, D2, X_)
            h = c2.st("3jca", [c2.st("3jca", [L2(trk[e], "%s e. KEx" % X_), L2(sS, "s e. %s" % D1), L2(tD, "T' e. %s" % D3)], "( %s e. KEx /\\ s e. %s /\\ T' e. %s )" % (X_, D1, D3)),
                               c2.st("jca", [fl, L2(r0, "%s e. %s" % (R0, D2))], "( %s e. %s /\\ %s e. %s )" % (fv, D2, R0, D2)), L2(clr[e], "( ( KCl ` %s ) ` (/) ) = 1o" % X_)], HY)
            d0 = c2.st("syl", [h, p.st("kdefcl0", [], "( %s -> %s = %s )" % (HY, KIt(X_, fv), KIt(X_, R0)))], "%s = %s" % (KIt(X_, fv), KIt(X_, R0)))
            ee[e] = c2.st("eqtrd", [d0, L2(top[e], "%s = %s" % (KIt(X_, R0), W0(e)))], "%s = %s" % (KIt(X_, fv), W0(e)))
        a = c2.st("eqtr4d", [c2.st("eqtrd", [ee[RL_], L2(v1, "%s = %s" % (W0(RL_), W0(RH_)))], "%s = %s" % (KIt(TR1p(RL_), fv), W0(RH_))), ee[RH_]],
                  "%s = %s" % (KIt(TR1p(RL_), fv), KIt(TR1p(RH_), fv)))
        b = c2.st("eleqtrrd", [c2.st("eqeltrd", [ee[RL_], L2(v2, "%s e. %s" % (W0(RL_), W0(RY_)))], "%s e. %s" % (KIt(TR1p(RL_), fv), W0(RY_))), ee[RY_]],
                  "%s e. %s" % (KIt(TR1p(RL_), fv), KIt(TR1p(RY_), fv)))
        return c2.st("jca", [a, b], IOR(fv))
    ral_intro(p, c, "f", fv, D2, IOR, prove)
    p.done()


if __name__ == "__main__":
    gen_kex4()
    gen_krstb1("4o")
    gen_krstb1("5o")
    gen_krmiorstwp()
    open("k107h.msrc", "w").write("\n".join(kh.L) + "\n")
