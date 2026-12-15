#!/usr/bin/env python3
"""Step 4b (k35, discharging the semantic hypotheses of the environment
step): the names of the binder types of a telescope instantiated at
earlier arguments ( knmty : the binder type ` K ` of ` <. A , G >. KTy K `
mentions only names that ` A ` and the arguments mention).  Writes
k35c.msrc."""
import kh
import k14e as K14E
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import up, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k15b import R0
from k19a import NM, PM, nm_eq, nm_split
import k20d as K20D
import k20e as K20E
from k30y import pick
from k30o import xtshr_b
del kh.L[:]

Z0, Z3 = K20D.Z0, K20E.Z3


def split_imp(s):
    """'( X -> Y )' at top level -> (X, Y)"""
    t = s.split()
    assert t[0] == "(" and t[-1] == ")"
    d = 0
    for i, x in enumerate(t):
        if x in ("(", "<.", "{"):
            d += 1
        elif x in (")", ">.", "}"):
            d -= 1
        elif x == "->" and d == 1:
            return " ".join(t[1:i]), " ".join(t[i + 1:-1])
    raise ValueError(s[:200])


def split_and(s):
    t = s.split()
    assert t[0] == "(" and t[-1] == ")"
    d = 0
    for i, x in enumerate(t):
        if x in ("(", "<.", "{"):
            d += 1
        elif x in (")", ">.", "}"):
            d -= 1
        elif x == "/\\" and d == 1:
            return " ".join(t[1:i]), " ".join(t[i + 1:-1])
    raise ValueError(s[:200])


KITY0 = "( J e. _om -> %s )" % K14E.PHC("J")
TYJ = lambda j: "( <. A , G >. KTy %s )" % j
DMT = lambda j: "( 1st ` ( 2nd ` %s ) )" % TYJ(j)
BDT = lambda j: "( 2nd ` ( 2nd ` %s ) )" % TYJ(j)
GKX = "A. k e. N ( G ` k ) e. KEx"
GNM = "A. k e. N %s" % NM("( G ` k )", "Y")
KNMTY_H = ((("A e. KEx", CL("A", "(/)")), ("N e. _om", KPS("A", "N"))), ("Y e. %s" % PM, NM("A", "Y")), (("G e. _V", GKX), GNM))
KNMTY = "A. j e. N ( %s e. KEx /\\ %s )" % (DMT("j"), NM(DMT("j"), "Y"))


def pi_split(p, cx, g, J, Jl, Jin, Jss):
    """in cx (whose conjuncts include those of KNMTY_H, read through g): KTy J is a Pi node;
    returns labels for its domain and body in KEx and the split of its names"""
    inst = tsub(KITY0, {"J": J, "S": Z0, "R": R0, "T": Z3, "Q": R0})
    a1, rest = split_imp(inst)
    HH, rest2 = split_imp(rest)
    a3, CONC = split_imp(rest2)
    assert a1 == "%s e. _om" % J and a3 == "%s C_ N" % J
    z0 = cx.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    r0 = cx.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    z3 = cx.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3))
    H1 = "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. %s /\\ G e. _V ) )" % (Z0, D1, R0, D2, Z3, D3, R0, D2)
    h1 = cx.st("jca", [cx.st("3jca", [z0, r0, z3], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (Z0, D1, R0, D2, Z3, D3)),
                       cx.st("jca", [r0, g("G e. _V")], "( %s e. %s /\\ G e. _V )" % (R0, D2))], H1)
    H2 = "( ( A e. KEx /\\ %s ) /\\ ( N e. _om /\\ %s ) /\\ %s )" % (CL("A", "(/)"), KPS("A", "N"), GKX)
    h2 = cx.st("3jca", [cx.st("jca", [g("A e. KEx"), g(CL("A", "(/)"))], "( A e. KEx /\\ %s )" % CL("A", "(/)")),
                        cx.st("jca", [g("N e. _om"), g(KPS("A", "N"))], "( N e. _om /\\ %s )" % KPS("A", "N")), g(GKX)], H2)
    assert HH == "( %s /\\ %s )" % (H1, H2), HH
    hh = cx.st("jca", [h1, h2], HH)
    k1 = cx.st("syl", [Jl, p.st("kity0", [], inst)], "( %s -> ( %s C_ N -> %s ) )" % (HH, J, CONC))
    k3 = cx.st("mpd", [Jss, cx.st("mpd", [hh, k1], "( %s C_ N -> %s )" % (J, CONC))], CONC)
    KX, ALLM = split_and(CONC)
    assert KX == "%s e. KEx" % TYJ(J)
    kK = cx.st("simpld", [k3], KX)
    allm = cx.st("simprd", [k3], ALLM)
    pre = "A. m e. _om A. z e. %s " % D2
    assert ALLM.startswith(pre)
    BODYMZ = ALLM[len(pre):]
    bm = lambda m_: "A. z e. %s %s" % (D2, tsub(BODYMZ, {"m": m_}))
    s1 = rsp_at(p, cx, "m", "(/)", "_om", bm, allm, cx.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"))
    s2 = rsp_at(p, cx, "z", R0, D2, lambda z_: tsub(BODYMZ, {"m": "(/)", "z": z_}), s1, r0)
    na = cx.st("syl", [Jl, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (J, J, J))], "( %s +o (/) ) = %s" % (J, J))
    jin0 = cx.st("eqeltrd", [na, Jin], "( %s +o (/) ) e. N" % J)
    BD0 = tsub(BODYMZ, {"m": "(/)", "z": R0})
    _, C2 = split_imp(BD0)
    FIVE, _ = split_and(C2)
    assert FIVE == "( 1st ` ( ( KBd ` %s ) ` (/) ) ) = 5o" % TYJ(J), FIVE
    f5 = cx.st("simpld", [cx.st("mpd", [jin0, s2], C2)], FIVE)
    b0 = cx.st("syl", [kK, p.st("kbd0", [], "( %s e. KEx -> ( ( KBd ` %s ) ` (/) ) = %s )" % (TYJ(J), TYJ(J), TYJ(J)))], "( ( KBd ` %s ) ` (/) ) = %s" % (TYJ(J), TYJ(J)))
    f6 = cx.st("eqtr3d", [cx.st("fveq2d", [b0], "( 1st ` ( ( KBd ` %s ) ` (/) ) ) = ( 1st ` %s )" % (TYJ(J), TYJ(J))), f5], "( 1st ` %s ) = 5o" % TYJ(J))
    X5 = "<. 5o , <. %s , %s >. >." % (DMT(J), BDT(J))
    KK = "( %s e. KEx /\\ %s e. KEx )" % (DMT(J), BDT(J))
    k5 = cx.st("sylc", [kK, f6, p.st("kex5", [], "( %s e. KEx -> ( ( 1st ` %s ) = 5o -> ( %s = %s /\\ %s ) ) )" % (TYJ(J), TYJ(J), TYJ(J), X5, KK))],
               "( %s = %s /\\ %s )" % (TYJ(J), X5, KK))
    eq = cx.st("simpld", [k5], "%s = %s" % (TYJ(J), X5))
    dK = cx.st("simpld", [cx.st("simprd", [k5], KK)], "%s e. KEx" % DMT(J))
    bK = cx.st("simprd", [cx.st("simprd", [k5], KK)], "%s e. KEx" % BDT(J))
    spl = cx.st("bitrd", [nm_eq(p, cx, eq, TYJ(J), X5, "Y"),
                          nm_split(p, cx, "5o", DMT(J), BDT(J), "Y", g("Y e. %s" % PM), p.st("fvex", [], "%s e. _V" % DMT(J)), p.st("fvex", [], "%s e. _V" % BDT(J)))],
                "( %s <-> ( %s /\\ %s ) )" % (NM(TYJ(J), "Y"), NM(DMT(J), "Y"), NM(BDT(J), "Y")))
    return dict(dK=dK, bK=bK, spl=spl)


def gen_knmty():
    p = P("knmty", "The binder types of a telescope instantiated at earlier arguments mention only names that the telescope and the arguments mention.")
    TA_t = KNMTY_H
    TA = tstr(TA_t)
    toks = set(TA.split()) | set(KNMTY.split()) | set(KITY0.split()) | set("abcdefghijklmnopqrstuvwxyz")
    MV, NV, JV = pick(toks, 3)
    BOD = lambda m: "( %s C_ N -> %s )" % (m, NM(TYJ(m), "Y"))
    PH = lambda m: "( %s -> %s )" % (TA, BOD(m))
    f = [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (MV, v, PH(MV), PH(v))) for v in ("(/)", NV, "suc %s" % NV, JV)]
    # base
    c0 = Ctx(p, TA_t)
    av = c0.st("elexd", [c0.get("A e. KEx")], "A e. _V")
    AG = "( A e. _V /\\ G e. _V )"
    t0 = c0.st("syl", [c0.st("jca", [av, c0.get("G e. _V")], AG), p.st("kty0p", [], "( %s -> %s = A )" % (AG, TYJ("(/)")))], "%s = A" % TYJ("(/)"))
    b0 = c0.st("mpbird", [c0.get(NM("A", "Y")), nm_eq(p, c0, t0, TYJ("(/)"), "A", "Y")], NM(TYJ("(/)"), "Y"))
    base = c0.st("a1d", [b0], BOD("(/)"))
    # step
    sn = "suc %s" % NV
    c = Ctx(p, ((("%s e. _om" % NV, PH(NV)), TA_t), "%s C_ N" % sn))
    g = c.get
    nl = g("%s e. _om" % NV)
    ssn = c.st("sstrd", [c.st("a1i", [p.st("sssucid", [], "%s C_ %s" % (NV, sn))], "%s C_ %s" % (NV, sn)), g("%s C_ N" % sn)], "%s C_ N" % NV)
    ih = c.st("mpd", [ssn, c.st("mpd", [g(TA), g(PH(NV))], BOD(NV))], NM(TYJ(NV), "Y"))
    nN = c.st("sylc", [nl, g("%s C_ N" % sn), p.st("sucssel", [], "( %s e. _om -> ( %s C_ N -> %s e. N ) )" % (NV, sn, NV))], "%s e. N" % NV)
    ps_ = pi_split(p, c, g, NV, nl, nN, ssn)
    nmB = c.st("simprd", [c.st("mpbid", [ih, ps_["spl"]], "( %s /\\ %s )" % (NM(DMT(NV), "Y"), NM(BDT(NV), "Y")))], NM(BDT(NV), "Y"))
    gK = rsp_at(p, c, "k", NV, "N", lambda k: "( G ` %s ) e. KEx" % k, g(GKX), nN)
    gN = rsp_at(p, c, "k", NV, "N", lambda k: NM("( G ` %s )" % k, "Y"), g(GNM), nN)
    INS = "( ( KInst ` %s ) ` <. ( G ` %s ) , (/) >. )" % (BDT(NV), NV)
    ts = c.st("syl", [c.st("jca", [c.st("jca", [c.st("elexd", [g("A e. KEx")], "A e. _V"), g("G e. _V")], AG), nl], "( %s /\\ %s e. _om )" % (AG, NV)),
                      p.st("ktysucp", [], "( ( %s /\\ %s e. _om ) -> %s = %s )" % (AG, NV, TYJ(sn), INS))], "%s = %s" % (TYJ(sn), INS))
    HI = "( ( %s e. KEx /\\ ( G ` %s ) e. KEx ) /\\ ( Y e. %s /\\ (/) e. _om ) /\\ ( %s /\\ %s ) )" % (BDT(NV), NV, PM, NM(BDT(NV), "Y"), NM("( G ` %s )" % NV, "Y"))
    hi = c.st("3jca", [c.st("jca", [ps_["bK"], gK], "( %s e. KEx /\\ ( G ` %s ) e. KEx )" % (BDT(NV), NV)),
                       c.st("jca", [g("Y e. %s" % PM), c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( Y e. %s /\\ (/) e. _om )" % PM),
                       c.st("jca", [nmB, gN], "( %s /\\ %s )" % (NM(BDT(NV), "Y"), NM("( G ` %s )" % NV, "Y")))], HI)
    ni = c.st("syl", [hi, p.st("knminst", [], "( %s -> %s )" % (HI, NM(INS, "Y")))], NM(INS, "Y"))
    fin0 = c.st("mpbird", [ni, nm_eq(p, c, ts, TYJ(sn), INS, "Y")], NM(TYJ(sn), "Y"))
    H0 = "( ( %s e. _om /\\ %s ) /\\ %s )" % (NV, PH(NV), TA)
    s1 = p.st("ex", [fin0], "( %s -> %s )" % (H0, BOD(sn)))
    s2 = p.st("ex", [s1], "( ( %s e. _om /\\ %s ) -> %s )" % (NV, PH(NV), PH(sn)))
    s3 = p.st("ex", [s2], "( %s e. _om -> ( %s -> %s ) )" % (NV, PH(NV), PH(sn)))
    fin = p.st("finds", f + [base, s3], "( %s e. _om -> %s )" % (JV, PH(JV)))

    def pj(c2):
        jN = c2.get("%s e. N" % JV)
        nO = c2.get("N e. _om")
        jo = c2.st("syl2anc", [jN, nO, p.st("elnn", [], "( ( %s e. N /\\ N e. _om ) -> %s e. _om )" % (JV, JV))], "%s e. _om" % JV)
        jss = c2.st("syl2anc", [c2.st("syl", [nO, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), jN, p.st("ordelss", [], "( ( Ord N /\\ %s e. N ) -> %s C_ N )" % (JV, JV))], "%s C_ N" % JV)
        phj = c2.st("syl", [jo, fin], PH(JV))
        nmj = c2.st("mpd", [jss, c2.st("mpd", [c2.get(TA), phj], BOD(JV))], NM(TYJ(JV), "Y"))
        sp = pi_split(p, c2, c2.get, JV, jo, jN, jss)
        nmd = c2.st("simpld", [c2.st("mpbid", [nmj, sp["spl"]], "( %s /\\ %s )" % (NM(DMT(JV), "Y"), NM(BDT(JV), "Y")))], NM(DMT(JV), "Y"))
        return c2.st("jca", [sp["dK"], nmd], "( %s e. KEx /\\ %s )" % (DMT(JV), NM(DMT(JV), "Y")))
    ral_intro(p, c0, "j", JV, "N", lambda v: "( %s e. KEx /\\ %s )" % (DMT(v), NM(DMT(v), "Y")), pj)
    p.done()


# ------------------------------------------------------------------ ktyg
XTs = lambda e, N, s, r, t: "( ( KXt ` %s ) ` <. %s , <. %s , <. %s , %s >. >. >. )" % (e, N, s, r, t)
DMG = lambda k: "( 1st ` ( 2nd ` ( <. A , G >. KTy %s ) ) )" % k
DERG = lambda k: "<. 1o , <. ( E KTl N ) , <. ( G ` %s ) , <. ( G ` %s ) , %s >. >. >. >. e. ( KDer ` F )" % (k, k, DMG(k))
GKXM = "A. k e. M ( G ` k ) e. KEx"
GNMM = "A. k e. M %s" % NM("( G ` k )", "Y")
GDER = "A. k e. M %s" % DERG("k")
AGTU = "A. o e. Y ( T ` o ) = ( U ` o )"
KTYG_H = ((("U KMod F", "E e. KEx"), ("N e. _om", KPS("E", "N"))),
          (("A e. KEx", CL("A", "(/)")), ("M e. _om", KPS("A", "M")), ("Y e. %s" % PM, NM("A", "Y"))),
          ((("G e. _V", GKXM), GNMM, GDER),
           ("S e. %s" % D1, "T e. %s" % D3, AGTU)))
VAL = lambda e, t: "( ( KI ` %s ) ` <. S , <. x , %s >. >. )" % (e, t)
TYB = lambda k: "%s e. %s" % (VAL("( G ` %s )" % k, "T"), VAL(DMG(k), "T"))
KTYG = "A. x e. %s A. k' e. M %s" % (XTs("E", "N", "S", Z0, "U"), TYB("k'"))


def kinmo_tu(p, c, e, el, nml, xl, facts):
    """( H -> KI e <S, x, T> = KI e <S, x, U> )"""
    HK = (("%s e. KEx" % e, "Y e. %s" % PM, NM(e, "Y")), ("S e. %s" % D1, "x e. %s" % D2), (("T e. %s" % D3, "U e. %s" % D3), AGTU))
    f = dict(facts)
    f["%s e. KEx" % e] = el
    f[NM(e, "Y")] = nml
    f["x e. %s" % D2] = xl
    return kasm.apply(p, c, "kinmo", HK, "%s = %s" % (VAL(e, "T"), VAL(e, "U")), f)


def gen_ktyg():
    p = P("ktyg", "Arguments whose typings against the binder types of a telescope are derivable in an environment have those types in the values of the constants of a model of it, read at constants that agree with the model on the names they mention.")
    c = Ctx(p, KTYG_H)
    g = c.get
    KH = tinst(KNMTY_H, {"N": "M"})
    nmt = kasm.apply(p, c, "knmty", KH, tsub(KNMTY, {"N": "M"}), {GKX.replace("N", "M"): g(GKXM), GNM.replace("N", "M"): g(GNMM)})
    ul = c.st("syl", [g("U KMod F"), p.st("kmodd3", [], "( U KMod F -> U e. %s )" % D3)], "U e. %s" % D3)
    z0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2))

    def px(c2):
        xl = c2.get("x e. %s" % XTs("E", "N", "S", Z0, "U"))
        ch = [c.H, c2.H]
        G2 = lambda x: up(p, g(x), x, ch)
        xd = c2.st("simpld", [xtshr_b(p, c2, "E", G2("E e. KEx"), "N", G2("N e. _om"), G2(KPS("E", "N")), Z0, up(p, z0, "%s e. %s" % (Z0, D2), ch), "x", xl, "S", G2("S e. %s" % D1), "U", up(p, ul, "U e. %s" % D3, ch))],
                    "x e. %s" % D2)

        def pk(c3):
            ch3 = ch + [c3.H]
            G3 = lambda x: up(p, g(x), x, ch3)
            kl = c3.get("k' e. M")
            gk = rsp_at(p, c3, "k", "k'", "M", lambda k: "( G ` %s ) e. KEx" % k, G3(GKXM), kl)
            gn = rsp_at(p, c3, "k", "k'", "M", lambda k: NM("( G ` %s )" % k, "Y"), G3(GNMM), kl)
            dr = rsp_at(p, c3, "k", "k'", "M", DERG, G3(GDER), kl)
            nt = rsp_at(p, c3, "j", "k'", "M", lambda j: "( %s e. KEx /\\ %s )" % (DMG(j), NM(DMG(j), "Y")), up(p, nmt, tsub(KNMTY, {"N": "M"}), ch3), kl)
            dk = c3.st("simpld", [nt], "%s e. KEx" % DMG("k'"))
            dn = c3.st("simprd", [nt], NM(DMG("k'"), "Y"))
            x3 = up(p, xl, "x e. %s" % XTs("E", "N", "S", Z0, "U"), [c2.H, c3.H])
            xd3 = up(p, xd, "x e. %s" % D2, [c2.H, c3.H])
            HD = (("U KMod F", ("E e. KEx", "N e. _om", KPS("E", "N")), ("( G ` k' ) e. _V", "%s e. _V" % DMG("k'"))),
                  (DERG("k'"), ("S e. %s" % D1, "%s e. %s" % (Z0, D2))))
            CD = "A. q e. %s %s e. %s" % (XTs("E", "N", "S", Z0, "U"), "( ( KI ` ( G ` k' ) ) ` <. S , <. q , U >. >. )", "( ( KI ` %s ) ` <. S , <. q , U >. >. )" % DMG("k'"))
            fd = {"U KMod F": G3("U KMod F"), "E e. KEx": G3("E e. KEx"), "N e. _om": G3("N e. _om"), KPS("E", "N"): G3(KPS("E", "N")),
                  "( G ` k' ) e. _V": c3.st("a1i", [p.st("fvex", [], "( G ` k' ) e. _V")], "( G ` k' ) e. _V"),
                  "%s e. _V" % DMG("k'"): c3.st("a1i", [p.st("fvex", [], "%s e. _V" % DMG("k'"))], "%s e. _V" % DMG("k'")),
                  DERG("k'"): dr, "S e. %s" % D1: G3("S e. %s" % D1), "%s e. %s" % (Z0, D2): up(p, z0, "%s e. %s" % (Z0, D2), ch3)}
            kd = kasm.apply(p, c3, "kderxt", HD, CD, fd)
            vu = rsp_at(p, c3, "q", "x", XTs("E", "N", "S", Z0, "U"),
                        lambda q: "( ( KI ` ( G ` k' ) ) ` <. S , <. %s , U >. >. ) e. ( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (q, DMG("k'"), q), kd, x3)
            facts = {"Y e. %s" % PM: G3("Y e. %s" % PM), "S e. %s" % D1: G3("S e. %s" % D1), "T e. %s" % D3: G3("T e. %s" % D3),
                     "U e. %s" % D3: up(p, ul, "U e. %s" % D3, ch3), AGTU: G3(AGTU)}
            e1 = kinmo_tu(p, c3, "( G ` k' )", gk, gn, xd3, facts)
            e2 = kinmo_tu(p, c3, DMG("k'"), dk, dn, xd3, facts)
            bi = c3.st("eleq12d", [e1, e2], "( %s <-> %s e. %s )" % (TYB("k'"), VAL("( G ` k' )", "U"), VAL(DMG("k'"), "U")))
            return c3.st("mpbird", [vu, bi], TYB("k'"))
        return ral_intro(p, c2, "k'", "k'", "M", TYB, pk)
    ral_intro(p, c, "x", "x", XTs("E", "N", "S", Z0, "U"), lambda x: "A. k' e. M %s" % tsub(TYB("k'"), {"x": x}), px)
    p.done()


# ------------------------------------------------------------------ ktyk
def xtcmp_g(p, c, E, El, R, Rl, N, Nl, K, Kl, kpslab, s, sl, t, tl):
    """( H -> XT(E, ( N +o K ), R) = U_ g e. XT(E, N, R) XT(KBd(E,N), K, g) ), level valuation s, constants t"""
    for x in (E, R, N, K, s, t):
        assert not ({"a", "b", "g"} & set(x.split())), x[:80]
    Yf = lambda e, g_: XTs("( ( KBd ` %s ) ` %s )" % (e, N), K, s, g_, t)
    concl = lambda e, r: "%s = U_ g e. %s %s" % (XTs(e, "( %s +o %s )" % (N, K), s, r, t), XTs(e, N, s, r, t), Yf(e, "g"))
    body = lambda e, r: "( %s -> %s )" % (KPS(e, N), concl(e, r))
    CT = "( ( %s e. %s /\\ %s e. %s ) /\\ %s e. _om )" % (s, D1, t, D3, K)
    k = p.st("kxtcmp", [], "( %s e. _om -> ( %s -> A. a e. KEx A. b e. %s %s ) )" % (N, CT, D2, body("a", "b")))
    ctx = c.st("jca", [c.st("jca", [sl, tl], "( %s e. %s /\\ %s e. %s )" % (s, D1, t, D3)), Kl], CT)
    allr = c.st("sylc", [Nl, ctx, k], "A. a e. KEx A. b e. %s %s" % (D2, body("a", "b")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (E, body("a", "b"), body(E, "b"))), p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (R, body(E, "b"), body(E, R)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( A. a e. KEx A. b e. %s %s -> %s ) )" % (E, R, D2, D2, body("a", "b"), body(E, R)))
    b = c.st("sylc", [c.st("jca", [El, Rl], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2)), allr, r2s], body(E, R))
    return c.st("mpd", [kpslab, b], concl(E, R)), Yf(E, "g")


def iun_in(p, c, y, Z, eqlab, X, Yg, g0, g0l, yl):
    """from ( H -> Z = U_ g e. X Yg ), ( H -> g0 e. X ), ( H -> y e. Yg[g0] ): ( H -> y e. Z )"""
    Y0 = tsub(Yg, {"g": g0})
    ex = c.st("syl", [c.st("jca", [g0l, yl], "( %s e. %s /\\ %s e. %s )" % (g0, X, y, Y0)),
                      p.st("rspcev", [p.st("!cong", [], "( g = %s -> ( %s e. %s <-> %s e. %s ) )" % (g0, y, Yg, y, Y0))], "( ( %s e. %s /\\ %s e. %s ) -> E. g e. %s %s e. %s )" % (g0, X, y, Y0, X, y, Yg))],
              "E. g e. %s %s e. %s" % (X, y, Yg))
    iu = "U_ g e. %s %s" % (X, Yg)
    m = c.st("sylibr", [ex, p.st("eliun", [], "( %s e. %s <-> E. g e. %s %s e. %s )" % (y, iu, X, y, Yg))], "%s e. %s" % (y, iu))
    return c.st("eleqtrrd", [m, eqlab], "%s e. %s" % (y, Z))


NK = "( N +o K )"
EP = "( ( KRc ` E ) ` <. %s , B >. )" % NK
NKL = "( %s +o L )" % NK
KTYK_H = (("U KMod F", ("E e. KEx", "N e. _om", KPS("E", "N")), ("K e. _om", KPS("( ( KBd ` E ) ` N )", "K"))),
          (("B e. KEx", "L e. _om", KPS("B", "L")), ("A e. KEx", CL("A", "(/)"), "M e. _om"), (KPS("A", "M"), "Y e. %s" % PM, NM("A", "Y"))),
          (("G e. _V", GKXM, GNMM), tsub(GDER, {"E": EP, "N": NKL}), ("S e. %s" % D1, "T e. %s" % D3, AGTU)))
TYBv = lambda k, v: tsub(TYB(k), {"x": v})
KTYK = "A. m e. %s A. h e. %s A. y' e. %s A. k' e. M %s" % (XTs("E", "N", "S", Z0, "U"), XTs("( ( KBd ` E ) ` N )", "K", "S", "m", "U"), XTs("B", "L", "S", "h", "U"), TYBv("k'", "y'"))


def gen_ktyk():
    p = P("ktyk", "Index arguments of the codomain of a field whose typings are derivable in the context of the earlier binders and the field's own binders have the binder types in a model, read at constants that agree with it on the names they mention.")
    c = Ctx(p, KTYK_H)
    g = c.get
    ul = c.st("syl", [g("U KMod F"), p.st("kmodd3", [], "( U KMod F -> U e. %s )" % D3)], "U e. %s" % D3)
    z0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2))
    nk = c.st("syl2anc", [g("N e. _om"), g("K e. _om"), p.st("nnacl", [], "( ( N e. _om /\\ K e. _om ) -> %s e. _om )" % NK)], "%s e. _om" % NK)
    nkl = c.st("syl2anc", [nk, g("L e. _om"), p.st("nnacl", [], "( ( %s e. _om /\\ L e. _om ) -> %s e. _om )" % (NK, NKL))], "%s e. _om" % NKL)
    kpNK = kasm.apply(p, c, "kpscmp", (("E e. KEx", "N e. _om", KPS("E", "N")), ("K e. _om", KPS("( ( KBd ` E ) ` N )", "K"))), KPS("E", NK), {})
    DAG = "A. k e. %s ( 1st ` ( 2nd ` ( ( KBd ` %s ) ` k ) ) ) = ( 1st ` ( 2nd ` ( ( KBd ` E ) ` k ) ) )" % (NK, EP)
    BDE = "( ( KBd ` %s ) ` %s ) = B" % (EP, NK)
    dm = kasm.apply(p, c, "kdmrc", (("E e. KEx", "%s e. _om" % NK, KPS("E", NK)), "B e. KEx"), "( %s e. KEx /\\ %s /\\ ( %s /\\ %s ) )" % (EP, KPS(EP, NK), DAG, BDE),
                    {"%s e. _om" % NK: nk, KPS("E", NK): kpNK})
    epK = c.st("simp1d", [dm], "%s e. KEx" % EP)
    kpE = c.st("simp2d", [dm], KPS(EP, NK))
    dag = c.st("simpld", [c.st("simp3d", [dm], "( %s /\\ %s )" % (DAG, BDE))], DAG)
    bde = c.st("simprd", [c.st("simp3d", [dm], "( %s /\\ %s )" % (DAG, BDE))], BDE)
    BEP = "( ( KBd ` %s ) ` %s )" % (EP, NK)
    kpB = c.st("mpbird", [g(KPS("B", "L")), c.st("syl", [bde, p.st("!cong", [], "( %s = B -> ( %s <-> %s ) )" % (BEP, KPS(BEP, "L"), KPS("B", "L")))], "( %s <-> %s )" % (KPS(BEP, "L"), KPS("B", "L")))], KPS(BEP, "L"))
    kpNKL = kasm.apply(p, c, "kpscmp", tinst((("E e. KEx", "N e. _om", KPS("E", "N")), ("K e. _om", KPS("( ( KBd ` E ) ` N )", "K"))), {"E": EP, "N": NK, "K": "L"}), KPS(EP, NKL),
                       {"%s e. KEx" % EP: epK, "%s e. _om" % NK: nk, KPS(EP, NK): kpE, KPS(BEP, "L"): kpB})
    xdm = kasm.apply(p, c, "kxtdm", (("S e. %s" % D1, "%s e. %s" % (Z0, D2), "U e. %s" % D3), ("%s e. KEx" % EP, "E e. KEx", "%s e. _om" % NK), (KPS(EP, NK), KPS("E", NK), DAG)),
                     "%s = %s" % (XTs(EP, NK, "S", Z0, "U"), XTs("E", NK, "S", Z0, "U")),
                     {"%s e. %s" % (Z0, D2): z0, "U e. %s" % D3: ul, "%s e. KEx" % EP: epK, "%s e. _om" % NK: nk, KPS(EP, NK): kpE, KPS("E", NK): kpNK, DAG: dag})
    cmp1, Y1 = xtcmp_g(p, c, "E", g("E e. KEx"), Z0, z0, "N", g("N e. _om"), "K", g("K e. _om"), g(KPS("E", "N")), "S", g("S e. %s" % D1), "U", ul)
    cmp2, Y2 = xtcmp_g(p, c, EP, epK, Z0, z0, NK, nk, "L", g("L e. _om"), kpE, "S", g("S e. %s" % D1), "U", ul)
    KH = tinst(KTYG_H, {"E": EP, "N": NKL})
    tyg = kasm.apply(p, c, "ktyg", KH, tsub(KTYG, {"E": EP, "N": NKL}), {"%s e. KEx" % EP: epK, "%s e. _om" % NKL: nkl, KPS(EP, NKL): kpNKL, "U e. %s" % D3: ul})
    XM = XTs("E", "N", "S", Z0, "U")
    XH = lambda m: XTs("( ( KBd ` E ) ` N )", "K", "S", m, "U")
    XY = lambda h: XTs("B", "L", "S", h, "U")

    def pm(c2):
        ch2 = [c.H, c2.H]
        ml = c2.get("m e. %s" % XM)

        def ph(c3):
            ch3 = ch2 + [c3.H]
            hl = c3.get("h e. %s" % XH("m"))

            def py(c4):
                ch4 = ch3 + [c4.H]
                L4 = lambda lab, x: up(p, lab, x, ch4)
                yl = c4.get("y' e. %s" % XY("h"))
                m4 = up(p, ml, "m e. %s" % XM, [c2.H, c3.H, c4.H])
                h4 = up(p, hl, "h e. %s" % XH("m"), [c3.H, c4.H])
                hE = iun_in(p, c4, "h", XTs("E", NK, "S", Z0, "U"), L4(cmp1, "%s = U_ g e. %s %s" % (XTs("E", NK, "S", Z0, "U"), XM, Y1)), XM, Y1, "m", m4, h4)
                hEP = c4.st("eleqtrrd", [hE, L4(xdm, "%s = %s" % (XTs(EP, NK, "S", Z0, "U"), XTs("E", NK, "S", Z0, "U")))], "h e. %s" % XTs(EP, NK, "S", Z0, "U"))
                XBe = c4.st("fveq1d", [c4.st("fveq2d", [L4(bde, BDE)], "( KXt ` %s ) = ( KXt ` B )" % BEP)], "%s = %s" % (XTs(BEP, "L", "S", "h", "U"), XY("h")))
                yB = c4.st("eleqtrrd", [yl, XBe], "y' e. %s" % XTs(BEP, "L", "S", "h", "U"))
                yE = iun_in(p, c4, "y'", XTs(EP, NKL, "S", Z0, "U"), L4(cmp2, "%s = U_ g e. %s %s" % (XTs(EP, NKL, "S", Z0, "U"), XTs(EP, NK, "S", Z0, "U"), Y2)),
                            XTs(EP, NK, "S", Z0, "U"), Y2, "h", hEP, yB)
                CK = tsub(KTYG, {"E": EP, "N": NKL})
                return rsp_at(p, c4, "x", "y'", XTs(EP, NKL, "S", Z0, "U"), lambda v: "A. k' e. M %s" % TYBv("k'", v), L4(tyg, CK), yE)
            return ral_intro(p, c3, "y'", "y'", XY("h"), lambda v: "A. k' e. M %s" % TYBv("k'", v), py)
        return ral_intro(p, c2, "h", "h", XH("m"), lambda v: "A. y' e. %s A. k' e. M %s" % (XY(v), TYBv("k'", "y'")), ph)
    ral_intro(p, c, "m", "m", XM, lambda v: "A. h e. %s A. y' e. %s A. k' e. M %s" % (XH(v), XY("h"), TYBv("k'", "y'")), pm)
    p.done()


# ------------------------------------------------------------------ kubg
DERU = "<. 1o , <. ( E KTl N ) , <. X , <. X , <. 1o , v >. >. >. >. >. e. ( KDer ` F )"
EVV = lambda l: "( ( KEv ` %s ) ` S )" % l
KUBG_H = (("T KMod F", ("E e. KEx", "N e. _om", KPS("E", "N")), "X e. _V"),
          (DERU, "v e. ( KLv ` _om )", "%s C_ %s" % (EVV("v"), EVV("L"))),
          ("L e. ( KLv ` _om )", "S e. %s" % D1, "R e. %s" % D2))
LUL = "( LU ` U. %s )" % EVV("L")
KUBG = "A. q e. %s ( ( KI ` X ) ` <. S , <. q , T >. >. ) e. %s" % (XTs("E", "N", "S", "R", "T"), LUL)


def gen_kubg():
    p = P("kubg", "A type derivably of a universe level below a given one has its values in that universe, in every model, at every valuation reached through the binders of its context.")
    c = Ctx(p, KUBG_H)
    g = c.get
    tl = c.st("syl", [g("T KMod F"), p.st("kmodd3", [], "( T KMod F -> T e. %s )" % D3)], "T e. %s" % D3)
    SRT = "<. 1o , v >."
    XQ = XTs("E", "N", "S", "R", "T")
    HD = (("T KMod F", ("E e. KEx", "N e. _om", KPS("E", "N")), ("X e. _V", "%s e. _V" % SRT)), (DERU, ("S e. %s" % D1, "R e. %s" % D2)))
    VX = lambda q: "( ( KI ` X ) ` <. S , <. %s , T >. >. )" % q
    VS = lambda q: "( ( KI ` %s ) ` <. S , <. %s , T >. >. )" % (SRT, q)
    kd = kasm.apply(p, c, "kderxt", HD, "A. q e. %s %s e. %s" % (XQ, VX("q"), VS("q")),
                    {"%s e. _V" % SRT: c.st("a1i", [p.st("opex", [], "%s e. _V" % SRT)], "%s e. _V" % SRT)})
    ev1 = c.st("syl2anc", [g("S e. %s" % D1), g("v e. ( KLv ` _om )"), p.st("kevom", [], "( ( S e. %s /\\ v e. ( KLv ` _om ) ) -> %s e. _om )" % (D1, EVV("v")))], "%s e. _om" % EVV("v"))
    ev2 = c.st("syl2anc", [g("S e. %s" % D1), g("L e. ( KLv ` _om )"), p.st("kevom", [], "( ( S e. %s /\\ L e. ( KLv ` _om ) ) -> %s e. _om )" % (D1, EVV("L")))], "%s e. _om" % EVV("L"))
    ls = c.st("syl3anc", [ev1, ev2, g("%s C_ %s" % (EVV("v"), EVV("L"))), p.st("lsortsubu", [], "( ( %s e. _om /\\ %s e. _om /\\ %s C_ %s ) -> ( LSort ` %s ) C_ %s )" % (EVV("v"), EVV("L"), EVV("v"), EVV("L"), EVV("v"), LUL))],
              "( LSort ` %s ) C_ %s" % (EVV("v"), LUL))

    def pq(c2):
        ch = [c.H, c2.H]
        L2 = lambda lab, x: up(p, lab, x, ch)
        ql = c2.get("q e. %s" % XQ)
        qd = c2.st("simpld", [xtshr_b(p, c2, "E", L2(g("E e. KEx"), "E e. KEx"), "N", L2(g("N e. _om"), "N e. _om"), L2(g(KPS("E", "N")), KPS("E", "N")), "R", L2(g("R e. %s" % D2), "R e. %s" % D2), "q", ql,
                                       "S", L2(g("S e. %s" % D1), "S e. %s" % D1), "T", L2(tl, "T e. %s" % D3))], "q e. %s" % D2)
        PQ = "%s e. %s" % (VX("q"), VS("q"))
        kq = c2.st("mpd", [ql, c2.st("syl", [L2(kd, "A. q e. %s %s" % (XQ, PQ)), p.st("rsp", [], "( A. q e. %s %s -> ( q e. %s -> %s ) )" % (XQ, PQ, XQ, PQ))], "( q e. %s -> %s )" % (XQ, PQ))], PQ)
        ks = c2.st("syl3anc", [L2(g("S e. %s" % D1), "S e. %s" % D1), qd, L2(tl, "T e. %s" % D3),
                               p.st("kist", [p.st("vex", [], "v e. _V")], "( ( S e. %s /\\ q e. %s /\\ T e. %s ) -> %s = ( LSort ` %s ) )" % (D1, D2, D3, VS("q"), EVV("v")))], "%s = ( LSort ` %s )" % (VS("q"), EVV("v")))
        m1 = c2.st("eleqtrd", [kq, ks], "%s e. ( LSort ` %s )" % (VX("q"), EVV("v")))
        return c2.st("sseldd", [L2(ls, "( LSort ` %s ) C_ %s" % (EVV("v"), LUL)), m1], "%s e. %s" % (VX("q"), LUL))
    ral_intro(p, c, "q", "q", XQ, lambda q: "%s e. %s" % (VX(q), LUL), pq)
    p.done()


# ------------------------------------------------------------------ kxtrc
NKJ = "( %s +o J )" % NK
EPJ = EP
BEN = "( ( KBd ` E ) ` N )"
KXTRC_H = ((("E e. KEx", "N e. _om", KPS("E", "N")), ("K e. _om", KPS(BEN, "K")), ("B e. KEx", "J e. _om", KPS("B", "J"))), ("S e. %s" % D1, "R e. %s" % D2, "U e. %s" % D3))
KXTRC_A = "( %s e. KEx /\\ %s )" % (EP, KPS(EP, NKJ))
KXTRC_B = "A. m e. %s A. h e. %s A. y e. %s y e. %s" % (XTs("E", "N", "S", "R", "U"), XTs(BEN, "K", "S", "m", "U"), XTs("B", "J", "S", "h", "U"), XTs(EP, NKJ, "S", "R", "U"))
KXTRC = "( %s /\\ %s )" % (KXTRC_A, KXTRC_B)


def gen_kxtrc():
    p = P("kxtrc", "A valuation reached through the first ` N ` binders, then ` K ` more, then ` J ` binders of ` B ` is reached through the first ` N + K + J ` binders of the expression whose body after ` N + K ` binders is replaced by ` B ` .")
    c = Ctx(p, KXTRC_H)
    g = c.get
    nk = c.st("syl2anc", [g("N e. _om"), g("K e. _om"), p.st("nnacl", [], "( ( N e. _om /\\ K e. _om ) -> %s e. _om )" % NK)], "%s e. _om" % NK)
    kpNK = kasm.apply(p, c, "kpscmp", (("E e. KEx", "N e. _om", KPS("E", "N")), ("K e. _om", KPS(BEN, "K"))), KPS("E", NK), {})
    DAG = "A. k e. %s ( 1st ` ( 2nd ` ( ( KBd ` %s ) ` k ) ) ) = ( 1st ` ( 2nd ` ( ( KBd ` E ) ` k ) ) )" % (NK, EP)
    BDE = "( ( KBd ` %s ) ` %s ) = B" % (EP, NK)
    dm = kasm.apply(p, c, "kdmrc", (("E e. KEx", "%s e. _om" % NK, KPS("E", NK)), "B e. KEx"), "( %s e. KEx /\\ %s /\\ ( %s /\\ %s ) )" % (EP, KPS(EP, NK), DAG, BDE),
                    {"%s e. _om" % NK: nk, KPS("E", NK): kpNK})
    epK = c.st("simp1d", [dm], "%s e. KEx" % EP)
    kpE = c.st("simp2d", [dm], KPS(EP, NK))
    dag = c.st("simpld", [c.st("simp3d", [dm], "( %s /\\ %s )" % (DAG, BDE))], DAG)
    bde = c.st("simprd", [c.st("simp3d", [dm], "( %s /\\ %s )" % (DAG, BDE))], BDE)
    BEP = "( ( KBd ` %s ) ` %s )" % (EP, NK)
    kpB = c.st("mpbird", [g(KPS("B", "J")), c.st("syl", [bde, p.st("!cong", [], "( %s = B -> ( %s <-> %s ) )" % (BEP, KPS(BEP, "J"), KPS("B", "J")))], "( %s <-> %s )" % (KPS(BEP, "J"), KPS("B", "J")))], KPS(BEP, "J"))
    kpNKJ = kasm.apply(p, c, "kpscmp", tinst((("E e. KEx", "N e. _om", KPS("E", "N")), ("K e. _om", KPS(BEN, "K"))), {"E": EP, "N": NK, "K": "J"}), KPS(EP, NKJ),
                       {"%s e. KEx" % EP: epK, "%s e. _om" % NK: nk, KPS(EP, NK): kpE, KPS(BEP, "J"): kpB})
    pa = c.st("jca", [epK, kpNKJ], KXTRC_A)
    xdm = kasm.apply(p, c, "kxtdm", (("S e. %s" % D1, "R e. %s" % D2, "U e. %s" % D3), ("%s e. KEx" % EP, "E e. KEx", "%s e. _om" % NK), (KPS(EP, NK), KPS("E", NK), DAG)),
                     "%s = %s" % (XTs(EP, NK, "S", "R", "U"), XTs("E", NK, "S", "R", "U")), {"%s e. KEx" % EP: epK, "%s e. _om" % NK: nk, KPS(EP, NK): kpE, KPS("E", NK): kpNK, DAG: dag})
    cmp1, Y1 = xtcmp_g(p, c, "E", g("E e. KEx"), "R", g("R e. %s" % D2), "N", g("N e. _om"), "K", g("K e. _om"), g(KPS("E", "N")), "S", g("S e. %s" % D1), "U", g("U e. %s" % D3))
    cmp2, Y2 = xtcmp_g(p, c, EP, epK, "R", g("R e. %s" % D2), NK, nk, "J", g("J e. _om"), kpE, "S", g("S e. %s" % D1), "U", g("U e. %s" % D3))
    XM = XTs("E", "N", "S", "R", "U")
    XH = lambda m: XTs(BEN, "K", "S", m, "U")
    XY = lambda h: XTs("B", "J", "S", h, "U")
    XF = XTs(EP, NKJ, "S", "R", "U")

    def pm(c2):
        ml = c2.get("m e. %s" % XM)

        def ph(c3):
            hl = c3.get("h e. %s" % XH("m"))

            def py(c4):
                ch4 = [c.H, c2.H, c3.H, c4.H]
                L4 = lambda lab, x: up(p, lab, x, ch4)
                yl = c4.get("y e. %s" % XY("h"))
                m4 = up(p, ml, "m e. %s" % XM, [c2.H, c3.H, c4.H])
                h4 = up(p, hl, "h e. %s" % XH("m"), [c3.H, c4.H])
                hE = iun_in(p, c4, "h", XTs("E", NK, "S", "R", "U"), L4(cmp1, "%s = U_ g e. %s %s" % (XTs("E", NK, "S", "R", "U"), XM, Y1)), XM, Y1, "m", m4, h4)
                hEP = c4.st("eleqtrrd", [hE, L4(xdm, "%s = %s" % (XTs(EP, NK, "S", "R", "U"), XTs("E", NK, "S", "R", "U")))], "h e. %s" % XTs(EP, NK, "S", "R", "U"))
                XBe = c4.st("fveq1d", [c4.st("fveq2d", [L4(bde, BDE)], "( KXt ` %s ) = ( KXt ` B )" % BEP)], "%s = %s" % (XTs(BEP, "J", "S", "h", "U"), XY("h")))
                yB = c4.st("eleqtrrd", [yl, XBe], "y e. %s" % XTs(BEP, "J", "S", "h", "U"))
                return iun_in(p, c4, "y", XF, L4(cmp2, "%s = U_ g e. %s %s" % (XF, XTs(EP, NK, "S", "R", "U"), Y2)), XTs(EP, NK, "S", "R", "U"), Y2, "h", hEP, yB)
            return ral_intro(p, c3, "y", "y", XY("h"), lambda v: "%s e. %s" % (v, XF), py)
        return ral_intro(p, c2, "h", "h", XH("m"), lambda v: "A. y e. %s y e. %s" % (XY(v), XF), ph)
    pb = ral_intro(p, c, "m", "m", XM, lambda v: "A. h e. %s A. y e. %s y e. %s" % (XH(v), XY("h"), XF), pm)
    c.st("jca", [pa, pb], KXTRC)
    p.done()


if __name__ == "__main__":
    gen_knmty()
    gen_ktyg()
    gen_ktyk()
    gen_kubg()
    gen_kxtrc()
    open("k35c.msrc", "w").write("\n".join(kh.L) + "\n")
