#!/usr/bin/env python3
"""Step 4a (k22, second part): the invariant of KEnvC (scoped, a model,
closed entries) is kept by the inductive step ( kenvcstep ), so every
environment with inductive declarations is scoped and has a model
( kenvcind ) and is consistent ( kenvccons ); KEnvC contains KEnvB
( kenvbc ) and is closed under the inductive step ( kenvcadd ).  Writes
k22b.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import KPS, rw, up
from k13c import ral_intro, rsp_at
from kasm import tsub, tinst, apply
from k16b import HD_t, GC
import k20c as K20
import k20e as K20E
import k21c as K21C
import k22a as A
import k11e as KB
import k11c as KC
from k6b import FJ, ev_ex
del kh.L[:]

EV, EV1, EV2 = A.EV, A.EV1, A.EV2
EXT, ADM, ADM_t = A.EXT, A.ADM, A.ADM_t
PGS, YC, CLEf, FAMC = A.PGS, A.YC, A.CLEf, A.FAMC
Y_ = K20.Y_
PG = lambda e: "( %s e. KScp /\\ E. t t KMod %s )" % (e, e)
KSTEP_H = (("E e. %s" % YC, "L e. _om", "M e. _om"), ADM_t)


def el_pgs(p, X):
    return p.st("elrab", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (X, PG("e"), PG(X)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (X, PGS, X, EV, PG(X)))


def el_yc(p, X):
    return p.st("elrab", [p.st("!cong", [], "( z = %s -> ( %s <-> %s ) )" % (X, CLEf("z"), CLEf(X)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (X, YC, X, PGS, CLEf(X)))


def dom_pm(p, c, el):
    """( H -> dom ( 1st ` E ) e. ~P _om ) from ( H -> E e. EV )"""
    e1 = c.st("syl", [c.st("syl", [el, p.st("xp1st", [], "( E e. %s -> ( 1st ` E ) e. ~P %s )" % (EV, EV1))], "( 1st ` E ) e. ~P %s" % EV1), p.st("elpwi", [], "( ( 1st ` E ) e. ~P %s -> ( 1st ` E ) C_ %s )" % (EV1, EV1))], "( 1st ` E ) C_ %s" % EV1)
    d1 = c.st("syl", [e1, p.st("dmss", [], "( ( 1st ` E ) C_ %s -> %s C_ dom %s )" % (EV1, Y_, EV1))], "%s C_ dom %s" % (Y_, EV1))
    d2 = c.st("sstrd", [d1, c.st("a1i", [p.st("dmxpss", [], "dom %s C_ _om" % EV1)], "dom %s C_ _om" % EV1)], "%s C_ _om" % Y_)
    ep = p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("elpw2g", [], "( _om e. _V -> ( %s e. ~P _om <-> %s C_ _om ) )" % (Y_, Y_))], "( %s e. ~P _om <-> %s C_ _om )" % (Y_, Y_))
    return c.st("mpbird", [d2, c.st("a1i", [ep], "( %s e. ~P _om <-> %s C_ _om )" % (Y_, Y_))], "%s e. ~P _om" % Y_)


def gen_kenvcstep():
    p = P("kenvcstep", "Adding an inductive declaration that passes Lean's checks to a scoped environment with a model and closed entries gives such an environment.")
    c = Ctx(p, KSTEP_H)
    g = c.get
    y = c.st("sylib", [g("E e. %s" % YC), el_yc(p, "E")], "( E e. %s /\\ %s )" % (PGS, CLEf("E")))
    pg = c.st("sylib", [c.st("simpld", [y], "E e. %s" % PGS), el_pgs(p, "E")], "( E e. %s /\\ %s )" % (EV, PG("E")))
    eE, sc, mo = c.st("simpld", [pg], "E e. %s" % EV), c.st("simpld", [c.st("simprd", [pg], PG("E"))], "E e. KScp"), c.st("simprd", [c.st("simprd", [pg], PG("E"))], "E. t t KMod E")
    cl = c.st("simprd", [y], CLEf("E"))
    yP = dom_pm(p, c, eE)
    ev = apply(p, c, "kextev", A.KEXTEV_H, "%s e. %s" % (EXT, EV), {"E e. %s" % EV: eE})
    f = {"E e. KScp": sc, "%s e. ~P _om" % Y_: yP}
    sp = apply(p, c, "kindscp", K20E.KSCP_H, "%s e. KScp" % EXT, f)
    clp = c.st("sylib", [cl, p.st("kclecbv", [], "( %s <-> %s )" % (CLEf("E"), A.CLEp("E")))], A.CLEp("E"))
    ce = apply(p, c, "kextcl", A.KEXTCL_H, CLEf(EXT), {A.CLEp("E"): clp})
    # the model
    KX = "E. t t KMod %s" % EXT
    mu = c.st("sylib", [mo, p.st("cbvexvw", [p.st("!cong", [], "( t = u -> ( t KMod E <-> u KMod E ) )")], "( E. t t KMod E <-> E. u u KMod E )")], "E. u u KMod E")
    cu = Ctx(p, (c.t, "u KMod E"))
    chu = [c.H, cu.H]
    fu = {"E e. KScp": up(p, sc, "E e. KScp", chu), "%s e. ~P _om" % Y_: up(p, yP, "%s e. ~P _om" % Y_, chu)}
    km = apply(p, cu, "kindexa", tinst(K21C.KINDXA_H, {"T": "u"}), KX, fu)
    mx = c.st("mpd", [mu, p.st("exlimdv", [p.st("ex", [km], "( %s -> ( u KMod E -> %s ) )" % (c.H, KX))], "( %s -> ( E. u u KMod E -> %s ) )" % (c.H, KX))], KX)
    pe = c.st("mpbird", [c.st("jca", [ev, c.st("jca", [sp, mx], PG(EXT))], "( %s e. %s /\\ %s )" % (EXT, EV, PG(EXT))), c.st("a1i", [el_pgs(p, EXT)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXT, PGS, EXT, EV, PG(EXT)))], "%s e. %s" % (EXT, PGS))
    c.st("mpbird", [c.st("jca", [pe, ce], "( %s e. %s /\\ %s )" % (EXT, PGS, CLEf(EXT))), c.st("a1i", [el_yc(p, EXT)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXT, YC, EXT, PGS, CLEf(EXT)))], "%s e. %s" % (EXT, YC))
    p.done()



SUBP, CLB, DOKB, ED_, EO_, JDER, DOK = KB.SUBP, KB.CLB, KB.DOKB, KB.ED_, KB.EO_, KB.JDER, KB.DOK
CLC = A.CLC
from k11c import rsp_inst


def gen_kenvcss():
    p = P("kenvcss", "Every environment with inductive declarations is scoped, has a model and has closed entries.")
    # YC e. ~P EV
    y1 = p.st("ssrab2", [], "%s C_ %s" % (YC, PGS))
    y1b = p.st("sstri", [y1, p.st("ssrab2", [], "%s C_ %s" % (PGS, EV))], "%s C_ %s" % (YC, EV))
    evx = ev_ex(p)
    yx = p.st("ssexi", [evx, y1b], "%s e. _V" % YC)
    y4 = p.st("mpbir", [y1b, p.st("elpw", [yx], "( %s e. ~P %s <-> %s C_ %s )" % (YC, EV, YC, EV))], "%s e. ~P %s" % (YC, EV))
    # the prelude's scoped sub-environments
    PS = lambda e: "( ( ( 1st ` %s ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` %s ) C_ ( 2nd ` KPrl ) ) /\\ %s e. KScp )" % (e, e, e)
    Hd = "g e. %s" % SUBP
    s1 = p.st("elrab", [p.st("!cong", [], "( e = g -> ( %s <-> %s ) )" % (PS("e"), PS("g")))], "( g e. %s <-> ( g e. %s /\\ %s ) )" % (SUBP, EV, PS("g")))
    s2 = p.st("simprbi", [s1], "( %s -> %s )" % (Hd, PS("g")))
    s3 = p.st("simpld", [s2], "( %s -> ( ( 1st ` g ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` g ) C_ ( 2nd ` KPrl ) ) )" % Hd)
    s4 = p.st("a1i", [p.st("pm3.2i", [p.st("kpcl1", [], KB.CLE1f("KPrl")), p.st("kpcl2", [], KB.CLE2f("KPrl"))], CLEf("KPrl"))], "( %s -> %s )" % (Hd, CLEf("KPrl")))
    s5 = p.st("kclesub", [], "( ( ( ( 1st ` g ) C_ ( 1st ` KPrl ) /\\ ( 2nd ` g ) C_ ( 2nd ` KPrl ) ) /\\ %s ) -> %s )" % (CLEf("KPrl"), CLEf("g")))
    s6 = p.st("syl2anc", [s3, s4, s5], "( %s -> %s )" % (Hd, CLEf("g")))
    s7 = p.st("sseli", [p.st("kenvasub", [], "%s C_ KEnvA" % SUBP)], "( %s -> g e. KEnvA )" % Hd)
    s7e = p.st("syl", [s7, p.st("sseli", [p.st("kenvaev", [], "KEnvA C_ %s" % EV)], "( g e. KEnvA -> g e. %s )" % EV)], "( %s -> g e. %s )" % (Hd, EV))
    s7p = p.st("syl", [s7, p.st("kenvaind", [], "( g e. KEnvA -> %s )" % PG("g"))], "( %s -> %s )" % (Hd, PG("g")))
    s8 = p.st("sylibr", [p.st("jca", [s7e, s7p], "( %s -> ( g e. %s /\\ %s ) )" % (Hd, EV, PG("g"))), el_pgs(p, "g")], "( %s -> g e. %s )" % (Hd, PGS))
    s9 = p.st("sylibr", [p.st("jca", [s8, s6], "( %s -> ( g e. %s /\\ %s ) )" % (Hd, PGS, CLEf("g"))), el_yc(p, "g")], "( %s -> g e. %s )" % (Hd, YC))
    s10 = p.st("ssriv", [s9], "%s C_ %s" % (SUBP, YC))
    # definitions and opaque declarations
    C_t = ((("w e. %s" % YC, "c e. _om"), ("k e. _om", "a e. KEx", "b e. KEx")), DOKB)
    c = Ctx(p, C_t)
    wy = c.st("sylib", [c.get("w e. %s" % YC), el_yc(p, "w")], "( w e. %s /\\ %s )" % (PGS, CLEf("w")))
    wpg = c.st("simpld", [wy], "w e. %s" % PGS)
    wc = c.st("simprd", [wy], CLEf("w"))
    wp = c.st("sylib", [wpg, el_pgs(p, "w")], "( w e. %s /\\ %s )" % (EV, PG("w")))
    wev = c.st("simpld", [wp], "w e. %s" % EV)
    wsc = c.st("simpld", [c.st("simprd", [wp], PG("w"))], "w e. KScp")
    HYPw = "( ( w e. %s /\\ w e. KScp ) /\\ %s )" % (EV, CLEf("w"))
    hw = c.st("jca", [c.st("jca", [wev, wsc], "( w e. %s /\\ w e. KScp )" % EV), wc], HYPw)
    CLNM = "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (CL("a", "(/)"), CL("b", "(/)"), KC.NM("w", "a"), KC.NM("w", "b"))
    kd = p.st("kderclo", [], "( ( %s /\\ %s ) -> %s )" % (HYPw, JDER, CLNM))
    jd = c.st("simprd", [c.get(DOKB)], JDER)
    cn = c.st("syl2anc", [hw, jd, kd], CLNM)
    nd = c.st("simpld", [c.get(DOKB)], "-. c e. dom ( 1st ` w )")
    dok = c.st("3jca", [nd, jd, cn], DOK)
    STEPP = "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (DOK, ED_, PGS, EO_, PGS)
    QP = "A. w e. %s A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % (PGS, STEPP)
    kcl = c.st("a1i", [p.st("kenvcl", [], QP)], QP)
    qs = [("w", PGS, wpg), ("c", "_om", c.get("c e. _om")), ("k", "_om", c.get("k e. _om")), ("a", "KEx", c.get("a e. KEx")), ("b", "KEx", c.get("b e. KEx"))]
    cur, curf = kcl, QP
    for (v_, dom_, ml) in qs:
        pre = "A. %s e. %s " % (v_, dom_)
        assert curf.startswith(pre)
        rest = curf[len(pre):]
        r_ = c.st("syl", [cur, p.st("rsp", [], "( %s -> ( %s e. %s -> %s ) )" % (curf, v_, dom_, rest))], "( %s e. %s -> %s )" % (v_, dom_, rest))
        cur, curf = c.st("mpd", [ml, r_], rest), rest
    q2 = cur
    q3 = c.st("mpd", [dok, q2], "( %s e. %s /\\ %s e. %s )" % (ED_, PGS, EO_, PGS))
    clab = c.st("simpld", [cn], "( %s /\\ %s )" % (CL("a", "(/)"), CL("b", "(/)")))
    kcd = p.st("kcledef", [], "( ( %s /\\ ( %s /\\ %s ) ) -> ( %s /\\ %s ) )" % (CLEf("w"), CL("a", "(/)"), CL("b", "(/)"), CLEf(ED_), CLEf(EO_)))
    kc = c.st("syl2anc", [wc, clab, kcd], "( %s /\\ %s )" % (CLEf(ED_), CLEf(EO_)))
    outs = []
    for Ex, rule in ((ED_, "simpld"), (EO_, "simprd")):
        m3 = c.st("jca", [c.st(rule, [q3], "%s e. %s" % (Ex, PGS)), c.st(rule, [kc], CLEf(Ex))], "( %s e. %s /\\ %s )" % (Ex, PGS, CLEf(Ex)))
        outs.append(c.st("sylibr", [m3, el_yc(p, Ex)], "%s e. %s" % (Ex, YC)))
    st = c.st("jca", outs, "( %s e. %s /\\ %s e. %s )" % (ED_, YC, EO_, YC))
    STEPY = "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (DOKB, ED_, YC, EO_, YC)
    H0 = "( ( w e. %s /\\ c e. _om ) /\\ ( k e. _om /\\ a e. KEx /\\ b e. KEx ) )" % YC
    t1 = p.st("ex", [st], "( %s -> %s )" % (H0, STEPY))
    t2 = p.st("ralrimivvva", [t1], "( ( w e. %s /\\ c e. _om ) -> A. k e. _om A. a e. KEx A. b e. KEx %s )" % (YC, STEPY))
    t3 = p.st("rgen2", [t2], "A. w e. %s A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % (YC, STEPY))
    clb = p.st("pm3.2i", [s10, t3], CLB(YC))
    # inductive declarations
    ADMi = A.ADMv("e0", "d0", "r0")
    EXTi = A.EXTv("e0", "d0", "r0", "l0", "n1")
    ci = Ctx(p, ((("e0 e. %s" % YC, "r0 e. _om"), ("l0 e. _om", "n1 e. _om")), ADMi))
    sb = {"E": "e0", "D": "d0", "R": "r0", "L": "l0", "M": "n1"}
    ks = apply(p, ci, "kenvcstep", tinst(KSTEP_H, sb), "%s e. %s" % (EXTi, YC), {})
    BOD = "( %s -> %s e. %s )" % (ADMi, EXTi, YC)
    i1 = p.st("ex", [ks], "( ( ( e0 e. %s /\\ r0 e. _om ) /\\ ( l0 e. _om /\\ n1 e. _om ) ) -> %s )" % (YC, BOD))
    i2 = p.st("ralrimivva", [i1], "( ( e0 e. %s /\\ r0 e. _om ) -> A. l0 e. _om A. n1 e. _om %s )" % (YC, BOD))
    i3 = p.st("ralrimiva", [i2], "( e0 e. %s -> A. r0 e. _om A. l0 e. _om A. n1 e. _om %s )" % (YC, BOD))
    i4 = p.st("alrimiv", [i3], "( e0 e. %s -> A. d0 A. r0 e. _om A. l0 e. _om A. n1 e. _om %s )" % (YC, BOD))
    i5 = p.st("rgen", [i4], A.IND(YC))
    cl = p.st("pm3.2i", [clb, i5], CLC(YC))
    f2 = p.st("elrab", [p.st("!cong", [], "( x = %s -> ( %s <-> %s ) )" % (YC, CLC("x"), CLC(YC)))], "( %s e. %s <-> ( %s e. ~P %s /\\ %s ) )" % (YC, FAMC, YC, EV, CLC(YC)))
    f3 = p.st("mpbir2an", [y4, cl, f2], "%s e. %s" % (YC, FAMC))
    f5 = p.st("ax-mp", [f3, p.st("intss1", [], "( %s e. %s -> |^| %s C_ %s )" % (YC, FAMC, FAMC, YC))], "|^| %s C_ %s" % (FAMC, YC))
    p.st("eqsstri", [p.st("df-kenvc", [], "KEnvC = |^| %s" % FAMC), f5], "KEnvC C_ %s" % YC)
    p.done()


def gen_kenvcind():
    p = P("kenvcind", "Every environment with inductive declarations is scoped and has a model.")
    a = p.st("sseli", [p.st("kenvcss", [], "KEnvC C_ %s" % YC)], "( E e. KEnvC -> E e. %s )" % YC)
    b = p.st("simpld", [p.st("sylib", [a, el_yc(p, "E")], "( E e. KEnvC -> ( E e. %s /\\ %s ) )" % (PGS, CLEf("E")))], "( E e. KEnvC -> E e. %s )" % PGS)
    p.st("simprd", [p.st("sylib", [b, el_pgs(p, "E")], "( E e. KEnvC -> ( E e. %s /\\ %s ) )" % (EV, PG("E")))], "( E e. KEnvC -> %s )" % PG("E"))
    p.done()
    p = P("kenvccons", "Consistency of Lean4Lean's judgment with Eq, Iff, Nonempty, Quot, the three axioms and non-recursive inductive declarations that pass Lean's checks: in no environment built by these declarations does a term have type ` forall p : Prop , p ` in the empty context.")
    a = p.st("simprd", [p.st("kenvcind", [], "( E e. KEnvC -> %s )" % PG("E"))], "( E e. KEnvC -> E. t t KMod E )")
    b = p.st("exlimiv", [p.st("kcons", [], "( t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)], "( E. t t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)
    p.st("syl", [a, b], "( E e. KEnvC -> -. %s e. ( KDer ` E ) )" % FJ)
    p.done()



def gen_kenvbc():
    p = P("kenvbc", "The environments built by Lean4Lean's definitions and opaque declarations are environments with inductive declarations.")
    FAMB = KB.FAMB
    a = p.st("ss2rabi", [p.st("a1i", [p.st("simpl", [], "( %s -> %s )" % (CLC("x"), CLB("x")))], "( x e. ~P %s -> ( %s -> %s ) )" % (EV, CLC("x"), CLB("x")))], "%s C_ %s" % (FAMC, FAMB))
    b = p.st("ax-mp", [a, p.st("intss", [], "( %s C_ %s -> |^| %s C_ |^| %s )" % (FAMC, FAMB, FAMB, FAMC))], "|^| %s C_ |^| %s" % (FAMB, FAMC))
    x1 = p.st("eqsstri", [p.st("df-kenvb", [], "KEnvB = |^| %s" % FAMB), b], "KEnvB C_ |^| %s" % FAMC)
    p.st("sseqtrri", [x1, p.st("df-kenvc", [], "KEnvC = |^| %s" % FAMC)], "KEnvB C_ KEnvC")
    p.done()



KADD_H = ("E e. KEnvC", ADM_t, ("L e. _om", "M e. _om"))


def gen_kenvcadd():
    p = P("kenvcadd", "The environments with inductive declarations are closed under adding a non-recursive inductive declaration that passes Lean's checks.")
    c = Ctx(p, KADD_H)
    g = c.get
    eV = c.st("elexd", [g("E e. KEnvC")], "E e. _V")
    df = p.st("df-kenvc", [], "KEnvC = |^| %s" % FAMC)
    e1 = c.st("eleqtrdi", [g("E e. KEnvC"), df], "E e. |^| %s" % FAMC)
    e2 = c.st("mpbid", [e1, c.st("syl", [eV, p.st("elintrabg", [], "( E e. _V -> ( E e. |^| %s <-> A. x e. ~P %s ( %s -> E e. x ) ) )" % (FAMC, EV, CLC("x")))],
                                 "( E e. |^| %s <-> A. x e. ~P %s ( %s -> E e. x ) )" % (FAMC, EV, CLC("x")))], "A. x e. ~P %s ( %s -> E e. x )" % (EV, CLC("x")))
    c2 = Ctx(p, ((c.t, "x e. ~P %s" % EV), CLC("x")))
    ch2 = [c.H, tstr((c.t, "x e. ~P %s" % EV)), c2.H]
    r = c2.st("syl", [up(p, e2, "A. x e. ~P %s ( %s -> E e. x )" % (EV, CLC("x")), ch2), p.st("rsp", [], "( A. x e. ~P %s ( %s -> E e. x ) -> ( x e. ~P %s -> ( %s -> E e. x ) ) )" % (EV, CLC("x"), EV, CLC("x")))],
                  "( x e. ~P %s -> ( %s -> E e. x ) )" % (EV, CLC("x")))
    eX = c2.st("mpd", [c2.get(CLC("x")), c2.st("mpd", [c2.get("x e. ~P %s" % EV), r], "( %s -> E e. x )" % CLC("x"))], "E e. x")
    ind = c2.st("simprd", [c2.get(CLC("x"))], A.IND("x"))
    B4 = lambda e, d, r_, l, n: "( %s -> %s e. x )" % (A.ADMv(e, d, r_), A.EXTv(e, d, r_, l, n))
    i1 = rsp_at(p, c2, "e0", "E", "x", lambda e: "A. d0 A. r0 e. _om A. l0 e. _om A. n1 e. _om %s" % B4(e, "d0", "r0", "l0", "n1"), ind, eX)
    dV = up(p, g("D e. _V"), "D e. _V", ch2)
    sg = p.st("spcgv", [p.st("!cong", [], "( d0 = D -> ( A. r0 e. _om A. l0 e. _om A. n1 e. _om %s <-> A. r0 e. _om A. l0 e. _om A. n1 e. _om %s ) )" % (B4("E", "d0", "r0", "l0", "n1"), B4("E", "D", "r0", "l0", "n1")))],
              "( D e. _V -> ( A. d0 A. r0 e. _om A. l0 e. _om A. n1 e. _om %s -> A. r0 e. _om A. l0 e. _om A. n1 e. _om %s ) )" % (B4("E", "d0", "r0", "l0", "n1"), B4("E", "D", "r0", "l0", "n1")))
    i2 = c2.st("sylc", [dV, i1, sg], "A. r0 e. _om A. l0 e. _om A. n1 e. _om %s" % B4("E", "D", "r0", "l0", "n1"))
    i3 = rsp_at(p, c2, "r0", "R", "_om", lambda r_: "A. l0 e. _om A. n1 e. _om %s" % B4("E", "D", r_, "l0", "n1"), i2, up(p, g("R e. _om"), "R e. _om", ch2))
    i4 = rsp_at(p, c2, "l0", "L", "_om", lambda l: "A. n1 e. _om %s" % B4("E", "D", "R", l, "n1"), i3, up(p, g("L e. _om"), "L e. _om", ch2))
    i5 = rsp_at(p, c2, "n1", "M", "_om", lambda n: B4("E", "D", "R", "L", n), i4, up(p, g("M e. _om"), "M e. _om", ch2))
    assert A.ADMv("E", "D", "R") == ADM
    xx = c2.st("mpd", [up(p, g(ADM), ADM, ch2), i5], "%s e. x" % EXT)
    r1 = p.st("ex", [xx], "( %s -> ( %s -> %s e. x ) )" % (tstr((c.t, "x e. ~P %s" % EV)), CLC("x"), EXT))
    r2 = p.st("ralrimiva", [r1], "( %s -> A. x e. ~P %s ( %s -> %s e. x ) )" % (c.H, EV, CLC("x"), EXT))
    bi = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % EXT), p.st("elintrabg", [], "( %s e. _V -> ( %s e. |^| %s <-> A. x e. ~P %s ( %s -> %s e. x ) ) )" % (EXT, EXT, FAMC, EV, CLC("x"), EXT))],
               "( %s e. |^| %s <-> A. x e. ~P %s ( %s -> %s e. x ) )" % (EXT, FAMC, EV, CLC("x"), EXT))
    r3 = c.st("sylibr", [r2, bi], "%s e. |^| %s" % (EXT, FAMC))
    c.st("eleqtrrdi", [r3, df], "%s e. KEnvC" % EXT)
    p.done()


if __name__ == "__main__":
    gen_kenvcstep()
    gen_kenvcss()
    gen_kenvcind()
    gen_kenvbc()
    gen_kenvcadd()
    open("k22b.msrc", "w").write("\n".join(kh.L) + "\n")
