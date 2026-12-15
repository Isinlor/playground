#!/usr/bin/env python3
"""Step 4c, M5 (k52, third part), ported from k37b: the admissibility
conditions of a mutual block ( ADMM : the leaves of ` kmindexar ` without the
model, the scoping of the environment, the domain of its names and the
expression facts of k52b, which the environment step derives, and with the
block nonempty), the step for a mutual block ( kmenvestep : a
scoped environment with a model and closed entries, extended by an admissible
mutual block, is again such an environment), and the environments KEnvE,
reachable from a scoped sub-environment of the prelude by Lean4Lean's
definitions and opaque declarations, by inductive declarations with one type
former ( df-kenvc , df-kenvd ) and by admissible mutual blocks: every such
environment is scoped and has a model ( kenveind ) and is consistent
( kenvecons ); KEnvE contains KEnvD ( kenvde ) and is closed under the three
kinds of declarations ( kenveadd , kenveaddr , kenveadda ).
Writes k52c.msrc."""
import re
import kh
from kh import P
from kind import Ctx, tstr
from k13b import up
from k13c import rsp_at
from kasm import tsub, tinst, apply
import k22a as A
import k22b as B
import k37a
import k37b
import k48b
import k48c
import k51b
import k52a
import k52b
from k33a import split_tree
from k30o import grp
from k6b import FJ, ev_ex
del kh.L[:]

EV, YC, PGS, CLEf, CLC = A.EV, A.YC, A.PGS, A.CLEf, A.CLC
PG, el_pgs, el_yc, dom_pm = B.PG, B.el_pgs, B.el_yc, B.dom_pm
YE, EXTM = k52a.YE, k52a.EXTM
assert B.Y_ == YE
YPM = "%s e. ~P _om" % YE
assert k51b.KMADM_L[:2] == ["T KMod E", "E e. KScp"] and YPM in k51b.KMADM_L
DER = [k52b.MKALL, k52b.GG2, k52b.GH2, k52b.A1K, k52b.A1P]
assert all(x in k51b.KMADM_L for x in DER + [k52b.PEREXF])
ADMM_L = [k52b.PEREXP if l == k52b.PEREXF else l for l in k51b.KMADM_L[2:] if l != YPM and l not in DER] + [k52b.NF0]
assert set(k52b.KMMKALL_L) | set(k52b.KMRTGX_L) | set(k52b.KMPEREX_L) <= set(ADMM_L)
ADMM_t = grp(ADMM_L)
ADMM = tstr(ADMM_t)
for _l in ADMM_L:
    assert not set(t for t in _l.split() if re.fullmatch(r"[A-Z]", t)) - {"D", "E", "L", "R"}, _l[:80]
assert set(k52a.CLRM_L) <= set(ADMM_L)
KSTEPM_H = (("E e. %s" % YC, "L e. _om", "M e. _om"), ADMM_t)
XV = k37b.XV
ADMMv = lambda e, d, r, l: tsub(ADMM, {"E": e, "D": d, "R": r, "L": l})
EXTMv = lambda e, d, r, l, n: tsub(EXTM, {"E": e, "D": d, "R": r, "L": l, "M": n})
INDM = lambda x: "A. e0 e. %s A. d0 A. r0 A. l0 e. _om A. n1 e. _om ( %s -> %s e. %s )" % (x, ADMMv("e0", "d0", "r0", "l0"), EXTMv("e0", "d0", "r0", "l0", "n1"), x)
CLD, INDR = k37b.CLD, k37b.INDR
CLM = lambda x: "( %s /\\ %s )" % (CLD(x), INDM(x))
FAME = "{ %s e. ~P %s | %s }" % (XV, EV, CLM(XV))
for _v in (XV, "y0", "e0", "d0", "r0", "l0", "n1", "u", "t"):
    assert _v not in ADMM.split() and _v not in EXTM.split(), _v
SB = {"E": "e0", "D": "d0", "R": "r0", "L": "l0", "M": "n1"}
assert "z" not in EXTM.split() and "z" not in EV.split()
CLEq = k52a.CLEq
assert YC == "{ z e. %s | %s }" % (PGS, CLEf("z"))


def el_ycq(p, X):
    """( X e. YC <-> ( X e. PGS /\\ CLEq(X) ) ) through kclecbq ( X may contain e )"""
    RQ = "{ z e. %s | %s }" % (PGS, CLEq("z"))
    eq = p.st("rabbii", [p.st("kclecbq", [], "( %s <-> %s )" % (CLEf("z"), CLEq("z")))], "%s = %s" % (YC, RQ))
    el = p.st("elrab", [p.st("!cong", [], "( z = %s -> ( %s <-> %s ) )" % (X, CLEq("z"), CLEq(X)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (X, RQ, X, PGS, CLEq(X)))
    return p.st("bitri", [p.st("eleq2i", [eq], "( %s e. %s <-> %s e. %s )" % (X, YC, X, RQ)), el], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (X, YC, X, PGS, CLEq(X)))


def el_pgsz(p, X):
    """( X e. PGS <-> ( X e. EV /\\ PG(X) ) ) through the bound variable z ( X may contain e )"""
    RZ = "{ z e. %s | %s }" % (EV, PG("z"))
    cb = p.st("cbvrabv", [p.st("!cong", [], "( e = z -> ( %s <-> %s ) )" % (PG("e"), PG("z")))], "%s = %s" % (PGS, RZ))
    el = p.st("elrab", [p.st("!cong", [], "( z = %s -> ( %s <-> %s ) )" % (X, PG("z"), PG(X)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (X, RZ, X, EV, PG(X)))
    return p.st("bitri", [p.st("eleq2i", [cb], "( %s e. %s <-> %s e. %s )" % (X, PGS, X, RZ)), el], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (X, PGS, X, EV, PG(X)))


def gen_kmenvestep():
    p = P("kmenvestep", "Adding an admissible mutual block to a scoped environment with a model and closed entries gives such an environment.")
    c = Ctx(p, KSTEPM_H)
    g = c.get
    y = c.st("sylib", [g("E e. %s" % YC), el_yc(p, "E")], "( E e. %s /\\ %s )" % (PGS, CLEf("E")))
    pg = c.st("sylib", [c.st("simpld", [y], "E e. %s" % PGS), el_pgs(p, "E")], "( E e. %s /\\ %s )" % (EV, PG("E")))
    eE, sc, mo = c.st("simpld", [pg], "E e. %s" % EV), c.st("simpld", [c.st("simprd", [pg], PG("E"))], "E e. KScp"), c.st("simprd", [c.st("simprd", [pg], PG("E"))], "E. t t KMod E")
    cl = c.st("simprd", [y], CLEf("E"))
    yP = dom_pm(p, c, eE)
    ev = apply(p, c, "kmextevr", k52a.KMEXTEVR_H, "%s e. %s" % (EXTM, EV), {"E e. %s" % EV: eE})
    YY = "%s C_ %s" % (YE, YE)
    yy = c.st("a1i", [p.st("ssid", [], YY)], YY)
    # the expression facts ( k52b )
    der = {k52b.MKALL: apply(p, c, "kmmkall", k52b.KMMKALL_H, k52b.MKALL, {}), k52b.PEREXF: apply(p, c, "kmperex", k52b.KMPEREX_H, k52b.PEREXF, {})}
    der.update(split_tree(p, c, apply(p, c, "kmrtgx", k52b.KMRTGX_H, k52b.KMRTGX, {}), grp([k52b.GG2, k52b.GH2, k52b.A1K, k52b.A1P])))
    fs = {"E e. KScp": sc, YPM: yP, YY: yy}
    fs.update(der)
    sp = apply(p, c, "kmindscpr", tinst(k48c.KMSCPR_H, {"Y": YE}), "%s e. KScp" % EXTM, fs)
    clp = c.st("sylib", [cl, p.st("kclecbv", [], "( %s <-> %s )" % (CLEf("E"), A.CLEp("E")))], A.CLEp("E"))
    fx = {A.CLEp("E"): clp}
    ce = apply(p, c, "kmextclr", k52a.KMEXTCLR_H, CLEq(EXTM), fx)
    # the model
    KX = "E. t t KMod %s" % EXTM
    assert k48b.KMINDXR == "E. l l KMod %s" % EXTM and "l" not in c.H.split()
    mu = c.st("sylib", [mo, p.st("cbvexvw", [p.st("!cong", [], "( t = u -> ( t KMod E <-> u KMod E ) )")], "( E. t t KMod E <-> E. u u KMod E )")], "E. u u KMod E")
    cu = Ctx(p, (c.t, "u KMod E"))
    chu = [c.H, cu.H]
    fu = {"E e. KScp": up(p, sc, "E e. KScp", chu), YPM: up(p, yP, YPM, chu)}
    for k_, v_ in der.items():
        fu[k_] = up(p, v_, k_, chu)
    km = apply(p, cu, "kmindexar", tinst(k51b.KMADM_H, {"T": "u"}), k48b.KMINDXR, fu)
    km2 = cu.st("sylib", [km, p.st("cbvexvw", [p.st("!cong", [], "( l = t -> ( l KMod %s <-> t KMod %s ) )" % (EXTM, EXTM))], "( %s <-> %s )" % (k48b.KMINDXR, KX))], KX)
    mx = c.st("mpd", [mu, p.st("exlimdv", [p.st("ex", [km2], "( %s -> ( u KMod E -> %s ) )" % (c.H, KX))], "( %s -> ( E. u u KMod E -> %s ) )" % (c.H, KX))], KX)
    pe = c.st("mpbird", [c.st("jca", [ev, c.st("jca", [sp, mx], PG(EXTM))], "( %s e. %s /\\ %s )" % (EXTM, EV, PG(EXTM))), c.st("a1i", [el_pgsz(p, EXTM)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTM, PGS, EXTM, EV, PG(EXTM)))], "%s e. %s" % (EXTM, PGS))
    c.st("mpbird", [c.st("jca", [pe, ce], "( %s e. %s /\\ %s )" % (EXTM, PGS, CLEq(EXTM))), c.st("a1i", [el_ycq(p, EXTM)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTM, YC, EXTM, PGS, CLEq(EXTM)))], "%s e. %s" % (EXTM, YC))
    p.done()


def gen_defs():
    toks = sorted(set(t for t in FAME.split() if re.fullmatch(r"[a-z]'?|[a-z][01]", t)))
    kh.L.extend([
        "$( The environments with the axioms and inductive declarations, also",
        "   mutual ones: those reachable from a scoped sub-environment of the",
        "   prelude by Lean4Lean's definitions and opaque declarations, by",
        "   inductive declarations with one type former ( ` df-kenvc ` ,",
        "   ` df-kenvd ` ) and by mutual blocks that pass Lean's checks.  A block",
        "   ` d0 ` with recursor names ` r0 ` adds the type formers, the",
        "   constructors and the recursors with induction hypotheses (with level",
        "   counts ` l0 ` and ` n1 ` ) and the iota rules. $)",
        "$c KEnvE $.",
        "$( Extend class notation with the environments with mutual inductive",
        "   declarations. $)",
        "ckenve $a class KEnvE $.",
        "${",
        "  $d %s $." % " ".join(toks),
        "  $( Define the environments with mutual inductive declarations. $)",
        "  df-kenve $a |- KEnvE = |^| %s $." % FAME,
        "$}",
        ""])


def ind_yc(p, step, H_t, sb, ADMi, EXTi, rdom):
    """|- A. e0 e. YC A. d0 A. r0 [ e. _om ] A. l0 e. _om A. n1 e. _om ( ADMi -> EXTi e. YC ) from the step lemma"""
    ER = ("e0 e. %s" % YC, "r0 e. _om") if rdom else "e0 e. %s" % YC
    ci = Ctx(p, ((ER, ("l0 e. _om", "n1 e. _om")), ADMi))
    ks = apply(p, ci, step, tinst(H_t, sb), "%s e. %s" % (EXTi, YC), {})
    BOD = "( %s -> %s e. %s )" % (ADMi, EXTi, YC)
    i1 = p.st("ex", [ks], "( %s -> %s )" % (tstr((ER, ("l0 e. _om", "n1 e. _om"))), BOD))
    i2 = p.st("ralrimivva", [i1], "( %s -> A. l0 e. _om A. n1 e. _om %s )" % (tstr(ER), BOD))
    if rdom:
        RQ = "A. r0 e. _om"
        i3 = p.st("ralrimiva", [i2], "( e0 e. %s -> %s A. l0 e. _om A. n1 e. _om %s )" % (YC, RQ, BOD))
    else:
        RQ = "A. r0"
        i3 = p.st("alrimiv", [i2], "( e0 e. %s -> %s A. l0 e. _om A. n1 e. _om %s )" % (YC, RQ, BOD))
    i4 = p.st("alrimiv", [i3], "( e0 e. %s -> A. d0 %s A. l0 e. _om A. n1 e. _om %s )" % (YC, RQ, BOD))
    return p.st("rgen", [i4], "A. e0 e. %s A. d0 %s A. l0 e. _om A. n1 e. _om %s" % (YC, RQ, BOD))


def gen_kenvess():
    p = P("kenvess", "Every environment with mutual inductive declarations is scoped, has a model and has closed entries.")
    y1 = p.st("ssrab2", [], "%s C_ %s" % (YC, PGS))
    y1b = p.st("sstri", [y1, p.st("ssrab2", [], "%s C_ %s" % (PGS, EV))], "%s C_ %s" % (YC, EV))
    evx = ev_ex(p)
    yx = p.st("ssexi", [evx, y1b], "%s e. _V" % YC)
    y4 = p.st("mpbir", [y1b, p.st("elpw", [yx], "( %s e. ~P %s <-> %s C_ %s )" % (YC, EV, YC, EV))], "%s e. ~P %s" % (YC, EV))
    cl = p.st("kyccl", [], CLC(YC))
    sbr = dict(SB)
    ADMr, EXTr = k37b.ADMRv("e0", "d0", "r0", "l0"), k37b.EXTRv("e0", "d0", "r0", "l0", "n1")
    ir = ind_yc(p, "kenvdstep", k37b.KSTEPR_H, sbr, ADMr, EXTr, True)
    assert "A. e0 e. %s A. d0 A. r0 e. _om A. l0 e. _om A. n1 e. _om ( %s -> %s e. %s )" % (YC, ADMr, EXTr, YC) == INDR(YC)
    im = ind_yc(p, "kmenvestep", KSTEPM_H, SB, ADMMv("e0", "d0", "r0", "l0"), EXTMv("e0", "d0", "r0", "l0", "n1"), False)
    cd = p.st("pm3.2i", [cl, ir], CLD(YC))
    cm = p.st("pm3.2i", [cd, im], CLM(YC))
    f2 = p.st("elrab", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XV, YC, CLM(XV), CLM(YC)))], "( %s e. %s <-> ( %s e. ~P %s /\\ %s ) )" % (YC, FAME, YC, EV, CLM(YC)))
    f3 = p.st("mpbir2an", [y4, cm, f2], "%s e. %s" % (YC, FAME))
    f5 = p.st("ax-mp", [f3, p.st("intss1", [], "( %s e. %s -> |^| %s C_ %s )" % (YC, FAME, FAME, YC))], "|^| %s C_ %s" % (FAME, YC))
    p.st("eqsstri", [p.st("df-kenve", [], "KEnvE = |^| %s" % FAME), f5], "KEnvE C_ %s" % YC)
    p.done()


def gen_kenveind():
    p = P("kenveind", "Every environment with mutual inductive declarations is scoped and has a model.")
    a = p.st("sseli", [p.st("kenvess", [], "KEnvE C_ %s" % YC)], "( E e. KEnvE -> E e. %s )" % YC)
    b = p.st("simpld", [p.st("sylib", [a, el_yc(p, "E")], "( E e. KEnvE -> ( E e. %s /\\ %s ) )" % (PGS, CLEf("E")))], "( E e. KEnvE -> E e. %s )" % PGS)
    p.st("simprd", [p.st("sylib", [b, el_pgs(p, "E")], "( E e. KEnvE -> ( E e. %s /\\ %s ) )" % (EV, PG("E")))], "( E e. KEnvE -> %s )" % PG("E"))
    p.done()
    p = P("kenvecons", "Consistency of Lean4Lean's judgment with Eq, Iff, Nonempty, Quot, the three axioms and inductive declarations, also mutual ones and ones with recursive fields, that pass Lean's checks: in no environment built by these declarations does a term have type ` forall p : Prop , p ` in the empty context.")
    a = p.st("simprd", [p.st("kenveind", [], "( E e. KEnvE -> %s )" % PG("E"))], "( E e. KEnvE -> E. t t KMod E )")
    b = p.st("exlimiv", [p.st("kcons", [], "( t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)], "( E. t t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)
    p.st("syl", [a, b], "( E e. KEnvE -> -. %s e. ( KDer ` E ) )" % FJ)
    p.done()


def gen_kenvde():
    p = P("kenvde", "The environments with recursive inductive declarations are environments with mutual inductive declarations.")
    FAMD = k37b.FAMD
    a = p.st("elrab", [p.st("!cong", [], "( %s = y0 -> ( %s <-> %s ) )" % (XV, CLM(XV), CLM("y0")))], "( y0 e. %s <-> ( y0 e. ~P %s /\\ %s ) )" % (FAME, EV, CLM("y0")))
    b = p.st("elrab", [p.st("!cong", [], "( %s = y0 -> ( %s <-> %s ) )" % (XV, CLD(XV), CLD("y0")))], "( y0 e. %s <-> ( y0 e. ~P %s /\\ %s ) )" % (FAMD, EV, CLD("y0")))
    im = p.st("anim2i", [p.st("simpl", [], "( %s -> %s )" % (CLM("y0"), CLD("y0")))], "( ( y0 e. ~P %s /\\ %s ) -> ( y0 e. ~P %s /\\ %s ) )" % (EV, CLM("y0"), EV, CLD("y0")))
    e = p.st("3imtr4i", [im, a, b], "( y0 e. %s -> y0 e. %s )" % (FAME, FAMD))
    ss = p.st("ssriv", [e], "%s C_ %s" % (FAME, FAMD))
    b2 = p.st("ax-mp", [ss, p.st("intss", [], "( %s C_ %s -> |^| %s C_ |^| %s )" % (FAME, FAMD, FAMD, FAME))], "|^| %s C_ |^| %s" % (FAMD, FAME))
    x1 = p.st("eqsstri", [p.st("df-kenvd", [], "KEnvD = |^| %s" % FAMD), b2], "KEnvD C_ |^| %s" % FAME)
    p.st("sseqtrri", [x1, p.st("df-kenve", [], "KEnvE = |^| %s" % FAME)], "KEnvD C_ KEnvE")
    p.done()


def add_step(name, desc, H, ADMx, ADMf, EXTx, EXTf, indsel, rdom):
    """closure of KEnvE under a step: ADMf ( e , d , r , l ) the admissibility, EXTf ( e , d , r , l , n ) the extension;
    rdom: the recursor names r0 range over _om (one recursor) or over all sets (a family of recursor names)"""
    p = P(name, desc)
    c = Ctx(p, H)
    g = c.get
    eV = c.st("elexd", [g("E e. KEnvE")], "E e. _V")
    df = p.st("df-kenve", [], "KEnvE = |^| %s" % FAME)
    ALLX = "A. %s e. ~P %s ( %s -> E e. %s )" % (XV, EV, CLM(XV), XV)
    e1 = c.st("eleqtrdi", [g("E e. KEnvE"), df], "E e. |^| %s" % FAME)
    e2 = c.st("mpbid", [e1, c.st("syl", [eV, p.st("elintrabg", [], "( E e. _V -> ( E e. |^| %s <-> %s ) )" % (FAME, ALLX))], "( E e. |^| %s <-> %s )" % (FAME, ALLX))], ALLX)
    c1t = (c.t, "%s e. ~P %s" % (XV, EV))
    c2 = Ctx(p, (c1t, CLM(XV)))
    ch2 = [c.H, tstr(c1t), c2.H]
    r = c2.st("syl", [up(p, e2, ALLX, ch2), p.st("rsp", [], "( %s -> ( %s e. ~P %s -> ( %s -> E e. %s ) ) )" % (ALLX, XV, EV, CLM(XV), XV))], "( %s e. ~P %s -> ( %s -> E e. %s ) )" % (XV, EV, CLM(XV), XV))
    eX = c2.st("mpd", [c2.get(CLM(XV)), c2.st("mpd", [c2.get("%s e. ~P %s" % (XV, EV)), r], "( %s -> E e. %s )" % (CLM(XV), XV))], "E e. %s" % XV)
    INDx = indsel(p, c2)
    RQ = "A. r0 e. _om" if rdom else "A. r0"
    B4 = lambda e, d, r_, l, n: "( %s -> %s e. %s )" % (ADMf(e, d, r_, l), EXTf(e, d, r_, l, n), XV)
    Q = lambda e, d, r_, l, n: "%s A. l0 e. _om A. n1 e. _om %s" % (RQ, B4(e, d, r_, l, n))
    i1 = rsp_at(p, c2, "e0", "E", XV, lambda e: "A. d0 %s" % Q(e, "d0", "r0", "l0", "n1"), INDx, eX)

    def spc(lab, v, V, F):
        vV = up(p, g("%s e. _V" % V), "%s e. _V" % V, ch2)
        sg = p.st("spcgv", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (v, V, F(v), F(V)))], "( %s e. _V -> ( A. %s %s -> %s ) )" % (V, v, F(v), F(V)))
        return c2.st("sylc", [vV, lab, sg], F(V))
    i2 = spc(i1, "d0", "D", lambda d: Q("E", d, "r0", "l0", "n1"))
    R4 = lambda r_: "A. l0 e. _om A. n1 e. _om %s" % B4("E", "D", r_, "l0", "n1")
    if rdom:
        i3 = rsp_at(p, c2, "r0", "R", "_om", R4, i2, up(p, g("R e. _om"), "R e. _om", ch2))
    else:
        i3 = spc(i2, "r0", "R", R4)
    i4 = rsp_at(p, c2, "l0", "L", "_om", lambda l: "A. n1 e. _om %s" % B4("E", "D", "R", l, "n1"), i3, up(p, g("L e. _om"), "L e. _om", ch2))
    i5 = rsp_at(p, c2, "n1", "M", "_om", lambda n: B4("E", "D", "R", "L", n), i4, up(p, g("M e. _om"), "M e. _om", ch2))
    assert ADMf("E", "D", "R", "L") == ADMx and EXTf("E", "D", "R", "L", "M") == EXTx
    xx = c2.st("mpd", [up(p, g(ADMx), ADMx, ch2), i5], "%s e. %s" % (EXTx, XV))
    r1 = p.st("ex", [xx], "( %s -> ( %s -> %s e. %s ) )" % (tstr(c1t), CLM(XV), EXTx, XV))
    r2 = p.st("ralrimiva", [r1], "( %s -> A. %s e. ~P %s ( %s -> %s e. %s ) )" % (c.H, XV, EV, CLM(XV), EXTx, XV))
    bi = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % EXTx), p.st("elintrabg", [], "( %s e. _V -> ( %s e. |^| %s <-> A. %s e. ~P %s ( %s -> %s e. %s ) ) )" % (EXTx, EXTx, FAME, XV, EV, CLM(XV), EXTx, XV))],
               "( %s e. |^| %s <-> A. %s e. ~P %s ( %s -> %s e. %s ) )" % (EXTx, FAME, XV, EV, CLM(XV), EXTx, XV))
    r3 = c.st("sylibr", [r2, bi], "%s e. |^| %s" % (EXTx, FAME))
    c.st("eleqtrrdi", [r3, df], "%s e. KEnvE" % EXTx)
    p.done()


def gen_kenveadd():
    H = ("E e. KEnvE", ADMM_t, ("L e. _om", "M e. _om"))
    add_step("kenveadd", "The environments with mutual inductive declarations are closed under adding a mutual block that passes Lean's checks.", H, ADMM, ADMMv, EXTM, EXTMv,
             lambda p, c2: c2.st("simprd", [c2.get(CLM(XV))], INDM(XV)), False)


def gen_kenveaddr():
    H = ("E e. KEnvE", k37b.ADMR_t, ("L e. _om", "M e. _om"))
    add_step("kenveaddr", "The environments with mutual inductive declarations are closed under adding a declaration with recursive fields that passes Lean's checks.", H, k37b.ADMR, k37b.ADMRv, k37a.EXTR, k37b.EXTRv,
             lambda p, c2: c2.st("simprd", [c2.st("simpld", [c2.get(CLM(XV))], CLD(XV))], INDR(XV)), True)


def gen_kenveadda():
    H = ("E e. KEnvE", A.ADM_t, ("L e. _om", "M e. _om"))
    ADMa = lambda e, d, r_, l: A.ADMv(e, d, r_)
    assert "L" not in A.ADM.split()
    add_step("kenveadda", "The environments with mutual inductive declarations are closed under adding a non-recursive inductive declaration that passes Lean's checks.", H, A.ADM, ADMa, A.EXT, A.EXTv,
             lambda p, c2: c2.st("simprd", [c2.st("simpld", [c2.st("simpld", [c2.get(CLM(XV))], CLD(XV))], CLC(XV))], A.IND(XV)), True)


if __name__ == "__main__":
    gen_kmenvestep()
    gen_defs()
    gen_kenvess()
    gen_kenveind()
    gen_kenvde()
    gen_kenveadd()
    gen_kenveaddr()
    gen_kenveadda()
    open("k52c.msrc", "w").write("\n".join(kh.L) + "\n")
