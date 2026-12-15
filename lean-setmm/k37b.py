#!/usr/bin/env python3
"""Step 4b (k37, second part): the environments KEnvD, reachable from a
scoped sub-environment of the prelude by Lean4Lean's definitions and opaque
declarations and by inductive declarations, non-recursive ( df-kenvc 's
step) or with recursive fields ( ADMR ), that pass Lean's checks.  The
invariant of KEnvC (scoped, a model, closed entries) is kept by the step
for declarations with recursive fields ( kenvdstep ), so every such
environment is scoped and has a model ( kenvdind ) and is consistent
( kenvdcons ); KEnvD contains KEnvC ( kenvcd ) and is closed under both
steps ( kenvdadd , kenvdadda ).  Writes k37b.msrc."""
import re
import inspect
import kh
from kh import P
from kind import Ctx, tstr
from k13b import up
from k13c import rsp_at
from kasm import tsub, tinst, apply
import k22a as A
import k22b as B
import k33b
import k36a
import k36b
import k37a
import k35a
from k13b import KPS
from k6b import FJ, ev_ex
del kh.L[:]

EV, YC, PGS, CLEf, FAMC, CLC = A.EV, A.YC, A.PGS, A.CLEf, A.FAMC, A.CLC
PG, el_pgs, el_yc, dom_pm = B.PG, B.el_pgs, B.el_yc, B.dom_pm
ADMR_t, ADMR, EXTR = k37a.ADMR_t, k37a.ADMR, k37a.EXTR
YE = k36a.YE
assert B.Y_ == YE
KSTEPR_H = (("E e. %s" % YC, "L e. _om", "M e. _om"), ADMR_t)
XV = "x0"
ADMRv = lambda e, d, r, l: tsub(ADMR, {"E": e, "D": d, "R": r, "L": l})
EXTRv = lambda e, d, r, l, n: tsub(EXTR, {"E": e, "D": d, "R": r, "L": l, "M": n})
INDR = lambda x: "A. e0 e. %s A. d0 A. r0 e. _om A. l0 e. _om A. n1 e. _om ( %s -> %s e. %s )" % (x, ADMRv("e0", "d0", "r0", "l0"), EXTRv("e0", "d0", "r0", "l0", "n1"), x)
CLD = lambda x: "( %s /\\ %s )" % (CLC(x), INDR(x))
FAMD = "{ %s e. ~P %s | %s }" % (XV, EV, CLD(XV))
for _v in (XV, "y0", "e0", "d0", "r0", "l0", "n1"):
    assert _v not in ADMR.split() and _v not in EXTR.split(), _v
for _v in (XV, "y0"):
    assert _v not in CLC("x").split() and _v not in YC.split() and _v not in A.ADM.split() and _v not in A.EXT.split(), _v


def gen_kenvdstep():
    p = P("kenvdstep", "Adding a declaration with recursive fields that passes Lean's checks to a scoped environment with a model and closed entries gives such an environment.")
    c = Ctx(p, KSTEPR_H)
    g = c.get
    y = c.st("sylib", [g("E e. %s" % YC), el_yc(p, "E")], "( E e. %s /\\ %s )" % (PGS, CLEf("E")))
    pg = c.st("sylib", [c.st("simpld", [y], "E e. %s" % PGS), el_pgs(p, "E")], "( E e. %s /\\ %s )" % (EV, PG("E")))
    eE, sc, mo = c.st("simpld", [pg], "E e. %s" % EV), c.st("simpld", [c.st("simprd", [pg], PG("E"))], "E e. KScp"), c.st("simprd", [c.st("simprd", [pg], PG("E"))], "E. t t KMod E")
    cl = c.st("simprd", [y], CLEf("E"))
    yP = dom_pm(p, c, eE)
    ev = apply(p, c, "kextevr", k37a.KEXTEVR_H, "%s e. %s" % (EXTR, EV), {"E e. %s" % EV: eE})
    YY = "%s C_ %s" % (YE, YE)
    yy = c.st("a1i", [p.st("ssid", [], YY)], YY)
    sp = apply(p, c, "kindscpr", tinst(k33b.KSCPR_H, {"Y": YE}), "%s e. KScp" % EXTR, {"E e. KScp": sc, "%s e. ~P _om" % YE: yP, YY: yy})
    clp = c.st("sylib", [cl, p.st("kclecbv", [], "( %s <-> %s )" % (CLEf("E"), A.CLEp("E")))], A.CLEp("E"))
    ce = apply(p, c, "kextclr", k37a.KEXTCLR_H, CLEf(EXTR), {A.CLEp("E"): clp})
    # the model
    KX = "E. t t KMod %s" % EXTR
    assert k33b.KINDXR == "E. l l KMod %s" % EXTR
    assert "u" not in c.H.split() and "u" not in EXTR.split() and "t" not in EXTR.split()
    mu = c.st("sylib", [mo, p.st("cbvexvw", [p.st("!cong", [], "( t = u -> ( t KMod E <-> u KMod E ) )")], "( E. t t KMod E <-> E. u u KMod E )")], "E. u u KMod E")
    cu = Ctx(p, (c.t, "u KMod E"))
    chu = [c.H, cu.H]
    # the leaves of KADM that ADMR leaves out
    mk = apply(p, c, "kmkall", tinst(k35a.KMKALL_H, {"Y": YE}), k35a.MKALL, {})
    rx = apply(p, c, "krtgx", tinst(k35a.KRTGX_H, {"Y": YE}), k35a.KRTGX, {})
    RK, KP = "%s e. KEx" % k35a.RTG2, KPS(k35a.RTG2, k35a.NR)
    assert k35a.KRTGX == "( %s /\\ ( %s /\\ %s ) )" % (k35a.GGM, RK, KP)
    gg = c.st("simpld", [rx], k35a.GGM)
    r2 = c.st("simprd", [rx], "( %s /\\ %s )" % (RK, KP))
    der = {k35a.MKALL: mk, k35a.GGM: gg, RK: c.st("simpld", [r2], RK), KP: c.st("simprd", [r2], KP)}
    assert sorted(der) == sorted(k37a.DERIVED)
    fu = {"E e. KScp": up(p, sc, "E e. KScp", chu), "%s e. ~P _om" % YE: up(p, yP, "%s e. ~P _om" % YE, chu)}
    for k_, v_ in der.items():
        fu[k_] = up(p, v_, k_, chu)
    km = apply(p, cu, "kindexar", tinst(k36b.KADM_H, {"T": "u"}), k33b.KINDXR, fu)
    km2 = cu.st("sylib", [km, p.st("cbvexvw", [p.st("!cong", [], "( l = t -> ( l KMod %s <-> t KMod %s ) )" % (EXTR, EXTR))], "( %s <-> %s )" % (k33b.KINDXR, KX))], KX)
    mx = c.st("mpd", [mu, p.st("exlimdv", [p.st("ex", [km2], "( %s -> ( u KMod E -> %s ) )" % (c.H, KX))], "( %s -> ( E. u u KMod E -> %s ) )" % (c.H, KX))], KX)
    pe = c.st("mpbird", [c.st("jca", [ev, c.st("jca", [sp, mx], PG(EXTR))], "( %s e. %s /\\ %s )" % (EXTR, EV, PG(EXTR))), c.st("a1i", [el_pgs(p, EXTR)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTR, PGS, EXTR, EV, PG(EXTR)))], "%s e. %s" % (EXTR, PGS))
    c.st("mpbird", [c.st("jca", [pe, ce], "( %s e. %s /\\ %s )" % (EXTR, PGS, CLEf(EXTR))), c.st("a1i", [el_yc(p, EXTR)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTR, YC, EXTR, PGS, CLEf(EXTR)))], "%s e. %s" % (EXTR, YC))
    p.done()


def gen_kyccl():
    src = inspect.getsource(B.gen_kenvcss)
    src = src.replace("def gen_kenvcss():", "def gen_kyccl():", 1)
    old = 'p = P("kenvcss", "Every environment with inductive declarations is scoped, has a model and has closed entries.")'
    assert old in src
    src = src.replace(old, 'p = P("kyccl", "The scoped environments with a model and closed entries are closed under the steps of ` df-kenvc ` .")', 1)
    cut = '    cl = p.st("pm3.2i", [clb, i5], CLC(YC))\n'
    assert cut in src
    src = src[:src.index(cut) + len(cut)] + "    p.done()\n"
    ns = dict(vars(B))
    exec(src, ns)
    ns["gen_kyccl"]()


def gen_defs():
    toks = sorted(set(t for t in FAMD.split() if re.fullmatch(r"[a-z]'?|[a-z][01]", t)))
    kh.L.extend([
        "$( The environments with the axioms and inductive declarations, also",
        "   with recursive fields: those reachable from a scoped sub-environment",
        "   of the prelude by Lean4Lean's definitions and opaque declarations, by",
        "   non-recursive inductive declarations ( ` df-kenvc ` ) and by",
        "   declarations with recursive fields that pass Lean's checks.  A",
        "   declaration ` d0 ` with recursor name ` r0 ` adds the type former,",
        "   the constructors and the recursor with induction hypotheses (with",
        "   level counts ` l0 ` and ` n1 ` ) and the iota rules. $)",
        "$c KEnvD $.",
        "$( Extend class notation with the environments with recursive",
        "   inductive declarations. $)",
        "ckenvd $a class KEnvD $.",
        "${",
        "  $d %s $." % " ".join(toks),
        "  $( Define the environments with recursive inductive declarations. $)",
        "  df-kenvd $a |- KEnvD = |^| %s $." % FAMD,
        "$}",
        ""])


def gen_kenvdss():
    p = P("kenvdss", "Every environment with recursive inductive declarations is scoped, has a model and has closed entries.")
    y1 = p.st("ssrab2", [], "%s C_ %s" % (YC, PGS))
    y1b = p.st("sstri", [y1, p.st("ssrab2", [], "%s C_ %s" % (PGS, EV))], "%s C_ %s" % (YC, EV))
    evx = ev_ex(p)
    yx = p.st("ssexi", [evx, y1b], "%s e. _V" % YC)
    y4 = p.st("mpbir", [y1b, p.st("elpw", [yx], "( %s e. ~P %s <-> %s C_ %s )" % (YC, EV, YC, EV))], "%s e. ~P %s" % (YC, EV))
    cl = p.st("kyccl", [], CLC(YC))
    ADMi = ADMRv("e0", "d0", "r0", "l0")
    EXTi = EXTRv("e0", "d0", "r0", "l0", "n1")
    ci = Ctx(p, ((("e0 e. %s" % YC, "r0 e. _om"), ("l0 e. _om", "n1 e. _om")), ADMi))
    sb = {"E": "e0", "D": "d0", "R": "r0", "L": "l0", "M": "n1"}
    assert tstr(tinst(ADMR_t, sb)) == ADMi
    ks = apply(p, ci, "kenvdstep", tinst(KSTEPR_H, sb), "%s e. %s" % (EXTi, YC), {})
    BOD = "( %s -> %s e. %s )" % (ADMi, EXTi, YC)
    i1 = p.st("ex", [ks], "( ( ( e0 e. %s /\\ r0 e. _om ) /\\ ( l0 e. _om /\\ n1 e. _om ) ) -> %s )" % (YC, BOD))
    i2 = p.st("ralrimivva", [i1], "( ( e0 e. %s /\\ r0 e. _om ) -> A. l0 e. _om A. n1 e. _om %s )" % (YC, BOD))
    i3 = p.st("ralrimiva", [i2], "( e0 e. %s -> A. r0 e. _om A. l0 e. _om A. n1 e. _om %s )" % (YC, BOD))
    i4 = p.st("alrimiv", [i3], "( e0 e. %s -> A. d0 A. r0 e. _om A. l0 e. _om A. n1 e. _om %s )" % (YC, BOD))
    i5 = p.st("rgen", [i4], INDR(YC))
    cd = p.st("pm3.2i", [cl, i5], CLD(YC))
    f2 = p.st("elrab", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XV, YC, CLD(XV), CLD(YC)))], "( %s e. %s <-> ( %s e. ~P %s /\\ %s ) )" % (YC, FAMD, YC, EV, CLD(YC)))
    f3 = p.st("mpbir2an", [y4, cd, f2], "%s e. %s" % (YC, FAMD))
    f5 = p.st("ax-mp", [f3, p.st("intss1", [], "( %s e. %s -> |^| %s C_ %s )" % (YC, FAMD, FAMD, YC))], "|^| %s C_ %s" % (FAMD, YC))
    p.st("eqsstri", [p.st("df-kenvd", [], "KEnvD = |^| %s" % FAMD), f5], "KEnvD C_ %s" % YC)
    p.done()


def gen_kenvdind():
    p = P("kenvdind", "Every environment with recursive inductive declarations is scoped and has a model.")
    a = p.st("sseli", [p.st("kenvdss", [], "KEnvD C_ %s" % YC)], "( E e. KEnvD -> E e. %s )" % YC)
    b = p.st("simpld", [p.st("sylib", [a, el_yc(p, "E")], "( E e. KEnvD -> ( E e. %s /\\ %s ) )" % (PGS, CLEf("E")))], "( E e. KEnvD -> E e. %s )" % PGS)
    p.st("simprd", [p.st("sylib", [b, el_pgs(p, "E")], "( E e. KEnvD -> ( E e. %s /\\ %s ) )" % (EV, PG("E")))], "( E e. KEnvD -> %s )" % PG("E"))
    p.done()
    p = P("kenvdcons", "Consistency of Lean4Lean's judgment with Eq, Iff, Nonempty, Quot, the three axioms and inductive declarations, also with recursive fields, that pass Lean's checks: in no environment built by these declarations does a term have type ` forall p : Prop , p ` in the empty context.")
    a = p.st("simprd", [p.st("kenvdind", [], "( E e. KEnvD -> %s )" % PG("E"))], "( E e. KEnvD -> E. t t KMod E )")
    b = p.st("exlimiv", [p.st("kcons", [], "( t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)], "( E. t t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)
    p.st("syl", [a, b], "( E e. KEnvD -> -. %s e. ( KDer ` E ) )" % FJ)
    p.done()


def gen_kenvcd():
    p = P("kenvcd", "The environments with non-recursive inductive declarations are environments with recursive inductive declarations.")
    a = p.st("elrab", [p.st("!cong", [], "( %s = y0 -> ( %s <-> %s ) )" % (XV, CLD(XV), CLD("y0")))], "( y0 e. %s <-> ( y0 e. ~P %s /\\ %s ) )" % (FAMD, EV, CLD("y0")))
    b = p.st("elrab", [p.st("!cong", [], "( x = y0 -> ( %s <-> %s ) )" % (CLC("x"), CLC("y0")))], "( y0 e. %s <-> ( y0 e. ~P %s /\\ %s ) )" % (FAMC, EV, CLC("y0")))
    im = p.st("anim2i", [p.st("simpl", [], "( %s -> %s )" % (CLD("y0"), CLC("y0")))], "( ( y0 e. ~P %s /\\ %s ) -> ( y0 e. ~P %s /\\ %s ) )" % (EV, CLD("y0"), EV, CLC("y0")))
    e = p.st("3imtr4i", [im, a, b], "( y0 e. %s -> y0 e. %s )" % (FAMD, FAMC))
    ss = p.st("ssriv", [e], "%s C_ %s" % (FAMD, FAMC))
    b2 = p.st("ax-mp", [ss, p.st("intss", [], "( %s C_ %s -> |^| %s C_ |^| %s )" % (FAMD, FAMC, FAMC, FAMD))], "|^| %s C_ |^| %s" % (FAMC, FAMD))
    x1 = p.st("eqsstri", [p.st("df-kenvc", [], "KEnvC = |^| %s" % FAMC), b2], "KEnvC C_ |^| %s" % FAMD)
    p.st("sseqtrri", [x1, p.st("df-kenvd", [], "KEnvD = |^| %s" % FAMD)], "KEnvC C_ KEnvD")
    p.done()


def add_step(name, desc, H, ADMx, ADMf, EXTx, EXTf, indsel):
    """closure of KEnvD under a step: ADMf ( e , d , r , l ) the admissibility, EXTf ( e , d , r , l , n ) the extension"""
    p = P(name, desc)
    c = Ctx(p, H)
    g = c.get
    eV = c.st("elexd", [g("E e. KEnvD")], "E e. _V")
    df = p.st("df-kenvd", [], "KEnvD = |^| %s" % FAMD)
    ALLX = "A. %s e. ~P %s ( %s -> E e. %s )" % (XV, EV, CLD(XV), XV)
    e1 = c.st("eleqtrdi", [g("E e. KEnvD"), df], "E e. |^| %s" % FAMD)
    e2 = c.st("mpbid", [e1, c.st("syl", [eV, p.st("elintrabg", [], "( E e. _V -> ( E e. |^| %s <-> %s ) )" % (FAMD, ALLX))], "( E e. |^| %s <-> %s )" % (FAMD, ALLX))], ALLX)
    c1t = (c.t, "%s e. ~P %s" % (XV, EV))
    c2 = Ctx(p, (c1t, CLD(XV)))
    ch2 = [c.H, tstr(c1t), c2.H]
    r = c2.st("syl", [up(p, e2, ALLX, ch2), p.st("rsp", [], "( %s -> ( %s e. ~P %s -> ( %s -> E e. %s ) ) )" % (ALLX, XV, EV, CLD(XV), XV))], "( %s e. ~P %s -> ( %s -> E e. %s ) )" % (XV, EV, CLD(XV), XV))
    eX = c2.st("mpd", [c2.get(CLD(XV)), c2.st("mpd", [c2.get("%s e. ~P %s" % (XV, EV)), r], "( %s -> E e. %s )" % (CLD(XV), XV))], "E e. %s" % XV)
    INDx = indsel(p, c2)
    B4 = lambda e, d, r_, l, n: "( %s -> %s e. %s )" % (ADMf(e, d, r_, l), EXTf(e, d, r_, l, n), XV)
    Q = lambda e, d, r_, l, n: "A. r0 e. _om A. l0 e. _om A. n1 e. _om %s" % B4(e, d, r_, l, n)
    i1 = rsp_at(p, c2, "e0", "E", XV, lambda e: "A. d0 %s" % Q(e, "d0", "r0", "l0", "n1"), INDx, eX)
    dV = up(p, g("D e. _V"), "D e. _V", ch2)
    sg = p.st("spcgv", [p.st("!cong", [], "( d0 = D -> ( %s <-> %s ) )" % (Q("E", "d0", "r0", "l0", "n1"), Q("E", "D", "r0", "l0", "n1")))],
              "( D e. _V -> ( A. d0 %s -> %s ) )" % (Q("E", "d0", "r0", "l0", "n1"), Q("E", "D", "r0", "l0", "n1")))
    i2 = c2.st("sylc", [dV, i1, sg], Q("E", "D", "r0", "l0", "n1"))
    i3 = rsp_at(p, c2, "r0", "R", "_om", lambda r_: "A. l0 e. _om A. n1 e. _om %s" % B4("E", "D", r_, "l0", "n1"), i2, up(p, g("R e. _om"), "R e. _om", ch2))
    i4 = rsp_at(p, c2, "l0", "L", "_om", lambda l: "A. n1 e. _om %s" % B4("E", "D", "R", l, "n1"), i3, up(p, g("L e. _om"), "L e. _om", ch2))
    i5 = rsp_at(p, c2, "n1", "M", "_om", lambda n: B4("E", "D", "R", "L", n), i4, up(p, g("M e. _om"), "M e. _om", ch2))
    assert ADMf("E", "D", "R", "L") == ADMx and EXTf("E", "D", "R", "L", "M") == EXTx
    xx = c2.st("mpd", [up(p, g(ADMx), ADMx, ch2), i5], "%s e. %s" % (EXTx, XV))
    r1 = p.st("ex", [xx], "( %s -> ( %s -> %s e. %s ) )" % (tstr(c1t), CLD(XV), EXTx, XV))
    r2 = p.st("ralrimiva", [r1], "( %s -> A. %s e. ~P %s ( %s -> %s e. %s ) )" % (c.H, XV, EV, CLD(XV), EXTx, XV))
    bi = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % EXTx), p.st("elintrabg", [], "( %s e. _V -> ( %s e. |^| %s <-> A. %s e. ~P %s ( %s -> %s e. %s ) ) )" % (EXTx, EXTx, FAMD, XV, EV, CLD(XV), EXTx, XV))],
               "( %s e. |^| %s <-> A. %s e. ~P %s ( %s -> %s e. %s ) )" % (EXTx, FAMD, XV, EV, CLD(XV), EXTx, XV))
    r3 = c.st("sylibr", [r2, bi], "%s e. |^| %s" % (EXTx, FAMD))
    c.st("eleqtrrdi", [r3, df], "%s e. KEnvD" % EXTx)
    p.done()


def gen_kenvdadd():
    H = ("E e. KEnvD", ADMR_t, ("L e. _om", "M e. _om"))
    add_step("kenvdadd", "The environments with recursive inductive declarations are closed under adding a declaration with recursive fields that passes Lean's checks.", H, ADMR, ADMRv, EXTR, EXTRv,
             lambda p, c2: c2.st("simprd", [c2.get(CLD(XV))], INDR(XV)))


def gen_kenvdadda():
    H = ("E e. KEnvD", A.ADM_t, ("L e. _om", "M e. _om"))
    ADMa = lambda e, d, r_, l: A.ADMv(e, d, r_)
    assert "L" not in A.ADM.split()
    add_step("kenvdadda", "The environments with recursive inductive declarations are closed under adding a non-recursive inductive declaration that passes Lean's checks.", H, A.ADM, ADMa, A.EXT, A.EXTv,
             lambda p, c2: c2.st("simprd", [c2.st("simpld", [c2.get(CLD(XV))], CLC(XV))], A.IND(XV)))


if __name__ == "__main__":
    gen_kenvdstep()
    gen_kyccl()
    gen_defs()
    gen_kenvdss()
    gen_kenvdind()
    gen_kenvcd()
    gen_kenvdadd()
    gen_kenvdadda()
    open("k37b.msrc", "w").write("\n".join(kh.L) + "\n")
