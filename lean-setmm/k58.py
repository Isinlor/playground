#!/usr/bin/env python3
"""Step 4e (k58): the environments with structures.  ADMS: Lean's checks
for a structure declaration (4a's checks for its inductive type, one
constructor, no indices, not in ` Prop ` , and projection names that are
distinct naturals not declared after the inductive type).  kenvfstep:
adding a structure declaration, its projection constants and its eta and
reduction entries to a scoped environment with a model and closed entries
gives such an environment.  KEnvF ( df-kenvf ): the environments reachable
from a scoped sub-environment of the prelude by Lean4Lean's definitions and
opaque declarations, by inductive declarations (one type former, with
recursive fields, mutual blocks) and by structure declarations: every such
environment is scoped and has a model ( kenvfind ) and is consistent
( kenvfcons ); KEnvF contains KEnvE ( kenvef ) and is closed under the four
kinds of declarations ( kenvfadd , kenvfadde , kenvfaddr , kenvfadda ).
Writes k58.msrc."""
import re
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import KPS, up
from k13c import rsp_at
from kasm import tsub, tinst, apply
from k16b import GC, GCo, Ks, Pp, Qq, Mm, As
import k20c as K20
from k20c import EXT
import k20e as K20E
import k22a as A
import k22b as B
import k37a
import k37b
import k52c
from k52c import FAME, CLM, INDM, XV, ADMMv, EXTMv
from k6b import FJ, ev_ex
from k57c import C0, NF
from k57e import st0, G2_0
from k57h import NPF
from k57s import INJN
from k57t import EXTS
import k57u
from k57u import KMODS_H, KMODS, FRN, NUS, DM1
import k57v
from k57v import dom_pm_x
del kh.L[:]

EV, YC, PGS, CLEf, CLC = A.EV, A.YC, A.PGS, A.CLEf, A.CLC
PG, el_pgs, el_yc, dom_pm = B.PG, B.el_pgs, B.el_yc, B.dom_pm
Y_ = K20.Y_
K0 = Ks("(/)")
STRC = (("%s = 1o" % Mm, "%s = (/)" % Qq), ("A. j e. %s ( N ` j ) e. _om" % NF, INJN, FRN), NUS)
ADMS_t = (A.ADM_t, STRC)
ADMS = tstr(ADMS_t)
KSTEPS_H = (("E e. %s" % YC, "L e. _om", "M e. _om"), ("N e. _V", ADMS_t))
SB = {"E": "e0", "D": "d0", "R": "r0", "L": "l0", "M": "n1", "N": "m0"}
ADMSv = lambda e, d, r, l, m, n: tsub(ADMS, {"E": e, "D": d, "R": r, "L": l, "M": m, "N": n})
EXTSv = lambda e, d, r, l, m, n: tsub(EXTS, {"E": e, "D": d, "R": r, "L": l, "M": m, "N": n})
INDS = lambda x: "A. e0 e. %s A. d0 A. r0 e. _om A. l0 e. _om A. n1 e. _om A. m0 ( %s -> %s e. %s )" % (x, ADMSv("e0", "d0", "r0", "l0", "n1", "m0"), EXTSv("e0", "d0", "r0", "l0", "n1", "m0"), x)
CLF = lambda x: "( %s /\\ %s )" % (CLM(x), INDS(x))
FAMF = "{ %s e. ~P %s | %s }" % (XV, EV, CLF(XV))
for _v in (XV, "e0", "d0", "r0", "l0", "n1", "m0", "u", "t"):
    assert _v not in ADMS.split() and _v not in EXTS.split(), _v
assert not set(t for t in ADMS.split() if re.fullmatch(r"[A-Z]", t)) - {"D", "E", "L", "M", "N", "R"}
assert not set(t for t in EXTS.split() if re.fullmatch(r"[A-Z]", t)) - {"D", "E", "L", "M", "N", "R"}


def gen_kenvfstep():
    p = P("kenvfstep", "Adding a structure declaration that passes Lean's checks, with its projection constants and its eta and reduction entries, to a scoped environment with a model and closed entries gives such an environment.")
    c = Ctx(p, KSTEPS_H)
    g = c.get
    y = c.st("sylib", [g("E e. %s" % YC), el_yc(p, "E")], "( E e. %s /\\ %s )" % (PGS, CLEf("E")))
    pg = c.st("sylib", [c.st("simpld", [y], "E e. %s" % PGS), el_pgs(p, "E")], "( E e. %s /\\ %s )" % (EV, PG("E")))
    eE, sc, mo = c.st("simpld", [pg], "E e. %s" % EV), c.st("simpld", [c.st("simprd", [pg], PG("E"))], "E e. KScp"), c.st("simprd", [c.st("simprd", [pg], PG("E"))], "E. t t KMod E")
    cl = c.st("simprd", [y], CLEf("E"))
    yP = dom_pm(p, c, eE)
    # 4a's extension
    ev = apply(p, c, "kextev", A.KEXTEV_H, "%s e. %s" % (EXT, EV), {"E e. %s" % EV: eE})
    sp = apply(p, c, "kindscp", K20E.KSCP_H, "%s e. KScp" % EXT, {"E e. KScp": sc, "%s e. ~P _om" % Y_: yP})
    clp = c.st("sylib", [cl, p.st("kclecbv", [], "( %s <-> %s )" % (CLEf("E"), A.CLEp("E")))], A.CLEp("E"))
    ce = apply(p, c, "kextcl", A.KEXTCL_H, CLEf(EXT), {A.CLEp("E"): clp})
    # the structure's facts
    f0 = st0(p, c)
    gc0 = rsp_at(p, c, "j'", "(/)", Mm, GCo, g(GC), f0["z1"])
    k0 = c.st("simp1d", [c.st("simprd", [gc0], G2_0)], "%s e. _om" % K0)
    cl0 = rsp_at(p, c, "j'", "(/)", Mm, lambda j: CL("( 1st ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) ` %s ) ) )" % j, "(/)"), g(K20.CLH[1]), f0["z1"])
    assert "( 1st ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) ` (/) ) ) )" == C0
    sff = {KPS(As, Pp): f0["kpP"], "%s e. KEx" % C0: f0["cK"], KPS(C0, NPF): f0["kpC"], CL(C0, "(/)"): cl0, "%s e. _om" % NF: f0["sF"], "%s e. _om" % K0: k0}
    # the extension by the projections and the entries
    evs = apply(p, c, "kextevs", k57v.KEXTEVS_H, "%s e. %s" % (EXTS, EV), dict(sff, **{"%s e. %s" % (EXT, EV): ev}))
    clx = c.st("sylib", [ce, p.st("kclecbv", [], "( %s <-> %s )" % (CLEf(EXT), A.CLEp(EXT)))], A.CLEp(EXT))
    ces = apply(p, c, "kextcls", k57v.KEXTCLS_H, CLEf(EXTS), dict(sff, **{A.CLEp(EXT): clx}))
    scs = apply(p, c, "kscps", k57v.KSCPS_H, "%s e. KScp" % EXTS, dict(sff, **{"%s e. KScp" % EXT: sp, "%s e. %s" % (EXTS, EV): evs}))
    # the model
    dpm = dom_pm_x(p, c, EXT, ev)
    mu = c.st("sylib", [mo, p.st("cbvexvw", [p.st("!cong", [], "( t = u -> ( t KMod E <-> u KMod E ) )")], "( E. t t KMod E <-> E. u u KMod E )")], "E. u u KMod E")
    cu = Ctx(p, (c.t, "u KMod E"))
    chu = [c.H, cu.H]
    fu = {"E e. KScp": up(p, sc, "E e. KScp", chu), "%s e. ~P _om" % Y_: up(p, yP, "%s e. ~P _om" % Y_, chu), "%s e. ~P _om" % DM1: up(p, dpm, "%s e. ~P _om" % DM1, chu)}
    km = apply(p, cu, "kmods", tinst(KMODS_H, {"T": "u"}), KMODS, fu)
    mx = c.st("mpd", [mu, p.st("exlimdv", [p.st("ex", [km], "( %s -> ( u KMod E -> %s ) )" % (c.H, KMODS))], "( %s -> ( E. u u KMod E -> %s ) )" % (c.H, KMODS))], KMODS)
    assert KMODS == "E. t t KMod %s" % EXTS
    pe = c.st("mpbird", [c.st("jca", [evs, c.st("jca", [scs, mx], PG(EXTS))], "( %s e. %s /\\ %s )" % (EXTS, EV, PG(EXTS))), c.st("a1i", [el_pgs(p, EXTS)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTS, PGS, EXTS, EV, PG(EXTS)))],
               "%s e. %s" % (EXTS, PGS))
    c.st("mpbird", [c.st("jca", [pe, ces], "( %s e. %s /\\ %s )" % (EXTS, PGS, CLEf(EXTS))), c.st("a1i", [el_yc(p, EXTS)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (EXTS, YC, EXTS, PGS, CLEf(EXTS)))], "%s e. %s" % (EXTS, YC))
    p.done()


def gen_defs():
    toks = sorted(set(t for t in FAMF.split() if re.fullmatch(r"[a-z]'?|[a-z][01]", t)))
    kh.L.extend([
        "$( The environments with the axioms, inductive declarations and",
        "   structures: those reachable from a scoped sub-environment of the",
        "   prelude by Lean4Lean's definitions and opaque declarations, by",
        "   inductive declarations with one type former ( ` df-kenvc ` ,",
        "   ` df-kenvd ` ), by mutual blocks ( ` df-kenve ` ) and by structure",
        "   declarations that pass Lean's checks.  A structure ` d0 ` with recursor",
        "   name ` r0 ` and projection names ` m0 ` adds its type former,",
        "   constructor and recursor (with level counts ` l0 ` and ` n1 ` ) and",
        "   iota rule, the projection constants and the eta and projection",
        "   reduction entries. $)",
        "$c KEnvF $.",
        "$( Extend class notation with the environments with structures. $)",
        "ckenvf $a class KEnvF $.",
        "${",
        "  $d %s $." % " ".join(toks),
        "  $( Define the environments with structures. $)",
        "  df-kenvf $a |- KEnvF = |^| %s $." % FAMF,
        "$}",
        ""])


def ind_ycs(p):
    """|- INDS(YC) from the structure step"""
    ER = (("e0 e. %s" % YC, "r0 e. _om"), ("l0 e. _om", "n1 e. _om"))
    ADMi, EXTi = ADMSv("e0", "d0", "r0", "l0", "n1", "m0"), EXTSv("e0", "d0", "r0", "l0", "n1", "m0")
    ci = Ctx(p, (ER, ADMi))
    ks = apply(p, ci, "kenvfstep", tinst(KSTEPS_H, SB), "%s e. %s" % (EXTi, YC), {"m0 e. _V": ci.st("a1i", [p.st("vex", [], "m0 e. _V")], "m0 e. _V")})
    BOD = "( %s -> %s e. %s )" % (ADMi, EXTi, YC)
    i1 = p.st("ex", [ks], "( %s -> %s )" % (tstr(ER), BOD))
    i1b = p.st("alrimiv", [i1], "( %s -> A. m0 %s )" % (tstr(ER), BOD))
    i2 = p.st("ralrimivva", [i1b], "( %s -> A. l0 e. _om A. n1 e. _om A. m0 %s )" % (tstr(ER[0]), BOD))
    i3 = p.st("ralrimiva", [i2], "( e0 e. %s -> A. r0 e. _om A. l0 e. _om A. n1 e. _om A. m0 %s )" % (YC, BOD))
    i4 = p.st("alrimiv", [i3], "( e0 e. %s -> A. d0 A. r0 e. _om A. l0 e. _om A. n1 e. _om A. m0 %s )" % (YC, BOD))
    r = p.st("rgen", [i4], "A. e0 e. %s A. d0 A. r0 e. _om A. l0 e. _om A. n1 e. _om A. m0 %s" % (YC, BOD))
    assert "A. e0 e. %s A. d0 A. r0 e. _om A. l0 e. _om A. n1 e. _om A. m0 %s" % (YC, BOD) == INDS(YC)
    return r


def gen_kenvfss():
    p = P("kenvfss", "Every environment with structures is scoped, has a model and has closed entries.")
    y1 = p.st("ssrab2", [], "%s C_ %s" % (YC, PGS))
    y1b = p.st("sstri", [y1, p.st("ssrab2", [], "%s C_ %s" % (PGS, EV))], "%s C_ %s" % (YC, EV))
    evx = ev_ex(p)
    yx = p.st("ssexi", [evx, y1b], "%s e. _V" % YC)
    y4 = p.st("mpbir", [y1b, p.st("elpw", [yx], "( %s e. ~P %s <-> %s C_ %s )" % (YC, EV, YC, EV))], "%s e. ~P %s" % (YC, EV))
    cl = p.st("kyccl", [], CLC(YC))
    ADMr, EXTr = k37b.ADMRv("e0", "d0", "r0", "l0"), k37b.EXTRv("e0", "d0", "r0", "l0", "n1")
    sb5 = {k_: v_ for k_, v_ in SB.items() if k_ != "N"}
    ir = k52c.ind_yc(p, "kenvdstep", k37b.KSTEPR_H, dict(sb5), ADMr, EXTr, True)
    im = k52c.ind_yc(p, "kmenvestep", k52c.KSTEPM_H, dict(sb5), ADMMv("e0", "d0", "r0", "l0"), EXTMv("e0", "d0", "r0", "l0", "n1"), False)
    ist = ind_ycs(p)
    cd = p.st("pm3.2i", [cl, ir], k37b.CLD(YC))
    cm = p.st("pm3.2i", [cd, im], CLM(YC))
    cf = p.st("pm3.2i", [cm, ist], CLF(YC))
    f2 = p.st("elrab", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XV, YC, CLF(XV), CLF(YC)))], "( %s e. %s <-> ( %s e. ~P %s /\\ %s ) )" % (YC, FAMF, YC, EV, CLF(YC)))
    f3 = p.st("mpbir2an", [y4, cf, f2], "%s e. %s" % (YC, FAMF))
    f5 = p.st("ax-mp", [f3, p.st("intss1", [], "( %s e. %s -> |^| %s C_ %s )" % (YC, FAMF, FAMF, YC))], "|^| %s C_ %s" % (FAMF, YC))
    p.st("eqsstri", [p.st("df-kenvf", [], "KEnvF = |^| %s" % FAMF), f5], "KEnvF C_ %s" % YC)
    p.done()


def gen_kenvfind():
    p = P("kenvfind", "Every environment with structures is scoped and has a model.")
    a = p.st("sseli", [p.st("kenvfss", [], "KEnvF C_ %s" % YC)], "( E e. KEnvF -> E e. %s )" % YC)
    b = p.st("simpld", [p.st("sylib", [a, el_yc(p, "E")], "( E e. KEnvF -> ( E e. %s /\\ %s ) )" % (PGS, CLEf("E")))], "( E e. KEnvF -> E e. %s )" % PGS)
    p.st("simprd", [p.st("sylib", [b, el_pgs(p, "E")], "( E e. KEnvF -> ( E e. %s /\\ %s ) )" % (EV, PG("E")))], "( E e. KEnvF -> %s )" % PG("E"))
    p.done()
    p = P("kenvfcons", "Consistency of Lean4Lean's judgment with Eq, Iff, Nonempty, Quot, the three axioms, inductive declarations (also mutual ones and ones with recursive fields) and structures with their projections and eta, that pass Lean's checks: in no environment built by these declarations does a term have type ` forall p : Prop , p ` in the empty context.")
    a = p.st("simprd", [p.st("kenvfind", [], "( E e. KEnvF -> %s )" % PG("E"))], "( E e. KEnvF -> E. t t KMod E )")
    b = p.st("exlimiv", [p.st("kcons", [], "( t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)], "( E. t t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)
    p.st("syl", [a, b], "( E e. KEnvF -> -. %s e. ( KDer ` E ) )" % FJ)
    p.done()


def gen_kenvef():
    p = P("kenvef", "The environments with mutual inductive declarations are environments with structures.")
    a = p.st("elrab", [p.st("!cong", [], "( %s = y0 -> ( %s <-> %s ) )" % (XV, CLF(XV), CLF("y0")))], "( y0 e. %s <-> ( y0 e. ~P %s /\\ %s ) )" % (FAMF, EV, CLF("y0")))
    b = p.st("elrab", [p.st("!cong", [], "( %s = y0 -> ( %s <-> %s ) )" % (XV, CLM(XV), CLM("y0")))], "( y0 e. %s <-> ( y0 e. ~P %s /\\ %s ) )" % (FAME, EV, CLM("y0")))
    im = p.st("anim2i", [p.st("simpl", [], "( %s -> %s )" % (CLF("y0"), CLM("y0")))], "( ( y0 e. ~P %s /\\ %s ) -> ( y0 e. ~P %s /\\ %s ) )" % (EV, CLF("y0"), EV, CLM("y0")))
    e = p.st("3imtr4i", [im, a, b], "( y0 e. %s -> y0 e. %s )" % (FAMF, FAME))
    ss = p.st("ssriv", [e], "%s C_ %s" % (FAMF, FAME))
    b2 = p.st("ax-mp", [ss, p.st("intss", [], "( %s C_ %s -> |^| %s C_ |^| %s )" % (FAMF, FAME, FAME, FAMF))], "|^| %s C_ |^| %s" % (FAME, FAMF))
    x1 = p.st("eqsstri", [p.st("df-kenve", [], "KEnvE = |^| %s" % FAME), b2], "KEnvE C_ |^| %s" % FAMF)
    p.st("sseqtrri", [x1, p.st("df-kenvf", [], "KEnvF = |^| %s" % FAMF)], "KEnvE C_ KEnvF")
    p.done()


def add_stepf(name, desc, H, ADMx, ADMf, EXTx, EXTf, indsel, rdom, nq):
    """closure of KEnvF under a step: ADMf ( e , d , r , l , m , n ) the admissibility, EXTf ( e , d , r , l , m , n ) the extension;
    rdom: the recursor names r0 range over _om or over all sets; nq: a family of projection names m0 (structures)"""
    p = P(name, desc)
    c = Ctx(p, H)
    g = c.get
    eV = c.st("elexd", [g("E e. KEnvF")], "E e. _V")
    df = p.st("df-kenvf", [], "KEnvF = |^| %s" % FAMF)
    ALLX = "A. %s e. ~P %s ( %s -> E e. %s )" % (XV, EV, CLF(XV), XV)
    e1 = c.st("eleqtrdi", [g("E e. KEnvF"), df], "E e. |^| %s" % FAMF)
    e2 = c.st("mpbid", [e1, c.st("syl", [eV, p.st("elintrabg", [], "( E e. _V -> ( E e. |^| %s <-> %s ) )" % (FAMF, ALLX))], "( E e. |^| %s <-> %s )" % (FAMF, ALLX))], ALLX)
    c1t = (c.t, "%s e. ~P %s" % (XV, EV))
    c2 = Ctx(p, (c1t, CLF(XV)))
    ch2 = [c.H, tstr(c1t), c2.H]
    r = c2.st("syl", [up(p, e2, ALLX, ch2), p.st("rsp", [], "( %s -> ( %s e. ~P %s -> ( %s -> E e. %s ) ) )" % (ALLX, XV, EV, CLF(XV), XV))], "( %s e. ~P %s -> ( %s -> E e. %s ) )" % (XV, EV, CLF(XV), XV))
    eX = c2.st("mpd", [c2.get(CLF(XV)), c2.st("mpd", [c2.get("%s e. ~P %s" % (XV, EV)), r], "( %s -> E e. %s )" % (CLF(XV), XV))], "E e. %s" % XV)
    INDx = indsel(p, c2)
    RQ = "A. r0 e. _om" if rdom else "A. r0"
    NQ = "A. m0 " if nq else ""
    B4 = lambda e, d, r_, l, m, n: "( %s -> %s e. %s )" % (ADMf(e, d, r_, l, m, n), EXTf(e, d, r_, l, m, n), XV)
    i1 = rsp_at(p, c2, "e0", "E", XV, lambda e: "A. d0 %s A. l0 e. _om A. n1 e. _om %s%s" % (RQ, NQ, B4(e, "d0", "r0", "l0", "n1", "m0")), INDx, eX)

    def spc(lab, v, V, F):
        vV = up(p, g("%s e. _V" % V), "%s e. _V" % V, ch2)
        sg = p.st("spcgv", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (v, V, F(v), F(V)))], "( %s e. _V -> ( A. %s %s -> %s ) )" % (V, v, F(v), F(V)))
        return c2.st("sylc", [vV, lab, sg], F(V))
    i2 = spc(i1, "d0", "D", lambda d: "%s A. l0 e. _om A. n1 e. _om %s%s" % (RQ, NQ, B4("E", d, "r0", "l0", "n1", "m0")))
    R4 = lambda r_: "A. l0 e. _om A. n1 e. _om %s%s" % (NQ, B4("E", "D", r_, "l0", "n1", "m0"))
    if rdom:
        i3 = rsp_at(p, c2, "r0", "R", "_om", R4, i2, up(p, g("R e. _om"), "R e. _om", ch2))
    else:
        i3 = spc(i2, "r0", "R", R4)
    i4 = rsp_at(p, c2, "l0", "L", "_om", lambda l: "A. n1 e. _om %s%s" % (NQ, B4("E", "D", "R", l, "n1", "m0")), i3, up(p, g("L e. _om"), "L e. _om", ch2))
    i5 = rsp_at(p, c2, "n1", "M", "_om", lambda m: "%s%s" % (NQ, B4("E", "D", "R", "L", m, "m0")), i4, up(p, g("M e. _om"), "M e. _om", ch2))
    if nq:
        i5 = spc(i5, "m0", "N", lambda n: B4("E", "D", "R", "L", "M", n))
    assert ADMf("E", "D", "R", "L", "M", "N") == ADMx and EXTf("E", "D", "R", "L", "M", "N") == EXTx
    xx = c2.st("mpd", [up(p, g(ADMx), ADMx, ch2), i5], "%s e. %s" % (EXTx, XV))
    r1 = p.st("ex", [xx], "( %s -> ( %s -> %s e. %s ) )" % (tstr(c1t), CLF(XV), EXTx, XV))
    r2 = p.st("ralrimiva", [r1], "( %s -> A. %s e. ~P %s ( %s -> %s e. %s ) )" % (c.H, XV, EV, CLF(XV), EXTx, XV))
    bi = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % EXTx), p.st("elintrabg", [], "( %s e. _V -> ( %s e. |^| %s <-> A. %s e. ~P %s ( %s -> %s e. %s ) ) )" % (EXTx, EXTx, FAMF, XV, EV, CLF(XV), EXTx, XV))],
               "( %s e. |^| %s <-> A. %s e. ~P %s ( %s -> %s e. %s ) )" % (EXTx, FAMF, XV, EV, CLF(XV), EXTx, XV))
    r3 = c.st("sylibr", [r2, bi], "%s e. |^| %s" % (EXTx, FAMF))
    c.st("eleqtrrdi", [r3, df], "%s e. KEnvF" % EXTx)
    p.done()


def gen_kenvfadd():
    H = ("E e. KEnvF", ADMS_t, ("L e. _om", "M e. _om", "N e. _V"))
    add_stepf("kenvfadd", "The environments with structures are closed under adding a structure declaration that passes Lean's checks, with its projection constants and its eta and reduction entries.",
              H, ADMS, ADMSv, EXTS, EXTSv, lambda p, c2: c2.st("simprd", [c2.get(CLF(XV))], INDS(XV)), True, True)


def gen_kenvfadde():
    H = ("E e. KEnvF", k52c.ADMM_t, ("L e. _om", "M e. _om"))
    add_stepf("kenvfadde", "The environments with structures are closed under adding a mutual block that passes Lean's checks.", H, k52c.ADMM,
              lambda e, d, r_, l, m, n: ADMMv(e, d, r_, l), k52c.EXTM, lambda e, d, r_, l, m, n: EXTMv(e, d, r_, l, m),
              lambda p, c2: c2.st("simprd", [c2.st("simpld", [c2.get(CLF(XV))], CLM(XV))], INDM(XV)), False, False)


def gen_kenvfaddr():
    H = ("E e. KEnvF", k37b.ADMR_t, ("L e. _om", "M e. _om"))
    add_stepf("kenvfaddr", "The environments with structures are closed under adding a declaration with recursive fields that passes Lean's checks.", H, k37b.ADMR,
              lambda e, d, r_, l, m, n: k37b.ADMRv(e, d, r_, l), k37a.EXTR, lambda e, d, r_, l, m, n: k37b.EXTRv(e, d, r_, l, m),
              lambda p, c2: c2.st("simprd", [c2.st("simpld", [c2.st("simpld", [c2.get(CLF(XV))], CLM(XV))], k37b.CLD(XV))], k37b.INDR(XV)), True, False)


def gen_kenvfadda():
    H = ("E e. KEnvF", A.ADM_t, ("L e. _om", "M e. _om"))
    assert "L" not in A.ADM.split()
    add_stepf("kenvfadda", "The environments with structures are closed under adding a non-recursive inductive declaration that passes Lean's checks.", H, A.ADM,
              lambda e, d, r_, l, m, n: A.ADMv(e, d, r_), A.EXT, lambda e, d, r_, l, m, n: A.EXTv(e, d, r_, l, m),
              lambda p, c2: c2.st("simprd", [c2.st("simpld", [c2.st("simpld", [c2.st("simpld", [c2.get(CLF(XV))], CLM(XV))], k37b.CLD(XV))], CLC(XV))], A.IND(XV)), True, False)


if __name__ == "__main__":
    gen_kenvfstep()
    gen_defs()
    gen_kenvfss()
    gen_kenvfind()
    gen_kenvef()
    gen_kenvfadd()
    gen_kenvfadde()
    gen_kenvfaddr()
    gen_kenvfadda()
    open("k58.msrc", "w").write("\n".join(kh.L) + "\n")
