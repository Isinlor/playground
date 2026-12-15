#!/usr/bin/env python3
"""Step 4d (k88, sixth part): the environments with nested declarations.
KEnvG ( df-kenvg ): the pairs of an environment and a record of blocks
reachable from the environments with structures with the empty record by
definitions and opaque declarations, inductive declarations with one type
former (recording the block when it lies in ` KBLK ` , or not), with
recursive fields, mutual blocks, structures and nested inductive
declarations that pass the checks of ` ADMNG ` (Lean's checks for the
auxiliary block and the nested data, every recorded block of an auxiliary
former in the record).  kenvgss: every such pair is in the invariant
` YG ` ; kenvgind, kenvgcons: its environment is scoped and has a model, so
it is consistent; kenvfg: KEnvF with the empty record is in KEnvG; kenvgadd*:
closure under the steps.  Writes k88f.msrc."""
import re
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import up
from k13c import rsp_at
from k44m import grp, conj_split
import k22a as A
import k22b as B
import k37a
import k37b
import k52a
import k52c
import k57t
import k58
import k20c as K20
from k6b import FJ, ev_ex
import k86c
import k88c
import k88e
from k88c import YC, YG, YGb, KBLK, ADMNG_t, ADMNG
del kh.L[:]

EV, PGS, CLEf = A.EV, A.PGS, A.CLEf
XG = 'x"'
EVB = "( %s X. ~P %s )" % (EV, KBLK)
H3 = k88c.H3
PAIR = lambda e, b, x: "<. %s , %s >. e. %s" % (e, b, x)
VM = {"E": "h0", "B": "q0", "D": "k0", "R": "r1", "L": "l1", "M": "z0", 'M"': "m0", "N": 'n"', "C": 'p"', 'C"': "p'", "M'": "p0", 'W"': 'q"', 'V"': "q'", 'R"': 'r"', "X'": "s1",
      'A"': 't"', 'B"': "t'", 'G"': 'u"', "H'": "u1", "F'": "v0", "K'": 'w"', "O'": "w1", "P'": "x'", "Q'": 'y"', "W'": "y1", 'K"': 'z"'}
assert len(set(VM.values())) == len(VM) and XG not in VM.values()
NCV = sorted(t for t in set(ADMNG.split()) | set(k86c.EXTN.split()) if re.fullmatch(r"[A-Z]['\"]?", t))
assert set(NCV) == set(VM), set(NCV) ^ set(VM)


class Step:
    """a step clause : A. E0 A. Q0 ( <. E0 , Q0 >. e. x -> PRE ( ANT -> CONC ( x ) ) ) , the lemma ( ph-form ) proving it at YG"""

    def __init__(self, name, lemma, env, pre, ant_t, rest_t, hyps, concl_fn, adm=None):
        self.name, self.lemma, self.env, self.pre, self.ant_t, self.rest_t, self.hyps = name, lemma, env, pre, ant_t, rest_t, hyps
        self.concl_fn = concl_fn
        self.ANT = tstr(ant_t)
        self.ADM = self.ANT if adm is None else adm

    def body(self, x):
        q = " ".join("A. %s e. %s" % (v, d) if d else "A. %s" % v for v, d in self.pre)
        return "%s ( %s -> %s )" % (q, self.ANT, self.concl_fn(x))

    def clause(self, x):
        return "A. %s A. q0 ( %s -> %s )" % (self.env, PAIR(self.env, "q0", x), self.body(x))


def sub(t, m):
    return tinst(t, m) if not isinstance(t, str) else tsub(t, m)


V5 = {k: VM[k] for k in ("E", "B", "D", "R", "L", "M", "N")}
PRE4 = [("k0", None), ("r1", None), ("l1", "_om"), ("z0", "_om")]
REST4A = (("L e. _om", "M e. _om"), A.ADM_t)
REST4B = (("L e. _om", "M e. _om"), k37b.ADMR_t)
RESTM = (("L e. _om", "M e. _om"), k52c.ADMM_t)
RESTS = (("L e. _om", "M e. _om"), ("N e. _V", k58.ADMS_t))
H4 = lambda rest: ["E e. %s" % YC, "B e. ~P %s" % KBLK, H3, tstr(rest)]
pc = lambda ext, b: lambda x: PAIR(sub(ext, V5), b, x)
STEPS = [
    Step("4a", "kyg4a", "h0", PRE4, sub(A.ADM_t, V5), sub(REST4A, V5), H4(REST4A), pc(K20.EXT, "q0")),
    Step("4ar", "kyg4ar", "h0", PRE4, (sub(A.ADM_t, V5), "k0 e. %s" % KBLK), sub(REST4A, V5), H4(REST4A) + ["D e. %s" % KBLK], pc(K20.EXT, "( q0 u. { k0 } )"),
         adm=tstr(sub(A.ADM_t, V5))),
    Step("4b", "kyg4b", "h0", PRE4, sub(k37b.ADMR_t, V5), sub(REST4B, V5), H4(REST4B), pc(k37a.EXTR, "q0")),
    Step("m", "kygm", "h0", PRE4, sub(k52c.ADMM_t, V5), sub(RESTM, V5), H4(RESTM), pc(k52a.EXTM, "q0")),
    Step("s", "kygs", "h0", [("k0", None), ("r1", None), ('n"', None), ("l1", "_om"), ("z0", "_om")], sub(k58.ADMS_t, V5), sub(RESTS, V5), H4(RESTS), pc(k57t.EXTS, "q0")),
    Step("n", "knenvestep", "h0", [(VM[k], None) for k in NCV if k not in ("E", "B")], tinst(ADMNG_t, VM), None, k88c.KNENV_L,
         lambda x: PAIR(tsub(k86c.EXTN, VM), "q0", x)),
]
VD = {"E": "w", "B": "q0"}
DEFS = Step("def", "kygdef", "w", [("p", "_om"), ("u", "_om"), ("g", "KEx"), ("x1", "KEx")], k88e.DOKB, None, k88e.KYGDEF_L,
            lambda x: "( %s /\\ %s )" % (PAIR(k88e.EDg, "q0", x), PAIR(k88e.EOg, "q0", x)))
CB = lambda x: "A. h0 e. KEnvF %s" % PAIR("h0", "(/)", x)
ALL = [DEFS] + STEPS
CLGt = lambda x: ((CB(x), DEFS.clause(x)), (STEPS[0].clause(x), STEPS[1].clause(x)), ((STEPS[2].clause(x), STEPS[3].clause(x)), (STEPS[4].clause(x), STEPS[5].clause(x))))
CLG = lambda x: tstr(CLGt(x))
FAMG = "{ %s e. ~P %s | %s }" % (XG, EVB, CLG(XG))
for _v in [XG, "h0", "q0"] + list(VM.values()):
    assert _v not in ADMNG.split() and _v not in YG.split(), _v
assert "w" not in YG.split()


def gen_defs():
    toks = sorted(set(t for t in FAMG.split() if re.fullmatch(r"[a-z](['\"]|[01])?", t)))
    kh.L.extend([
        "$( The environments with nested inductive declarations, each with a",
        "   record of blocks: the pairs reachable from the environments with",
        "   structures with the empty record by Lean4Lean's definitions and",
        "   opaque declarations, by inductive declarations with one type former",
        "   (which may record their block), with recursive fields, by mutual",
        "   blocks, by structures and by nested inductive declarations whose",
        "   auxiliary formers' recorded blocks are in the record. $)",
        "$c KEnvG $.",
        "$( Extend class notation with the environments with nested inductive",
        "   declarations. $)",
        "ckenvg $a class KEnvG $.",
        "${",
        "  $d %s $." % " ".join(toks),
        "  $( Define the environments with nested inductive declarations. $)",
        "  df-kenvg $a |- KEnvG = |^| %s $." % FAMG,
        "$}",
        ""])


def gen_kygcl():
    """the clauses of KEnvG hold at the invariant : kygcl"""
    p = P("kygcl", "v1: the invariant of the environments with nested declarations meets the clauses of their definition.")
    labs = {}
    labs["base"] = p.st("rgen", [p.st("kygbase", [], "( h0 e. KEnvF -> %s )" % PAIR("h0", "(/)", YG))], CB(YG))
    for s in ALL:
        env = s.env
        m = dict(VD if s is DEFS else VM)
        H0 = PAIR(env, "q0", YG)
        t = H0
        typed = [(v, d) for v, d in s.pre if d]
        for v, d in typed:
            t = (t, "%s e. %s" % (v, d))
        c = Ctx(p, (t, s.ant_t))
        yb = c.st("sylib", [c.get(H0), p.st("opelopab", [p.st("vex", [], "%s e. _V" % env), p.st("vex", [], "q0 e. _V"),
                                                          p.st("!cong", [], "( i0 = %s -> ( %s <-> %s ) )" % (env, YGb("i0", "j0", "t0"), YGb(env, "j0", "t0"))),
                                                          p.st("!cong", [], "( j0 = q0 -> ( %s <-> %s ) )" % (YGb(env, "j0", "t0"), YGb(env, "q0", "t0")))],
                                               "( %s <-> %s )" % (H0, YGb(env, "q0", "t0")))], YGb(env, "q0", "t0"))
        a, ex0 = "( %s e. %s /\\ q0 e. ~P %s )" % (env, YC, KBLK), YGb(env, "q0", "t0")[len("( ( %s e. %s /\\ q0 e. ~P %s ) /\\ " % (env, YC, KBLK)):-2]
        aa = c.st("simpld", [yb], a)
        ycl, bpl = c.st("simpld", [aa], "%s e. %s" % (env, YC)), c.st("simprd", [aa], "q0 e. ~P %s" % KBLK)
        e0 = c.st("simprd", [yb], ex0)
        H3s = sub(H3, m)
        BG = lambda g: "( %s KMod %s /\\ %s )" % (g, env, k88c.REC("dom ( 1st ` %s )" % env, "q0", g))
        assert ex0 == "E. t0 %s" % BG("t0") and H3s == "E. g1 %s" % BG("g1")
        h3 = c.st("sylib", [e0, p.st("cbvexvw", [p.st("!cong", [], "( t0 = g1 -> ( %s <-> %s ) )" % (BG("t0"), BG("g1")))], "( %s <-> %s )" % (ex0, H3s))], H3s)
        facts = {sub(s.hyps[0], m): ycl, sub(s.hyps[1], m): bpl, H3s: h3}
        if s.rest_t is not None:
            fr = {v_: c.get(v_) for v_ in ["%s e. %s" % (v, d) for v, d in typed]}
            fr[s.ADM] = c.get(s.ADM)
            if s.name == "s":
                fr['n" e. _V'] = c.st("a1i", [p.st("vex", [], 'n" e. _V')], 'n" e. _V')
            facts[tstr(s.rest_t)] = kasm.build(p, c, s.rest_t, fr)
        elif s is DEFS:
            fr = {v_: c.get(v_) for v_ in ["%s e. %s" % (v, d) for v, d in typed]}
            fr[s.ANT] = c.get(s.ANT)
            facts[tstr(k88e.REST)] = kasm.build(p, c, k88e.REST, fr)
        else:
            facts[sub(ADMNG, m)] = c.get(s.ANT)
        if s.name == "4ar":
            facts["k0 e. %s" % KBLK] = c.get("k0 e. %s" % KBLK)
        refs = [facts[sub(h, m)] for h in s.hyps]
        G = s.concl_fn(YG)
        lab = p.st(s.lemma, refs, "( %s -> %s )" % (c.H, G))
        # generalize
        cur = p.st("ex", [lab], "( %s -> ( %s -> %s ) )" % (tstr(t), s.ANT, G))
        inner = "( %s -> %s )" % (s.ANT, G)
        rem = list(s.pre)
        tt = t
        while rem:
            v, d = rem.pop()
            if d:
                tt = tt[0]
                inner = "A. %s e. %s %s" % (v, d, inner)
                cur = p.st("ralrimiva", [cur], "( %s -> %s )" % (tstr(tt), inner))
            else:
                inner = "A. %s %s" % (v, inner)
                cur = p.st("alrimiv", [cur], "( %s -> %s )" % (tstr(tt), inner))
        assert tt == H0 and inner == s.body(YG)
        labs[s.name] = p.st("gen2", [cur], s.clause(YG))
    CLAUSE = {"base": CB(YG), "def": DEFS.clause(YG)}
    CLAUSE.update({s.name: s.clause(YG) for s in STEPS})

    def tre(node):
        return CLAUSE[node] if isinstance(node, str) else tuple(tre(n) for n in node)

    def comb(node):
        if isinstance(node, str):
            return labs[node]
        return p.st("pm3.2i" if len(node) == 2 else "3pm3.2i", [comb(n) for n in node], tstr(tre(node)))
    ORDER = (("base", "def"), ("4a", "4ar"), (("4b", "m"), ("s", "n")))
    assert tstr(tre(ORDER)) == CLG(YG)
    comb(ORDER)
    p.done()


YCX = "( %s X. ~P %s )" % (YC, KBLK)


def yg_sub(p):
    """|- YG C_ ( YC X. ~P KBLK )"""
    return p.st("opabssxp", [], "%s C_ %s" % (YG, YCX))


def kblk_ex(p):
    om, kx = p.st("omex", [], "_om e. _V"), p.st("kexex", [], "KEx e. _V")
    xp = lambda a, b, A_, B_: p.st("xpex", [a, b], "( %s X. %s ) e. _V" % (A_, B_))
    x1 = xp(om, kx, "_om", "KEx")
    x2 = xp(om, om, "_om", "_om")
    x3 = xp(kx, om, "KEx", "_om")
    x4 = xp(om, x3, "_om", "( KEx X. _om )")
    x5 = xp(om, x4, "_om", "( _om X. ( KEx X. _om ) )")
    S5 = "( _om X. ( _om X. ( KEx X. _om ) ) )"
    x6 = p.st("pwex", [x5], "~P %s e. _V" % S5)
    x7 = xp(om, x6, "_om", "~P %s" % S5)
    x8 = xp(x2, x7, "( _om X. _om )", "( _om X. ~P %s )" % S5)
    kb = xp(x1, x8, "( _om X. KEx )", "( ( _om X. _om ) X. ( _om X. ~P %s ) )" % S5)
    assert "( ( _om X. KEx ) X. ( ( _om X. _om ) X. ( _om X. ~P %s ) ) )" % S5 == KBLK
    return kb


def gen_kenvgss():
    p = P("kenvgss", "v1: every environment with nested declarations, with its record, is in the invariant: scoped, with a model and closed entries, and a model that keeps the record.")
    kb = kblk_ex(p)
    evb = p.st("xpex", [ev_ex(p), p.st("pwex", [kb], "~P %s e. _V" % KBLK)], "%s e. _V" % EVB)
    ycev = p.st("sstri", [p.st("ssrab2", [], "%s C_ %s" % (YC, PGS)), p.st("ssrab2", [], "%s C_ %s" % (PGS, EV))], "%s C_ %s" % (YC, EV))
    s2 = p.st("ax-mp", [ycev, p.st("xpss1", [], "( %s C_ %s -> %s C_ %s )" % (YC, EV, YCX, EVB))], "%s C_ %s" % (YCX, EVB))
    s3 = p.st("sstri", [yg_sub(p), s2], "%s C_ %s" % (YG, EVB))
    ygV = p.st("ssexi", [evb, s3], "%s e. _V" % YG)
    y4 = p.st("mpbir", [s3, p.st("elpw", [ygV], "( %s e. ~P %s <-> %s C_ %s )" % (YG, EVB, YG, EVB))], "%s e. ~P %s" % (YG, EVB))
    cl = p.st("kygcl", [], CLG(YG))
    f2 = p.st("elrab", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XG, YG, CLG(XG), CLG(YG)))], "( %s e. %s <-> ( %s e. ~P %s /\\ %s ) )" % (YG, FAMG, YG, EVB, CLG(YG)))
    f3 = p.st("mpbir2an", [y4, cl, f2], "%s e. %s" % (YG, FAMG))
    f5 = p.st("ax-mp", [f3, p.st("intss1", [], "( %s e. %s -> |^| %s C_ %s )" % (YG, FAMG, FAMG, YG))], "|^| %s C_ %s" % (FAMG, YG))
    p.st("eqsstri", [p.st("df-kenvg", [], "KEnvG = |^| %s" % FAMG), f5], "KEnvG C_ %s" % YG)
    p.done()


PB = PAIR("E", "B", "KEnvG")


def pair_yc(p, c, lab):
    """( c.H -> ( E e. YC /\\ B e. ~P KBLK ) ) from lab : ( c.H -> <. E , B >. e. KEnvG )"""
    a = c.st("sseldd", [c.st("a1i", [p.st("sstri", [p.st("kenvgss", [], "KEnvG C_ %s" % YG), yg_sub(p)], "KEnvG C_ %s" % YCX)], "KEnvG C_ %s" % YCX), lab], "<. E , B >. e. %s" % YCX)
    return c.st("sylib", [a, p.st("opelxp", [], "( <. E , B >. e. %s <-> ( E e. %s /\\ B e. ~P %s ) )" % (YCX, YC, KBLK))], "( E e. %s /\\ B e. ~P %s )" % (YC, KBLK))


def gen_kenvgind():
    p = P("kenvgind", "v1: the environment of a pair in KEnvG is scoped and has a model.")
    c = Ctx(p, PB)
    yc = c.st("simpld", [pair_yc(p, c, c.get(PB))], "E e. %s" % YC)
    pg = c.st("simpld", [c.st("sylib", [yc, B.el_yc(p, "E")], "( E e. %s /\\ %s )" % (PGS, CLEf("E")))], "E e. %s" % PGS)
    c.st("simprd", [c.st("sylib", [pg, B.el_pgs(p, "E")], "( E e. %s /\\ %s )" % (EV, B.PG("E")))], B.PG("E"))
    p.done()
    p = P("kenvgcons", "v1: consistency of Lean4Lean's judgment with Eq, Iff, Nonempty, Quot, the three axioms and inductive declarations, also mutual ones, ones with recursive fields, structures and nested ones, that pass the checks: in no environment built by these declarations does a term have type ` forall p : Prop , p ` in the empty context.")
    a = p.st("simprd", [p.st("kenvgind", [], "( %s -> %s )" % (PB, B.PG("E")))], "( %s -> E. t t KMod E )" % PB)
    b = p.st("exlimiv", [p.st("kcons", [], "( t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)], "( E. t t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)
    p.st("syl", [a, b], "( %s -> -. %s e. ( KDer ` E ) )" % (PB, FJ))
    p.done()


def gen_kenvfg():
    p = P("kenvfg", "v1: the environments with structures, with the empty record, are environments with nested declarations.")
    c = Ctx(p, "E e. KEnvF")
    c2 = Ctx(p, (("E e. KEnvF", "%s e. ~P %s" % (XG, EVB)), CLGt(XG)))
    r = rsp_at(p, c2, "h0", "E", "KEnvF", lambda h: PAIR(h, "(/)", XG), c2.get(CB(XG)), c2.get("E e. KEnvF"))
    BOD = "( %s -> %s )" % (CLG(XG), PAIR("E", "(/)", XG))
    r1 = p.st("ex", [r], "( ( E e. KEnvF /\\ %s e. ~P %s ) -> %s )" % (XG, EVB, BOD))
    r2 = p.st("ralrimiva", [r1], "( E e. KEnvF -> A. %s e. ~P %s %s )" % (XG, EVB, BOD))
    EP = "<. E , (/) >."
    el = p.st("elintrab", [p.st("opex", [], "%s e. _V" % EP)], "( %s e. |^| %s <-> A. %s e. ~P %s %s )" % (EP, FAMG, XG, EVB, BOD))
    r3 = c.st("sylibr", [r2, el], "%s e. |^| %s" % (EP, FAMG))
    c.st("eleqtrrdi", [r3, p.st("df-kenvg", [], "KEnvG = |^| %s" % FAMG)], "%s e. KEnvG" % EP)
    p.done()


def gen_add(s, name, desc):
    """closure of KEnvG under the step s : its clause at every member of the family , instantiated at classes"""
    inv = {"w": "E", "q0": "B", "p": "C", "u": "K", "g": "Y", "x1": "V"} if s is DEFS else dict((v, k) for k, v in VM.items())
    ANTt = tinst(s.ant_t, inv)
    pre_h = ["%s e. %s" % (inv[v], d if d else "_V") for v, d in s.pre]
    p = P(name, desc)
    c = Ctx(p, (grp([PB] + pre_h), ANTt))
    g = c.get
    pyc = pair_yc(p, c, g(PB))
    vals = {"E": c.st("elexd", [c.st("simpld", [pyc], "E e. %s" % YC)], "E e. _V"), "B": c.st("elexd", [c.st("simprd", [pyc], "B e. ~P %s" % KBLK)], "B e. _V")}
    df = p.st("df-kenvg", [], "KEnvG = |^| %s" % FAMG)
    ALLX = "A. %s e. ~P %s ( %s -> <. E , B >. e. %s )" % (XG, EVB, CLG(XG), XG)
    e1 = c.st("eleqtrdi", [g(PB), df], "<. E , B >. e. |^| %s" % FAMG)
    el0 = p.st("elintrab", [p.st("opex", [], "<. E , B >. e. _V")], "( <. E , B >. e. |^| %s <-> %s )" % (FAMG, ALLX))
    e2 = c.st("mpbid", [e1, c.st("a1i", [el0], "( <. E , B >. e. |^| %s <-> %s )" % (FAMG, ALLX))], ALLX)
    X1 = "%s e. ~P %s" % (XG, EVB)
    t1 = (c.t, X1)
    c2 = Ctx(p, (t1, CLGt(XG)))
    ch2 = [c.H, tstr(t1), c2.H]
    L2 = lambda lab, x: up(p, lab, x, ch2)
    BX = "( %s -> <. E , B >. e. %s )" % (CLG(XG), XG)
    r = c2.st("syl", [L2(e2, ALLX), p.st("rsp", [], "( %s -> ( %s -> %s ) )" % (ALLX, X1, BX))], "( %s -> %s )" % (X1, BX))
    pin = c2.st("mpd", [c2.get(CLG(XG)), c2.st("mpd", [c2.get(X1), r], BX)], "<. E , B >. e. %s" % XG)

    def inst(lab, F, v, d, val, vl):
        pre = "A. %s e. %s " % (v, d) if d else "A. %s " % v
        assert F.startswith(pre), (F[:60], pre)
        R = F[len(pre):]
        NR = tsub(R, {v: val})
        cg = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (v, val, R, NR))
        if d:
            th = p.st("rspcv", [cg], "( %s e. %s -> ( %s -> %s ) )" % (val, d, F, NR))
        else:
            th = p.st("spcgv", [cg], "( %s e. _V -> ( %s -> %s ) )" % (val, F, NR))
        return c2.st("sylc", [vl, lab, th], NR), NR
    F = s.clause(XG)
    lab = c2.get(F)
    lab, F = inst(lab, F, s.env, None, "E", L2(vals["E"], "E e. _V"))
    lab, F = inst(lab, F, "q0", None, "B", L2(vals["B"], "B e. _V"))
    assert F.startswith("( <. E , B >. e. %s -> " % XG)
    F = F[len("( <. E , B >. e. %s -> " % XG):-2]
    lab = c2.st("mpd", [pin, lab], F)
    for v, d in s.pre:
        h = "%s e. %s" % (inv[v], d if d else "_V")
        lab, F = inst(lab, F, v, d, inv[v], L2(g(h), h))
    ANTc = tstr(ANTt)
    assert F.startswith("( %s -> " % ANTc)
    CX = F[len("( %s -> " % ANTc):-2]
    cx = c2.st("mpd", [L2(g(ANTc), ANTc), lab], CX)
    comps = [cx] if s is not DEFS else [c2.st("simpld", [cx], conj_split(CX)[0]), c2.st("simprd", [cx], conj_split(CX)[1])]
    cstr = [CX] if s is not DEFS else list(conj_split(CX))
    outs = []
    for cl_, st_ in zip(comps, cstr):
        SFX = " e. %s" % XG
        assert st_.endswith(SFX)
        EP = st_[:-len(SFX)]
        BOD = "( %s -> %s )" % (CLG(XG), st_)
        r1 = p.st("ex", [cl_], "( %s -> %s )" % (tstr(t1), BOD))
        r2 = p.st("ralrimiva", [r1], "( %s -> A. %s e. ~P %s %s )" % (c.H, XG, EVB, BOD))
        el = p.st("elintrab", [p.st("opex", [], "%s e. _V" % EP)], "( %s e. |^| %s <-> A. %s e. ~P %s %s )" % (EP, FAMG, XG, EVB, BOD))
        r3 = c.st("sylibr", [r2, el], "%s e. |^| %s" % (EP, FAMG))
        outs.append((c.st("eleqtrrdi", [r3, df], "%s e. KEnvG" % EP), "%s e. KEnvG" % EP))
    if len(outs) == 2:
        c.st("jca", [outs[0][0], outs[1][0]], "( %s /\\ %s )" % (outs[0][1], outs[1][1]))
    p.done()


ADDS = [(DEFS, "kenvgadddef", "v1: the environments with nested declarations are closed under definitions and opaque declarations."),
        (STEPS[0], "kenvgadd4a", "v1: the environments with nested declarations are closed under inductive declarations with one type former that pass Lean's checks."),
        (STEPS[1], "kenvgadd4ar", "v1: the environments with nested declarations are closed under inductive declarations with one type former that pass Lean's checks, recording the declaration's block."),
        (STEPS[2], "kenvgadd4b", "v1: the environments with nested declarations are closed under declarations with recursive fields that pass Lean's checks."),
        (STEPS[3], "kenvgaddm", "v1: the environments with nested declarations are closed under mutual blocks that pass Lean's checks."),
        (STEPS[4], "kenvgadds", "v1: the environments with nested declarations are closed under structure declarations that pass Lean's checks."),
        (STEPS[5], "kenvgaddn", "v1: the environments with nested declarations are closed under nested inductive declarations that pass the checks, the recorded blocks of the auxiliary formers in the record.")]


if __name__ == "__main__":
    gen_defs()
    gen_kygcl()
    gen_kenvgss()
    gen_kenvgind()
    gen_kenvfg()
    for _s, _n, _d in ADDS:
        gen_add(_s, _n, _d)
    open("k88f.msrc", "w").write("\n".join(kh.L) + "\n")
