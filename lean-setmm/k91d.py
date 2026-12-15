#!/usr/bin/env python3
"""v2 (k91, fourth part): the environments with records of Step 4a and Step
4b blocks.  KEnvH ( df-kenvh ): the triples ` <. <. e , b >. , q >. ` of an
environment, a record of Step 4a blocks and a record of Step 4b blocks
reachable from the environments with structures with empty records by
definitions and opaque declarations, inductive declarations with one type
former (recording the block among the Step 4a blocks, or not), with
recursive fields (recording the block among the Step 4b blocks, or not),
mutual blocks, structures (recording the block among the Step 4a blocks,
or not) and nested inductive declarations that pass the checks of
` ADMNG ` (v1: the auxiliary formers' blocks among the Step 4a blocks) or
of k101c's ` ADMNGW ` (the auxiliary formers in ` K ` with their blocks
among the Step 4b blocks, the others among the Step 4a blocks).  In the
build this part follows k101c and k102a, whose kyhnw and kyhsr prove those
clauses at the invariant.  koprabxp: an operation class abstraction of members of three
classes lies in their product; kenvhss: every triple is in the invariant
` YH ` ; kenvhind, kenvhcons: its environment is scoped and has a model,
so it is consistent; kenvfh: KEnvF with empty records is in KEnvH;
kenvhadd*: closure under the steps.  Writes k91d.msrc."""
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
import k88e
import k88f
import k91c
from k88c import YC, KBLK, ADMNG_t, ADMNG
from k101c import ADMNGW_t, ADMNGW, KYHNW_L
from k91c import YH, YHb, H3H, RECS
del kh.L[:]

EV, PGS, CLEf = A.EV, A.PGS, A.CLEf
XH = 'x"'
QV = "f1"
EVH = "( ( %s X. ~P %s ) X. ~P %s )" % (EV, KBLK, KBLK)
TR = lambda e, b, q, x: "<. <. %s , %s >. , %s >. e. %s" % (e, b, q, x)
VM = dict(k88f.VM)
VM["Q"] = QV
assert QV not in k88f.VM.values() and QV not in ADMNG.split()
VM["K"] = "g0"
assert "g0" not in k88f.VM.values() and "g0" not in ADMNG.split() and "g0" not in ADMNGW.split() and "g0" not in k86c.EXTN.split()
NCVW = sorted(t for t in set(ADMNGW.split()) | set(k86c.EXTN.split()) if re.fullmatch(r"[A-Z]['\"]?", t))
assert set(NCVW) <= set(VM) and "K" in NCVW and "Q" in NCVW, sorted(set(NCVW) - set(VM))


class Step:
    """a step clause : A. E0 A. q0 A. f1 ( <. <. E0 , q0 >. , f1 >. e. x -> PRE ( ANT -> CONC ( x ) ) ) , the lemma ( ph-form ) proving it at YH"""

    def __init__(self, name, lemma, env, pre, ant_t, rest_t, hyps, concl_fn, adm=None):
        self.name, self.lemma, self.env, self.pre, self.ant_t, self.rest_t, self.hyps = name, lemma, env, pre, ant_t, rest_t, hyps
        self.concl_fn = concl_fn
        self.ANT = tstr(ant_t)
        self.ADM = self.ANT if adm is None else adm

    def body(self, x):
        q = " ".join("A. %s e. %s" % (v, d) if d else "A. %s" % v for v, d in self.pre)
        return "%s ( %s -> %s )" % (q, self.ANT, self.concl_fn(x))

    def clause(self, x):
        return "A. %s A. q0 A. %s ( %s -> %s )" % (self.env, QV, TR(self.env, "q0", QV, x), self.body(x))


sub = k88f.sub
V5 = {k: VM[k] for k in ("E", "B", "D", "R", "L", "M", "N")}
PRE4 = k88f.PRE4
REST4A, REST4B, RESTM, RESTS = k88f.REST4A, k88f.REST4B, k88f.RESTM, k88f.RESTS
H4 = lambda rest: ["E e. %s" % YC, "B e. ~P %s" % KBLK, "Q e. ~P %s" % KBLK, H3H, tstr(rest)]
pc = lambda ext, b, q: lambda x: TR(sub(ext, V5), b, q, x)
STEPS = [
    Step("4a", "kyh4a", "h0", PRE4, sub(A.ADM_t, V5), sub(REST4A, V5), H4(REST4A), pc(K20.EXT, "q0", QV)),
    Step("4ar", "kyh4ar", "h0", PRE4, (sub(A.ADM_t, V5), "k0 e. %s" % KBLK), sub(REST4A, V5), H4(REST4A) + ["D e. %s" % KBLK], pc(K20.EXT, "( q0 u. { k0 } )", QV),
         adm=tstr(sub(A.ADM_t, V5))),
    Step("4b", "kyh4b", "h0", PRE4, sub(k37b.ADMR_t, V5), sub(REST4B, V5), H4(REST4B), pc(k37a.EXTR, "q0", QV)),
    Step("4br", "kyh4br", "h0", PRE4, (sub(k37b.ADMR_t, V5), "k0 e. %s" % KBLK), sub(REST4B, V5), H4(REST4B) + ["D e. %s" % KBLK], pc(k37a.EXTR, "q0", "( %s u. { k0 } )" % QV),
         adm=tstr(sub(k37b.ADMR_t, V5))),
    Step("m", "kyhm", "h0", PRE4, sub(k52c.ADMM_t, V5), sub(RESTM, V5), H4(RESTM), pc(k52a.EXTM, "q0", QV)),
    Step("s", "kyhs", "h0", [("k0", None), ("r1", None), ('n"', None), ("l1", "_om"), ("z0", "_om")], sub(k58.ADMS_t, V5), sub(RESTS, V5), H4(RESTS), pc(k57t.EXTS, "q0", QV)),
    Step("sr", "kyhsr", "h0", [("k0", None), ("r1", None), ('n"', None), ("l1", "_om"), ("z0", "_om")], (sub(k58.ADMS_t, V5), "k0 e. %s" % KBLK), sub(RESTS, V5), H4(RESTS) + ["D e. %s" % KBLK],
         pc(k57t.EXTS, "( q0 u. { k0 } )", QV), adm=tstr(sub(k58.ADMS_t, V5))),
    Step("n", "kyhn", "h0", [(VM[k], None) for k in k88f.NCV if k not in ("E", "B")], tinst(ADMNG_t, VM), None, k91c.KYHN_L,
         lambda x: TR(tsub(k86c.EXTN, VM), "q0", QV, x)),
    Step("n2", "kyhnw", "h0", [(VM[k], None) for k in NCVW if k not in ("E", "B", "Q")], tinst(ADMNGW_t, VM), None, KYHNW_L,
         lambda x: TR(tsub(k86c.EXTN, VM), "q0", QV, x)),
]
VD = {"E": "w", "B": "q0", "Q": QV}
DEFS = Step("def", "kyhdef", "w", [("p", "_om"), ("u", "_om"), ("g", "KEx"), ("x1", "KEx")], k88e.DOKB, None, k91c.KYHDEF_L,
            lambda x: "( %s /\\ %s )" % (TR(k88e.EDg, "q0", QV, x), TR(k88e.EOg, "q0", QV, x)))
CB = lambda x: "A. h0 e. KEnvF %s" % TR("h0", "(/)", "(/)", x)
ALL = [DEFS] + STEPS
SD = {s.name: s for s in STEPS}
CLHt = lambda x: ((CB(x), DEFS.clause(x)), (SD["4a"].clause(x), SD["4ar"].clause(x)), ((SD["4b"].clause(x), SD["4br"].clause(x)), (SD["m"].clause(x), SD["s"].clause(x), SD["sr"].clause(x)), (SD["n"].clause(x), SD["n2"].clause(x))))
CLH = lambda x: tstr(CLHt(x))
FAMH = "{ %s e. ~P %s | %s }" % (XH, EVH, CLH(XH))
for _v in [XH, "h0", "q0", QV] + list(VM.values()):
    assert _v not in ADMNG.split() and _v not in ADMNGW.split() and _v not in YH.split(), _v
assert "w" not in YH.split()


def gen_defs():
    toks = sorted(set(t for t in FAMH.split() if re.fullmatch(r"[a-z](['\"]|[01])?", t)))
    kh.L.extend([
        "$( The environments with records of Step 4a and Step 4b blocks: the",
        "   triples of an environment and two records reachable from the",
        "   environments with structures with empty records by Lean4Lean's",
        "   definitions and opaque declarations, by inductive declarations with",
        "   one type former (which may record their block among the Step 4a",
        "   blocks), with recursive fields (which may record their block among",
        "   the Step 4b blocks), by mutual blocks, by structures (which may",
        "   record their block among the Step 4a blocks) and by nested",
        "   inductive declarations whose auxiliary formers' recorded blocks are",
        "   in the record of Step 4a blocks, or, for those in a set K, in the record",
        "   of Step 4b blocks and for the others in the record of Step 4a blocks. $)",
        "$c KEnvH $.",
        "$( Extend class notation with the environments with records of Step 4a",
        "   and Step 4b blocks. $)",
        "ckenvh $a class KEnvH $.",
        "${",
        "  $d %s $." % " ".join(toks),
        "  $( Define the environments with records of Step 4a and Step 4b blocks. $)",
        "  df-kenvh $a |- KEnvH = |^| %s $." % FAMH,
        "$}",
        ""])


def gen_koprabxp():
    """{ <. <. x , y >. , z >. | ( ( x e. A /\\ y e. B ) /\\ z e. C ) } C_ ( ( A X. B ) X. C )"""
    p = P("koprabxp", "An operation class abstraction of members of three classes lies in their product.")
    PH = "( ( x e. A /\\ y e. B ) /\\ z e. C )"
    OP = "{ <. <. x , y >. , z >. | %s }" % PH
    c = Ctx(p, "w e. %s" % OP)
    g = c.get
    W1, W11, W12, W2 = "( 1st ` w )", "( 1st ` ( 1st ` w ) )", "( 2nd ` ( 1st ` w ) )", "( 2nd ` w )"
    TH = "( ( %s e. A /\\ %s e. B ) /\\ %s e. C )" % (W11, W12, W2)
    PS1 = "( ( %s e. A /\\ y e. B ) /\\ z e. C )" % W11
    PS2 = "( ( %s e. A /\\ %s e. B ) /\\ z e. C )" % (W11, W12)
    e1 = p.st("!cong", [], "( x = %s -> ( %s <-> %s ) )" % (W11, PH, PS1))
    e2 = p.st("!cong", [], "( y = %s -> ( %s <-> %s ) )" % (W12, PS1, PS2))
    e3 = p.st("!cong", [], "( z = %s -> ( %s <-> %s ) )" % (W2, PS2, TH))
    th = c.st("syl", [g("w e. %s" % OP), p.st("eloprabi", [e1, e2, e3], "( w e. %s -> %s )" % (OP, TH))], TH)
    VVV = "( ( _V X. _V ) X. _V )"
    wv = c.st("sseldd", [c.st("a1i", [p.st("oprabss", [], "%s C_ %s" % (OP, VVV))], "%s C_ %s" % (OP, VVV)), g("w e. %s" % OP)], "w e. %s" % VVV)
    x7 = p.st("elxp7", [], "( w e. %s <-> ( w e. ( _V X. _V ) /\\ ( %s e. ( _V X. _V ) /\\ %s e. _V ) ) )" % (VVV, W1, W2))
    wq = c.st("sylib", [wv, x7], "( w e. ( _V X. _V ) /\\ ( %s e. ( _V X. _V ) /\\ %s e. _V ) )" % (W1, W2))
    w2 = c.st("simpld", [wq], "w e. ( _V X. _V )")
    w1 = c.st("simpld", [c.st("simprd", [wq], "( %s e. ( _V X. _V ) /\\ %s e. _V )" % (W1, W2))], "%s e. ( _V X. _V )" % W1)
    ab = c.st("simpld", [th], "( %s e. A /\\ %s e. B )" % (W11, W12))
    f1 = c.st("mpbird", [c.st("jca", [w1, ab], "( %s e. ( _V X. _V ) /\\ ( %s e. A /\\ %s e. B ) )" % (W1, W11, W12)),
                         c.st("a1i", [p.st("elxp7", [], "( %s e. ( A X. B ) <-> ( %s e. ( _V X. _V ) /\\ ( %s e. A /\\ %s e. B ) ) )" % (W1, W1, W11, W12))],
                              "( %s e. ( A X. B ) <-> ( %s e. ( _V X. _V ) /\\ ( %s e. A /\\ %s e. B ) ) )" % (W1, W1, W11, W12))], "%s e. ( A X. B )" % W1)
    f2 = c.st("jca", [f1, c.st("simprd", [th], "%s e. C" % W2)], "( %s e. ( A X. B ) /\\ %s e. C )" % (W1, W2))
    m = c.st("mpbird", [c.st("jca", [w2, f2], "( w e. ( _V X. _V ) /\\ ( %s e. ( A X. B ) /\\ %s e. C ) )" % (W1, W2)),
                        c.st("a1i", [p.st("elxp7", [], "( w e. ( ( A X. B ) X. C ) <-> ( w e. ( _V X. _V ) /\\ ( %s e. ( A X. B ) /\\ %s e. C ) ) )" % (W1, W2))],
                             "( w e. ( ( A X. B ) X. C ) <-> ( w e. ( _V X. _V ) /\\ ( %s e. ( A X. B ) /\\ %s e. C ) ) )" % (W1, W2))], "w e. ( ( A X. B ) X. C )")
    p.st("ssriv", [m], "%s C_ ( ( A X. B ) X. C )" % OP)
    p.done()


YCX = "( ( %s X. ~P %s ) X. ~P %s )" % (YC, KBLK, KBLK)


def yh_sub(p):
    """|- YH C_ ( ( YC X. ~P KBLK ) X. ~P KBLK )"""
    PH = "( ( i0 e. %s /\\ j0 e. ~P %s ) /\\ l0 e. ~P %s )" % (YC, KBLK, KBLK)
    OPP = "{ <. <. i0 , j0 >. , l0 >. | %s }" % PH
    a = conj_split(YHb("i0", "j0", "l0", "t0"))
    im = p.st("ssoprab2i", [p.st("jca", [p.st("simpl", [], "( %s -> %s )" % (YHb("i0", "j0", "l0", "t0"), a[0])),
                                          p.st("adantl", [p.st("simpl", [], "( %s -> l0 e. ~P %s )" % (a[1], KBLK))], "( %s -> l0 e. ~P %s )" % (YHb("i0", "j0", "l0", "t0"), KBLK))],
                                         "( %s -> %s )" % (YHb("i0", "j0", "l0", "t0"), PH))], "%s C_ %s" % (YH, OPP))
    return p.st("sstri", [im, p.st("koprabxp", [], "%s C_ %s" % (OPP, YCX))], "%s C_ %s" % (YH, YCX))


def gen_kyhcl():
    """the clauses of KEnvH hold at the invariant : kyhcl"""
    p = P("kyhcl", "v2: the invariant of the environments with records of Step 4a and Step 4b blocks meets the clauses of their definition.")
    labs = {}
    labs["base"] = p.st("rgen", [p.st("kyhbase", [], "( h0 e. KEnvF -> %s )" % TR("h0", "(/)", "(/)", YH))], CB(YH))
    for s in ALL:
        env = s.env
        m = dict(VD if s is DEFS else VM)
        H0 = TR(env, "q0", QV, YH)
        t = H0
        typed = [(v, d) for v, d in s.pre if d]
        for v, d in typed:
            t = (t, "%s e. %s" % (v, d))
        c = Ctx(p, (t, s.ant_t))
        YB = YHb(env, "q0", QV, "t0")
        el = p.st("eloprabg", [p.st("!cong", [], "( i0 = %s -> ( %s <-> %s ) )" % (env, YHb("i0", "j0", "l0", "t0"), YHb(env, "j0", "l0", "t0"))),
                               p.st("!cong", [], "( j0 = q0 -> ( %s <-> %s ) )" % (YHb(env, "j0", "l0", "t0"), YHb(env, "q0", "l0", "t0"))),
                               p.st("!cong", [], "( l0 = %s -> ( %s <-> %s ) )" % (QV, YHb(env, "q0", "l0", "t0"), YB))],
                   "( ( %s e. _V /\\ q0 e. _V /\\ %s e. _V ) -> ( %s <-> %s ) )" % (env, QV, H0, YB))
        el2 = p.st("mp3an", [p.st("vex", [], "%s e. _V" % env), p.st("vex", [], "q0 e. _V"), p.st("vex", [], "%s e. _V" % QV), el], "( %s <-> %s )" % (H0, YB))
        yb = c.st("sylib", [c.get(H0), el2], YB)
        a, b_ = conj_split(YB)
        aa = c.st("simpld", [yb], a)
        bb = c.st("simprd", [yb], b_)
        ycl, bpl = c.st("simpld", [aa], "%s e. %s" % (env, YC)), c.st("simprd", [aa], "q0 e. ~P %s" % KBLK)
        qpl = c.st("simpld", [bb], "%s e. ~P %s" % (QV, KBLK))
        ex0 = conj_split(b_)[1]
        e0 = c.st("simprd", [bb], ex0)
        H3s = sub(H3H, m)
        BG = lambda g: "( %s KMod %s /\\ %s )" % (g, env, RECS("dom ( 1st ` %s )" % env, "q0", QV, g))
        assert ex0 == "E. t0 %s" % BG("t0") and H3s == "E. g1 %s" % BG("g1"), (ex0[:200], H3s[:200])
        h3 = c.st("sylib", [e0, p.st("cbvexvw", [p.st("!cong", [], "( t0 = g1 -> ( %s <-> %s ) )" % (BG("t0"), BG("g1")))], "( %s <-> %s )" % (ex0, H3s))], H3s)
        facts = {sub(s.hyps[0], m): ycl, sub(s.hyps[1], m): bpl, sub(s.hyps[2], m): qpl, H3s: h3}
        if s.rest_t is not None:
            fr = {v_: c.get(v_) for v_ in ["%s e. %s" % (v, d) for v, d in typed]}
            fr[s.ADM] = c.get(s.ADM)
            if s.name in ("s", "sr"):
                fr['n" e. _V'] = c.st("a1i", [p.st("vex", [], 'n" e. _V')], 'n" e. _V')
            facts[tstr(s.rest_t)] = kasm.build(p, c, s.rest_t, fr)
        elif s is DEFS:
            fr = {v_: c.get(v_) for v_ in ["%s e. %s" % (v, d) for v, d in typed]}
            fr[s.ANT] = c.get(s.ANT)
            facts[tstr(k88e.REST)] = kasm.build(p, c, k88e.REST, fr)
        else:
            assert sub(s.hyps[4], m) == s.ANT
            facts[s.ANT] = c.get(s.ANT)
        if s.name in ("4ar", "4br", "sr"):
            facts["k0 e. %s" % KBLK] = c.get("k0 e. %s" % KBLK)
        refs = [facts[sub(h, m)] for h in s.hyps]
        G = s.concl_fn(YH)
        lab = p.st(s.lemma, refs, "( %s -> %s )" % (c.H, G))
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
        assert tt == H0 and inner == s.body(YH)
        g2 = p.st("ax-gen", [cur], "A. %s ( %s -> %s )" % (QV, H0, inner))
        labs[s.name] = p.st("gen2", [g2], s.clause(YH))
    CLAUSE = {"base": CB(YH), "def": DEFS.clause(YH)}
    CLAUSE.update({s.name: s.clause(YH) for s in STEPS})

    def tre(node):
        return CLAUSE[node] if isinstance(node, str) else tuple(tre(n) for n in node)

    def comb(node):
        if isinstance(node, str):
            return labs[node]
        return p.st("pm3.2i" if len(node) == 2 else "3pm3.2i", [comb(n) for n in node], tstr(tre(node)))
    ORDER = (("base", "def"), ("4a", "4ar"), (("4b", "4br"), ("m", "s", "sr"), ("n", "n2")))
    assert tstr(tre(ORDER)) == CLH(YH)
    comb(ORDER)
    p.done()


def gen_kenvhss():
    p = P("kenvhss", "v2: every environment with records of Step 4a and Step 4b blocks, with its records, is in the invariant: scoped, with a model and closed entries, and a model that keeps both records.")
    kb = k88f.kblk_ex(p)
    pk = p.st("pwex", [kb], "~P %s e. _V" % KBLK)
    evb = p.st("xpex", [p.st("xpex", [ev_ex(p), pk], "( %s X. ~P %s ) e. _V" % (EV, KBLK)), pk], "%s e. _V" % EVH)
    ycev = p.st("sstri", [p.st("ssrab2", [], "%s C_ %s" % (YC, PGS)), p.st("ssrab2", [], "%s C_ %s" % (PGS, EV))], "%s C_ %s" % (YC, EV))
    s1 = p.st("ax-mp", [ycev, p.st("xpss1", [], "( %s C_ %s -> ( %s X. ~P %s ) C_ ( %s X. ~P %s ) )" % (YC, EV, YC, KBLK, EV, KBLK))], "( %s X. ~P %s ) C_ ( %s X. ~P %s )" % (YC, KBLK, EV, KBLK))
    s2 = p.st("ax-mp", [s1, p.st("xpss1", [], "( ( %s X. ~P %s ) C_ ( %s X. ~P %s ) -> %s C_ %s )" % (YC, KBLK, EV, KBLK, YCX, EVH))], "%s C_ %s" % (YCX, EVH))
    s3 = p.st("sstri", [yh_sub(p), s2], "%s C_ %s" % (YH, EVH))
    yhV = p.st("ssexi", [evb, s3], "%s e. _V" % YH)
    y4 = p.st("mpbir", [s3, p.st("elpw", [yhV], "( %s e. ~P %s <-> %s C_ %s )" % (YH, EVH, YH, EVH))], "%s e. ~P %s" % (YH, EVH))
    cl = p.st("kyhcl", [], CLH(YH))
    f2 = p.st("elrab", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XH, YH, CLH(XH), CLH(YH)))], "( %s e. %s <-> ( %s e. ~P %s /\\ %s ) )" % (YH, FAMH, YH, EVH, CLH(YH)))
    f3 = p.st("mpbir2an", [y4, cl, f2], "%s e. %s" % (YH, FAMH))
    f5 = p.st("ax-mp", [f3, p.st("intss1", [], "( %s e. %s -> |^| %s C_ %s )" % (YH, FAMH, FAMH, YH))], "|^| %s C_ %s" % (FAMH, YH))
    p.st("eqsstri", [p.st("df-kenvh", [], "KEnvH = |^| %s" % FAMH), f5], "KEnvH C_ %s" % YH)
    p.done()


PT = TR("E", "B", "Q", "KEnvH")


def triple_yc(p, c, lab):
    """( c.H -> ( ( E e. YC /\\ B e. ~P KBLK ) /\\ Q e. ~P KBLK ) ) from lab : ( c.H -> <. <. E , B >. , Q >. e. KEnvH )"""
    T3 = "<. <. E , B >. , Q >."
    a = c.st("sseldd", [c.st("a1i", [p.st("sstri", [p.st("kenvhss", [], "KEnvH C_ %s" % YH), yh_sub(p)], "KEnvH C_ %s" % YCX)], "KEnvH C_ %s" % YCX), lab], "%s e. %s" % (T3, YCX))
    YB2 = "( %s X. ~P %s )" % (YC, KBLK)
    b = c.st("sylib", [a, p.st("opelxp", [], "( %s e. %s <-> ( <. E , B >. e. %s /\\ Q e. ~P %s ) )" % (T3, YCX, YB2, KBLK))], "( <. E , B >. e. %s /\\ Q e. ~P %s )" % (YB2, KBLK))
    e = c.st("sylib", [c.st("simpld", [b], "<. E , B >. e. %s" % YB2), p.st("opelxp", [], "( <. E , B >. e. %s <-> ( E e. %s /\\ B e. ~P %s ) )" % (YB2, YC, KBLK))], "( E e. %s /\\ B e. ~P %s )" % (YC, KBLK))
    return c.st("jca", [e, c.st("simprd", [b], "Q e. ~P %s" % KBLK)], "( ( E e. %s /\\ B e. ~P %s ) /\\ Q e. ~P %s )" % (YC, KBLK, KBLK))


def gen_kenvhind():
    p = P("kenvhind", "v2: the environment of a triple in KEnvH is scoped and has a model.")
    c = Ctx(p, PT)
    yc = c.st("simpld", [c.st("simpld", [triple_yc(p, c, c.get(PT))], "( E e. %s /\\ B e. ~P %s )" % (YC, KBLK))], "E e. %s" % YC)
    pg = c.st("simpld", [c.st("sylib", [yc, B.el_yc(p, "E")], "( E e. %s /\\ %s )" % (PGS, CLEf("E")))], "E e. %s" % PGS)
    c.st("simprd", [c.st("sylib", [pg, B.el_pgs(p, "E")], "( E e. %s /\\ %s )" % (EV, B.PG("E")))], B.PG("E"))
    p.done()
    p = P("kenvhcons", "v2: consistency of Lean4Lean's judgment with Eq, Iff, Nonempty, Quot, the three axioms and inductive declarations, also mutual ones, ones with recursive fields, structures and nested ones, that pass the checks, with records of Step 4a and Step 4b blocks: in no environment built by these declarations does a term have type ` forall p : Prop , p ` in the empty context.")
    a = p.st("simprd", [p.st("kenvhind", [], "( %s -> %s )" % (PT, B.PG("E")))], "( %s -> E. t t KMod E )" % PT)
    b = p.st("exlimiv", [p.st("kcons", [], "( t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)], "( E. t t KMod E -> -. %s e. ( KDer ` E ) )" % FJ)
    p.st("syl", [a, b], "( %s -> -. %s e. ( KDer ` E ) )" % (PT, FJ))
    p.done()


def gen_kenvfh():
    p = P("kenvfh", "v2: the environments with structures, with empty records, are environments with records of Step 4a and Step 4b blocks.")
    c = Ctx(p, "E e. KEnvF")
    c2 = Ctx(p, (("E e. KEnvF", "%s e. ~P %s" % (XH, EVH)), CLHt(XH)))
    r = rsp_at(p, c2, "h0", "E", "KEnvF", lambda h: TR(h, "(/)", "(/)", XH), c2.get(CB(XH)), c2.get("E e. KEnvF"))
    BOD = "( %s -> %s )" % (CLH(XH), TR("E", "(/)", "(/)", XH))
    r1 = p.st("ex", [r], "( ( E e. KEnvF /\\ %s e. ~P %s ) -> %s )" % (XH, EVH, BOD))
    r2 = p.st("ralrimiva", [r1], "( E e. KEnvF -> A. %s e. ~P %s %s )" % (XH, EVH, BOD))
    EP = "<. <. E , (/) >. , (/) >."
    el = p.st("elintrab", [p.st("opex", [], "%s e. _V" % EP)], "( %s e. |^| %s <-> A. %s e. ~P %s %s )" % (EP, FAMH, XH, EVH, BOD))
    r3 = c.st("sylibr", [r2, el], "%s e. |^| %s" % (EP, FAMH))
    c.st("eleqtrrdi", [r3, p.st("df-kenvh", [], "KEnvH = |^| %s" % FAMH)], "%s e. KEnvH" % EP)
    p.done()


def gen_add(s, name, desc):
    """closure of KEnvH under the step s : its clause at every member of the family , instantiated at classes"""
    inv = {"w": "E", "q0": "B", QV: "Q", "p": "C", "u": "K", "g": "Y", "x1": "V"} if s is DEFS else dict((v, k) for k, v in VM.items())
    ANTt = tinst(s.ant_t, inv)
    pre_h = ["%s e. %s" % (inv[v], d if d else "_V") for v, d in s.pre]
    p = P(name, desc)
    c = Ctx(p, (grp([PT] + pre_h), ANTt))
    g = c.get
    pyc = triple_yc(p, c, g(PT))
    eb = c.st("simpld", [pyc], "( E e. %s /\\ B e. ~P %s )" % (YC, KBLK))
    vals = {"E": c.st("elexd", [c.st("simpld", [eb], "E e. %s" % YC)], "E e. _V"), "B": c.st("elexd", [c.st("simprd", [eb], "B e. ~P %s" % KBLK)], "B e. _V"),
            "Q": c.st("elexd", [c.st("simprd", [pyc], "Q e. ~P %s" % KBLK)], "Q e. _V")}
    df = p.st("df-kenvh", [], "KEnvH = |^| %s" % FAMH)
    T3 = "<. <. E , B >. , Q >."
    ALLX = "A. %s e. ~P %s ( %s -> %s e. %s )" % (XH, EVH, CLH(XH), T3, XH)
    e1 = c.st("eleqtrdi", [g(PT), df], "%s e. |^| %s" % (T3, FAMH))
    el0 = p.st("elintrab", [p.st("opex", [], "%s e. _V" % T3)], "( %s e. |^| %s <-> %s )" % (T3, FAMH, ALLX))
    e2 = c.st("mpbid", [e1, c.st("a1i", [el0], "( %s e. |^| %s <-> %s )" % (T3, FAMH, ALLX))], ALLX)
    X1 = "%s e. ~P %s" % (XH, EVH)
    t1 = (c.t, X1)
    c2 = Ctx(p, (t1, CLHt(XH)))
    ch2 = [c.H, tstr(t1), c2.H]
    L2 = lambda lab, x: up(p, lab, x, ch2)
    BX = "( %s -> %s e. %s )" % (CLH(XH), T3, XH)
    r = c2.st("syl", [L2(e2, ALLX), p.st("rsp", [], "( %s -> ( %s -> %s ) )" % (ALLX, X1, BX))], "( %s -> %s )" % (X1, BX))
    pin = c2.st("mpd", [c2.get(CLH(XH)), c2.st("mpd", [c2.get(X1), r], BX)], "%s e. %s" % (T3, XH))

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
    F = s.clause(XH)
    lab = c2.get(F)
    lab, F = inst(lab, F, s.env, None, "E", L2(vals["E"], "E e. _V"))
    lab, F = inst(lab, F, "q0", None, "B", L2(vals["B"], "B e. _V"))
    lab, F = inst(lab, F, QV, None, "Q", L2(vals["Q"], "Q e. _V"))
    assert F.startswith("( %s e. %s -> " % (T3, XH))
    F = F[len("( %s e. %s -> " % (T3, XH)):-2]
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
        SFX = " e. %s" % XH
        assert st_.endswith(SFX)
        EP = st_[:-len(SFX)]
        BOD = "( %s -> %s )" % (CLH(XH), st_)
        r1 = p.st("ex", [cl_], "( %s -> %s )" % (tstr(t1), BOD))
        r2 = p.st("ralrimiva", [r1], "( %s -> A. %s e. ~P %s %s )" % (c.H, XH, EVH, BOD))
        el = p.st("elintrab", [p.st("opex", [], "%s e. _V" % EP)], "( %s e. |^| %s <-> A. %s e. ~P %s %s )" % (EP, FAMH, XH, EVH, BOD))
        r3 = c.st("sylibr", [r2, el], "%s e. |^| %s" % (EP, FAMH))
        outs.append((c.st("eleqtrrdi", [r3, df], "%s e. KEnvH" % EP), "%s e. KEnvH" % EP))
    if len(outs) == 2:
        c.st("jca", [outs[0][0], outs[1][0]], "( %s /\\ %s )" % (outs[0][1], outs[1][1]))
    p.done()


ADDS = [(DEFS, "kenvhadddef", "v2: the environments with records of Step 4a and Step 4b blocks are closed under definitions and opaque declarations."),
        (SD["4a"], "kenvhadd4a", "v2: the environments with records of Step 4a and Step 4b blocks are closed under inductive declarations with one type former that pass Lean's checks."),
        (SD["4ar"], "kenvhadd4ar", "v2: the environments with records of Step 4a and Step 4b blocks are closed under inductive declarations with one type former that pass Lean's checks, recording the declaration's block."),
        (SD["4b"], "kenvhadd4b", "v2: the environments with records of Step 4a and Step 4b blocks are closed under declarations with recursive fields that pass Lean's checks."),
        (SD["4br"], "kenvhadd4br", "v2: the environments with records of Step 4a and Step 4b blocks are closed under declarations with recursive fields that pass Lean's checks, recording the declaration's block."),
        (SD["m"], "kenvhaddm", "v2: the environments with records of Step 4a and Step 4b blocks are closed under mutual blocks that pass Lean's checks."),
        (SD["s"], "kenvhadds", "v2: the environments with records of Step 4a and Step 4b blocks are closed under structure declarations that pass Lean's checks."),
        (SD["sr"], "kenvhaddsr", "v2: the environments with records of Step 4a and Step 4b blocks are closed under structure declarations that pass Lean's checks, recording the structure's block among the Step 4a blocks."),
        (SD["n"], "kenvhaddn", "v2: the environments with records of Step 4a and Step 4b blocks are closed under nested inductive declarations that pass the checks, the recorded blocks of the auxiliary formers in the record of Step 4a blocks."),
        (SD["n2"], "kenvhaddn2", "v2: the environments with records of Step 4a and Step 4b blocks are closed under nested inductive declarations that pass the checks, the recorded blocks of the auxiliary formers in ` K ` in the record of Step 4b blocks and of the others in the record of Step 4a blocks.")]


if __name__ == "__main__":
    gen_defs()
    gen_koprabxp()
    gen_kyhcl()
    gen_kenvhss()
    gen_kenvhind()
    gen_kenvfh()
    for _s, _n, _d in ADDS:
        gen_add(_s, _n, _d)
    open("k91d.msrc", "w").write("\n".join(kh.L) + "\n")
