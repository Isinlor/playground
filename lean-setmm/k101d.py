#!/usr/bin/env python3
"""Smoke test of the nested clause with a Step 4b container (k101d): a type
nested through List,

  inductive T | node : List T -> T

declared in the environment of k91f (the prelude with Lean's List, its
block recorded among the Step 4b blocks).  The kernel's translation
(gen4d.py) gives the auxiliary block with formers T (20) and the copy of
List T (22), constructors T.node (21) and the copies of List.nil (23) and
List.cons (24), recursors 25 and 26.  The nested data as k89b's for Option,
with List's block recorded among the Step 4b blocks: the auxiliary former
in ` K = { 1o } ` , the constructor map 1 -> 0, 2 -> 1, the templates
List.{0} T , @List.nil.{0} T and @List.cons.{0} T , and the copy of cons
with two recursive fields (the first targets T , the second the copy of
List T ).  kadmnlh: the data pass k101c's ` ADMNGW ` (k89b's evaluator
over k91f's, which evaluates the recursive positions of List's
constructors); the leaves quantified over a lift amount or a level
valuation come from kadmnlr and kadmnlv as in k89b.  kenvhnl: the
environment of List extended by T , with List's block recorded, is in
` KEnvH ` ( ` kenvhaddn2 ` ); kconsnl: it is consistent.  The evaluator,
the lifted leaves and the environment's explicit form are k89b's code with
the names of this test.  Writes k101d.msrc."""
import inspect
import os
import sys
import textwrap

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

import kh
from kh import P
from kind import tstr
from kpre import NUM, term_end
import ksmoke as S
from kasm import tsub, tinst
from k44m import grp
from k6b import FJ
import k86c
import k89a
import k89b
import k91d
import k91f
from k101c import ADMNGW_L, ADMNGW_t
del kh.L[:]

I_T, I_NODE, I_AUX, I_ANIL, I_ACONS, R_T, R_AUX = 20, 21, 22, 23, 24, 25, 26
D1 = "( _om ^m _om )"
ZL = k91f.ZLIST
S1, ILST, LV0, TSN, RN = k89b.S1, k89b.ILST, k89b.LV0, k89b.TSN, k89b.RN
assert (k89b.I_T, k89b.I_AUX, k89b.R_T, k89b.R_AUX) == (I_T, I_AUX, R_T, R_AUX)
CT = "<. 2o , <. %s , %s >. >." % (NUM(I_T), ZL)
CA = "<. 2o , <. %s , %s >. >." % (NUM(I_AUX), ZL)
assert (CT, CA) == (k89b.CT, k89b.CA)
C_NODE = "<. 5o , <. %s , %s >. >." % (CA, CT)
C_ANIL = CA
C_ACONS = "<. 5o , <. %s , <. 5o , <. %s , %s >. >. >. >." % (CT, CA, CA)
CSN = "( b e. 3o |-> if ( b = (/) , <. %s , <. %s , <. 1o , (/) >. >. >. , if ( b = 1o , <. %s , <. %s , <. (/) , 1o >. >. >. , if ( b = 2o , <. %s , <. %s , <. 2o , 1o >. >. >. , (/) ) ) ) )" % (
    NUM(I_NODE), C_NODE, NUM(I_ANIL), C_ANIL, NUM(I_ACONS), C_ACONS)
DN = "<. %s , <. <. (/) , 1o >. , %s >. >." % (TSN, CSN)
DC_L = k91f.DC_L
# k91f's environment with its entries written out and its rules' map binding a' ( the clause has $d E j )
P1 = "( ( 1st ` KPrl ) u. ( { <. %s , <. 1o , %s >. >. , <. %s , <. 2o , ( KRtr ` %s ) >. >. } u. { <. %s , <. 1o , %s >. >. , <. %s , <. 1o , %s >. >. } ) )" % (
    NUM(k91f.I_L), k91f.A_L, NUM(k91f.R_L), DC_L, NUM(k91f.I_NIL), k91f.C_NIL, NUM(k91f.I_CONS), k91f.C_CONS)
Q1 = "( ( 2nd ` KPrl ) u. ran ( a' e. dom ( 2nd ` ( 2nd ` ( 2nd ` %s ) ) ) |-> <. 2o , <. ( ( %s KRlr %s ) ` a' ) , <. ( ( %s KRhr %s ) ` a' ) , ( %s KRyr a' ) >. >. >. ) )" % (
    DC_L, NUM(k91f.R_L), DC_L, NUM(k91f.R_L), DC_L, DC_L)
E1 = "<. %s , %s >." % (P1, Q1)
EXT_L, REC_L = k91f.EXT_L, k91f.REC_L

# ------------------------------------------------------------------ k89b's code with this test's names
NS = dict(vars(k89b))
NS.update({"DN": DN, "E1": E1, "EXT_L": EXT_L, "k91f": k91f, "ADMNGW_L": ADMNGW_L, "ADMNGW_t": ADMNGW_t, "DHYP": "D = %s" % DN})


def _copy(obj, reps):
    src = inspect.getsource(obj)
    for a, b in reps:
        assert a in src, (obj.__name__, a)
        src = src.replace(a, b)
    exec(src, NS)


_copy(k89b.AdN2, [("class AdN2(k89a.AdS):", "class AdN2b(k91f.AdL):"), ("k89a.AdS.", "k91f.AdL."),
                  ('"""k89a\'s evaluator at the auxiliary block', '"""k91f\'s evaluator at the auxiliary block')])


# k91f's substitution treats ( v e. M as a binder also in a conjunction ( v e. M /\ ... ) ; here only a map ( v e. M |-> B ) binds
NS2 = dict(vars(k91f))
_SUBST_OLD = 'if t in ("(", "{") and k + 2 < e and tk[k + 1] == v and tk[k + 2] in ("e.", "|"):'
_SUBST_NEW = ('if t in ("(", "{") and k + 2 < e and tk[k + 1] == v and tk[k + 2] in ("e.", "|") and '
              '(t == "{" or tk[term_end(tk, k + 3)] == "|->"):')


def _copy2(obj, reps, name):
    src = textwrap.dedent(inspect.getsource(obj))
    for a_, b_ in reps:
        assert src.count(a_) == 1, (name, a_)
        src = src.replace(a_, b_)
    exec(src, NS2)
    return NS2[name]


subst2 = _copy2(k91f.subst, [(_SUBST_OLD, _SUBST_NEW), ("def subst(s, v, x):", "def subst2(s, v, x):")], "subst2")
NS2["subst"] = subst2
assert subst2("( k e. 2o /\\ k = k )", "k", "1o") == "( 1o e. 2o /\\ 1o = 1o )"
assert subst2("( ( k e. 2o |-> k ) ` k )", "k", "1o") == "( ( k e. 2o |-> k ) ` 1o )"


class AdN2(NS["AdN2b"]):
    """the evaluator over k91f's: KRc and KRs by ksmoke's evaluator ( k91f's KRc takes no KRs ) , the recursive positions
    at a block given by a term , restricted classes over the empty set and singletons as subsets"""

    ral_num = _copy2(k91f.AdL.ral_num, [], "ral_num")
    rab_num = _copy2(k91f.AdL.rab_num, [], "rab_num")

    def der_const(self, J, EE, st):
        """a constant's type ( kdrconstdf ) : in the empty context k53's , in another context as k91f's der_const_g with the
        entry's membership from ent_mem"""
        G, X, Y, T = self.judg(J)
        if G == "<. (/) , (/) >.":
            return NS["AdN2b"].der_const(self, J, EE, st)
        tg, xs = S.parts(X)
        assert X == Y and tg == 2, J[:200]
        c, U = xs
        P1, Q, ENT, kk, t, e3 = self.ent_mem(EE, c)
        KI = "( ( KInsL ` %s ) ` %s )" % (t, U)
        V, lv = self.kinsl(t, U)
        assert V == T, (V, T)
        OMMO = S.OMMO
        BODY = "( ( KEv ` ( %s ` o ) ) ` q ) = ( ( KEv ` ( %s ` o ) ) ` q )" % (U, U)
        ALLEV = "A. o e. _om A. q e. %s %s" % (D1, BODY)
        al = self.st("rgen2", [self.st("a1i", [self.st("eqid", [], BODY)], "( ( o e. _om /\\ q e. %s ) -> %s )" % (D1, BODY))], ALLEV)
        h1 = self.st("3pm3.2i", [self.ctx(G), self.nn(S.numv(c)), self.uklv(U)], "( %s e. KCtx /\\ %s e. _om /\\ %s e. %s )" % (G, c, U, OMMO))
        h2 = self.st("3pm3.2i", [self.uklv(U), self.nn(S.numv(kk)), self.kex(t)], "( %s e. %s /\\ %s e. _om /\\ %s e. KEx )" % (U, OMMO, kk, t))
        h3 = self.st("pm3.2i", [e3, al], "( %s e. ( 1st ` %s ) /\\ %s )" % (ENT, EE, ALLEV))
        h4 = self.st("pm3.2i", [h2, h3], "( ( %s e. %s /\\ %s e. _om /\\ %s e. KEx ) /\\ ( %s e. ( 1st ` %s ) /\\ %s ) )" % (U, OMMO, kk, t, ENT, EE, ALLEV))
        H5 = "( ( %s e. KCtx /\\ %s e. _om /\\ %s e. %s ) /\\ ( ( %s e. %s /\\ %s e. _om /\\ %s e. KEx ) /\\ ( %s e. ( 1st ` %s ) /\\ %s ) ) )" % (G, c, U, OMMO, U, OMMO, kk, t, ENT, EE, ALLEV)
        h5 = self.st("pm3.2i", [h1, h4], H5)
        H = "( %s e. _V /\\ %s )" % (EE, H5)
        h6 = self.st("pm3.2i", [self.isset(EE), h5], H)
        C = "<. 1o , <. %s , <. %s , <. %s , %s >. >. >. >. e. ( KDer ` %s )" % (G, X, X, KI, EE)
        SG = lambda g, c_, u, w, k_, t_: "( ( %s e. _V /\\ ( ( %s e. KCtx /\\ %s e. _om /\\ %s e. %s ) /\\ ( ( %s e. %s /\\ %s e. _om /\\ %s e. KEx ) /\\ ( <. %s , <. %s , %s >. >. e. ( 1st ` %s ) /\\ A. o e. _om A. q e. %s ( ( KEv ` ( %s ` o ) ) ` q ) = ( ( KEv ` ( %s ` o ) ) ` q ) ) ) ) ) -> <. 1o , <. %s , <. <. 2o , <. %s , %s >. >. , <. <. 2o , <. %s , %s >. >. , ( ( KInsL ` %s ) ` %s ) >. >. >. >. e. ( KDer ` %s ) )" % (
            EE, g, c_, u, OMMO, w, OMMO, k_, t_, c_, k_, t_, EE, D1, u, w, g, c_, u, c_, w, t_, u, EE)
        lem = self.vinst("kdrconstdf", SG, ["g", "c", "u", "w", "k", "t"], [G, c, U, U, kk, t])
        assert SG(G, c, U, U, kk, t) == "( %s -> %s )" % (H, C)
        cc = self.st("ax-mp", [h6, lem], C)
        bi = self.st("ax-mp", [lv, self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (KI, V, C, st))], "( %s <-> %s )" % (C, st))
        return self.st("mpbi", [cc, bi], st)

    def krc(self, e, n, X, rs=False):
        if rs:
            return S.Ev.krc(self, e, n, X, rs=True)
        return k91f.AdL.krc(self, e, n, X)

    def krp(self, X):
        vx, lx = self.norm(X)
        r = k91f.AdL.krp(self, vx)
        if r is None or lx is None:
            return r
        v, l2 = r
        return v, self.tr("( KRp ` %s )" % X, "( KRp ` %s )" % vx, v, self.c_fv("KRp", X, "KRp", vx, None, lx), l2)

    def _value(self, T):
        tk = T.split()
        if len(tk) > 5 and tk[0] == "{" and tk[2:5] == ["e.", "(/)", "|"] and term_end(tk, 0) == len(tk):
            return "(/)", self.st("rab0", [], "%s = (/)" % T)
        if len(tk) > 5 and tk[0] == "{" and tk[1:3] == ["k", "e."] and term_end(tk, 0) == len(tk):
            j = term_end(tk, 3)
            if tk[j] == "|":
                M_, ps = " ".join(tk[3:j]), " ".join(tk[j + 1:-1])
                Mv, lm = self.norm(M_)
                n = S.numv(Mv)
                if n is not None:
                    T2 = "{ k e. %s | %s }" % (Mv, ps)
                    l1 = None if lm is None else self.st("rabeqi", [lm], "%s = %s" % (T, T2))
                    v, l2 = self.rab_num(ps, n)
                    return v, self.tr(T, T2, v, l1, l2)
        return NS["AdN2b"]._value(self, T)

    def ex_lift(self, st, a, ph):
        """E. a e. KEx X = ( ( KLift ` a ) ` <. M , K >. ) for numerals M , K and X with a sort or a constant as value : the
        witness is X 's value ( klift*p ) , else None"""
        ps = S.split0(ph.split(), "=")
        if len(ps) != 2:
            return None
        L_, R_ = " ".join(ps[0]), ps[1]
        if R_[:7] != ["(", "(", "KLift", "`", a, ")", "`"] or R_[-1] != ")":
            return None
        pr = S.pair(" ".join(R_[7:-1]))
        if pr is None or S.numv(pr[0]) is None or S.numv(pr[1]) is None:
            return None
        v, lL = self.norm(L_)
        t = S.tag(v)
        if t not in (1, 2):
            return None
        RV = "( ( KLift ` %s ) ` <. %s , %s >. )" % (v, pr[0], pr[1])
        x = self.st("klift%sp" % S.TAGL[t], self.comp_hyps(v), "( ( %s e. _om /\\ %s e. _om ) -> %s = %s )" % (pr[0], pr[1], RV, v))
        l2 = self.st("mp2an", [self.nn(S.numv(pr[0])), self.nn(S.numv(pr[1])), x], "%s = %s" % (RV, v))
        phv = "%s = %s" % (L_, RV)
        eq = self.st("eqtr4i", [self.refl(L_, lL), l2], phv)
        h = self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (a, v, ph, phv))
        rx = self.st("rspcev", [h], "( ( %s e. KEx /\\ %s ) -> %s )" % (v, phv, st))
        return self.st("mp2an", [self.kex(v), eq, rx], st)

    def _prove(self, st):
        tk = st.split()
        if len(tk) > 3 and tk[0] == "{" and tk[2] == "}" and tk[3] == "C_":
            A_, B_ = tk[1], " ".join(tk[4:])
            return self.st("ax-mp", [self.prove("%s e. %s" % (A_, B_)), self.st("snssi", [], "( %s e. %s -> %s )" % (A_, B_, st))], st)
        if len(tk) > 4 and tk[0] == "E." and tk[2:4] == ["e.", "KEx"]:
            r = self.ex_lift(st, tk[1], " ".join(tk[4:]))
            if r is not None:
                return r
        return NS["AdN2b"]._prove(self, st)


NS["AdN2"] = AdN2
_copy(k89b.AdR, [])
_copy(k89b.AdV, [])
_copy(k89b.ext_eq, [('"""k89a\'s environment EXT_O = E1 ( rnmptpr , cbvmptv )"""', '"""k91f\'s environment EXT_L = E1 ( rnmptpr , cbvmptv )"""'),
                    ("k89a.EXT_O", "EXT_L")])
AdW, AdWR, AdWV = NS["AdN2"], NS["AdR"], NS["AdV"]
assert AdW is AdN2 and AdW.blk == DN and AdWR.__mro__[1] is AdW and AdWV.__mro__[1] is AdW and AdW.__mro__[2] is k91f.AdL
ext_eq = NS["ext_eq"]


def template(ev, name):
    """KInst ( KInsL ( KBa ( name applied to List's parameter ) ) ` List.{0} ) at T , as a value"""
    T = "( ( KInst ` ( ( KInsL ` ( ( KBa ` <. <. 2o , <. %s , %s >. >. , 1o >. ) ` (/) ) ) ` %s ) ) ` <. %s , (/) >. )" % (NUM(name), ILST, LV0, CT)
    v, _ = ev.norm(T)
    return v


def data(ev):
    t_l, t_nil, t_cons = template(ev, k91f.I_L), template(ev, k91f.I_NIL), template(ev, k91f.I_CONS)
    return {
        "E": E1, "B": "(/)", "Q": REC_L, "K": "{ 1o }", "D": DN, "R": RN, "L": "(/)", 'M"': "1o", 'K"': "1o", "N": "1o",
        "M": "( b e. 3o |-> if ( b = 2o , 1o , (/) ) )",
        'W"': "( b e. 2o |-> %s )" % DC_L,
        'V"': "( b e. 2o |-> %s )" % LV0,
        'R"': "( b e. 2o |-> %s )" % CT,
        "C": "( b e. 2o |-> %s )" % t_l,
        "M'": "( b e. { %s , %s , %s } |-> if ( b = %s , %s , if ( b = %s , %s , %s ) ) )" % (NUM(I_AUX), NUM(I_ANIL), NUM(I_ACONS), NUM(I_AUX), t_l, NUM(I_ANIL), t_nil, t_cons),
        'C"': "( b e. 3o |-> <. 5o , <. %s , %s >. >. )" % (t_l, CT),
        "F'": "( b e. 3o |-> if ( b = (/) , 1o , if ( b = 1o , (/) , 2o ) ) )",
        "K'": "( b e. 3o |-> if ( b = (/) , %s , if ( b = 1o , %s , %s ) ) )" % (NUM(I_NODE), NUM(I_ANIL), NUM(I_ACONS)),
        "O'": "( b e. 3o |-> if ( b = (/) , (/) , 1o ) )",
        'A"': "( b e. 3o |-> (/) )",
        'G"': "( b e. 3o |-> if ( b = (/) , 1o , if ( b = 1o , (/) , 2o ) ) )",
        "H'": "( b e. 3o |-> if ( b = (/) , 2o , if ( b = 1o , (/) , 4o ) ) )",
        "X'": "( b e. 3o |-> if ( b = (/) , 1o , if ( b = 1o , (/) , { 1o } ) ) )",
        'B"': "( b e. 3o |-> ( h e. _om |-> if ( b = (/) , %s , if ( h = (/) , %s , %s ) ) ) )" % (NUM(I_AUX), NUM(I_T), NUM(I_AUX)),
        "W'": "( b e. 3o |-> ( h e. _om |-> if ( h = 3o , 1o , (/) ) ) )",
        "Q'": "( b e. 3o |-> ( h e. _om |-> if ( b = (/) , 1o , if ( h = 2o , (/) , 1o ) ) ) )",
        "P'": "( b e. 3o |-> ( h e. _om |-> if ( b = (/) , (/) , if ( h = 2o , 3o , 2o ) ) ) )",
    }


NS["data"] = data
LIFT = {}
for _i, _x in enumerate(ADMNGW_L):
    if k89b.lift_split(_x) is not None:
        LIFT.setdefault(k89b.lift_split(_x)[2], []).append(_i)
assert sorted(LIFT) == [D1, "_om"] and len(LIFT["_om"]) == 1, sorted(LIFT)
LNAME = {"_om": "kadmnlr", D1: "kadmnlv"}
NS.update({"LIFT": LIFT, "LNAME": LNAME})
_copy(k89b.gen_lift, [("k88c.ADMNG_L", "ADMNGW_L"),
                      ("Lemma for ` kadmnesth ` : the IH types of the recursive fields of the nested declaration ` T ` are expressions for a lift by a natural number ` Z ` .",
                       "Lemma for ` kadmnlh ` : the IH types of the recursive fields of the declaration ` T ` nested through List are expressions for a lift by a natural number ` Z ` ."),
                      ("Lemma for ` kadmnesth ` : the level conditions of the nested declaration ` T ` at a level valuation ` Z ` .",
                       "Lemma for ` kadmnlh ` : the level conditions of the declaration ` T ` nested through List at a level valuation ` Z ` .")])
_copy(k89b.lift_leaves, [("k88c.ADMNG_L", "ADMNGW_L")])
_copy(k89b.gen_kadmnesth, [("def gen_kadmnesth():", "def gen_kadmnlh():"),
                           ('p = P("kadmnesth", "The nested declaration ` T ` (an inductive type nested through Option) passes the checks ` ADMNG ` of the nested clause of ` df-kenvg ` in the environment of Option, its block recorded, under a hypothesis naming its auxiliary block.",\n          hyps=["kadmnesth.1 |- %s" % DHYP])',
                            'p = P("kadmnlh", "The declaration ` T ` nested through List passes the checks ` ADMNGW ` of the nested clause of ` df-kenvh ` for Step 4b containers in the environment of List, its block recorded among the Step 4b blocks, under a hypothesis naming its auxiliary block.",\n          hyps=["kadmnlh.1 |- %s" % DHYP])'),
                           ('ev = AdN2(p, "kadmnesth.1")', 'ev = AdN2(p, "kadmnlh.1")'),
                           ("for i, x in enumerate(k88c.ADMNG_L):", "for i, x in enumerate(ADMNGW_L):"),
                           ("k89a.build_tree(p, tinst(k88c.ADMNG_t, m), labs)", "k89a.build_tree(p, tinst(ADMNGW_t, m), labs)")])
gen_lift, gen_kadmnlh = NS["gen_lift"], NS["gen_kadmnlh"]
DHYP = NS["DHYP"]
nod = k89b.nod


# ------------------------------------------------------------------ kenvhnl
SN2 = k91d.SD["n2"]
INV = dict((v, k) for k, v in k91d.VM.items())
ANT_C = tinst(SN2.ant_t, INV)
assert ANT_C == ADMNGW_t
PRE_C = ["%s e. %s" % (INV[v], d if d else "_V") for v, d in SN2.pre]
ADD_H = (grp([k91d.PT] + PRE_C), ANT_C)
ADD_C = tinst(SN2.concl_fn("KEnvH"), INV)


def gen_kenvhnl():
    p = P("kenvhnlh", "The environment of List extended by the declaration ` T ` nested through List, with the empty record of Step 4a blocks and the record of Step 4b blocks that holds List's block, is an environment of ` KEnvH ` , under a hypothesis naming its auxiliary block.",
          hyps=["kenvhnlh.1 |- %s" % DHYP])
    ev = AdW(p, "kenvhnlh.1")
    m = nod(data(ev))
    g0 = p.st("kenvhlist", [], k91f.TRI(EXT_L, "(/)", REC_L))
    eq1 = p.st("opeq1i", [ext_eq(p, ev)], "<. %s , (/) >. = <. %s , (/) >." % (EXT_L, E1))
    eq2 = p.st("opeq1i", [eq1], "<. <. %s , (/) >. , %s >. = <. <. %s , (/) >. , %s >." % (EXT_L, REC_L, E1, REC_L))
    g1 = p.st("eqeltrri", [eq2, g0], k91f.TRI(E1, "(/)", REC_L))
    assert (m["E"], m["B"], m["Q"]) == (E1, "(/)", REC_L)
    H = tinst(ADD_H, m)
    labs = {tsub(k91d.PT, m): g1, "D e. _V": ev.isset("D")}
    for v, d in SN2.pre:
        k = INV[v]
        if k != "D":
            assert d is None
            labs["%s e. _V" % m[k]] = ev.isset(m[k])
    h1 = k89a.build_tree(p, H[0], labs)
    h2 = p.st("kadmnlh", ["kenvhnlh.1"], tstr(H[1]))
    h = p.st("pm3.2i", [h1, h2], tstr(H))
    C = tsub(ADD_C, m)
    p.st("ax-mp", [h, p.st("kenvhaddn2", [], "( %s -> %s )" % (tstr(H), C))], C)
    p.done()
    p = P("kenvhnl", "The environment of List extended by the declaration ` T ` nested through List, with the empty record of Step 4a blocks and the record of Step 4b blocks that holds List's block, is an environment of ` KEnvH ` .")
    CD = tsub(ADD_C, dict(m, D=DN))
    p.st("kenvhnlh", [p.st("eqid", [], "%s = %s" % (DN, DN))], CD)
    p.done()
    EN = tsub(k86c.EXTN, dict(m, D=DN))
    assert CD == k91f.TRI(EN, "(/)", REC_L)
    p = P("kconsnl", "Consistency of the environment of List extended by the declaration ` T ` nested through List: no closed term has type ` forall A : Prop , A ` .")
    a = p.st("kenvhnl", [], CD)
    b = p.st("kenvhcons", [], "( %s -> -. %s e. ( KDer ` %s ) )" % (CD, FJ, EN))
    p.st("ax-mp", [a, b], "-. %s e. ( KDer ` %s )" % (FJ, EN))
    p.done()


def dry(only):
    p = P("kscratch", "scratch", hyps=["kscratch.1 |- %s" % DHYP])
    ev = AdW(p, "kscratch.1")
    m = nod(data(ev))
    evl = {}
    for M_, cls in (("_om", AdWR), (D1, AdWV)):
        pl = P("kscratch2", "scratch", hyps=["kscratch2.1 |- %s e. %s" % (k89b.ZV, M_), "kscratch2.2 |- %s" % DHYP])
        evl[M_] = cls(pl, "kscratch2.2", k89b.ZV, "kscratch2.1")
    lifted = dict((i, M_) for M_, ids in LIFT.items() for i in ids)
    for i, l in enumerate(ADMNGW_L):
        if only and i not in only:
            continue
        try:
            if i in lifted:
                evl[lifted[i]].prove(k89b.lift_aux(tsub(l, m), k89b.ZV))
            else:
                ev.prove(tsub(l, m))
            print(i, "OK", flush=True)
        except (ValueError, AssertionError, KeyError, TypeError, IndexError) as e:
            print(i, "FAIL", type(e).__name__, str(e)[:300], flush=True)
            print("   LEAF", tsub(l, m)[:4000], flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--dry":
        dry(set(int(x) for x in sys.argv[2:]))
    else:
        gen_lift("_om")
        gen_lift(D1)
        gen_kadmnlh()
        gen_kenvhnl()
        open(sys.argv[1] if len(sys.argv) > 1 else "k101d.msrc", "w").write("\n".join(kh.L) + "\n")
