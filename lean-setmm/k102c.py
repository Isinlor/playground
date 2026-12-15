#!/usr/bin/env python3
"""Smoke test of the nested clause with a structure as container (k102c): a
type nested through Array, as Init's Lean.Syntax nests,

  inductive T | node : Array T -> T

declared in the environment of k102b (the prelude with Lean's List, its
block recorded among the Step 4b blocks, and Lean's Array, its block
recorded among the Step 4a blocks).  The kernel's translation (gen4d.py)
gives the auxiliary block with formers T (24), the copy of Array T (26) and
the copy of List T (28) (Array.mk's field List T is nested in turn),
constructors T.node (25), the copy of Array.mk (27) and the copies of
List.nil (29) and List.cons (30), recursors 31, 32, 33.  The nested data:
the copy of List T in ` K = { 2o } ` with List's block in the record of
Step 4b blocks, the copy of Array T with Array's block in the record of
Step 4a blocks; the constructor map; the templates Array.{0} T ,
@Array.mk.{0} T , List.{0} T , @List.nil.{0} T , @List.cons.{0} T ; the
copy of Array.mk with one field targeting the copy of List T , the copy of
cons with two (the first targets T , the second the copy of List T ).
kadmnah: the data pass k101c's ` ADMNGW ` (k101d's evaluator over
k102b's); the leaves quantified over a lift amount or a level valuation
come from kadmnar and kadmnav as in k89b.  kenvhnah, kenvhna: the
environment of Array extended by T , with Array's and List's blocks
recorded, is in ` KEnvH ` ( ` kenvhaddn2 ` ; k102b's environment written
out without the bound variables that the clause keeps apart from ` E ` );
kconsna: it is consistent.  Writes k102c.msrc."""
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
from k6b import FJ
import k29
import k58
import k86c
import k89a
import k89b
import k91d
import k91f
import k101d
import k102b
from k101c import ADMNGW_L, ADMNGW_t
del kh.L[:]

I_T, I_NODE, I_A, I_AMK, I_L, I_LNIL, I_LCONS, R_T, R_A, R_L = 24, 25, 26, 27, 28, 29, 30, 31, 32, 33
D1 = "( _om ^m _om )"
ZL = k91f.ZLIST
S1, ILST, LV0 = k89b.S1, k89b.ILST, k89b.LV0
CT, CA, CL = ["<. 2o , <. %s , %s >. >." % (NUM(n), ZL) for n in (I_T, I_A, I_L)]
C_NODE = "<. 5o , <. %s , %s >. >." % (CA, CT)
C_AMK = "<. 5o , <. %s , %s >. >." % (CL, CA)
C_LNIL = CL
C_LCONS = "<. 5o , <. %s , <. 5o , <. %s , %s >. >. >. >." % (CT, CL, CL)
TSN = "( b e. 3o |-> if ( b = (/) , <. %s , <. %s , (/) >. >. , if ( b = 1o , <. %s , <. %s , (/) >. >. , if ( b = 2o , <. %s , <. %s , (/) >. >. , (/) ) ) ) )" % (
    NUM(I_T), S1, NUM(I_A), S1, NUM(I_L), S1)
CSN = ("( b e. 4o |-> if ( b = (/) , <. %s , <. %s , <. 1o , (/) >. >. >. , if ( b = 1o , <. %s , <. %s , <. 1o , 1o >. >. >. , "
       "if ( b = 2o , <. %s , <. %s , <. (/) , 2o >. >. >. , if ( b = 3o , <. %s , <. %s , <. 2o , 2o >. >. >. , (/) ) ) ) ) )") % (
    NUM(I_NODE), C_NODE, NUM(I_AMK), C_AMK, NUM(I_LNIL), C_LNIL, NUM(I_LCONS), C_LCONS)
DN = "<. %s , <. <. (/) , 1o >. , %s >. >." % (TSN, CSN)
RN = "( b e. 3o |-> if ( b = (/) , %s , if ( b = 1o , %s , %s ) ) )" % (NUM(R_T), NUM(R_A), NUM(R_L))
DC_A, DC_L, REC_A, REC_L = k102b.DC_A, k91f.DC_L, k102b.REC_A, k91f.REC_L
EA = tsub(k58.EXTS, k102b.SUBST)
TRI = k91f.TRI


# ------------------------------------------------------------------ k102b's environment written out ( E2 )
def free_sub(s, v, x):
    """s with the free occurrences of v replaced by x ( k101d's subst2 )"""
    return k101d.subst2(s, v, x)


def maps_at(st, head):
    """the distinct terms ( head ... ) in st , head a token list ( a map's opening ) , in order of first occurrence"""
    tk = st.split()
    out = []
    n = len(head)
    for i in range(len(tk) - n):
        if tk[i] == "(" and tk[i + 1:i + 1 + n] == head:
            t = " ".join(tk[i:term_end(tk, i)])
            if t not in out:
                out.append(t)
    return out


def env2(p, ev):
    """( label of TRI ( E2 , REC_A , REC_L ) , E2 ) from kenvharr : k102b's environment EA with the singleton ranges of its
    constructor , rule , projection and reduction entries written out , the names of the former and the projection
    evaluated , the components of E1 and of 4a's extension written out , and the seqom maps ' first bound variable renamed
    ( the nested clause keeps E apart from j , j' and k )"""
    st = TRI(EA, REC_A, REC_L)
    lab = p.st("kenvharr", [], st)

    def conv(lab, st, Ax, Av, l):
        assert Ax in st, Ax[:200]
        return ev.conv(lab, st, Ax, Av, l)

    # the seqom maps : j' to e' ( cbvmpo1vw2 )
    for M in maps_at(st, ["j'", "e.", "_om", ",", "y'", "e.", "_V", "|->"]):
        tk = M.split()
        Bd = " ".join(tk[9:-1])
        assert "e'" not in M.split()
        Bd2 = free_sub(Bd, "j'", "e'")
        M2 = "( e' e. _om , y' e. _V |-> %s )" % Bd2
        h1 = ev.st("!cong", [], "( j' = e' -> %s = %s )" % (Bd, Bd2))
        h2 = ev.st("!cong", [], "( j' = e' -> _V = _V )")
        h3 = ev.st("!cong", [], "( j' = e' -> _om = _om )")
        l = ev.st("cbvmpo1vw2", [h1, h2, h3], "%s = %s" % (M, M2))
        lab, st = conv(lab, st, M, M2, l)
    # the singleton ranges ( ran ( v e. M |-> B ) with M of value 1o ) : { B at (/) }
    for v in ("j", "k"):
        tk = st.split()
        rans = [" ".join(tk[i:term_end(tk, i + 1)]) for i in range(len(tk) - 3) if tk[i:i + 4] == ["ran", "(", v, "e."]]
        for T in dict.fromkeys(rans):
            l, v0 = ran_one(ev, T)
            lab, st = conv(lab, st, T, "{ %s }" % v0, l)
    # the names of the former , the constructor and the projection , the types of the former and the constructor ( with
    # List's level list ZLIST : the values bind i )
    CS0 = "( ( 2nd ` ( 2nd ` ( 2nd ` %s ) ) ) ` (/) )" % DC_A
    for X in ("( 1st ` ( 1st ` %s ) )" % DC_A, "( 2nd ` ( 1st ` %s ) )" % DC_A, "( 1st ` %s )" % CS0, "( %s ` (/) )" % k102b.NMAP):
        v, l = ev.norm(X)
        assert l is not None and "i" not in v.split(), X
        lab, st = conv(lab, st, X, v, l)
    X = "( 1st ` ( 2nd ` %s ) )" % CS0
    lab, st = conv(lab, st, X, k102b.C_MK, ev.prove("%s = %s" % (X, k102b.C_MK)))
    # E1 's components , 4a's extension's components
    E1 = k101d.E1
    P1, Q1 = S.pair(E1)
    lab, st = conv(lab, st, "( 1st ` %s )" % E1, P1, ev.st("op1st", [ev.isset(P1), ev.isset(Q1)], "( 1st ` %s ) = %s" % (E1, P1)))
    lab, st = conv(lab, st, "( 2nd ` %s )" % E1, Q1, ev.st("op2nd", [ev.isset(P1), ev.isset(Q1)], "( 2nd ` %s ) = %s" % (E1, Q1)))
    tk = st.split()
    i = next(i for i in range(len(tk)) if tk[i:i + 4] == ["(", "1st", "`", "<."] and " ".join(tk[i + 3:i + 3 + len(P1.split()) + 2]) == "<. ( " + P1)
    X = " ".join(tk[i + 3:term_end(tk, i) - 1])
    XP, XQ = S.pair(X)
    lab, st = conv(lab, st, "( 1st ` %s )" % X, XP, ev.st("op1st", [ev.isset(XP), ev.isset(XQ)], "( 1st ` %s ) = %s" % (X, XP)))
    lab, st = conv(lab, st, "( 2nd ` %s )" % X, XQ, ev.st("op2nd", [ev.isset(XP), ev.isset(XQ)], "( 2nd ` %s ) = %s" % (X, XQ)))
    pre = "<. <. "
    assert st.startswith(pre) and st.endswith(" , %s >. , %s >. e. KEnvH" % ("( (/) u. { %s } )" % DC_A, REC_L)), st[-300:]
    E2 = " ".join(st.split()[2:term_end(st.split(), 2)])
    assert st == TRI(E2, REC_A, REC_L)
    return lab, E2


def ran_one(ev, T):
    """( label of T = { B0 } , B0 ) for T = ran ( v e. M |-> B ) with M of value 1o , B0 = B at (/) ( df1o2 , fmptsng ,
    rnsnop ; k90a's v_ran without the value of B0 )"""
    rp = ev.ran_parts(T)
    assert rp is not None, T[:200]
    v, M, B = rp
    Mv, lm = ev.norm(M)
    assert S.numv(Mv) == 1, (M, Mv)
    G = "( %s e. %s |-> %s )" % (v, M, B)
    G1 = "( %s e. { (/) } |-> %s )" % (v, B)
    d1 = ev.st("df1o2", [], "1o = { (/) }")
    l1 = ev.st("mpteq1i", [d1 if lm is None else ev.st("eqtri", [lm, d1], "%s = { (/) }" % M)], "%s = %s" % (G, G1))
    B0 = free_sub(B, v, "(/)")
    f = ev.st("fmptsng", [ev.st("!cong", [], "( %s = (/) -> %s = %s )" % (v, B, B0))], "( ( (/) e. _V /\\ %s e. _V ) -> { <. (/) , %s >. } = %s )" % (B0, B0, G1))
    f = ev.st("mp2an", [ev.isset("(/)"), ev.isset(B0), f], "{ <. (/) , %s >. } = %s" % (B0, G1))
    g = ev.st("eqtr4i", [l1, f], "%s = { <. (/) , %s >. }" % (G, B0))
    r = ev.st("eqtri", [ev.st("rneqi", [g], "%s = ran { <. (/) , %s >. }" % (T, B0)), ev.st("rnsnop", [ev.isset("(/)")], "ran { <. (/) , %s >. } = { %s }" % (B0, B0))], "%s = { %s }" % (T, B0))
    return r, B0



# ------------------------------------------------------------------ k101d's evaluator at this test's block ( k89b's code with
# this test's names , k101d's additions , k102b's environment mixin )
NS = dict(vars(k89b))
NS.update({"DN": DN, "k91f": k91f, "k101d": k101d, "ADMNGW_L": ADMNGW_L, "ADMNGW_t": ADMNGW_t, "DHYP": "D = %s" % DN, "D1": D1})
NS["NS"] = NS


def _copy(obj, reps):
    src = inspect.getsource(obj)
    for a, b in reps:
        assert a in src, (obj.__name__, a)
        src = src.replace(a, b)
    exec(src, NS)


_copy(k89b.AdN2, [("class AdN2(k89a.AdS):", "class AdN2b(k91f.AdL):"), ("k89a.AdS.", "k91f.AdL."),
                  ('"""k89a\'s evaluator at the auxiliary block', '"""k91f\'s evaluator at the auxiliary block')])
_copy(k101d.AdN2, [('ral_num = _copy2(k91f.AdL.ral_num, [], "ral_num")', 'ral_num = k101d.AdN2.__dict__["ral_num"]'),
                   ('rab_num = _copy2(k91f.AdL.rab_num, [], "rab_num")', 'rab_num = k101d.AdN2.__dict__["rab_num"]')])


def free_vars2(tk):
    """k29's free_vars , with the second variable of a two-place map ( x e. A , y e. B |-> C ) bound too ( E2's seqom
    maps )"""
    bound = set()
    for i, t in enumerate(tk):
        if t == "(" and i + 2 < len(tk) and k29.SETVAR.match(tk[i + 1]) and tk[i + 2] == "e.":
            j = term_end(tk, i)
            d = 0
            for q in range(i + 3, j - 1):
                u = tk[q]
                if u in ("(", "<.", "{"):
                    d += 1
                elif u in (")", ">.", "}"):
                    d -= 1
                elif d == 0 and u == "|->":
                    break
                elif d == 0 and u == "," and q + 2 < j and k29.SETVAR.match(tk[q + 1]) and tk[q + 2] == "e." and "|->" in tk[q:j]:
                    bound.add(tk[q + 1])
    return k29.free_vars(tk) - bound


_ns29 = dict(vars(k29))
_ns29["free_vars"] = free_vars2
exec(textwrap.dedent(inspect.getsource(k29.Ad.rewrite)), _ns29)


class AdW(k102b.EnvMixin, NS["AdN2"]):
    """k101d's evaluator at this test's auxiliary block , with k102b's environment mixin ( constants in any explicit entry
    of E2 , judgments at an environment with a bound i computed without it ) ; rewriting also inside two-place maps"""

    rewrite = _ns29["rewrite"]

    def union_parts(self, M):
        """( A , B ) for M = ( A u. B ) with A , B explicit sets of numerals , else None"""
        mt = M.split()
        if mt[0] != "(" or term_end(mt, 0) != len(mt):
            return None
        k = self.top_index(mt[1:-1], "u.")
        if k is None:
            return None
        A_, B_ = " ".join(mt[1:k + 1]), " ".join(mt[k + 2:-1])
        for X in (A_, B_):
            xt = X.split()
            if xt[0] != "{" or term_end(xt, 0) != len(xt) or "|" in xt or any(S.numv(" ".join(e)) is None for e in S.split0(xt[1:-1], ",")):
                return None
        return A_, B_

    def _prove(self, st):
        """quantifiers over a union of two explicit sets of numerals ( ralunb ) , its inclusion in _om ( unss ) and membership
        in it ( elun1 , elun2 ) , else the base class's"""
        tk = st.split()
        if tk[0] == "A." and tk[2] == "e.":
            x = tk[1]
            j = term_end(tk, 3) if tk[3] in ("(", "{", "<.") else (term_end(tk, 4) if tk[3] == "dom" else 4)
            M, ph = " ".join(tk[3:j]), " ".join(tk[j:])
            Mv, lm = self.norm(M)
            up_ = self.union_parts(Mv)
            if up_ is not None:
                A_, B_ = up_
                QA, QB = "A. %s e. %s %s" % (x, A_, ph), "A. %s e. %s %s" % (x, B_, ph)
                STv = "A. %s e. %s %s" % (x, Mv, ph)
                bi = self.st("ralunb", [], "( %s <-> ( %s /\\ %s ) )" % (STv, QA, QB))
                lab = self.st("mpbir", [self.st("pm3.2i", [self.prove(QA), self.prove(QB)], "( %s /\\ %s )" % (QA, QB)), bi], STv)
                if lm is None:
                    return lab
                return self.st("mpbir", [lab, self.st("raleqi", [lm], "( %s <-> %s )" % (st, STv))], st)
        ps = S.split0(tk, "C_")
        if len(ps) == 2 and " ".join(ps[1]) == "_om" and ps[0][0] == "{" and term_end(ps[0], 0) == len(ps[0]) and "|" not in ps[0]:
            els = [" ".join(e) for e in S.split0(ps[0][1:-1], ",")]
            if len(els) == 2 and all(S.numv(e) is not None for e in els):
                h = "( %s e. _om /\\ %s e. _om )" % tuple(els)
                return self.st("ax-mp", [self.st("pm3.2i", [self.nn(S.numv(e)) for e in els], h), self.st("prssi", [], "( %s -> %s )" % (h, st))], st)
        if len(ps) == 2 and " ".join(ps[1]) == "_om" and self.union_parts(" ".join(ps[0])) is not None:
            A_, B_ = self.union_parts(" ".join(ps[0]))
            return self.st("mpbi", [self.st("pm3.2i", [self.prove("%s C_ _om" % A_), self.prove("%s C_ _om" % B_)], "( %s C_ _om /\\ %s C_ _om )" % (A_, B_)),
                                    self.st("unss", [], "( ( %s C_ _om /\\ %s C_ _om ) <-> %s )" % (A_, B_, st))], st)
        ps = S.split0(tk, "e.")
        if len(ps) == 2 and S.numv(" ".join(ps[0])) is not None:
            n_, M = " ".join(ps[0]), " ".join(ps[1])
            Mv, lm = self.norm(M)
            up_ = self.union_parts(Mv)
            if up_ is not None:
                A_, B_ = up_
                for rule, X in (("elun1", A_), ("elun2", B_)):
                    try:
                        lx = self.prove("%s e. %s" % (n_, X))
                    except (ValueError, AssertionError):
                        continue
                    lab = self.st("ax-mp", [lx, self.st(rule, [], "( %s e. %s -> %s e. %s )" % (n_, X, n_, Mv))], "%s e. %s" % (n_, Mv))
                    return self.conv(lab, "%s e. %s" % (n_, Mv), Mv, M, None if lm is None else self.st("eqcomi", [lm], "%s = %s" % (Mv, M)))[0]
                raise ValueError("not a member: " + st[:200])
        return super()._prove(st)

    def fvmpt(self, F, a):
        """( F ` NUM(a) ) for a map on a union of two explicit sets of numerals ( the membership by _prove ) , else the base
        class's"""
        m = S.mptparts(F)
        if m is None or self.union_parts(m[1]) is None:
            return super().fvmpt(F, a)
        v, M, B = m
        A_ = NUM(a)
        mem = self.prove("%s e. %s" % (A_, M))
        C = " ".join(A_ if t == v else t for t in B.split())
        h = self.st("!cong", [], "( %s = %s -> %s = %s )" % (v, A_, B, C))
        x = self.st("fvmpt", [h, self.st("eqid", [], "%s = %s" % (F, F)), self.isset(C)], "( %s e. %s -> ( %s ` %s ) = %s )" % (A_, M, F, A_, C))
        l1 = self.st("ax-mp", [mem, x], "( %s ` %s ) = %s" % (F, A_, C))
        v2, l2 = self.norm(C)
        return v2, self.tr("( %s ` %s )" % (F, A_), C, v2, l1, l2)

    def _refute(self, st):
        """-. NUM e. ( A u. B ) for explicit sets ( elun , pm3.2ni ) , else the base class's"""
        tk = st.split()
        ps = S.split0(tk, "e.")
        if len(ps) == 2 and S.numv(" ".join(ps[0])) is not None:
            n_, M = " ".join(ps[0]), " ".join(ps[1])
            Mv, lm = self.norm(M)
            up_ = self.union_parts(Mv)
            if up_ is not None:
                A_, B_ = up_
                OR = "( %s e. %s \\/ %s e. %s )" % (n_, A_, n_, B_)
                no = self.st("pm3.2ni", [self.refute("%s e. %s" % (n_, A_)), self.refute("%s e. %s" % (n_, B_))], "-. %s" % OR)
                lab = self.st("mtbir", [no, self.st("elun", [], "( %s e. %s <-> %s )" % (n_, Mv, OR))], "-. %s e. %s" % (n_, Mv))
                return self.conv(lab, "-. %s e. %s" % (n_, Mv), Mv, M, None if lm is None else self.st("eqcomi", [lm], "%s = %s" % (Mv, M)))[0]
        return super()._refute(st)


NS["AdN2"] = AdW
_copy(k89b.AdR, [])
_copy(k89b.AdV, [])
AdWR, AdWV = NS["AdR"], NS["AdV"]
assert AdW.blk == DN and AdWR.__mro__[1] is AdW and AdWV.__mro__[1] is AdW and NS["AdN2b"].__mro__[1] is k91f.AdL


def template(ev, name):
    """KInst ( KInsL ( KBa ( name applied to the container's parameter ) ) ` .{0} ) at T , as a value"""
    T = "( ( KInst ` ( ( KInsL ` ( ( KBa ` <. <. 2o , <. %s , %s >. >. , 1o >. ) ` (/) ) ) ` %s ) ) ` <. %s , (/) >. )" % (NUM(name), ILST, LV0, CT)
    v, _ = ev.norm(T)
    return v


AUXN = [I_A, I_AMK, I_L, I_LNIL, I_LCONS]
assert AUXN == list(range(I_A, I_LCONS + 1))
MDOM = "( { %s , %s , %s } u. { %s , %s } )" % tuple(NUM(n) for n in AUXN)


def data(ev, E2):
    t_a, t_mk = template(ev, k102b.I_A), template(ev, k102b.I_MK)
    t_l, t_nil, t_cons = template(ev, k91f.I_L), template(ev, k91f.I_NIL), template(ev, k91f.I_CONS)
    return {
        "E": E2, "B": REC_A, "Q": REC_L, "K": "{ 2o }", "D": DN, "R": RN, "L": "(/)", 'M"': "1o", 'K"': "1o", "N": "1o",
        "M": "( b e. 4o |-> if ( b = 3o , 1o , (/) ) )",
        'W"': "( b e. 3o |-> if ( b = 1o , %s , %s ) )" % (DC_A, DC_L),
        'V"': "( b e. 3o |-> %s )" % LV0,
        'R"': "( b e. 3o |-> %s )" % CT,
        "C": "( b e. 3o |-> if ( b = 1o , %s , %s ) )" % (t_a, t_l),
        "M'": "( b e. %s |-> if ( b = %s , %s , if ( b = %s , %s , if ( b = %s , %s , if ( b = %s , %s , %s ) ) ) ) )" % (
            MDOM, NUM(I_A), t_a, NUM(I_AMK), t_mk, NUM(I_L), t_l, NUM(I_LNIL), t_nil, t_cons),
        'C"': "( b e. 4o |-> <. 5o , <. %s , %s >. >. )" % (t_a, CT),
        "F'": "( b e. 4o |-> if ( b = 2o , (/) , if ( b = 3o , 2o , 1o ) ) )",
        "K'": "( b e. 4o |-> if ( b = (/) , %s , if ( b = 1o , %s , if ( b = 2o , %s , %s ) ) ) )" % (NUM(I_NODE), NUM(I_AMK), NUM(I_LNIL), NUM(I_LCONS)),
        "O'": "( b e. 4o |-> if ( b = (/) , (/) , if ( b = 1o , 1o , 2o ) ) )",
        'A"': "( b e. 4o |-> (/) )",
        'G"': "( b e. 4o |-> if ( b = 2o , (/) , if ( b = 3o , 2o , 1o ) ) )",
        "H'": "( b e. 4o |-> if ( b = 2o , (/) , if ( b = 3o , 4o , 2o ) ) )",
        "X'": "( b e. 4o |-> if ( b = 2o , (/) , if ( b = 3o , { 1o } , 1o ) ) )",
        'B"': "( b e. 4o |-> ( h e. _om |-> if ( b = (/) , %s , if ( b = 1o , %s , if ( h = (/) , %s , %s ) ) ) ) )" % (NUM(I_A), NUM(I_L), NUM(I_T), NUM(I_L)),
        "W'": "( b e. 4o |-> ( h e. _om |-> if ( h = 3o , 1o , (/) ) ) )",
        "Q'": "( b e. 4o |-> ( h e. _om |-> if ( b = (/) , 1o , if ( b = 1o , 2o , if ( h = 2o , (/) , 2o ) ) ) ) )",
        "P'": "( b e. 4o |-> ( h e. _om |-> if ( b = (/) , 1o , if ( b = 1o , 1o , if ( h = 2o , 5o , 3o ) ) ) ) )",
    }


LIFT, LNAME = k101d.LIFT, {"_om": "kadmnar", D1: "kadmnav"}
NS.update({"LIFT": LIFT, "LNAME": LNAME})
E2_CACHE = {}
DHYP = NS["DHYP"]


def env_written():
    """E2 , computed once with a scratch theorem ( never written out ; kenvhnah makes its label )"""
    if "E2" not in E2_CACHE:
        ps = P("kscratch9", "scratch")
        E2_CACHE["E2"] = env2(ps, k102b.AdA(ps))[1]
    return E2_CACHE["E2"]


NS["data"] = lambda ev: data(ev, env_written())
_copy(k89b.gen_lift, [("k88c.ADMNG_L", "ADMNGW_L"),
                      ("Lemma for ` kadmnesth ` : the IH types of the recursive fields of the nested declaration ` T ` are expressions for a lift by a natural number ` Z ` .",
                       "Lemma for ` kadmnah ` : the IH types of the recursive fields of the declaration ` T ` nested through Array are expressions for a lift by a natural number ` Z ` ."),
                      ("Lemma for ` kadmnesth ` : the level conditions of the nested declaration ` T ` at a level valuation ` Z ` .",
                       "Lemma for ` kadmnah ` : the level conditions of the declaration ` T ` nested through Array at a level valuation ` Z ` .")])
_copy(k89b.lift_leaves, [("k88c.ADMNG_L", "ADMNGW_L")])
_copy(k89b.gen_kadmnesth, [("def gen_kadmnesth():", "def gen_kadmnah():"),
                           ('p = P("kadmnesth", "The nested declaration ` T ` (an inductive type nested through Option) passes the checks ` ADMNG ` of the nested clause of ` df-kenvg ` in the environment of Option, its block recorded, under a hypothesis naming its auxiliary block.",\n          hyps=["kadmnesth.1 |- %s" % DHYP])',
                            'p = P("kadmnah", "The declaration ` T ` nested through Array passes the checks ` ADMNGW ` of the nested clause of ` df-kenvh ` for Step 4b containers in the environment of Array and List, Array\'s block recorded among the Step 4a blocks and List\'s among the Step 4b blocks, under a hypothesis naming its auxiliary block.",\n          hyps=["kadmnah.1 |- %s" % DHYP])'),
                           ('ev = AdN2(p, "kadmnesth.1")', 'ev = AdN2(p, "kadmnah.1")'),
                           ("for i, x in enumerate(k88c.ADMNG_L):", "for i, x in enumerate(ADMNGW_L):"),
                           ("k89a.build_tree(p, tinst(k88c.ADMNG_t, m), labs)", "k89a.build_tree(p, tinst(ADMNGW_t, m), labs)")])
gen_lift, gen_kadmnah = NS["gen_lift"], NS["gen_kadmnah"]


# ------------------------------------------------------------------ kenvhnah , kenvhna , kconsna
SN2, INV, ADD_H, ADD_C = k101d.SN2, k101d.INV, k101d.ADD_H, k101d.ADD_C


def gen_kenvhna():
    p = P("kenvhnah", "The environment of List and Array extended by the declaration ` T ` nested through Array, with Array's block as the record of Step 4a blocks and List's block as the record of Step 4b blocks, is an environment of ` KEnvH ` , under a hypothesis naming its auxiliary block.",
          hyps=["kenvhnah.1 |- %s" % DHYP])
    ev = AdW(p, "kenvhnah.1")
    g1, E2 = env2(p, ev)
    assert E2 == env_written()
    m = k89b.nod(data(ev, E2))
    assert (m["E"], m["B"], m["Q"]) == (E2, REC_A, REC_L)
    H = tinst(ADD_H, m)
    labs = {tsub(k91d.PT, m): g1, "D e. _V": ev.isset("D")}
    for v, d in SN2.pre:
        k = INV[v]
        if k != "D":
            assert d is None
            labs["%s e. _V" % m[k]] = ev.isset(m[k])
    h1 = k89a.build_tree(p, H[0], labs)
    h2 = p.st("kadmnah", ["kenvhnah.1"], tstr(H[1]))
    h = p.st("pm3.2i", [h1, h2], tstr(H))
    C = tsub(ADD_C, m)
    p.st("ax-mp", [h, p.st("kenvhaddn2", [], "( %s -> %s )" % (tstr(H), C))], C)
    p.done()
    p = P("kenvhna", "The environment of List and Array extended by the declaration ` T ` nested through Array, with Array's block as the record of Step 4a blocks and List's block as the record of Step 4b blocks, is an environment of ` KEnvH ` .")
    CD = tsub(ADD_C, dict(m, D=DN))
    p.st("kenvhnah", [p.st("eqid", [], "%s = %s" % (DN, DN))], CD)
    p.done()
    EN = tsub(k86c.EXTN, dict(m, D=DN))
    assert CD == TRI(EN, REC_A, REC_L)
    p = P("kconsna", "Consistency of the environment of List and Array extended by the declaration ` T ` nested through Array: no closed term has type ` forall A : Prop , A ` .")
    a = p.st("kenvhna", [], CD)
    b = p.st("kenvhcons", [], "( %s -> -. %s e. ( KDer ` %s ) )" % (CD, FJ, EN))
    p.st("ax-mp", [a, b], "-. %s e. ( KDer ` %s )" % (FJ, EN))
    p.done()


def dry(only):
    p = P("kscratch", "scratch", hyps=["kscratch.1 |- %s" % DHYP])
    ev = AdW(p, "kscratch.1")
    m = k89b.nod(data(ev, env_written()))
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
            print("   LEAF", tsub(l, m)[:3000], flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--dry":
        dry(set(int(x) for x in sys.argv[2:]))
    else:
        gen_lift("_om")
        gen_lift(D1)
        gen_kadmnah()
        gen_kenvhna()
        open(sys.argv[1] if len(sys.argv) > 1 else "k102c.msrc", "w").write("\n".join(kh.L) + "\n")
