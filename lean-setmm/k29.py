#!/usr/bin/env python3
"""Step 4a, admissibility on a real declaration (k29): the prelude extended
by Lean's inductive type True lies in KEnvC.

` kadmtrue ` proves the admissibility clause of ` df-kenvc ` (the 28
conditions of ` kenvcadd ` 's hypothesis: freshness and distinctness of the
names, the shapes of the type former and the constructor, closedness, the
names they mention, the universe bound, the elimination criterion and the
typing of the result's index arguments) for the encoding of True at the
prelude ` KPrl ` , with names 16 (True), 17 (True.intro) and 18 (True.rec).
` kenvctrue ` : the extension is in KEnvC (by ` kenvcadd ` , ` kenvbc ` ,
` kenvbpre ` ).  The proofs evaluate the printed clause: a rewriting loop
replaces closed subterms by their values (projections of pairs, maps at
numerals, domains of maps, ordinal sums, KBd, KSp, the names of KPrl) and
decides what remains, using only set.mm and the equation lemmas of the
syntax functions.

The constructor's result head is encoded with the level list
( i e. _om |-> <. 4o , i >. ) (the declared constant applied to its own
level parameters), which the clause asks for; the encoding of Lean's
export writes a finite list there (True has no level parameters, so both
denote the same Lean term).  Writes k29.msrc."""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

import kh
from kh import P
from kpre import NUM, term_end
import ksmoke as S
import kasm
from kind import tstr
import k22a as A
import k22b as B          # (clears kh.L on import, so it comes before any generation)
import k9spec as K9

LOG = []

# ------------------------------------------------------------------ the declaration
I_T, I_INTRO, R_T = 16, 17, 18
A_T = "<. 1o , <. (/) , (/) >. >."
# bound variables y , z : ` kenvcadd ` keeps D distinct from i , x and others
ZLIST, ILIST = "( z e. _om |-> <. 4o , z >. )", "( i e. _om |-> <. 4o , i >. )"
C_T = "<. 2o , <. %s , %s >. >." % (NUM(I_T), ZLIST)
CS = "( y e. 1o |-> if ( y = (/) , <. %s , <. %s , (/) >. >. , (/) ) )" % (NUM(I_INTRO), C_T)
DC = "<. <. %s , %s >. , <. <. (/) , (/) >. , <. (/) , %s >. >. >." % (NUM(I_T), A_T, CS)
SUBST = {"D": DC, "E": "KPrl", "R": NUM(R_T)}
ADMT = kasm.tinst(A.ADM_t, SUBST)


def toks(s):
    return s.split()


def balanced_spans(tk):
    """(i, j) spans of balanced subterms starting with an opener, and ' dom X ' spans"""
    out = []
    for i, t in enumerate(tk):
        if t in ("(", "<.", "{"):
            out.append((i, term_end(tk, i)))
        elif t == "dom" and i + 1 < len(tk) and tk[i + 1] in ("(", "<.", "{"):
            out.append((i, term_end(tk, i + 1)))
    return out


SETVAR = re.compile(r"^[a-z]['\"]*$")


def free_vars(tk):
    """setvar tokens of a term not bound inside it (binders: mapping, quantifiers, class abstraction)"""
    bound = set()
    for i, t in enumerate(tk):
        if t in ("A.", "E.", "E!") and i + 1 < len(tk):
            bound.add(tk[i + 1])
        if t == "(" and i + 2 < len(tk) and SETVAR.match(tk[i + 1]) and tk[i + 2] == "e.":
            j = term_end(tk, i)
            if "|->" in tk[i:j]:
                bound.add(tk[i + 1])
        if t == "{" and i + 2 < len(tk) and SETVAR.match(tk[i + 1]) and tk[i + 2] in ("e.", "|"):
            bound.add(tk[i + 1])
    return {t for t in tk if SETVAR.match(t)} - bound


class Ad(S.Ev):
    """the evaluator of ksmoke with closed-term rewriting and a decision procedure for the clause"""

    def __init__(self, p):
        S.Ev.__init__(self, p, None, None)
        self.cache_set = {}

    # ---------------- values of closed terms
    def value(self, T):
        """(V, label of T = V) or None"""
        key = ("value", T)
        if key in self.memo:
            return self.memo[key]
        r = self._value(T)
        self.memo[key] = r
        return r

    def _value(self, T):
        tk = toks(T)
        if T == ZLIST:
            c = self.st("!cong", [], "( z = i -> <. 4o , z >. = <. 4o , i >. )")
            return ILIST, self.st("cbvmptv", [c], "%s = %s" % (ZLIST, ILIST))
        pa = S.pair(T)
        if pa is not None:
            va, la = self.norm(pa[0])
            vb, lb = self.norm(pa[1])
            return "<. %s , %s >." % (va, vb), self.c_op(pa[0], pa[1], va, vb, la, lb)
        if T == "( 1st ` KPrl )":
            df = self.st("df-kprl", [], "KPrl = %s" % K9.PRL)
            a = self.st("fveq2i", [df], "( 1st ` KPrl ) = ( 1st ` %s )" % K9.PRL)
            b = self.st("op1st", [self.setlab(K9.A[16]), self.setlab(K9.B[4])], "( 1st ` %s ) = %s" % (K9.PRL, K9.A[16]))
            return K9.A[16], self.st("eqtri", [a, b], "( 1st ` KPrl ) = %s" % K9.A[16])
        if tk[0] == "dom":
            X = " ".join(tk[1:])
            vx = self.value(X)
            Xv, lx = (X, None) if vx is None else vx
            if Xv == K9.A[16]:
                r = (K9.DN[16], self.st("kpdom16", [], "dom %s = %s" % (K9.A[16], K9.DN[16])))
            else:
                m = S.mptparts(Xv)
                if m is None:
                    return None
                v, M, B = m
                e = self.st("eqid", [], "%s = %s" % (Xv, Xv))
                r = (M, self.st("dmmpti", [e, self.isset(B)], "dom %s = %s" % (Xv, M)))
            if lx is None:
                return r
            a = self.st("dmeqi", [lx], "dom %s = dom %s" % (X, Xv))
            return r[0], self.st("eqtri", [a, r[1]], "dom %s = %s" % (X, r[0]))
        if tk[0] != "(" or term_end(tk, 0) != len(tk):
            return None
        inner = tk[1:-1]
        # ( 1st ` X ) , ( 2nd ` X ) , ( F ` A )
        if len(inner) >= 3 and inner[1] == "`" or "`" in inner:
            k = self.top_index(inner, "`")
            if k is not None:
                F, X = " ".join(inner[:k]), " ".join(inner[k + 1:])
                return self.apply_fn(T, F, X)
        k = self.top_index(inner, "+o")
        if k is not None:
            a, b = " ".join(inner[:k]), " ".join(inner[k + 1:])
            va, la = self.norm(a)
            vb, lb = self.norm(b)
            na, nb = S.numv(va), S.numv(vb)
            if na is None or nb is None:
                return None
            l1 = self.c_ov(a, "+o", b, va, vb, la, lb)
            l2 = self.addn(na, nb)
            return NUM(na + nb), self.tr(T, "( %s +o %s )" % (va, vb), NUM(na + nb), l1, l2)
        k = self.top_index(inner, "KSp")
        if k is not None:
            e, n = " ".join(inner[:k]), " ".join(inner[k + 1:])
            vn, ln = self.norm(n)
            if vn != "(/)":
                return None
            ve, le = self.norm(e)
            l1 = self.c_ov(e, "KSp", n, ve, vn, le, ln)
            l2 = self.st("ksp0", [self.isset(ve)], "( %s KSp (/) ) = %s" % (ve, ve))
            v2, l3 = self.norm(ve)
            return v2, self.tr(T, "( %s KSp (/) )" % ve, v2, l1, self.tr("( %s KSp (/) )" % ve, ve, v2, l2, l3))
        return None

    def top_index(self, tk, op):
        d = 0
        for i, t in enumerate(tk):
            if t in ("(", "<.", "{"):
                d += 1
            elif t in (")", ">.", "}"):
                d -= 1
            elif d == 0 and t == op:
                return i
        return None

    def apply_fn(self, T, F, X):
        if F in ("1st", "2nd"):
            vx, lx = self.norm(X)
            pa = S.pair(vx)
            if pa is None:
                return None
            v = pa[0] if F == "1st" else pa[1]
            l1 = self.c_fv(F, X, F, vx, None, lx)
            l2 = self.st("op1st" if F == "1st" else "op2nd", [self.isset(pa[0]), self.isset(pa[1])], "( %s ` %s ) = %s" % (F, vx, v))
            v2, l3 = self.norm(v)
            return v2, self.tr(T, "( %s ` %s )" % (F, vx), v2, l1, self.tr("( %s ` %s )" % (F, vx), v, v2, l2, l3))
        ftk = toks(F)
        if ftk[0] == "(" and ftk[1] == "KBd":
            E = " ".join(ftk[3:-1])
            ve, le = self.norm(E)
            vx, lx = self.norm(X)
            n = S.numv(vx)
            if n is None:
                return None
            l1 = self.c_fv("( KBd ` %s )" % E, X, "( KBd ` %s )" % ve, vx, self.c_fv("KBd", E, "KBd", ve, None, le), lx)
            v, l2 = self.kbd(ve, n)
            return v, self.tr(T, "( ( KBd ` %s ) ` %s )" % (ve, vx), v, l1, l2)
        vf, lf = self.norm(F)
        if S.mptparts(vf) is None:
            return None
        vx, lx = self.norm(X)
        n = S.numv(vx)
        if n is None:
            return None
        l1 = self.c_fv(F, X, vf, vx, lf, lx)
        v, l2 = self.fvmpt(vf, n)
        return v, self.tr(T, "( %s ` %s )" % (vf, vx), v, l1, l2)

    def norm(self, T):
        r = self.value(T)
        return (T, None) if r is None else r

    def setlab(self, s):
        return K9.set_lab(self.p, s, self.cache_set)

    # ---------------- rewriting a statement
    def rewrite(self, st):
        """(st', label of ( st <-> st' ) or None): replace outermost evaluable closed subterms"""
        tk = toks(st)
        spans = balanced_spans(tk)
        spans.sort(key=lambda ij: (ij[0], -ij[1]))
        cur, lab = st, None
        done_until = -1
        for (i, j) in spans:
            if i < done_until:
                continue
            sub = tk[i:j]
            if free_vars(sub):
                continue
            T = " ".join(sub)
            r = self.value(T)
            if r is None or r[0] == T:
                continue
            V, l = r
            done_until = j
            if l is None:
                continue
            nxt = cur.replace(T, V)
            if nxt == cur:
                continue
            c = self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (T, V, cur, nxt))
            b = self.st("ax-mp", [l, c], "( %s <-> %s )" % (cur, nxt))
            lab = b if lab is None else self.st("bitri", [lab, b], "( %s <-> %s )" % (st, nxt))
            cur = nxt
        return cur, lab

    # ---------------- deciding the clause
    def prove(self, st):
        """label of the closed statement st"""
        key = ("prove", st)
        if key in self.memo:
            return self.memo[key]
        r = self._prove(st)
        self.memo[key] = r
        return r

    def _prove(self, st):
        tk = toks(st)
        # connectives first, so that each part is rewritten on its own
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            body = tk[1:-1]
            for conn in ("/\\", "->", "\\/"):
                parts = S.split0(body, conn)
                if len(parts) < 2:
                    continue
                ps = [" ".join(q) for q in parts]
                if conn == "/\\":
                    labs = [self.prove(q) for q in ps]
                    return self.st("pm3.2i" if len(ps) == 2 else "3pm3.2i", labs, st)
                a, b = ps
                if conn == "->":
                    try:
                        return self.st("pm2.21i", [self.refute(a)], st)
                    except (ValueError, AssertionError):
                        return self.st("a1i", [self.prove(b)], st)
                try:
                    return self.st("orci", [self.prove(a)], st)
                except (ValueError, AssertionError):
                    return self.st("olci", [self.prove(b)], st)
        if tk[0] == "-.":
            return self.refute(" ".join(tk[1:]))
        # A. x e. M ph : the domain first
        if tk[0] == "A." and tk[2] == "e.":
            x = tk[1]
            if tk[3] in ("(", "<.", "{"):
                j = term_end(tk, 3)
            elif tk[3] == "dom":
                j = term_end(tk, 4)
            else:
                j = 4
            M, ph = " ".join(tk[3:j]), " ".join(tk[j:])
            r = self.value(M)
            if r is not None and r[1] is not None:
                Mv, lm = r
                st2 = "A. %s e. %s %s" % (x, Mv, ph)
                e = self.st("raleqi", [lm], "( %s <-> %s )" % (st, st2))
                return self.st("mpbir", [self.prove(st2), e], st)
            if M == "(/)":
                return self.st("ral0", [], st)
            if S.numv(M) == 1:
                a = self.st("raleqi", [self.st("df1o2", [], "1o = { (/) }")], "( %s <-> A. %s e. { (/) } %s )" % (st, x, ph))
                ph0 = " ".join("(/)" if t == x else t for t in toks(ph))
                c = self.st("!cong", [], "( %s = (/) -> ( %s <-> %s ) )" % (x, ph, ph0))
                b = self.st("ralsn", [self.isset("(/)"), c], "( A. %s e. { (/) } %s <-> %s )" % (x, ph, ph0))
                e = self.st("bitri", [a, b], "( %s <-> %s )" % (st, ph0))
                return self.st("mpbir", [self.prove(ph0), e], st)
            raise ValueError("quantifier over " + M)
        st2, bl = self.rewrite(st)
        if bl is not None:
            return self.st("mpbir", [self.prove(st2), bl], st)
        # A = A
        ps = S.split0(tk, "=")
        if len(ps) == 2 and ps[0] == ps[1]:
            return self.st("eqid", [], st)
        ps = S.split0(tk, "e.")
        if len(ps) == 2:
            a, b = " ".join(ps[0]), " ".join(ps[1])
            if b == "KEx":
                return self.kex(a)
            if b == "_om" and S.numv(a) is not None:
                return self.nn(S.numv(a))
            if b == "_V":
                return self.isset(a)
            if b == "( KLv ` _om )":
                return self.lvmem(a)
        m = re.match(r"^\( \( KCl ` (.*) \) ` \(/\) \) = 1o$", st)
        if m:
            e = m.group(1)
            t, _ = S.parts(e)
            lem = {1: "kclsv", 2: "kclcv"}[t]
            x = self.st(lem, self.comp_hyps(e), "( (/) e. _om -> %s )" % st)
            return self.st("ax-mp", [self.nn(0), x], st)
        raise ValueError("cannot decide: " + st[:300])

    def refute(self, st):
        """label of -. st"""
        key = ("refute", st)
        if key in self.memo:
            return self.memo[key]
        r = self._refute(st)
        self.memo[key] = r
        return r

    def _refute(self, st):
        tk = toks(st)
        if tk[0] == "-.":
            return self.st("notnoti", [self.prove(" ".join(tk[1:]))], "-. %s" % st)
        st2, bl = self.rewrite(st)
        if bl is not None:
            return self.st("mtbir", [self.refute(st2), bl], "-. %s" % st)
        ps = S.split0(tk, "=")
        if len(ps) == 2:
            a, b = S.numv(" ".join(ps[0])), S.numv(" ".join(ps[1]))
            if a is not None and b is not None and a != b:
                return self.neq(a, b)
        ps = S.split0(tk, "e.")
        if len(ps) == 2 and " ".join(ps[1]) == K9.DN[16] and S.numv(" ".join(ps[0])) is not None:
            return self.notin_dn(S.numv(" ".join(ps[0])), 16)
        raise ValueError("cannot refute: " + st[:300])

    def notin_dn(self, a, k):
        """-. NUM(a) e. DN[k] for a >= k"""
        A_ = NUM(a)
        if k == 0:
            return self.st("noel", [], "-. %s e. (/)" % A_)
        X = K9.DN[k - 1]
        n1 = self.notin_dn(a, k - 1)
        e = self.st("elsn", [self.isset(A_)], "( %s e. { %s } <-> %s = %s )" % (A_, NUM(k - 1), A_, NUM(k - 1)))
        n2 = self.st("mtbir", [self.neq(a, k - 1), e], "-. %s e. { %s }" % (A_, NUM(k - 1)))
        u = self.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. { %s } ) )" % (A_, K9.DN[k], A_, X, A_, NUM(k - 1)))
        no = self.st("pm3.2ni", [n1, n2], "-. ( %s e. %s \\/ %s e. { %s } )" % (A_, X, A_, NUM(k - 1)))
        return self.st("mtbir", [no, u], "-. %s e. %s" % (A_, K9.DN[k]))


def gen_kadmtrue():
    p = P("kadmtrue", "The inductive type True (names 16, 17 and its recursor 18) passes the admissibility clause of ` df-kenvc ` at the prelude.")
    ev = Ad(p)
    labs = {}
    for leaf in kasm.leaves(ADMT):
        labs[leaf] = ev.prove(leaf)

    def build(t):
        if isinstance(t, str):
            return labs[t]
        ls = [build(x) for x in t]
        return p.st("pm3.2i" if len(t) == 2 else "3pm3.2i", ls, tstr(t))
    build(ADMT)
    p.done()


def gen_kenvctrue():
    p = P("kenvctrue", "The prelude extended by the inductive type True (type former 16, constructor 17, recursor 18) is an environment of ` KEnvC ` .")
    ev = Ad(p)
    m = dict(SUBST, L="(/)", M="1o")
    H = kasm.tinst(B.KADD_H, m)
    EXT = kasm.tsub(A.EXT, m)
    pre = p.st("kenvbpre", [], "KPrl e. KEnvB")
    bc = p.st("kenvbc", [], "KEnvB C_ KEnvC")
    ec = p.st("sselii", [bc, pre], "KPrl e. KEnvC")
    adm = p.st("kadmtrue", [], tstr(ADMT))
    lm = p.st("pm3.2i", [ev.nn(0), ev.nn(1)], "( (/) e. _om /\\ 1o e. _om )")
    h = p.st("3pm3.2i", [ec, adm, lm], tstr(H))
    k = p.st("kenvcadd", [], "( %s -> %s e. KEnvC )" % (tstr(H), EXT))
    p.st("ax-mp", [h, k], "%s e. KEnvC" % EXT)
    p.done()
    p = P("kconstrue", "Consistency of the prelude extended by the inductive type True: no closed term has type ` forall A : Prop , A ` .")
    FJ = "<. 1o , <. <. (/) , (/) >. , <. x , <. x , <. 5o , <. <. 1o , <. (/) , (/) >. >. , <. (/) , (/) >. >. >. >. >. >. >."
    a = p.st("kenvctrue", [], "%s e. KEnvC" % EXT)
    b = p.st("kenvccons", [], "( %s e. KEnvC -> -. %s e. ( KDer ` %s ) )" % (EXT, FJ, EXT))
    p.st("ax-mp", [a, b], "-. %s e. ( KDer ` %s )" % (FJ, EXT))
    p.done()


if __name__ == "__main__":
    out = sys.argv[1] if len(sys.argv) > 1 else "k29.msrc"
    gen_kadmtrue()
    gen_kenvctrue()
    open(out, "w").write("\n".join(kh.L) + "\n")
