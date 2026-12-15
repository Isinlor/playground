"""Step 5 smoke tests: a proof-producing evaluator of the recursor templates
(k12tpl.py, k23tpl.py) on concrete declarations.

For a declaration D (a closed term built from numerals, pairs, if-chains
and maps over finite ordinals) the evaluator proves, in Metamath, that the
printed definition (df-krt, df-krh, ...) applied to D equals a closed
normal form X.  The proof uses only the equation lemmas of the building
blocks (KBd, KRc, KRs, KPl, KBa, KSb, KLift, KInsL, KInL) and set.mm.  The
normal form is then read back in Python (read_expr) and compared with the
declaration's recursor in Lean's export: this checks the Metamath
definitions themselves, as printed, rather than their Python
interpretation.

Evaluation runs under a hypothesis  |- D = DC  with D a class variable, so
each step mentions the single token D instead of the declaration; the
closed theorem follows by instantiating D with DC.

Normal forms: numerals (/), 1o, ..., 9o, suc ... 9o; expressions as in
kpre.enc; levels as in kpre.enc_l; level lists as
( v e. _om |-> if ( v = (/) , L0 , if ( v = 1o , L1 , ... <. (/) , (/) >. ) ) )
or the parameter lists ( i e. _om |-> <. 4o , i >. ) and
( i e. _om |-> <. 4o , suc i >. )."""
from kpre import NUM, NUMS, term_end, knn_name, kne0_name, kuni_name
import k12tpl as KT

OPEN = ("(", "{", "<.")
CLOSE = (")", "}", ">.")
TAGL = "bscalf"           # lemma suffixes by expression tag 0..5
LVO = "( KLv ` _om )"
OMMO = "( ( KLv ` _om ) ^m _om )"
LWO = "( LW ^m _om )"


# ------------------------------------------------------------------ term syntax
def numv(s):
    if s in NUMS:
        return NUMS.index(s)
    t = s.split()
    if len(t) > 1 and t[-1] == "9o" and all(x == "suc" for x in t[:-1]):
        return 9 + len(t) - 1
    return None


def split0(tk, sep):
    out, cur, d = [], [], 0
    for t in tk:
        if t in OPEN:
            d += 1
        elif t in CLOSE:
            d -= 1
        if d == 0 and t == sep:
            out.append(cur)
            cur = []
        else:
            cur.append(t)
    out.append(cur)
    return out


def pair(s):
    tk = s.split()
    if not tk or tk[0] != "<.":
        return None
    e = term_end(tk, 1)
    assert tk[e] == "," and tk[-1] == ">." and term_end(tk, 0) == len(tk), s
    return " ".join(tk[1:e]), " ".join(tk[e + 1:-1])


def ifparts(s):
    tk = s.split()
    if len(tk) < 2 or tk[0] != "if":
        return None
    assert tk[1] == "(" and tk[-1] == ")" and term_end(tk, 0) == len(tk), s
    ps = split0(tk[2:-1], ",")
    assert len(ps) == 3, s
    return tuple(" ".join(x) for x in ps)


def mptparts(s):
    tk = s.split()
    if len(tk) < 4 or tk[0] != "(" or tk[2] != "e.":
        return None
    e = term_end(tk, 3)
    if tk[e] != "|->":
        return None
    assert term_end(tk, 0) == len(tk), s
    return tk[1], " ".join(tk[3:e]), " ".join(tk[e + 1:-1])


def tag(e):
    pa = pair(e)
    assert pa is not None, e
    t = numv(pa[0])
    assert t is not None and 0 <= t <= 5, e
    return t


def parts(e):
    """components of an expression: tag 0/1 -> (A,), else (A, B)"""
    t = tag(e)
    rest = pair(e)[1]
    if t <= 1:
        return t, (rest,)
    return t, pair(rest)


def US(shift):
    return "( i e. _om |-> <. 4o , %si >. )" % ("suc " if shift else "")


# ------------------------------------------------------------------ template printing with substitution
def pr(n, env):
    """KT node printed with template variables replaced by env[name]"""
    if isinstance(n, KT.V):
        return env.get(n.n, n.n)
    if isinstance(n, KT.K):
        return n.s
    if isinstance(n, KT.LNode):
        return "<. (/) , (/) >." if n.t == "z" else "<. 4o , %s >." % pr(n.x, env)
    if isinstance(n, KT.Node):
        ps = [pr(x, env) for x in n.parts]
        if len(ps) == 1:
            return "<. %s , %s >." % (KT.Node.TAG[n.t], ps[0])
        return "<. %s , <. %s , %s >. >." % (KT.Node.TAG[n.t], ps[0], ps[1])
    k = n.kind
    if k == "mpt_om":
        v, body = n.args
        e2 = dict(env)
        e2.pop(v, None)
        return "( %s e. _om |-> %s )" % (v, pr(body, e2))
    if k == "seqom":
        kv, yv, step, init, m = n.args
        e2 = dict(env)
        e2.pop(kv, None)
        e2.pop(yv, None)
        return "( seqom ( ( %s e. _om , %s e. _V |-> %s ) , %s ) ` %s )" % (kv, yv, pr(step, e2), pr(init, env), pr(m, env))
    a = [pr(x, env) for x in n.args]
    if k == "npi":
        return "|^| { n e. _om | -. ( 1st ` ( ( KBd ` %s ) ` n ) ) = 5o }" % a[0]
    if k == "pidom":
        return "( 1st ` ( 2nd ` %s ) )" % a[0]
    if k == "ifnm":
        return "if ( ( ( KNm ` %s ) ` ( _om \\ { %s } ) ) = 1o , %s , %s )" % tuple(a)
    if k in ("1st", "2nd"):
        return "( %s ` %s )" % (k, a[0])
    if k == "dom":
        return "dom %s" % a[0]
    if k == "fv":
        return "( %s ` %s )" % (a[0], a[1])
    if k == "pair":
        return "<. %s , %s >." % (a[0], a[1])
    if k == "suc":
        return "suc %s" % a[0]
    if k == "add":
        return "( %s +o %s )" % (a[0], a[1])
    if k == "ifz":
        return "if ( %s = (/) , %s , %s )" % tuple(a)
    if k in ("KBd", "KPl"):
        return "( ( %s ` %s ) ` %s )" % (k, a[0], a[1])
    if k in ("KRc", "KRs", "KLift"):
        return "( ( %s ` %s ) ` <. %s , %s >. )" % (k, a[0], a[1], a[2])
    if k == "KInsL":
        return "( ( KInsL ` %s ) ` %s )" % (a[0], a[1])
    if k == "KBa":
        return "( ( KBa ` <. %s , %s >. ) ` %s )" % (a[0], a[2], a[1])
    if k == "KSb":
        return "( KSb ` <. %s , %s >. )" % (a[0], a[1])
    raise ValueError(k)


# ------------------------------------------------------------------ the evaluator
class Ev:
    def __init__(self, p, Dval, hyp, Dvar="D"):
        self.p = p
        self.Dval = Dval
        self.hyp = hyp
        self.Dvar = Dvar
        self.memo = {}
        self.lab = {}

    def st(self, rule, refs, stmt):
        key = (rule, tuple(refs), stmt)
        if key not in self.lab:
            self.lab[key] = self.p.st(rule, list(refs), stmt)
        return self.lab[key]

    def tr(self, x, y, z, l1, l2):
        """x = y by l1, y = z by l2 (None: syntactic identity)"""
        if l1 is None:
            return l2
        if l2 is None:
            return l1
        return self.st("eqtri", [l1, l2], "%s = %s" % (x, z))

    def refl(self, x, l):
        return l if l is not None else self.st("eqid", [], "%s = %s" % (x, x))

    # ---------------- congruences (closed)
    def c_fv(self, F, x, F2, x2, lF, lx):
        s = "( %s ` %s ) = ( %s ` %s )" % (F, x, F2, x2)
        if lF is None and lx is None:
            return None
        if lF is None:
            return self.st("fveq2i", [lx], s)
        if lx is None:
            return self.st("fveq1i", [lF], s)
        return self.st("fveq12i", [lF, lx], s)

    def c_op(self, A, B, A2, B2, lA, lB):
        s = "<. %s , %s >. = <. %s , %s >." % (A, B, A2, B2)
        if lA is None and lB is None:
            return None
        if lA is None:
            return self.st("opeq2i", [lB], s)
        if lB is None:
            return self.st("opeq1i", [lA], s)
        return self.st("opeq12i", [lA, lB], s)

    def c_ov(self, A, op, B, A2, B2, lA, lB):
        s = "( %s %s %s ) = ( %s %s %s )" % (A, op, B, A2, op, B2)
        if lA is None and lB is None:
            return None
        if lA is None:
            return self.st("oveq2i", [lB], s)
        if lB is None:
            return self.st("oveq1i", [lA], s)
        return self.st("oveq12i", [lA, lB], s)

    def c_suc(self, A, A2, l):
        if l is None:
            return None
        a = self.st("suceq", [], "( %s = %s -> suc %s = suc %s )" % (A, A2, A, A2))
        return self.st("ax-mp", [l, a], "suc %s = suc %s" % (A, A2))

    # ---------------- sethood
    def isset(self, s):
        if s in self.memo.get("isset", {}):
            return self.memo["isset"][s]
        lab = self._isset(s)
        self.memo.setdefault("isset", {})[s] = lab
        return lab

    def _isset(self, s):
        tk = s.split()
        if tk[0] == "<.":
            return self.st("opex", [], "%s e. _V" % s)
        if s == "(/)":
            return self.st("0ex", [], "(/) e. _V")
        k = numv(s)
        if k is not None:
            return self.st("elexi", [self.nn(k)], "%s e. _V" % s)
        m = mptparts(s)
        if m is not None:
            return self.st("mptex", [self.isset(m[1])], "%s e. _V" % s)
        if s == "_om":
            return self.st("omex", [], "_om e. _V")
        ip = ifparts(s)
        if ip is not None:
            return self.st("ifex", [self.isset(ip[1]), self.isset(ip[2])], "%s e. _V" % s)
        if tk[0] == "(" and term_end(tk, 0) == len(tk) and "`" in tk:
            ps = split0(tk[1:-1], "`")
            if len(ps) == 2:
                return self.st("fvex", [], "%s e. _V" % s)
        if tk[0] == "(" and term_end(tk, 0) == len(tk) and len(tk) > 2:
            a = term_end(tk, 1)
            if a + 1 < len(tk) - 1 and term_end(tk, a + 1) == len(tk) - 1:
                return self.st("ovex", [], "%s e. _V" % s)
        if len(tk) == 1:
            return self.st("vex", [], "%s e. _V" % s)
        raise ValueError("isset: " + s)

    # ---------------- numerals
    def nn(self, k):
        if k == 0:
            return self.st("peano1", [], "(/) e. _om")
        if k <= 15:
            return self.st(knn_name(k), [], "%s e. _om" % NUM(k))
        a = self.nn(k - 1)
        b = self.st("peano2", [], "( %s e. _om -> %s e. _om )" % (NUM(k - 1), NUM(k)))
        return self.st("ax-mp", [a, b], "%s e. _om" % NUM(k))

    def unf(self, k):
        """NUM(k) = suc NUM(k-1)"""
        assert k >= 1
        if k >= 10:
            return None
        return self.st("df-%so" % NUMS[k][0], [], "%s = suc %s" % (NUM(k), NUM(k - 1)))

    def fold(self, k):
        """suc NUM(k-1) = NUM(k)"""
        u = self.unf(k)
        if u is None:
            return None
        return self.st("eqcomi", [u], "suc %s = %s" % (NUM(k - 1), NUM(k)))

    def lt(self, a, b):
        """NUM(a) e. NUM(b), a < b"""
        assert a < b
        A = NUM(a)
        x = self.st("sucid", [self.isset(A)], "%s e. suc %s" % (A, A))
        f = self.fold(a + 1)
        if f is not None:
            x = self.st("eleqtri", [x, f], "%s e. %s" % (A, NUM(a + 1)))
        for c in range(a + 1, b):
            y = self.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (A, NUM(c), A, NUM(c)))
            x = self.st("ax-mp", [x, y], "%s e. suc %s" % (A, NUM(c)))
            f = self.fold(c + 1)
            if f is not None:
                x = self.st("eleqtri", [x, f], "%s e. %s" % (A, NUM(c + 1)))
        return x

    def nlt(self, a, b):
        """-. NUM(a) e. NUM(b), a >= b"""
        if a == b:
            return self.st("elirr", [], "-. %s e. %s" % (NUM(a), NUM(a)))
        x = self.lt(b, a)
        y = self.st("elnotel", [], "( %s e. %s -> -. %s e. %s )" % (NUM(b), NUM(a), NUM(a), NUM(b)))
        return self.st("ax-mp", [x, y], "-. %s e. %s" % (NUM(a), NUM(b)))

    def neq(self, a, b):
        """-. NUM(a) = NUM(b), a != b"""
        assert a != b
        A, B = NUM(a), NUM(b)
        if min(a, b) == 0 and max(a, b) <= 15:
            ne = self.st(kne0_name(max(a, b)), [], "%s =/= (/)" % NUM(max(a, b)))
            if a == 0:
                ne = self.st("necomi", [ne], "(/) =/= %s" % B)
            return self.st("neii", [ne], "-. %s = %s" % (A, B))
        if a < b:
            ne = self.st("elneq", [], "( %s e. %s -> %s =/= %s )" % (A, B, A, B))
            ne = self.st("ax-mp", [self.lt(a, b), ne], "%s =/= %s" % (A, B))
        else:
            ne = self.st("elneq", [], "( %s e. %s -> %s =/= %s )" % (B, A, B, A))
            ne = self.st("ax-mp", [self.lt(b, a), ne], "%s =/= %s" % (B, A))
            ne = self.st("necomi", [ne], "%s =/= %s" % (A, B))
        return self.st("neii", [ne], "-. %s = %s" % (A, B))

    def sucn(self, s):
        """for s = suc NUM(k): (NUM(k+1), label suc NUM(k) = NUM(k+1))"""
        tk = s.split()
        assert tk[0] == "suc", s
        k = numv(" ".join(tk[1:]))
        assert k is not None, s
        return NUM(k + 1), self.fold(k + 1)

    def addn(self, a, b):
        """( NUM(a) +o NUM(b) ) = NUM(a+b)"""
        A, B = NUM(a), NUM(b)
        t = "( %s +o %s )" % (A, B)
        if b == 0:
            x = self.st("nna0", [], "( %s e. _om -> %s = %s )" % (A, t, A))
            return self.st("ax-mp", [self.nn(a), x], "%s = %s" % (t, A))
        Bp = NUM(b - 1)
        l1 = self.c_ov(A, "+o", B, A, "suc %s" % Bp, None, self.unf(b))
        x = self.st("nnasuc", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o suc %s ) = suc ( %s +o %s ) )" % (A, Bp, A, Bp, A, Bp))
        l2 = self.st("mp2an", [self.nn(a), self.nn(b - 1), x], "( %s +o suc %s ) = suc ( %s +o %s )" % (A, Bp, A, Bp))
        inner = "( %s +o %s )" % (A, Bp)
        l3 = self.c_suc(inner, NUM(a + b - 1), self.addn(a, b - 1))
        l4 = self.fold(a + b)
        cur = self.tr(t, "( %s +o suc %s )" % (A, Bp), "suc ( %s +o %s )" % (A, Bp), l1, l2)
        cur = self.tr(t, "suc ( %s +o %s )" % (A, Bp), "suc %s" % NUM(a + b - 1), cur, l3)
        return self.tr(t, "suc %s" % NUM(a + b - 1), NUM(a + b), cur, l4)

    # ---------------- conditions
    def decide(self, ph):
        """(truth, label of ph or of -. ph) for ph = ( A = B ) or ( A e. B ) on numerals"""
        tk = ph.split()
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            cj = split0(tk[1:-1], "/\\")
            if len(cj) == 2:
                a, b = " ".join(cj[0]), " ".join(cj[1])
                ta, la = self.decide(a)
                if not ta:
                    return False, self.st("intnanr", [la], "-. %s" % ph)
                tb, lb = self.decide(b)
                if not tb:
                    return False, self.st("intnan", [lb], "-. %s" % ph)
                return True, self.st("pm3.2i", [la, lb], ph)
        ps = split0(tk, "e.")
        if len(ps) == 2 and ps[1][:3] == ["(", "_om", "\\"]:
            A, Bs = " ".join(ps[0]), " ".join(ps[1])
            a = numv(A)
            b = numv(" ".join(ps[1][4:-2]))
            assert ps[1][3] == "{" and ps[1][-2:] == ["}", ")"] and a is not None and b is not None, ph
            SN = "{ %s }" % NUM(b)
            if a == b:
                x = self.st("snid", [self.isset(A)], "%s e. %s" % (A, SN))
                y = self.st("eldifn", [], "( %s -> -. %s e. %s )" % (ph, A, SN))
                return False, self.st("mt2", [x, y], "-. %s" % ph)
            x = self.st("elsn", [self.isset(A)], "( %s e. %s <-> %s = %s )" % (A, SN, A, NUM(b)))
            x = self.st("mtbir", [self.neq(a, b), x], "-. %s e. %s" % (A, SN))
            y = self.st("pm3.2i", [self.nn(a), x], "( %s e. _om /\\ -. %s e. %s )" % (A, A, SN))
            z = self.st("eldif", [], "( %s <-> ( %s e. _om /\\ -. %s e. %s ) )" % (ph, A, A, SN))
            return True, self.st("mpbir", [y, z], ph)
        for rel in ("=", "e."):
            ps = split0(tk, rel)
            if len(ps) == 2:
                a, b = numv(" ".join(ps[0])), numv(" ".join(ps[1]))
                assert a is not None and b is not None, ph
                if rel == "=":
                    if a == b:
                        return True, self.st("eqid", [], ph)
                    return False, self.neq(a, b)
                if a < b:
                    return True, self.lt(a, b)
                return False, self.nlt(a, b)
        raise ValueError(ph)

    def ifsel(self, s):
        """if-chain with decidable conditions: (value, label s = value)"""
        ip = ifparts(s)
        if ip is None:
            return s, None
        ph, A, B = ip
        ok, l = self.decide(ph)
        if ok:
            x = self.st("iftrue", [], "( %s -> %s = %s )" % (ph, s, A))
            return A, self.st("ax-mp", [l, x], "%s = %s" % (s, A))
        x = self.st("iffalse", [], "( -. %s -> %s = %s )" % (ph, s, B))
        l1 = self.st("ax-mp", [l, x], "%s = %s" % (s, B))
        v, l2 = self.ifsel(B)
        return v, self.tr(s, B, v, l1, l2)

    # ---------------- maps applied to numerals
    def fvmpt(self, F, a):
        """( F ` NUM(a) ) for a map F = ( v e. M |-> B ): (value, label)"""
        m = mptparts(F)
        assert m is not None, F
        v, M, B = m
        A = NUM(a)
        C = " ".join(sum(([*A.split()] if t == v else [t] for t in B.split()), []))
        h = self.st("!cong", [], "( %s = %s -> %s = %s )" % (v, A, B, C))
        e = self.st("eqid", [], "%s = %s" % (F, F))
        x = self.st("fvmpt", [h, e, self.isset(C)], "( %s e. %s -> ( %s ` %s ) = %s )" % (A, M, F, A, C))
        if M == "_om":
            mem = self.nn(a)
        else:
            mem = self.lt(a, numv(M))
        l1 = self.st("ax-mp", [mem, x], "( %s ` %s ) = %s" % (F, A, C))
        v2, l2 = self.normv(C)
        return v2, self.tr("( %s ` %s )" % (F, A), C, v2, l1, l2)

    def normv(self, C):
        """normalize a closed value: if-chains on numerals, suc of numerals, inside pairs"""
        if ifparts(C) is not None:
            v, l1 = self.ifsel(C)
            v2, l2 = self.normv(v)
            return v2, self.tr(C, v, v2, l1, l2)
        tk = C.split()
        if tk[0] == "suc":
            inner = " ".join(tk[1:])
            vi, li = self.normv(inner)
            k = numv(vi)
            assert k is not None, C
            l1 = self.c_suc(inner, vi, li)
            v2, l2 = self.sucn("suc " + vi)
            return v2, self.tr(C, "suc " + vi, v2, l1, l2)
        pa = pair(C)
        if pa is not None:
            a, la = self.normv(pa[0])
            b, lb = self.normv(pa[1])
            v = "<. %s , %s >." % (a, b)
            return v, self.c_op(pa[0], pa[1], a, b, la, lb)
        return C, None

    # ---------------- membership: levels, level lists, expressions
    def omp(self):
        return self.st("pwid", [self.st("omex", [], "_om e. _V")], "_om e. ~P _om")

    def lvmem(self, l):
        """l e. ( KLv ` _om ) for a level value l"""
        t, ps = parts_l(l)
        if t == 0:
            x = self.st("kulvz", [], "( _om e. ~P _om -> %s e. %s )" % (l, LVO))
            return self.st("ax-mp", [self.omp(), x], "%s e. %s" % (l, LVO))
        if t == 1:
            x = self.st("kulvs", [], "( ( _om e. ~P _om /\\ %s e. %s ) -> %s e. %s )" % (ps[0], LVO, l, LVO))
            return self.st("mp2an", [self.omp(), self.lvmem(ps[0]), x], "%s e. %s" % (l, LVO))
        if t in (2, 3):
            A, B = ps
            c2 = "<. 2o , <. %s , %s >. >." % (A, B)
            c3 = "<. 3o , <. %s , %s >. >." % (A, B)
            x = self.st("kulvmi", [], "( ( _om e. ~P _om /\\ %s e. %s /\\ %s e. %s ) -> ( %s e. %s /\\ %s e. %s ) )" % (A, LVO, B, LVO, c2, LVO, c3, LVO))
            y = self.st("mp3an", [self.omp(), self.lvmem(A), self.lvmem(B), x], "( %s e. %s /\\ %s e. %s )" % (c2, LVO, c3, LVO))
            return self.st("simpli" if t == 2 else "simpri", [y], "%s e. %s" % (l, LVO))
        k = numv(ps[0])
        x = self.st("kulvp", [], "( ( _om e. ~P _om /\\ %s e. _om ) -> %s e. %s )" % (ps[0], l, LVO))
        return self.st("mp2an", [self.omp(), self.nn(k), x], "%s e. %s" % (l, LVO))

    def uklv(self, U):
        """U e. ( ( KLv ` _om ) ^m _om ) for a level list U"""
        key = ("uklv", U)
        if key in self.memo:
            return self.memo[key]
        if U == US(0):
            r = self.st("kidlv", [], "%s e. %s" % (U, OMMO))
        else:
            v, M, B = mptparts(U)
            assert M == "_om", U
            H = "%s e. _om" % v
            if U == US(1):
                a = self.st("peano2", [], "( %s -> suc %s e. _om )" % (H, v))
                b = self.st("kulvp", [], "( ( _om e. ~P _om /\\ suc %s e. _om ) -> %s e. %s )" % (v, B, LVO))
                c = self.st("mpan", [self.omp(), b], "( suc %s e. _om -> %s e. %s )" % (v, B, LVO))
                bm = self.st("syl", [a, c], "( %s -> %s e. %s )" % (H, B, LVO))
            else:
                cur = self.lvmem_chain(B)
                bm = self.st("a1i", [cur], "( %s -> %s e. %s )" % (H, B, LVO))
            e = self.st("eqid", [], "%s = %s" % (U, U))
            f = self.st("fmpti", [e, bm], "%s : _om --> %s" % (U, LVO))
            d1 = self.st("fvex", [], "%s e. _V" % LVO)
            d2 = self.st("omex", [], "_om e. _V")
            d = self.st("elmap", [d1, d2], "( %s e. %s <-> %s : _om --> %s )" % (U, OMMO, U, LVO))
            r = self.st("mpbir", [f, d], "%s e. %s" % (U, OMMO))
        self.memo[key] = r
        return r

    def lvmem_chain(self, B):
        ip = ifparts(B)
        if ip is None:
            return self.lvmem(B)
        ph, A, R = ip
        return self.st("ifcli", [self.lvmem(A), self.lvmem_chain(R)], "%s e. %s" % (B, LVO))

    def ulw(self, U):
        key = ("ulw", U)
        if key not in self.memo:
            a = self.st("kulvmap", [], "%s C_ %s" % (OMMO, LWO))
            b = self.st("sseli", [a], "( %s e. %s -> %s e. %s )" % (U, OMMO, U, LWO))
            self.memo[key] = self.st("ax-mp", [self.uklv(U), b], "%s e. %s" % (U, LWO))
        return self.memo[key]

    def kex(self, X):
        key = ("kex", X)
        if key in self.memo:
            return self.memo[key]
        t, ps = parts(X)
        if t == 0:
            x = self.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (ps[0], X))
            r = self.st("ax-mp", [self.nn(numv(ps[0])), x], "%s e. KEx" % X)
        elif t == 1:
            x = self.st("kexso", [], "( %s e. %s -> %s e. KEx )" % (ps[0], LVO, X))
            r = self.st("ax-mp", [self.lvmem(ps[0]), x], "%s e. KEx" % X)
        elif t == 2:
            C, U = ps
            x = self.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (C, U, OMMO, X))
            r = self.st("mp2an", [self.nn(numv(C)), self.uklv(U), x], "%s e. KEx" % X)
        else:
            A, B = ps
            cs = ["<. %so , <. %s , %s >. >." % (q, A, B) for q in (3, 4, 5)]
            x = self.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> ( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx ) )" % (A, B, cs[0], cs[1], cs[2]))
            y = self.st("mp2an", [self.kex(A), self.kex(B), x], "( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx )" % tuple(cs))
            r = self.st(("simp1i", "simp2i", "simp3i")[t - 3], [y], "%s e. KEx" % X)
        self.memo[key] = r
        return r

    def lw(self, X):
        key = ("lw", X)
        if key not in self.memo:
            a = self.st("kexss", [], "KEx C_ LW")
            b = self.st("sseli", [a], "( %s e. KEx -> %s e. LW )" % (X, X))
            self.memo[key] = self.st("ax-mp", [self.kex(X), b], "%s e. LW" % X)
        return self.memo[key]

    def comp_hyps(self, e):
        t, ps = parts(e)
        return [self.isset(x) for x in ps]

    # ---------------- building blocks on values
    def iftrue0(self, s, A, ph="(/) = (/)"):
        x = self.st("iftrue", [], "( %s -> %s = %s )" % (ph, s, A))
        return self.st("ax-mp", [self.st("eqid", [], ph), x], "%s = %s" % (s, A))

    def kbd(self, e, n):
        """( ( KBd ` e ) ` NUM(n) )"""
        key = ("kbd", e, n)
        if key in self.memo:
            return self.memo[key]
        T = "( ( KBd ` %s ) ` %s )" % (e, NUM(n))
        t, ps = parts(e)
        if n == 0:
            R = "( ( KBd ` %s ) ` U. (/) )" % ps[1] if t == 5 else "(/)"
            ifs = "if ( (/) = (/) , %s , %s )" % (e, R)
            x = self.st("kbd%sv" % TAGL[t], self.comp_hyps(e), "( (/) e. _om -> %s = %s )" % (T, ifs))
            a = self.st("ax-mp", [self.nn(0), x], "%s = %s" % (T, ifs))
            r = (e, self.tr(T, ifs, e, a, self.iftrue0(ifs, e)))
        else:
            assert t == 5, e
            Np = NUM(n - 1)
            T1 = "( ( KBd ` %s ) ` suc %s )" % (e, Np)
            l1 = self.c_fv("( KBd ` %s )" % e, NUM(n), "( KBd ` %s )" % e, "suc %s" % Np, None, self.unf(n))
            x = self.st("kbdsuc", self.comp_hyps(e), "( %s e. _om -> %s = ( ( KBd ` %s ) ` %s ) )" % (Np, T1, ps[1], Np))
            l2 = self.st("ax-mp", [self.nn(n - 1), x], "%s = ( ( KBd ` %s ) ` %s )" % (T1, ps[1], Np))
            v, l3 = self.kbd(ps[1], n - 1)
            cur = self.tr(T, T1, "( ( KBd ` %s ) ` %s )" % (ps[1], Np), l1, l2)
            r = (v, self.tr(T, "( ( KBd ` %s ) ` %s )" % (ps[1], Np), v, cur, l3))
        self.memo[key] = r
        return r

    def kpl(self, e, n):
        key = ("kpl", e, n)
        if key in self.memo:
            return self.memo[key]
        T = "( ( KPl ` %s ) ` %s )" % (e, NUM(n))
        t, ps = parts(e)
        if n == 0:
            R = "<. 4o , <. %s , ( ( KPl ` %s ) ` U. (/) ) >. >." % ps if t == 5 else "(/)"
            ifs = "if ( (/) = (/) , %s , %s )" % (e, R)
            x = self.st("kpl%sv" % TAGL[t], self.comp_hyps(e), "( (/) e. _om -> %s = %s )" % (T, ifs))
            a = self.st("ax-mp", [self.nn(0), x], "%s = %s" % (T, ifs))
            r = (e, self.tr(T, ifs, e, a, self.iftrue0(ifs, e)))
        else:
            assert t == 5, e
            A, B = ps
            Np = NUM(n - 1)
            T1 = "( ( KPl ` %s ) ` suc %s )" % (e, Np)
            l1 = self.c_fv("( KPl ` %s )" % e, NUM(n), "( KPl ` %s )" % e, "suc %s" % Np, None, self.unf(n))
            inner = "( ( KPl ` %s ) ` %s )" % (B, Np)
            R1 = "<. 4o , <. %s , %s >. >." % (A, inner)
            x = self.st("kplsuc", self.comp_hyps(e), "( %s e. _om -> %s = %s )" % (Np, T1, R1))
            l2 = self.st("ax-mp", [self.nn(n - 1), x], "%s = %s" % (T1, R1))
            vi, li = self.kpl(B, n - 1)
            l3 = self.c_op(A, inner, A, vi, None, li)
            v = "<. 4o , <. %s , %s >. >." % (A, vi)
            l3 = self.c_op("4o", "<. %s , %s >." % (A, inner), "4o", "<. %s , %s >." % (A, vi), None, l3)
            cur = self.tr(T, T1, R1, l1, l2)
            r = (v, self.tr(T, R1, v, cur, l3))
        self.memo[key] = r
        return r

    def krc(self, e, n, X, rs=False):
        """( ( KRc ` e ) ` <. NUM(n) , X >. )  (or KRs)"""
        F = "KRs" if rs else "KRc"
        key = (F, e, n, X)
        if key in self.memo:
            return self.memo[key]
        T = "( ( %s ` %s ) ` <. %s , %s >. )" % (F, e, NUM(n), X)
        t, ps = parts(e)
        if n == 0:
            if t == 5 and not rs:
                R = "<. 5o , <. %s , ( ( KRc ` %s ) ` <. U. (/) , %s >. ) >. >." % (ps[0], ps[1], X)
            elif t == 3 and rs:
                R = "<. 3o , <. ( ( KRs ` %s ) ` <. U. (/) , %s >. ) , %s >. >." % (ps[0], X, ps[1])
            else:
                R = "(/)"
            ifs = "if ( (/) = (/) , %s , %s )" % (X, R)
            x = self.st("%s%sp" % (F.lower(), TAGL[t]), self.comp_hyps(e),
                        "( ( (/) e. _om /\\ %s e. LW ) -> %s = %s )" % (X, T, ifs))
            a = self.st("mp2an", [self.nn(0), self.lw(X), x], "%s = %s" % (T, ifs))
            r = (X, self.tr(T, ifs, X, a, self.iftrue0(ifs, X)))
        elif not rs:
            assert t == 5, e
            A, B = ps
            Np = NUM(n - 1)
            T1 = "( ( KRc ` %s ) ` <. suc %s , %s >. )" % (e, Np, X)
            l0 = self.c_op(NUM(n), X, "suc %s" % Np, X, self.unf(n), None)
            l1 = self.c_fv("( KRc ` %s )" % e, "<. %s , %s >." % (NUM(n), X), "( KRc ` %s )" % e, "<. suc %s , %s >." % (Np, X), None, l0)
            inner = "( ( KRc ` %s ) ` <. %s , %s >. )" % (B, Np, X)
            R1 = "<. 5o , <. %s , %s >. >." % (A, inner)
            x = self.st("krcsuc", self.comp_hyps(e), "( ( %s e. _om /\\ %s e. LW ) -> %s = %s )" % (Np, X, T1, R1))
            l2 = self.st("mp2an", [self.nn(n - 1), self.lw(X), x], "%s = %s" % (T1, R1))
            vi, li = self.krc(B, n - 1, X)
            l3 = self.c_op(A, inner, A, vi, None, li)
            l3 = self.c_op("5o", "<. %s , %s >." % (A, inner), "5o", "<. %s , %s >." % (A, vi), None, l3)
            v = "<. 5o , <. %s , %s >. >." % (A, vi)
            cur = self.tr(T, T1, R1, l1, l2)
            r = (v, self.tr(T, R1, v, cur, l3))
        else:
            assert t == 3, e
            A, B = ps
            N, Np = NUM(n), NUM(n - 1)
            in0 = "( ( KRs ` %s ) ` <. U. %s , %s >. )" % (A, N, X)
            R0 = "<. 3o , <. %s , %s >. >." % (in0, B)
            ifs = "if ( %s = (/) , %s , %s )" % (N, X, R0)
            x = self.st("krsap", self.comp_hyps(e), "( ( %s e. _om /\\ %s e. LW ) -> %s = %s )" % (N, X, T, ifs))
            a = self.st("mp2an", [self.nn(n), self.lw(X), x], "%s = %s" % (T, ifs))
            f = self.st("iffalse", [], "( -. %s = (/) -> %s = %s )" % (N, ifs, R0))
            b = self.st("ax-mp", [self.neq(n, 0), f], "%s = %s" % (ifs, R0))
            u = self.st(kuni_name(n), [], "U. %s = %s" % (N, Np))
            in1 = "( ( KRs ` %s ) ` <. %s , %s >. )" % (A, Np, X)
            lu = self.c_op("U. %s" % N, X, Np, X, u, None)
            lu = self.c_fv("( KRs ` %s )" % A, "<. U. %s , %s >." % (N, X), "( KRs ` %s )" % A, "<. %s , %s >." % (Np, X), None, lu)
            vi, li = self.krc(A, n - 1, X, rs=True)
            lin = self.tr(in0, in1, vi, lu, li)
            l3 = self.c_op(in0, B, vi, B, lin, None)
            l3 = self.c_op("3o", "<. %s , %s >." % (in0, B), "3o", "<. %s , %s >." % (vi, B), None, l3)
            v = "<. 3o , <. %s , %s >. >." % (vi, B)
            cur = self.tr(T, ifs, R0, a, b)
            r = (v, self.tr(T, R0, v, cur, l3))
        self.memo[key] = r
        return r

    def kba(self, h, s, c):
        """( ( KBa ` <. h , NUM(c) >. ) ` NUM(s) )"""
        key = ("kba", h, s, c)
        if key in self.memo:
            return self.memo[key]
        S, C = NUM(s), NUM(c)
        T = "( ( KBa ` <. %s , %s >. ) ` %s )" % (h, C, S)
        if c == 0:
            x = self.st("kba0", [self.isset(h)], "( %s e. _om -> %s = %s )" % (S, T, h))
            r = (h, self.st("ax-mp", [self.nn(s), x], "%s = %s" % (T, h)))
        else:
            Cp = NUM(c - 1)
            l0 = self.c_op(h, C, h, "suc %s" % Cp, None, self.unf(c))
            l0 = self.c_fv("KBa", "<. %s , %s >." % (h, C), "KBa", "<. %s , suc %s >." % (h, Cp), None, l0)
            T1 = "( ( KBa ` <. %s , suc %s >. ) ` %s )" % (h, Cp, S)
            l1 = self.c_fv("( KBa ` <. %s , %s >. )" % (h, C), S, "( KBa ` <. %s , suc %s >. )" % (h, Cp), S, l0, None)
            in0 = "( ( KBa ` <. %s , %s >. ) ` suc %s )" % (h, Cp, S)
            R1 = "<. 3o , <. %s , <. (/) , %s >. >. >." % (in0, S)
            x = self.st("kbas", [self.isset(h)], "( ( %s e. _om /\\ %s e. _om ) -> %s = %s )" % (Cp, S, T1, R1))
            l2 = self.st("mp2an", [self.nn(c - 1), self.nn(s), x], "%s = %s" % (T1, R1))
            in1 = "( ( KBa ` <. %s , %s >. ) ` %s )" % (h, Cp, NUM(s + 1))
            ls = self.c_fv("( KBa ` <. %s , %s >. )" % (h, Cp), "suc %s" % S, "( KBa ` <. %s , %s >. )" % (h, Cp), NUM(s + 1), None, self.fold(s + 1))
            vi, li = self.kba(h, s + 1, c - 1)
            lin = self.tr(in0, in1, vi, ls, li)
            B = "<. (/) , %s >." % S
            l3 = self.c_op(in0, B, vi, B, lin, None)
            l3 = self.c_op("3o", "<. %s , %s >." % (in0, B), "3o", "<. %s , %s >." % (vi, B), None, l3)
            v = "<. 3o , <. %s , %s >. >." % (vi, B)
            cur = self.tr(T, T1, R1, l1, l2)
            r = (v, self.tr(T, R1, v, cur, l3))
        self.memo[key] = r
        return r

    def ksb(self, a, b):
        """( KSb ` <. NUM(a) , NUM(b) >. ) = NUM(a-b)"""
        assert a >= b
        c = a - b
        A, B, Cn = NUM(a), NUM(b), NUM(c)
        S0 = "( %s +o %s )" % (B, Cn)
        x = self.st("ksbadd", [], "( ( %s e. _om /\\ %s e. _om ) -> ( KSb ` <. %s , %s >. ) = %s )" % (B, Cn, S0, B, Cn))
        l1 = self.st("mp2an", [self.nn(b), self.nn(c), x], "( KSb ` <. %s , %s >. ) = %s" % (S0, B, Cn))
        la = self.addn(b, c)
        if la is None:
            return Cn, l1
        l2 = self.c_op(S0, B, A, B, la, None)
        l2 = self.c_fv("KSb", "<. %s , %s >." % (S0, B), "KSb", "<. %s , %s >." % (A, B), None, l2)
        return Cn, self.st("eqtr3i", [l2, l1], "( KSb ` <. %s , %s >. ) = %s" % (A, B, Cn))

    def klift(self, e, n, k):
        """( ( KLift ` e ) ` <. NUM(n) , NUM(k) >. )"""
        key = ("klift", e, n, k)
        if key in self.memo:
            return self.memo[key]
        N, K = NUM(n), NUM(k)
        P_ = "<. %s , %s >." % (N, K)
        T = "( ( KLift ` %s ) ` %s )" % (e, P_)
        t, ps = parts(e)
        pre = "( ( %s e. _om /\\ %s e. _om ) -> " % (N, K)
        if t == 0:
            A = ps[0]
            i = numv(A)
            ifs = "if ( %s e. %s , %s , ( %s +o %s ) )" % (A, K, A, N, A)
            R = "<. (/) , %s >." % ifs
            x = self.st("kliftbp", self.comp_hyps(e), pre + "%s = %s )" % (T, R))
            l1 = self.st("mp2an", [self.nn(n), self.nn(k), x], "%s = %s" % (T, R))
            vi, li = self.ifsel(ifs)
            if numv(vi) is None:
                li = self.tr(ifs, vi, NUM(n + i), li, self.addn(n, i))
                vi = NUM(n + i)
            l3 = self.c_op("(/)", ifs, "(/)", vi, None, li)
            v = "<. (/) , %s >." % vi
            r = (v, self.tr(T, R, v, l1, l3))
        elif t in (1, 2):
            x = self.st("klift%sp" % TAGL[t], self.comp_hyps(e), pre + "%s = %s )" % (T, e))
            r = (e, self.st("mp2an", [self.nn(n), self.nn(k), x], "%s = %s" % (T, e)))
        else:
            A, B = ps
            TG = NUMS[t]
            P2 = "<. %s , suc %s >." % (N, K) if t > 3 else P_
            iA = "( ( KLift ` %s ) ` %s )" % (A, P_)
            iB = "( ( KLift ` %s ) ` %s )" % (B, P2)
            R = "<. %s , <. %s , %s >. >." % (TG, iA, iB)
            x = self.st("klift%sp" % TAGL[t], self.comp_hyps(e), pre + "%s = %s )" % (T, R))
            l1 = self.st("mp2an", [self.nn(n), self.nn(k), x], "%s = %s" % (T, R))
            vA, lA = self.klift(A, n, k)
            if t > 3:
                iB2 = "( ( KLift ` %s ) ` <. %s , %s >. )" % (B, N, NUM(k + 1))
                ls = self.c_op(N, "suc %s" % K, N, NUM(k + 1), None, self.fold(k + 1))
                ls = self.c_fv("( KLift ` %s )" % B, P2, "( KLift ` %s )" % B, "<. %s , %s >." % (N, NUM(k + 1)), None, ls)
                vB, lB = self.klift(B, n, k + 1)
                lB = self.tr(iB, iB2, vB, ls, lB)
            else:
                vB, lB = self.klift(B, n, k)
            l3 = self.c_op(iA, iB, vA, vB, lA, lB)
            l3 = self.c_op(TG, "<. %s , %s >." % (iA, iB), TG, "<. %s , %s >." % (vA, vB), None, l3)
            v = "<. %s , <. %s , %s >. >." % (TG, vA, vB)
            r = (v, self.tr(T, R, v, l1, l3))
        self.memo[key] = r
        return r

    def kinl(self, l, U):
        """( ( KInL ` l ) ` U ) for a level value l and a parameter list U"""
        key = ("kinl", l, U)
        if key in self.memo:
            return self.memo[key]
        T = "( ( KInL ` %s ) ` %s )" % (l, U)
        t, ps = parts_l(l)
        pre = "( %s e. %s -> " % (U, LWO)
        hy = [self.isset(x) for x in ps] if t != 0 else []
        if t == 0:
            x = self.st("kinl0v", [], pre + "%s = %s )" % (T, l))
            r = (l, self.st("ax-mp", [self.ulw(U), x], "%s = %s" % (T, l)))
        elif t == 1:
            i0 = "( ( KInL ` %s ) ` %s )" % (ps[0], U)
            R = "<. 1o , %s >." % i0
            x = self.st("kinlsv", hy, pre + "%s = %s )" % (T, R))
            l1 = self.st("ax-mp", [self.ulw(U), x], "%s = %s" % (T, R))
            vi, li = self.kinl(ps[0], U)
            v = "<. 1o , %s >." % vi
            r = (v, self.tr(T, R, v, l1, self.c_op("1o", i0, "1o", vi, None, li)))
        elif t in (2, 3):
            A, B = ps
            iA = "( ( KInL ` %s ) ` %s )" % (A, U)
            iB = "( ( KInL ` %s ) ` %s )" % (B, U)
            TG = NUMS[t]
            R = "<. %s , <. %s , %s >. >." % (TG, iA, iB)
            x = self.st("kinlmv" if t == 2 else "kinliv", hy, pre + "%s = %s )" % (T, R))
            l1 = self.st("ax-mp", [self.ulw(U), x], "%s = %s" % (T, R))
            vA, lA = self.kinl(A, U)
            vB, lB = self.kinl(B, U)
            l3 = self.c_op(iA, iB, vA, vB, lA, lB)
            l3 = self.c_op(TG, "<. %s , %s >." % (iA, iB), TG, "<. %s , %s >." % (vA, vB), None, l3)
            v = "<. %s , <. %s , %s >. >." % (TG, vA, vB)
            r = (v, self.tr(T, R, v, l1, l3))
        else:
            A = ps[0]
            R = "( %s ` %s )" % (U, A)
            x = self.st("kinlpv", hy, pre + "%s = %s )" % (T, R))
            l1 = self.st("ax-mp", [self.ulw(U), x], "%s = %s" % (T, R))
            v, l2 = self.fvmpt(U, numv(A))
            r = (v, self.tr(T, R, v, l1, l2))
        self.memo[key] = r
        return r

    def normlist(self, B, U):
        """( j e. _om |-> ( ( KInL ` ( B ` j ) ) ` U ) ) for a level list B"""
        T = "( j e. _om |-> ( ( KInL ` ( %s ` j ) ) ` %s ) )" % (B, U)
        key = ("normlist", B, U)
        if key in self.memo:
            return self.memo[key]
        v, M, Bb = mptparts(B)
        assert M == "_om" and v != "j", B
        C = " ".join("j" if x == v else x for x in Bb.split())
        H = "j e. _om"
        h = self.st("!cong", [], "( %s = j -> %s = %s )" % (v, Bb, C))
        e = self.st("eqid", [], "%s = %s" % (B, B))
        a = self.st("fvmpt", [h, e, self.isset(C)], "( %s -> ( %s ` j ) = %s )" % (H, B, C))
        b = self.st("fveq2d", [a], "( %s -> ( KInL ` ( %s ` j ) ) = ( KInL ` %s ) )" % (H, B, C))
        c = self.st("fveq1d", [b], "( %s -> ( ( KInL ` ( %s ` j ) ) ` %s ) = ( ( KInL ` %s ) ` %s ) )" % (H, B, U, C, U))
        C2, l2 = self.distrib(C, U)
        d = self.st("eqtrdi", [c, l2], "( %s -> ( ( KInL ` ( %s ` j ) ) ` %s ) = %s )" % (H, B, U, C2))
        V = "( j e. _om |-> %s )" % C2
        r = (V, self.st("mpteq2ia", [d], "%s = %s" % (T, V)))
        self.memo[key] = r
        return r

    def distrib(self, C, U):
        """( ( KInL ` C ) ` U ) for an if-chain C on j with level-value branches"""
        T = "( ( KInL ` %s ) ` %s )" % (C, U)
        ip = ifparts(C)
        if ip is None:
            return self.kinl(C, U)
        ph, A, R = ip
        FA, FR = "( KInL ` %s )" % A, "( KInL ` %s )" % R
        a = self.st("fvif", [], "( KInL ` %s ) = if ( %s , %s , %s )" % (C, ph, FA, FR))
        mid = "( if ( %s , %s , %s ) ` %s )" % (ph, FA, FR, U)
        a2 = self.st("fveq1i", [a], "%s = %s" % (T, mid))
        mid2 = "if ( %s , ( %s ` %s ) , ( %s ` %s ) )" % (ph, FA, U, FR, U)
        b = self.st("iffv", [], "%s = %s" % (mid, mid2))
        vA, lA = self.kinl(A, U)
        vR, lR = self.distrib(R, U)
        v = "if ( %s , %s , %s )" % (ph, vA, vR)
        bi = self.st("biid", [], "( %s <-> %s )" % (ph, ph))
        lA = self.refl("( %s ` %s )" % (FA, U), lA)
        lR = self.refl("( %s ` %s )" % (FR, U), lR)
        c = self.st("ifbieq12i", [bi, lA, lR], "%s = %s" % (mid2, v))
        return v, self.st("3eqtri", [a2, b, c], "%s = %s" % (T, v))

    def kinsl(self, e, U):
        """( ( KInsL ` e ) ` U )"""
        key = ("kinsl", e, U)
        if key in self.memo:
            return self.memo[key]
        T = "( ( KInsL ` %s ) ` %s )" % (e, U)
        t, ps = parts(e)
        pre = "( %s e. %s -> " % (U, LWO)
        if t == 0:
            x = self.st("kinslbv", self.comp_hyps(e), pre + "%s = %s )" % (T, e))
            r = (e, self.st("ax-mp", [self.ulw(U), x], "%s = %s" % (T, e)))
        elif t == 1:
            i0 = "( ( KInL ` %s ) ` %s )" % (ps[0], U)
            R = "<. 1o , %s >." % i0
            x = self.st("kinslsv", self.comp_hyps(e), pre + "%s = %s )" % (T, R))
            l1 = self.st("ax-mp", [self.ulw(U), x], "%s = %s" % (T, R))
            vi, li = self.kinl(ps[0], U)
            v = "<. 1o , %s >." % vi
            r = (v, self.tr(T, R, v, l1, self.c_op("1o", i0, "1o", vi, None, li)))
        elif t == 2:
            Cn, B = ps
            L0 = "( j e. _om |-> ( ( KInL ` ( %s ` j ) ) ` %s ) )" % (B, U)
            R = "<. 2o , <. %s , %s >. >." % (Cn, L0)
            x = self.st("kinslcv", self.comp_hyps(e), pre + "%s = %s )" % (T, R))
            l1 = self.st("ax-mp", [self.ulw(U), x], "%s = %s" % (T, R))
            vL, lL = self.normlist(B, U)
            l3 = self.c_op(Cn, L0, Cn, vL, None, lL)
            l3 = self.c_op("2o", "<. %s , %s >." % (Cn, L0), "2o", "<. %s , %s >." % (Cn, vL), None, l3)
            v = "<. 2o , <. %s , %s >. >." % (Cn, vL)
            r = (v, self.tr(T, R, v, l1, l3))
        else:
            A, B = ps
            TG = NUMS[t]
            iA = "( ( KInsL ` %s ) ` %s )" % (A, U)
            iB = "( ( KInsL ` %s ) ` %s )" % (B, U)
            R = "<. %s , <. %s , %s >. >." % (TG, iA, iB)
            x = self.st("kinsl%sv" % TAGL[t], self.comp_hyps(e), pre + "%s = %s )" % (T, R))
            l1 = self.st("ax-mp", [self.ulw(U), x], "%s = %s" % (T, R))
            vA, lA = self.kinsl(A, U)
            vB, lB = self.kinsl(B, U)
            l3 = self.c_op(iA, iB, vA, vB, lA, lB)
            l3 = self.c_op(TG, "<. %s , %s >." % (iA, iB), TG, "<. %s , %s >." % (vA, vB), None, l3)
            v = "<. %s , <. %s , %s >. >." % (TG, vA, vB)
            r = (v, self.tr(T, R, v, l1, l3))
        self.memo[key] = r
        return r

    # ---------------- template nodes
    def ev(self, n, env):
        """(term, value, label of term = value) for template node n; env: name -> (term, value, label)"""
        tenv = {k: v[0] for k, v in env.items()}
        T = pr(n, tenv)
        key = ("node", T)
        if key in self.memo:
            v, l = self.memo[key]
            return T, v, l
        v, l = self._ev(n, env, T)
        self.memo[key] = (v, l)
        return T, v, l

    def _ev(self, n, env, T):
        if isinstance(n, KT.V):
            if n.n in env:
                return env[n.n][1], env[n.n][2]
            return T, None
        if isinstance(n, KT.K):
            return T, None
        if isinstance(n, KT.LNode):
            if n.t == "z":
                return T, None
            a, va, la = self.ev(n.x, env)
            return "<. 4o , %s >." % va, self.c_op("4o", a, "4o", va, None, la)
        if isinstance(n, KT.Node):
            TG = KT.Node.TAG[n.t]
            rs = [self.ev(x, env) for x in n.parts]
            if len(rs) == 1:
                (a, va, la), = rs
                return "<. %s , %s >." % (TG, va), self.c_op(TG, a, TG, va, None, la)
            (a, va, la), (b, vb, lb) = rs
            l = self.c_op(a, b, va, vb, la, lb)
            return "<. %s , <. %s , %s >. >." % (TG, va, vb), self.c_op(TG, "<. %s , %s >." % (a, b), TG, "<. %s , %s >." % (va, vb), None, l)
        k = n.kind
        if k == "mpt_om":
            tenv = {kk: vv[0] for kk, vv in env.items()}
            assert pr(n, tenv) == pr(n, {}), T
            return T, None
        if k == "seqom":
            return self.ev_seqom(n, env, T)
        if k == "ifz":
            a, va, la = self.ev(n.args[0], env)
            c = numv(va)
            assert c is not None, va
            br = n.args[1] if c == 0 else n.args[2]
            b, vb, lb = self.ev(br, env)
            if c == 0:
                lz = self.refl(a, la)
                x = self.st("iftrue", [], "( %s = (/) -> %s = %s )" % (a, T, b))
                l1 = self.st("ax-mp", [lz, x], "%s = %s" % (T, b))
            else:
                ne = self.neq(c, 0)
                if la is not None:
                    bi = self.st("eqeq1i", [la], "( %s = (/) <-> %s = (/) )" % (a, va))
                    ne = self.st("mtbir", [ne, bi], "-. %s = (/)" % a)
                x = self.st("iffalse", [], "( -. %s = (/) -> %s = %s )" % (a, T, b))
                l1 = self.st("ax-mp", [ne, x], "%s = %s" % (T, b))
            return vb, self.tr(T, b, vb, l1, lb)
        if k == "ifnm":
            return self.ev_ifnm(n, env, T)
        if k == "npi":
            return self.ev_npi(n, env, T)
        if k == "pidom":
            a, va, la = self.ev(n.args[0], env)
            l1 = self.c_fv("1st", "( 2nd ` %s )" % a, "1st", "( 2nd ` %s )" % va, None,
                           self.c_fv("2nd", a, "2nd", va, None, la))
            TG, rest = pair(va)
            l2 = self.st("op2nd", [self.isset(TG), self.isset(rest)], "( 2nd ` %s ) = %s" % (va, rest))
            l2 = self.c_fv("1st", "( 2nd ` %s )" % va, "1st", rest, None, l2)
            A, B = pair(rest)
            l3 = self.st("op1st", [self.isset(A), self.isset(B)], "( 1st ` %s ) = %s" % (rest, A))
            T1 = "( 1st ` ( 2nd ` %s ) )" % va
            cur = self.tr(T, T1, "( 1st ` %s )" % rest, l1, l2)
            return A, self.tr(T, "( 1st ` %s )" % rest, A, cur, l3)
        rs = [self.ev(x, env) for x in n.args]
        ts = [r[0] for r in rs]
        vs = [r[1] for r in rs]
        ls = [r[2] for r in rs]
        if k in ("1st", "2nd"):
            T1 = "( %s ` %s )" % (k, vs[0])
            l1 = self.c_fv(k, ts[0], k, vs[0], None, ls[0])
            A, B = pair(vs[0])
            v = A if k == "1st" else B
            l2 = self.st("op1st" if k == "1st" else "op2nd", [self.isset(A), self.isset(B)], "%s = %s" % (T1, v))
            return v, self.tr(T, T1, v, l1, l2)
        if k == "dom":
            F = vs[0]
            l1 = None if ls[0] is None else self.st("dmeqi", [ls[0]], "dom %s = dom %s" % (ts[0], F))
            v, M, B = mptparts(F)
            l2 = self.st("dmmpti", [self.isset(B), self.st("eqid", [], "%s = %s" % (F, F))], "dom %s = %s" % (F, M))
            return M, self.tr(T, "dom %s" % F, M, l1, l2)
        if k == "fv":
            T1 = "( %s ` %s )" % (vs[0], vs[1])
            l1 = self.c_fv(ts[0], ts[1], vs[0], vs[1], ls[0], ls[1])
            v, l2 = self.fvmpt(vs[0], numv(vs[1]))
            return v, self.tr(T, T1, v, l1, l2)
        if k == "pair":
            return "<. %s , %s >." % (vs[0], vs[1]), self.c_op(ts[0], ts[1], vs[0], vs[1], ls[0], ls[1])
        if k == "suc":
            l1 = self.c_suc(ts[0], vs[0], ls[0])
            v, l2 = self.sucn("suc " + vs[0])
            return v, self.tr(T, "suc " + vs[0], v, l1, l2)
        if k == "add":
            T1 = "( %s +o %s )" % (vs[0], vs[1])
            l1 = self.c_ov(ts[0], "+o", ts[1], vs[0], vs[1], ls[0], ls[1])
            a, b = numv(vs[0]), numv(vs[1])
            return NUM(a + b), self.tr(T, T1, NUM(a + b), l1, self.addn(a, b))
        if k in ("KBd", "KPl"):
            G = "( %s ` %s )" % (k, ts[0])
            G1 = "( %s ` %s )" % (k, vs[0])
            lg = self.c_fv(k, ts[0], k, vs[0], None, ls[0])
            l1 = self.c_fv(G, ts[1], G1, vs[1], lg, ls[1])
            v, l2 = (self.kbd if k == "KBd" else self.kpl)(vs[0], numv(vs[1]))
            return v, self.tr(T, "( %s ` %s )" % (G1, vs[1]), v, l1, l2)
        if k in ("KRc", "KRs", "KLift"):
            G = "( %s ` %s )" % (k, ts[0])
            G1 = "( %s ` %s )" % (k, vs[0])
            lg = self.c_fv(k, ts[0], k, vs[0], None, ls[0])
            lp = self.c_op(ts[1], ts[2], vs[1], vs[2], ls[1], ls[2])
            P0, P1 = "<. %s , %s >." % (ts[1], ts[2]), "<. %s , %s >." % (vs[1], vs[2])
            l1 = self.c_fv(G, P0, G1, P1, lg, lp)
            if k == "KLift":
                v, l2 = self.klift(vs[0], numv(vs[1]), numv(vs[2]))
            else:
                v, l2 = self.krc(vs[0], numv(vs[1]), vs[2], rs=(k == "KRs"))
            return v, self.tr(T, "( %s ` %s )" % (G1, P1), v, l1, l2)
        if k == "KInsL":
            G = "( KInsL ` %s )" % ts[0]
            G1 = "( KInsL ` %s )" % vs[0]
            lg = self.c_fv("KInsL", ts[0], "KInsL", vs[0], None, ls[0])
            l1 = self.c_fv(G, ts[1], G1, vs[1], lg, ls[1])
            v, l2 = self.kinsl(vs[0], vs[1])
            return v, self.tr(T, "( %s ` %s )" % (G1, vs[1]), v, l1, l2)
        if k == "KBa":
            h, s, c = ts
            hv, sv, cv = vs
            lp = self.c_op(h, c, hv, cv, ls[0], ls[2])
            G = "( KBa ` <. %s , %s >. )" % (h, c)
            G1 = "( KBa ` <. %s , %s >. )" % (hv, cv)
            lg = self.c_fv("KBa", "<. %s , %s >." % (h, c), "KBa", "<. %s , %s >." % (hv, cv), None, lp)
            l1 = self.c_fv(G, s, G1, sv, lg, ls[1])
            v, l2 = self.kba(hv, numv(sv), numv(cv))
            return v, self.tr(T, "( %s ` %s )" % (G1, sv), v, l1, l2)
        if k == "KSb":
            lp = self.c_op(ts[0], ts[1], vs[0], vs[1], ls[0], ls[1])
            l1 = self.c_fv("KSb", "<. %s , %s >." % (ts[0], ts[1]), "KSb", "<. %s , %s >." % (vs[0], vs[1]), None, lp)
            v, l2 = self.ksb(numv(vs[0]), numv(vs[1]))
            return v, self.tr(T, "( KSb ` <. %s , %s >. )" % (vs[0], vs[1]), v, l1, l2)
        raise ValueError(k)

    def nset(self, I):
        return "( _om \\ { %s } )" % NUM(I)

    def nsetpw(self, I):
        key = ("nsetpw", I)
        if key not in self.memo:
            N = self.nset(I)
            a = self.st("difexi", [self.st("omex", [], "_om e. _V")], "%s e. _V" % N)
            b = self.st("elpw", [a], "( %s e. ~P _om <-> %s C_ _om )" % (N, N))
            c = self.st("difss", [], "%s C_ _om" % N)
            self.memo[key] = self.st("mpbir", [c, b], "%s e. ~P _om" % N)
        return self.memo[key]

    def knm(self, e, I):
        """( ( KNm ` e ) ` ( _om \\ { NUM(I) } ) ): 1o if e mentions no name I, else (/)"""
        key = ("knm", e, I)
        if key in self.memo:
            return self.memo[key]
        N = self.nset(I)
        T = "( ( KNm ` %s ) ` %s )" % (e, N)
        t, ps = parts(e)
        pre = "( %s e. ~P _om -> " % N
        if t <= 1:
            x = self.st("knm%sv" % TAGL[t], self.comp_hyps(e), pre + "%s = 1o )" % T)
            r = ("1o", self.st("ax-mp", [self.nsetpw(I), x], "%s = 1o" % T))
        elif t == 2:
            ifs = "if ( %s e. %s , 1o , (/) )" % (ps[0], N)
            x = self.st("knmcv", self.comp_hyps(e), pre + "%s = %s )" % (T, ifs))
            l1 = self.st("ax-mp", [self.nsetpw(I), x], "%s = %s" % (T, ifs))
            v, l2 = self.ifsel(ifs)
            r = (v, self.tr(T, ifs, v, l1, l2))
        else:
            A, B = ps
            XA = "( ( KNm ` %s ) ` %s )" % (A, N)
            XB = "( ( KNm ` %s ) ` %s )" % (B, N)
            cond = "( %s = 1o /\\ %s = 1o )" % (XA, XB)
            ifs = "if ( %s , 1o , (/) )" % cond
            x = self.st("knm%sv" % TAGL[t], self.comp_hyps(e), pre + "%s = %s )" % (T, ifs))
            l1 = self.st("ax-mp", [self.nsetpw(I), x], "%s = %s" % (T, ifs))
            va, la = self.knm(A, I)
            vb, lb = self.knm(B, I)
            ba = self.st("eqeq1i", [la], "( %s = 1o <-> %s = 1o )" % (XA, va))
            bb = self.st("eqeq1i", [lb], "( %s = 1o <-> %s = 1o )" % (XB, vb))
            cond2 = "( %s = 1o /\\ %s = 1o )" % (va, vb)
            bi = self.st("anbi12i", [ba, bb], "( %s <-> %s )" % (cond, cond2))
            ifs2 = "if ( %s , 1o , (/) )" % cond2
            l2 = self.st("ifbieq12i", [bi, self.st("eqid", [], "1o = 1o"), self.st("eqid", [], "(/) = (/)")],
                         "%s = %s" % (ifs, ifs2))
            v, l3 = self.ifsel(ifs2)
            cur = self.tr(T, ifs, ifs2, l1, l2)
            r = (v, self.tr(T, ifs2, v, cur, l3))
        self.memo[key] = r
        return r

    def ev_ifnm(self, n, env, T):
        Bn, In, an, bn = n.args
        b, vb, lb = self.ev(Bn, env)
        i, vi, li = self.ev(In, env)
        I = numv(vi)
        C0 = "( ( KNm ` %s ) ` ( _om \\ { %s } ) )" % (b, i)
        lS = None if li is None else self.st("sneqi", [li], "{ %s } = { %s }" % (i, vi))
        lD = None if lS is None else self.st("difeq2i", [lS], "( _om \\ { %s } ) = %s" % (i, self.nset(I)))
        lK = self.c_fv("KNm", b, "KNm", vb, None, lb)
        lC = self.c_fv("( KNm ` %s )" % b, "( _om \\ { %s } )" % i, "( KNm ` %s )" % vb, self.nset(I), lK, lD)
        cv, lc2 = self.knm(vb, I)
        lC = self.tr(C0, "( ( KNm ` %s ) ` %s )" % (vb, self.nset(I)), cv, lC, lc2)
        if cv == "1o":
            br = an
            x = self.st("iftrue", [], "( %s = 1o -> %s = %s )" % (C0, T, pr(an, {kk: vv[0] for kk, vv in env.items()})))
            l1 = self.st("ax-mp", [lC, x], "%s = %s" % (T, pr(an, {kk: vv[0] for kk, vv in env.items()})))
        else:
            assert cv == "(/)", cv
            br = bn
            bi = self.st("eqeq1i", [lC], "( %s = 1o <-> (/) = 1o )" % C0)
            ne = self.st("mtbir", [self.neq(0, 1), bi], "-. %s = 1o" % C0)
            x = self.st("iffalse", [], "( -. %s = 1o -> %s = %s )" % (C0, T, pr(bn, {kk: vv[0] for kk, vv in env.items()})))
            l1 = self.st("ax-mp", [ne, x], "%s = %s" % (T, pr(bn, {kk: vv[0] for kk, vv in env.items()})))
        t2, v2, l2 = self.ev(br, env)
        return v2, self.tr(T, t2, v2, l1, l2)

    def phi5(self, E, x):
        return "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (E, x)

    def first_of_bd(self, E, m):
        """( 1st ` ( ( KBd ` E ) ` NUM(m) ) ) = NUM(tag)"""
        V, lk = self.kbd(E, m)
        K = "( ( KBd ` %s ) ` %s )" % (E, NUM(m))
        TG, rest = pair(V)
        l1 = self.c_fv("1st", K, "1st", V, None, lk)
        l2 = self.st("op1st", [self.isset(TG), self.isset(rest)], "( 1st ` %s ) = %s" % (V, TG))
        return numv(TG), self.tr("( 1st ` %s )" % K, "( 1st ` %s )" % V, TG, l1, l2)

    def ev_npi(self, n, env, T):
        a, E, la = self.ev(n.args[0], env)
        T1 = "|^| { n e. _om | -. %s }" % self.phi5(E, "n")
        l1 = None
        if la is not None:
            l1 = self.st("!cong", [], "( %s = %s -> %s = %s )" % (a, E, T, T1))
            l1 = self.st("ax-mp", [la, l1], "%s = %s" % (T, T1))
        c = 0
        while True:
            tg, lt = self.first_of_bd(E, c)
            if tg != 5:
                break
            c += 1
        K1 = "( 1st ` ( ( KBd ` %s ) ` %s ) )" % (E, NUM(c))
        bi = self.st("eqeq1i", [lt], "( %s = 5o <-> %s = 5o )" % (K1, NUM(tg)))
        notpi = self.st("mtbir", [self.neq(tg, 5), bi], "-. %s" % self.phi5(E, NUM(c)))
        R = self.st("ral0", [], "A. k e. (/) %s" % self.phi5(E, "k"))
        for m in range(c):
            Nm = NUM(m)
            _, pm = self.first_of_bd(E, m)
            U = "( %s u. { %s } )" % (Nm, Nm)
            h = self.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (Nm, self.phi5(E, "k"), self.phi5(E, Nm)))
            x = self.st("ralunsn", [h], "( %s e. _V -> ( A. k e. %s %s <-> ( A. k e. %s %s /\\ %s ) ) )" % (
                Nm, U, self.phi5(E, "k"), Nm, self.phi5(E, "k"), self.phi5(E, Nm)))
            x = self.st("ax-mp", [self.isset(Nm), x], "( A. k e. %s %s <-> ( A. k e. %s %s /\\ %s ) )" % (
                U, self.phi5(E, "k"), Nm, self.phi5(E, "k"), self.phi5(E, Nm)))
            y = self.st("pm3.2i", [R, pm], "( A. k e. %s %s /\\ %s )" % (Nm, self.phi5(E, "k"), self.phi5(E, Nm)))
            z = self.st("mpbir", [y, x], "A. k e. %s %s" % (U, self.phi5(E, "k")))
            ds = self.st("df-suc", [], "suc %s = %s" % (Nm, U))
            ds = self.st("eqcomi", [ds], "%s = suc %s" % (U, Nm))
            du = self.tr(U, "suc %s" % Nm, NUM(m + 1), ds, self.fold(m + 1))
            q = self.st("raleqi", [du], "( A. k e. %s %s <-> A. k e. %s %s )" % (U, self.phi5(E, "k"), NUM(m + 1), self.phi5(E, "k")))
            R = self.st("mpbi", [z, q], "A. k e. %s %s" % (NUM(m + 1), self.phi5(E, "k")))
        x = self.st("knpival", [], "( ( %s e. _om /\\ -. %s /\\ A. k e. %s %s ) -> %s = %s )" % (
            NUM(c), self.phi5(E, NUM(c)), NUM(c), self.phi5(E, "k"), T1, NUM(c)))
        l2 = self.st("mp3an", [self.nn(c), notpi, R, x], "%s = %s" % (T1, NUM(c)))
        return NUM(c), self.tr(T, T1, NUM(c), l1, l2)

    def ev_seqom(self, n, env, T):
        kv, yv, step, init, m = n.args
        e2 = {kk: vv for kk, vv in env.items() if kk not in (kv, yv)}
        tenv = {kk: vv[0] for kk, vv in e2.items()}
        STEP = pr(step, tenv)
        it, iv, il = self.ev(init, env)
        F = "( %s e. _om , %s e. _V |-> %s )" % (kv, yv, STEP)
        G = "seqom ( %s , %s )" % (F, it)
        mt, mv, ml = self.ev(m, env)
        cnt = numv(mv)
        l0 = self.c_fv(G, mt, G, mv, None, ml)
        eqG = self.st("eqid", [], "%s = %s" % (G, G))
        x = self.st("seqom0g", [eqG], "( %s e. _V -> ( %s ` (/) ) = %s )" % (it, G, it))
        Y = iv
        lY = self.st("ax-mp", [self.isset(it), x], "( %s ` (/) ) = %s" % (G, it))
        lY = self.tr("( %s ` (/) )" % G, it, iv, lY, il)
        for t in range(cnt):
            Nt, N1 = NUM(t), NUM(t + 1)
            Gt = "( %s ` %s )" % (G, Nt)
            a = self.c_fv(G, N1, G, "suc %s" % Nt, None, self.unf(t + 1))
            b = self.st("seqomsuc", [eqG], "( %s e. _om -> ( %s ` suc %s ) = ( %s %s %s ) )" % (Nt, G, Nt, Nt, F, Gt))
            b = self.st("ax-mp", [self.nn(t), b], "( %s ` suc %s ) = ( %s %s %s )" % (G, Nt, Nt, F, Gt))
            c = self.c_ov(Nt, F, Gt, Nt, Y, None, lY)
            env2 = dict(e2)
            env2[kv] = (Nt, Nt, None)
            env2[yv] = (Y, Y, None)
            St, Sv, Sl = self.ev(step, env2)
            S1 = pr(step, dict(tenv, **{kv: Nt}))
            h1 = self.st("!cong", [], "( %s = %s -> %s = %s )" % (kv, Nt, STEP, S1))
            h2 = self.st("!cong", [], "( %s = %s -> %s = %s )" % (yv, Y, S1, St))
            mpo = self.st("eqid", [], "%s = %s" % (F, F))
            o = self.st("ovmpo", [h1, h2, mpo, self.isset(St)], "( ( %s e. _om /\\ %s e. _V ) -> ( %s %s %s ) = %s )" % (Nt, Y, Nt, F, Y, St))
            o = self.st("mp2an", [self.nn(t), self.isset(Y), o], "( %s %s %s ) = %s" % (Nt, F, Y, St))
            cur = self.tr("( %s ` %s )" % (G, N1), "( %s ` suc %s )" % (G, Nt), "( %s %s %s )" % (Nt, F, Gt), a, b)
            cur = self.tr("( %s ` %s )" % (G, N1), "( %s %s %s )" % (Nt, F, Gt), "( %s %s %s )" % (Nt, F, Y), cur, c)
            cur = self.tr("( %s ` %s )" % (G, N1), "( %s %s %s )" % (Nt, F, Y), St, cur, o)
            lY = self.tr("( %s ` %s )" % (G, N1), St, Sv, cur, Sl)
            Y = Sv
        return Y, self.tr(T, "( %s ` %s )" % (G, mv), Y, l0, lY)


def lemmas():
    """kseqomeq12d (congruence for seqom, used by the worksheet compiler's !cong) and
    knpival (the least index whose binder-body is not a Pi)"""
    from kh import P
    p = P("kseqomeq12d", "Equality deduction for ` seqom ` (used by the congruence tactic of the "
          "worksheet compiler).", hyps=["kseqomeq12d.1 |- ( ph -> A = B )", "kseqomeq12d.2 |- ( ph -> C = D )"])
    a = p.st("seqomeq12", [], "( ( A = B /\\ C = D ) -> seqom ( A , C ) = seqom ( B , D ) )")
    p.st("syl2anc", ["kseqomeq12d.1", "kseqomeq12d.2", a], "( ph -> seqom ( A , C ) = seqom ( B , D ) )")
    p.done()
    phi = lambda x: "( 1st ` ( ( KBd ` E ) ` %s ) ) = 5o" % x
    H = "( N e. _om /\\ -. %s /\\ A. k e. N %s )" % (phi("N"), phi("k"))
    S = "{ n e. _om | -. %s }" % phi("n")
    Hm = "( %s /\\ m e. %s )" % (H, S)
    p = P("knpival", "The least ` n ` with a non-Pi ` n ` -th binder body: the value of the "
          "intersection used by df-krtr for the number of a field's binders.")
    s1 = p.st("simp1", [], "( %s -> N e. _om )" % H)
    s2 = p.st("simp2", [], "( %s -> -. %s )" % (H, phi("N")))
    s3 = p.st("simp3", [], "( %s -> A. k e. N %s )" % (H, phi("k")))
    s4 = p.st("jca", [s1, s2], "( %s -> ( N e. _om /\\ -. %s ) )" % (H, phi("N")))
    c1 = p.st("!cong", [], "( n = N -> ( -. %s <-> -. %s ) )" % (phi("n"), phi("N")))
    e1 = p.st("elrab", [c1], "( N e. %s <-> ( N e. _om /\\ -. %s ) )" % (S, phi("N")))
    s5 = p.st("sylibr", [s4, e1], "( %s -> N e. %s )" % (H, S))
    s6 = p.st("intss1", [], "( N e. %s -> |^| %s C_ N )" % (S, S))
    s7 = p.st("syl", [s5, s6], "( %s -> |^| %s C_ N )" % (H, S))
    m1 = p.st("simpr", [], "( %s -> m e. %s )" % (Hm, S))
    c2 = p.st("!cong", [], "( n = m -> ( -. %s <-> -. %s ) )" % (phi("n"), phi("m")))
    e2 = p.st("elrab", [c2], "( m e. %s <-> ( m e. _om /\\ -. %s ) )" % (S, phi("m")))
    m2 = p.st("sylib", [m1, e2], "( %s -> ( m e. _om /\\ -. %s ) )" % (Hm, phi("m")))
    m3 = p.st("simpld", [m2], "( %s -> m e. _om )" % Hm)
    m4 = p.st("simprd", [m2], "( %s -> -. %s )" % (Hm, phi("m")))
    c3 = p.st("!cong", [], "( k = m -> ( %s <-> %s ) )" % (phi("k"), phi("m")))
    r1 = p.st("rspcv", [c3], "( m e. N -> ( A. k e. N %s -> %s ) )" % (phi("k"), phi("m")))
    r2 = p.st("com12", [r1], "( A. k e. N %s -> ( m e. N -> %s ) )" % (phi("k"), phi("m")))
    m5 = p.st("adantr", [s3], "( %s -> A. k e. N %s )" % (Hm, phi("k")))
    m6 = p.st("syl", [m5, r2], "( %s -> ( m e. N -> %s ) )" % (Hm, phi("m")))
    m7 = p.st("mtod", [m4, m6], "( %s -> -. m e. N )" % Hm)
    m8 = p.st("adantr", [s1], "( %s -> N e. _om )" % Hm)
    m9 = p.st("syl", [m8, p.st("nnon", [], "( N e. _om -> N e. On )")], "( %s -> N e. On )" % Hm)
    m10 = p.st("syl", [m3, p.st("nnon", [], "( m e. _om -> m e. On )")], "( %s -> m e. On )" % Hm)
    t1 = p.st("ontri1", [], "( ( N e. On /\\ m e. On ) -> ( N C_ m <-> -. m e. N ) )")
    m11 = p.st("syl2anc", [m9, m10, t1], "( %s -> ( N C_ m <-> -. m e. N ) )" % Hm)
    m12 = p.st("mpbird", [m7, m11], "( %s -> N C_ m )" % Hm)
    r3 = p.st("ralrimiva", [m12], "( %s -> A. m e. %s N C_ m )" % (H, S))
    i1 = p.st("ssint", [], "( N C_ |^| %s <-> A. m e. %s N C_ m )" % (S, S))
    s8 = p.st("sylibr", [r3, i1], "( %s -> N C_ |^| %s )" % (H, S))
    p.st("eqssd", [s7, s8], "( %s -> |^| %s = N )" % (H, S))
    p.done()


def parts_l(l):
    pa = pair(l)
    assert pa is not None, l
    t = numv(pa[0])
    if t == 0:
        return 0, ()
    if t in (1, 4):
        return t, (pa[1],)
    return t, pair(pa[1])


# ------------------------------------------------------------------ declarations and read-back
def enc_lvl(l):
    t = l[0]
    if t == "z":
        return "<. (/) , (/) >."
    if t == "s":
        return "<. 1o , %s >." % enc_lvl(l[1])
    if t == "p":
        return "<. 4o , %s >." % NUM(l[1])
    if t == "m":
        return "<. 2o , <. %s , %s >. >." % (enc_lvl(l[1]), enc_lvl(l[2]))
    if t == "i":
        return "<. 3o , <. %s , %s >. >." % (enc_lvl(l[1]), enc_lvl(l[2]))
    raise ValueError(l)


def enc_lst(ls):
    body = "<. (/) , (/) >."
    for k in reversed(range(len(ls))):
        body = "if ( i = %s , %s , %s )" % (NUM(k), enc_lvl(ls[k]), body)
    return "( i e. _om |-> %s )" % body


def enc_ex(e, sig):
    t = e[0]
    if t == "b":
        return "<. (/) , %s >." % NUM(e[1])
    if t == "S":
        return "<. 1o , %s >." % enc_lvl(e[1])
    if t == "c":
        return "<. 2o , <. %s , %s >. >." % (NUM(sig[e[1]]), enc_lst(e[2]))
    tg = {"a": "3o", "l": "4o", "P": "5o"}[t]
    return "<. %s , <. %s , %s >. >." % (tg, enc_ex(e[1], sig), enc_ex(e[2], sig))


def enc_decl(D, sig):
    (I, A), ((p, q), (lg, cs)) = D
    body = "(/)"
    for k in reversed(range(len(cs))):
        name, (C, f) = cs[k]
        body = "if ( x = %s , <. %s , <. %s , %s >. >. , %s )" % (NUM(k), NUM(sig[name]), enc_ex(C, sig), NUM(f), body)
    CS = "( x e. %s |-> %s )" % (NUM(len(cs)), body)
    return "<. <. %s , %s >. , <. <. %s , %s >. , <. %s , %s >. >. >." % (
        NUM(sig[I]), enc_ex(A, sig), NUM(p), NUM(q), NUM(lg), CS)


def read_lvl(s):
    t, ps = parts_l(s)
    if t == 0:
        return ("z",)
    if t == 1:
        return ("s", read_lvl(ps[0]))
    if t == 4:
        return ("p", numv(ps[0]))
    return ("m" if t == 2 else "i", read_lvl(ps[0]), read_lvl(ps[1]))


def read_list(s, n):
    """first n entries of a level list in normal form"""
    if s == US(0):
        return tuple(("p", q) for q in range(n))
    if s == US(1):
        return tuple(("p", q + 1) for q in range(n))
    v, M, B = mptparts(s)
    assert M == "_om", s
    out = []
    for q in range(n):
        cur = B
        while True:
            ip = ifparts(cur)
            if ip is None:
                out.append(read_lvl(cur))
                break
            ph, a, b = ip
            assert ph.split()[0] == v and ph.split()[1] == "=", s
            if numv(" ".join(ph.split()[2:])) == q:
                out.append(read_lvl(a))
                break
            cur = b
    return tuple(out)


def read_expr(s, unsig, nlev):
    t, ps = parts(s)
    if t == 0:
        return ("b", numv(ps[0]))
    if t == 1:
        return ("S", read_lvl(ps[0]))
    if t == 2:
        name = unsig[numv(ps[0])]
        return ("c", name, read_list(ps[1], nlev(name)))
    return ({3: "a", 4: "l", 5: "P"}[t], read_expr(ps[0], unsig, nlev), read_expr(ps[1], unsig, nlev))
