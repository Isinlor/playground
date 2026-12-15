#!/usr/bin/env python3
"""Step 5 smoke tests for Step 4c: the printed definitions df-kmrt and
df-kmrh (recursors of mutual blocks) evaluated in Metamath on Lean's mutual
blocks (mut_small.ndjson), with the normal forms read back and compared
with the export's recursor types and rule right sides.

For the block whose first former is NAME this proves ksmmNAMEtT:
( DC KMrt T ) = X for each former T and ksmmNAMEhJ: ( ( RC KMrh DC ) ` J ) = X'
for each constructor J, where DC encodes the block and RC maps the formers
to their recursors' names.  The evaluator is ksmoke's, extended by the
operations of k39tpl: the number of applications along a spine ( knapval ),
the spine's head ( KSp ), a constant's name, the choice of the target
former, and the names of an expression against the formers' names.

  python3 -I k39b.py [OUT.msrc [NAME...]]   generate the proofs
  python3 -I k39b.py --check lean.mm        compare the proved statements
                                            in lean.mm with the export"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

from kh import P, L
from kpre import NUM
import ksmoke as S
import k12tpl as KT
import k39tpl as MT
import recgen as R
from k26a import check, toksub, mm_statements, check_stmt, consts

EXPORT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "mut_small.ndjson")
TESTS = ["Tree", "A", "Q1"]
OP3 = ("nap", "ksp", "cname", "ifeq", "ifnmb", "ktg")
_pr0 = S.pr


def pr3(n, env):
    """ksmoke's template printing, with k39tpl's operations"""
    if isinstance(n, MT.Op3) and n.kind in OP3:
        k = n.kind
        if k == "ifnmb":
            e2 = {kk: vv for kk, vv in env.items() if kk != "o"}
            B, a, b = [pr3(x, env) for x in n.args]
            return "if ( ( ( KNm ` %s ) ` ( _om \\ ran ( o e. %s |-> %s ) ) ) = 1o , %s , %s )" % (B, pr3(MT.NF, e2), pr3(MT.I_(MT.o_), e2), a, b)
        a = [pr3(x, env) for x in n.args]
        if k == "nap":
            return "|^| { q e. _om | -. ( 1st ` ( %s KSp q ) ) = 3o }" % a[0]
        if k == "ksp":
            return "( %s KSp %s )" % (a[0], a[1])
        if k == "cname":
            return "( 1st ` ( 2nd ` %s ) )" % a[0]
        if k == "ktg":
            return "( KTg ` <. %s , %s >. )" % (a[0], a[1])
        return "if ( %s = %s , %s , %s )" % tuple(a)
    return _pr0(n, env)


S.pr = pr3


def block_names(ex, b):
    D, rnames, recs, nl = MT.block(ex, b)
    order = [I for I, _ in D[0]] + [cn for cn, _ in D[1][1]] + rnames
    for _, (A, q) in D[0]:
        consts(A, order)
    for _, (C, _) in D[1][1]:
        consts(C, order)
    sig = {nm: k for k, nm in enumerate(order)}
    return D, rnames, recs, nl, sig, order


def enc_block(D, sig):
    TSv, ((p, lg), CSv) = D
    body = "(/)"
    for k in reversed(range(len(TSv))):
        I, (A, q) = TSv[k]
        body = "if ( x = %s , <. %s , <. %s , %s >. >. , %s )" % (NUM(k), NUM(sig[I]), S.enc_ex(A, sig), NUM(q), body)
    TS = "( x e. %s |-> %s )" % (NUM(len(TSv)), body)
    body = "(/)"
    for k in reversed(range(len(CSv))):
        name, (C, (f, o)) = CSv[k]
        body = "if ( x = %s , <. %s , <. %s , <. %s , %s >. >. >. , %s )" % (NUM(k), NUM(sig[name]), S.enc_ex(C, sig), NUM(f), NUM(o), body)
    CS = "( x e. %s |-> %s )" % (NUM(len(CSv)), body)
    return "<. %s , <. <. %s , %s >. , %s >. >." % (TS, NUM(p), NUM(lg), CS)


def enc_recs(rnames, sig):
    body = "(/)"
    for k in reversed(range(len(rnames))):
        body = "if ( x = %s , %s , %s )" % (NUM(k), NUM(sig[rnames[k]]), body)
    return "( x e. %s |-> %s )" % (NUM(len(rnames)), body)


class EvM(S.Ev):
    """ksmoke's evaluator with k39tpl's operations"""

    def _ev(self, n, env, T):
        if isinstance(n, MT.Op3) and n.kind in OP3:
            return getattr(self, "ev_" + n.kind)(n, env, T)
        return S.Ev._ev(self, n, env, T)

    def kspv(self, X, c):
        """( X KSp NUM(c) ) for an expression value X: (value, label)"""
        key = ("kspv", X, c)
        if key in self.memo:
            return self.memo[key]
        T = "( %s KSp %s )" % (X, NUM(c))
        if c == 0:
            r = (X, self.st("ksp0", [self.isset(X)], "%s = %s" % (T, X)))
        else:
            Nc1 = NUM(c - 1)
            l1 = self.c_ov(X, "KSp", NUM(c), X, "suc %s" % Nc1, None, self.unf(c))
            F = "( 1st ` ( 2nd ` %s ) )" % X
            x = self.st("kspsuc", [self.isset(X)], "( %s e. _om -> ( %s KSp suc %s ) = ( %s KSp %s ) )" % (Nc1, X, Nc1, F, Nc1))
            l2 = self.st("ax-mp", [self.nn(c - 1), x], "( %s KSp suc %s ) = ( %s KSp %s )" % (X, Nc1, F, Nc1))
            TG, rest = S.pair(X)
            fa, ar = S.pair(rest)
            l3a = self.st("op2nd", [self.isset(TG), self.isset(rest)], "( 2nd ` %s ) = %s" % (X, rest))
            l3b = self.st("op1st", [self.isset(fa), self.isset(ar)], "( 1st ` %s ) = %s" % (rest, fa))
            l3 = self.tr(F, "( 1st ` %s )" % rest, fa, self.c_fv("1st", "( 2nd ` %s )" % X, "1st", rest, None, l3a), l3b)
            l4 = self.c_ov(F, "KSp", Nc1, fa, Nc1, l3, None)
            v, l5 = self.kspv(fa, c - 1)
            cur = self.tr(T, "( %s KSp suc %s )" % (X, Nc1), "( %s KSp %s )" % (F, Nc1), l1, l2)
            cur = self.tr(T, "( %s KSp %s )" % (F, Nc1), "( %s KSp %s )" % (fa, Nc1), cur, l4)
            r = (v, self.tr(T, "( %s KSp %s )" % (fa, Nc1), v, cur, l5))
        self.memo[key] = r
        return r

    def tag_of_ksp(self, X, c):
        """( 1st ` ( X KSp NUM(c) ) ) = NUM(tag): (tag, label)"""
        V, lk = self.kspv(X, c)
        K = "( %s KSp %s )" % (X, NUM(c))
        TG, rest = S.pair(V)
        l1 = self.c_fv("1st", K, "1st", V, None, lk)
        l2 = self.st("op1st", [self.isset(TG), self.isset(rest)], "( 1st ` %s ) = %s" % (V, TG))
        return S.numv(TG), self.tr("( 1st ` %s )" % K, "( 1st ` %s )" % V, TG, l1, l2)

    def ev_ksp(self, n, env, T):
        a, va, la = self.ev(n.args[0], env)
        b, vb, lb = self.ev(n.args[1], env)
        l1 = self.c_ov(a, "KSp", b, va, vb, la, lb)
        v, l2 = self.kspv(va, S.numv(vb))
        return v, self.tr(T, "( %s KSp %s )" % (va, vb), v, l1, l2)

    def ev_nap(self, n, env, T):
        a, E, la = self.ev(n.args[0], env)
        phi = lambda x: "( 1st ` ( %s KSp %s ) ) = 3o" % (E, x)
        T1 = "|^| { q e. _om | -. %s }" % phi("q")
        l1 = None
        if la is not None:
            l1 = self.st("!cong", [], "( %s = %s -> %s = %s )" % (a, E, T, T1))
            l1 = self.st("ax-mp", [la, l1], "%s = %s" % (T, T1))
        c = 0
        while True:
            tg, lt = self.tag_of_ksp(E, c)
            if tg != 3:
                break
            c += 1
        K1 = "( 1st ` ( %s KSp %s ) )" % (E, NUM(c))
        bi = self.st("eqeq1i", [lt], "( %s = 3o <-> %s = 3o )" % (K1, NUM(tg)))
        notap = self.st("mtbir", [self.neq(tg, 3), bi], "-. %s" % phi(NUM(c)))
        R_ = self.st("ral0", [], "A. k e. (/) %s" % phi("k"))
        for m in range(c):
            Nm = NUM(m)
            _, pm = self.tag_of_ksp(E, m)
            U = "( %s u. { %s } )" % (Nm, Nm)
            h = self.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (Nm, phi("k"), phi(Nm)))
            x = self.st("ralunsn", [h], "( %s e. _V -> ( A. k e. %s %s <-> ( A. k e. %s %s /\\ %s ) ) )" % (Nm, U, phi("k"), Nm, phi("k"), phi(Nm)))
            x = self.st("ax-mp", [self.isset(Nm), x], "( A. k e. %s %s <-> ( A. k e. %s %s /\\ %s ) )" % (U, phi("k"), Nm, phi("k"), phi(Nm)))
            y = self.st("pm3.2i", [R_, pm], "( A. k e. %s %s /\\ %s )" % (Nm, phi("k"), phi(Nm)))
            z = self.st("mpbir", [y, x], "A. k e. %s %s" % (U, phi("k")))
            ds = self.st("eqcomi", [self.st("df-suc", [], "suc %s = %s" % (Nm, U))], "%s = suc %s" % (U, Nm))
            du = self.tr(U, "suc %s" % Nm, NUM(m + 1), ds, self.fold(m + 1))
            q = self.st("raleqi", [du], "( A. k e. %s %s <-> A. k e. %s %s )" % (U, phi("k"), NUM(m + 1), phi("k")))
            R_ = self.st("mpbi", [z, q], "A. k e. %s %s" % (NUM(m + 1), phi("k")))
        x = self.st("knapval", [], "( ( %s e. _om /\\ -. %s /\\ A. k e. %s %s ) -> %s = %s )" % (NUM(c), phi(NUM(c)), NUM(c), phi("k"), T1, NUM(c)))
        l2 = self.st("mp3an", [self.nn(c), notap, R_, x], "%s = %s" % (T1, NUM(c)))
        return NUM(c), self.tr(T, T1, NUM(c), l1, l2)

    def ev_cname(self, n, env, T):
        a, va, la = self.ev(n.args[0], env)
        TG, rest = S.pair(va)
        c, us = S.pair(rest)
        l1 = self.c_fv("1st", "( 2nd ` %s )" % a, "1st", "( 2nd ` %s )" % va, None, self.c_fv("2nd", a, "2nd", va, None, la))
        l2 = self.st("op2nd", [self.isset(TG), self.isset(rest)], "( 2nd ` %s ) = %s" % (va, rest))
        l2 = self.c_fv("1st", "( 2nd ` %s )" % va, "1st", rest, None, l2)
        l3 = self.st("op1st", [self.isset(c), self.isset(us)], "( 1st ` %s ) = %s" % (rest, c))
        cur = self.tr(T, "( 1st ` ( 2nd ` %s ) )" % va, "( 1st ` %s )" % rest, l1, l2)
        return c, self.tr(T, "( 1st ` %s )" % rest, c, cur, l3)

    def ev_ktg(self, n, env, T):
        """KTg unfolded by ktgval, then the seqom evaluated"""
        a, va, la = self.ev(n.args[0], env)
        b, vb, lb = self.ev(n.args[1], env)
        t_old, v, l_old = self.ev(MT.KTG_SEQ(n.args[1]), env)
        x = self.st("ktgval", [], "( ( %s e. _V /\\ %s e. _V ) -> %s = %s )" % (a, b, T, t_old))
        sa = self.isset(a) if la is None else self.st("eqeltri", [la, self.isset(va)], "%s e. _V" % a)
        sb = self.isset(b) if lb is None else self.st("eqeltri", [lb, self.isset(vb)], "%s e. _V" % b)
        h = self.st("pm3.2i", [sa, sb], "( %s e. _V /\\ %s e. _V )" % (a, b))
        lk = self.st("ax-mp", [h, x], "%s = %s" % (T, t_old))
        return v, self.tr(T, t_old, v, lk, l_old)

    def ev_ifeq(self, n, env, T):
        A_, B_, C_, E_ = n.args
        a, va, la = self.ev(A_, env)
        b, vb, lb = self.ev(B_, env)
        ph = "%s = %s" % (a, b)
        ok, l = self.decide("%s = %s" % (va, vb))
        if la is not None or lb is not None:
            eqv = self.st("eqeq12i", [self.refl(a, la), self.refl(b, lb)], "( %s <-> %s = %s )" % (ph, va, vb))
            l = self.st("mpbir" if ok else "mtbir", [l, eqv], ph if ok else "-. %s" % ph)
        tenv = {kk: vv[0] for kk, vv in env.items()}
        if ok:
            br = C_
            x = self.st("iftrue", [], "( %s -> %s = %s )" % (ph, T, S.pr(C_, tenv)))
        else:
            br = E_
            x = self.st("iffalse", [], "( -. %s -> %s = %s )" % (ph, T, S.pr(E_, tenv)))
        l1 = self.st("ax-mp", [l, x], "%s = %s" % (T, S.pr(br, tenv)))
        t2, v2, l2 = self.ev(br, env)
        return v2, self.tr(T, t2, v2, l1, l2)

    # ---------------- the names of an expression against the formers' names
    def ns_parts(self, env):
        """the name set ( _om \\ ran ( o e. NF |-> I(o) ) ) printed, its evaluated domain and the formers' names"""
        tenv = {kk: vv[0] for kk, vv in env.items() if kk != "o"}
        NFt = S.pr(MT.NF, tenv)
        It = S.pr(MT.I_(MT.o_), tenv)
        F = "( o e. %s |-> %s )" % (NFt, It)
        NS = "( _om \\ ran %s )" % F
        return NS, F, NFt, It

    def name_in_ns(self, c, NS, F, NFt, It, env):
        """(truth, label of NUM(c) e. NS or of its negation)"""
        A_ = NUM(c)
        e2 = {kk: vv for kk, vv in env.items() if kk != "o"}
        _, vnf, lnf = self.ev(MT.NF, e2)
        n = S.numv(vnf)
        Xo = lambda o: S.pr(MT.I_(MT.o_), dict({kk: vv[0] for kk, vv in e2.items()}, o=o))
        vals = []
        for o in range(n):
            _, vo, lo = self.ev(MT.I_(MT.o_), dict(e2, o=(NUM(o), NUM(o), None)))
            vals.append((S.numv(vo), lo))
        st = "%s e. %s" % (A_, NS)
        RN = "ran %s" % F
        el = self.st("elrnmpt", [self.st("eqid", [], "%s = %s" % (F, F))], "( %s e. _V -> ( %s e. %s <-> E. o e. %s %s = %s ) )" % (A_, A_, RN, NFt, A_, It))
        el = self.st("ax-mp", [self.isset(A_), el], "( %s e. %s <-> E. o e. %s %s = %s )" % (A_, RN, NFt, A_, It))
        dif = self.st("eldif", [], "( %s <-> ( %s e. _om /\\ -. %s e. %s ) )" % (st, A_, A_, RN))
        EX = "E. o e. %s %s = %s" % (NFt, A_, It)
        hit = [o for o, (v, _) in enumerate(vals) if v == c]
        if hit:
            o0 = hit[0]
            v0, lo = vals[o0]
            X0 = Xo(NUM(o0))
            eq = self.st("eqcomi", [lo], "%s = %s" % (A_, X0)) if lo is not None else self.st("eqid", [], "%s = %s" % (A_, A_))
            h = self.st("!cong", [], "( o = %s -> ( %s = %s <-> %s = %s ) )" % (NUM(o0), A_, It, A_, X0))
            r = self.st("rspcev", [h], "( ( %s e. %s /\\ %s = %s ) -> %s )" % (NUM(o0), NFt, A_, X0, EX))
            mem = self.lt(o0, n) if lnf is None else self.st("eleqtrri", [self.lt(o0, n), lnf], "%s e. %s" % (NUM(o0), NFt))
            ex = self.st("mp2an", [mem, eq, r], EX)
            inr = self.st("mpbir", [ex, el], "%s e. %s" % (A_, RN))
            nn_ = self.st("intnan", [self.st("notnoti", [inr], "-. -. %s e. %s" % (A_, RN))], "-. ( %s e. _om /\\ -. %s e. %s )" % (A_, A_, RN))
            return False, self.st("mtbir", [nn_, dif], "-. %s" % st)
        ph = lambda o: "-. %s = %s" % (A_, Xo(o))
        R_ = self.st("ral0", [], "A. o e. (/) %s" % ph("o"))
        for m in range(n):
            Nm = NUM(m)
            vm, lm = vals[m]
            ne = self.neq(c, vm)
            if lm is not None:
                bi = self.st("eqeq2i", [lm], "( %s = %s <-> %s = %s )" % (A_, Xo(Nm), A_, NUM(vm)))
                ne = self.st("mtbir", [ne, bi], ph(Nm))
            U = "( %s u. { %s } )" % (Nm, Nm)
            hh = self.st("!cong", [], "( o = %s -> ( %s <-> %s ) )" % (Nm, ph("o"), ph(Nm)))
            x = self.st("ralunsn", [hh], "( %s e. _V -> ( A. o e. %s %s <-> ( A. o e. %s %s /\\ %s ) ) )" % (Nm, U, ph("o"), Nm, ph("o"), ph(Nm)))
            x = self.st("ax-mp", [self.isset(Nm), x], "( A. o e. %s %s <-> ( A. o e. %s %s /\\ %s ) )" % (U, ph("o"), Nm, ph("o"), ph(Nm)))
            y = self.st("pm3.2i", [R_, ne], "( A. o e. %s %s /\\ %s )" % (Nm, ph("o"), ph(Nm)))
            z = self.st("mpbir", [y, x], "A. o e. %s %s" % (U, ph("o")))
            ds = self.st("eqcomi", [self.st("df-suc", [], "suc %s = %s" % (Nm, U))], "%s = suc %s" % (U, Nm))
            du = self.tr(U, "suc %s" % Nm, NUM(m + 1), ds, self.fold(m + 1))
            q = self.st("raleqi", [du], "( A. o e. %s %s <-> A. o e. %s %s )" % (U, ph("o"), NUM(m + 1), ph("o")))
            R_ = self.st("mpbi", [z, q], "A. o e. %s %s" % (NUM(m + 1), ph("o")))
        if lnf is not None:
            q = self.st("raleqi", [lnf], "( A. o e. %s %s <-> A. o e. %s %s )" % (NFt, ph("o"), NUM(n), ph("o")))
            R_ = self.st("mpbir", [R_, q], "A. o e. %s %s" % (NFt, ph("o")))
        rn = self.st("ralnex", [], "( A. o e. %s %s <-> -. %s )" % (NFt, ph("o"), EX))
        nex = self.st("mpbi", [R_, rn], "-. %s" % EX)
        nin = self.st("mtbir", [nex, el], "-. %s e. %s" % (A_, RN))
        return True, self.st("mpbir", [self.st("pm3.2i", [self.nn(c), nin], "( %s e. _om /\\ -. %s e. %s )" % (A_, A_, RN)), dif], st)

    def ns_pw(self, NS, F):
        key = ("nspw", NS)
        if key not in self.memo:
            om = self.st("omex", [], "_om e. _V")
            ss = self.st("difss", [], "%s C_ _om" % NS)
            ep = self.st("ax-mp", [om, self.st("elpw2g", [], "( _om e. _V -> ( %s e. ~P _om <-> %s C_ _om ) )" % (NS, NS))], "( %s e. ~P _om <-> %s C_ _om )" % (NS, NS))
            self.memo[key] = self.st("mpbir", [ss, ep], "%s e. ~P _om" % NS)
        return self.memo[key]

    def knm_ns(self, e, nsinfo, env):
        """( ( KNm ` e ) ` NS ) for an expression value e: (value, label)"""
        NS, F, NFt, It = nsinfo
        key = ("knmns", e, NS)
        if key in self.memo:
            return self.memo[key]
        T = "( ( KNm ` %s ) ` %s )" % (e, NS)
        t, ps = S.parts(e)
        pre = "( %s e. ~P _om -> " % NS
        if t <= 1:
            x = self.st("knm%sv" % S.TAGL[t], self.comp_hyps(e), pre + "%s = 1o )" % T)
            r = ("1o", self.st("ax-mp", [self.ns_pw(NS, F), x], "%s = 1o" % T))
        elif t == 2:
            ifs = "if ( %s e. %s , 1o , (/) )" % (ps[0], NS)
            x = self.st("knmcv", self.comp_hyps(e), pre + "%s = %s )" % (T, ifs))
            l1 = self.st("ax-mp", [self.ns_pw(NS, F), x], "%s = %s" % (T, ifs))
            ok, lc = self.name_in_ns(S.numv(ps[0]), NS, F, NFt, It, env)
            if ok:
                v = "1o"
                l2 = self.st("ax-mp", [lc, self.st("iftrue", [], "( %s e. %s -> %s = 1o )" % (ps[0], NS, ifs))], "%s = 1o" % ifs)
            else:
                v = "(/)"
                l2 = self.st("ax-mp", [lc, self.st("iffalse", [], "( -. %s e. %s -> %s = (/) )" % (ps[0], NS, ifs))], "%s = (/)" % ifs)
            r = (v, self.tr(T, ifs, v, l1, l2))
        else:
            A_, B_ = ps
            XA = "( ( KNm ` %s ) ` %s )" % (A_, NS)
            XB = "( ( KNm ` %s ) ` %s )" % (B_, NS)
            cond = "( %s = 1o /\\ %s = 1o )" % (XA, XB)
            ifs = "if ( %s , 1o , (/) )" % cond
            x = self.st("knm%sv" % S.TAGL[t], self.comp_hyps(e), pre + "%s = %s )" % (T, ifs))
            l1 = self.st("ax-mp", [self.ns_pw(NS, F), x], "%s = %s" % (T, ifs))
            va, la = self.knm_ns(A_, nsinfo, env)
            vb, lb = self.knm_ns(B_, nsinfo, env)
            ba = self.st("eqeq1i", [la], "( %s = 1o <-> %s = 1o )" % (XA, va))
            bb = self.st("eqeq1i", [lb], "( %s = 1o <-> %s = 1o )" % (XB, vb))
            cond2 = "( %s = 1o /\\ %s = 1o )" % (va, vb)
            bi = self.st("anbi12i", [ba, bb], "( %s <-> %s )" % (cond, cond2))
            ifs2 = "if ( %s , 1o , (/) )" % cond2
            l2 = self.st("ifbieq12i", [bi, self.st("eqid", [], "1o = 1o"), self.st("eqid", [], "(/) = (/)")], "%s = %s" % (ifs, ifs2))
            v, l3 = self.ifsel(ifs2)
            cur = self.tr(T, ifs, ifs2, l1, l2)
            r = (v, self.tr(T, ifs2, v, cur, l3))
        self.memo[key] = r
        return r

    def ev_ifnmb(self, n, env, T):
        Bn, an, bn = n.args
        b, vb, lb = self.ev(Bn, env)
        nsinfo = self.ns_parts(env)
        NS = nsinfo[0]
        C0 = "( ( KNm ` %s ) ` %s )" % (b, NS)
        lK = self.c_fv("KNm", b, "KNm", vb, None, lb)
        lC = self.c_fv("( KNm ` %s )" % b, NS, "( KNm ` %s )" % vb, NS, lK, None)
        cv, lc2 = self.knm_ns(vb, nsinfo, env)
        lC = self.tr(C0, "( ( KNm ` %s ) ` %s )" % (vb, NS), cv, lC, lc2)
        tenv = {kk: vv[0] for kk, vv in env.items()}
        if cv == "1o":
            br = an
            x = self.st("iftrue", [], "( %s = 1o -> %s = %s )" % (C0, T, S.pr(an, tenv)))
            l1 = self.st("ax-mp", [lC, x], "%s = %s" % (T, S.pr(an, tenv)))
        else:
            assert cv == "(/)", cv
            br = bn
            bi = self.st("eqeq1i", [lC], "( %s = 1o <-> (/) = 1o )" % C0)
            ne = self.st("mtbir", [self.neq(0, 1), bi], "-. %s = 1o" % C0)
            x = self.st("iffalse", [], "( -. %s = 1o -> %s = %s )" % (C0, T, S.pr(bn, tenv)))
            l1 = self.st("ax-mp", [ne, x], "%s = %s" % (T, S.pr(bn, tenv)))
        t2, v2, l2 = self.ev(br, env)
        return v2, self.tr(T, t2, v2, l1, l2)


def gen_knapval():
    """the least ` n ` with a non-application spine head, as knpival"""
    phi = lambda x: "( 1st ` ( E KSp %s ) ) = 3o" % x
    H = "( N e. _om /\\ -. %s /\\ A. k e. N %s )" % (phi("N"), phi("k"))
    Sx = "{ q e. _om | -. %s }" % phi("q")
    Hm = "( %s /\\ m e. %s )" % (H, Sx)
    p = P("knapval", "The least ` n ` whose ` n ` -th spine head is not an application: the value of the intersection used by df-kmrt for the number of a codomain's arguments.")
    s1 = p.st("simp1", [], "( %s -> N e. _om )" % H)
    s2 = p.st("simp2", [], "( %s -> -. %s )" % (H, phi("N")))
    s3 = p.st("simp3", [], "( %s -> A. k e. N %s )" % (H, phi("k")))
    s4 = p.st("jca", [s1, s2], "( %s -> ( N e. _om /\\ -. %s ) )" % (H, phi("N")))
    c1 = p.st("!cong", [], "( q = N -> ( -. %s <-> -. %s ) )" % (phi("q"), phi("N")))
    e1 = p.st("elrab", [c1], "( N e. %s <-> ( N e. _om /\\ -. %s ) )" % (Sx, phi("N")))
    s5 = p.st("sylibr", [s4, e1], "( %s -> N e. %s )" % (H, Sx))
    s7 = p.st("syl", [s5, p.st("intss1", [], "( N e. %s -> |^| %s C_ N )" % (Sx, Sx))], "( %s -> |^| %s C_ N )" % (H, Sx))
    m1 = p.st("simpr", [], "( %s -> m e. %s )" % (Hm, Sx))
    c2 = p.st("!cong", [], "( q = m -> ( -. %s <-> -. %s ) )" % (phi("q"), phi("m")))
    e2 = p.st("elrab", [c2], "( m e. %s <-> ( m e. _om /\\ -. %s ) )" % (Sx, phi("m")))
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
    r3 = p.st("ralrimiva", [m12], "( %s -> A. m e. %s N C_ m )" % (H, Sx))
    i1 = p.st("ssint", [], "( N C_ |^| %s <-> A. m e. %s N C_ m )" % (Sx, Sx))
    s8 = p.st("sylibr", [r3, i1], "( %s -> N C_ |^| %s )" % (H, Sx))
    p.st("eqssd", [s7, s8], "( %s -> |^| %s = N )" % (H, Sx))
    p.done()


def find_block(ex, name):
    for b in ex.blocks:
        if ex.names[b["types"][0]["name"]] == name:
            return b
    raise KeyError(name)


def expected(ex, b, recs, rnames, D):
    """the export's recursor types and rule right sides, by former and by constructor"""
    tys, rhs = [], {}
    rule_ix = {}
    for jj, (cn, (C, (f, o))) in enumerate(D[1][1]):
        rule_ix.setdefault(o, []).append(jj)
    for o, rn in enumerate(rnames):
        rec = recs[rn]
        rl = [ex.names[x] for x in rec["levelParams"]]
        tys.append(KT.zeta(R.lp_index(ex.expr(rec["type"]), rl)))
        for jj, er in zip(rule_ix.get(o, []), rec["rules"]):
            rhs[jj] = KT.zeta(R.lp_index(ex.expr(er["rhs"]), rl))
    return tys, rhs


def gen(name, ex):
    b = find_block(ex, name)
    D, rnames, recs, nl, sig, order = block_names(ex, b)
    unsig = {k: nm for nm, k in sig.items()}

    def nlev(nm):
        return nl[nm] if nm in nl else len(ex.consts[nm]["lps"])
    tys, rhs = expected(ex, b, recs, rnames, D)
    DC = enc_block(D, sig)
    RC = enc_recs(rnames, sig)
    tag = "ksmm" + name.replace(".", "")
    RTD = toksub(MT.RTM.pr(), "d", "D")
    for t in range(len(rnames)):
        T = NUM(t)
        th = "%st%dh" % (tag, t)
        p = P(th, "Evaluation of the recursor type ` KMrt ` (df-kmrt) at the encoding of Lean's mutual block "
              "` %s ` and former %d (Step 5 smoke test, under a hypothesis naming the encoding)." % (name, t),
              hyps=["%s.1 |- D = %s" % (th, DC)])
        ev = EvM(p, DC, th + ".1")
        RTT = toksub(RTD, "t", T)
        _, X, lab = ev.ev(MT.RTM, {"d": ("D", DC, th + ".1"), "t": (T, T, None)})
        check(X, unsig, nlev, tys[t], "%s former %d type" % (name, t))
        h1 = p.st("!cong", [], "( d = D -> %s = %s )" % (MT.RTM.pr(), RTD))
        h2 = p.st("!cong", [], "( t = %s -> %s = %s )" % (T, RTD, RTT))
        df = p.st("df-kmrt", [], MT.DF_KMRT)
        x = p.st("ovmpo", [h1, h2, df, ev.isset(RTT)], "( ( D e. _V /\\ %s e. _om ) -> ( D KMrt %s ) = %s )" % (T, T, RTT))
        de = p.st("eqeltri", [th + ".1", p.st("opex", [], "%s e. _V" % DC)], "D e. _V")
        a = p.st("mp2an", [de, ev.nn(t), x], "( D KMrt %s ) = %s" % (T, RTT))
        p.st("eqtri", [a, lab], "( D KMrt %s ) = %s" % (T, X))
        p.done()
        p = P("%st%d" % (tag, t), "The recursor type ` KMrt ` (df-kmrt) at the encoding of Lean's mutual block "
              "` %s ` and former %d is the encoding of that recursor's type in Lean's export (Step 5 smoke test)." % (name, t))
        e = p.st("eqid", [], "%s = %s" % (DC, DC))
        p.st(th, [e], "( %s KMrt %s ) = %s" % (DC, T, X))
        p.done()
    M0 = "( j e. _om |-> %s )" % MT.RHM.pr()
    M1 = toksub(M0, "r", RC)
    M2 = toksub(M1, "d", "D")
    for jj in range(len(D[1][1])):
        J = NUM(jj)
        th = "%sh%dh" % (tag, jj)
        p = P(th, "Evaluation of the recursor rule ` KMrh ` (df-kmrh) at the encoding of Lean's mutual block "
              "` %s ` and constructor %d (Step 5 smoke test, under a hypothesis naming the encoding)." % (name, jj),
              hyps=["%s.1 |- D = %s" % (th, DC)])
        ev = EvM(p, DC, th + ".1")
        B2 = S.pr(MT.RHM, {"d": "D", "j": J, "r": RC})
        env = {"d": ("D", DC, th + ".1"), "j": (J, J, None), "r": (RC, RC, None)}
        _, X, lab = ev.ev(MT.RHM, env)
        check(X, unsig, nlev, rhs[jj], "%s rule %d" % (name, jj))
        h1 = p.st("!cong", [], "( r = %s -> %s = %s )" % (RC, M0, M1))
        h2 = p.st("!cong", [], "( d = D -> %s = %s )" % (M1, M2))
        df = p.st("df-kmrh", [], MT.DF_KMRH)
        om = p.st("omex", [], "_om e. _V")
        x = p.st("ovmpo", [h1, h2, df, p.st("mptex", [om], "%s e. _V" % M2)],
                 "( ( %s e. _V /\\ D e. _V ) -> ( %s KMrh D ) = %s )" % (RC, RC, M2))
        de = p.st("eqeltri", [th + ".1", p.st("opex", [], "%s e. _V" % DC)], "D e. _V")
        a = p.st("mp2an", [ev.isset(RC), de, x], "( %s KMrh D ) = %s" % (RC, M2))
        a = p.st("fveq1i", [a], "( ( %s KMrh D ) ` %s ) = ( %s ` %s )" % (RC, J, M2, J))
        body = M2[len("( j e. _om |-> "):-2]
        assert toksub(body, "j", J) == B2
        hj = p.st("!cong", [], "( j = %s -> %s = %s )" % (J, body, B2))
        f = p.st("fvmpt", [hj, p.st("eqid", [], "%s = %s" % (M2, M2)), ev.isset(B2)],
                 "( %s e. _om -> ( %s ` %s ) = %s )" % (J, M2, J, B2))
        f = p.st("ax-mp", [ev.nn(jj), f], "( %s ` %s ) = %s" % (M2, J, B2))
        a = p.st("eqtri", [a, f], "( ( %s KMrh D ) ` %s ) = %s" % (RC, J, B2))
        p.st("eqtri", [a, lab], "( ( %s KMrh D ) ` %s ) = %s" % (RC, J, X))
        p.done()
        p = P("%sh%d" % (tag, jj), "The recursor rule ` KMrh ` (df-kmrh) at the encoding of Lean's mutual block "
              "` %s ` and constructor %d is the encoding of the rule's right side in Lean's export "
              "(Step 5 smoke test)." % (name, jj))
        e = p.st("eqid", [], "%s = %s" % (DC, DC))
        p.st(th, [e], "( ( %s KMrh %s ) ` %s ) = %s" % (RC, DC, J, X))
        p.done()


def check_mm(path, names):
    """read the smoke tests back from a built lean.mm and compare with the export"""
    ex = R.Export(EXPORT)
    sts = mm_statements(path, "ksmm")
    n = 0
    for name in names:
        b = find_block(ex, name)
        D, rnames, recs, nl, sig, order = block_names(ex, b)
        unsig = {k: nm for nm, k in sig.items()}

        def nlev(nm):
            return nl[nm] if nm in nl else len(ex.consts[nm]["lps"])
        tys, rhs = expected(ex, b, recs, rnames, D)
        DC = enc_block(D, sig)
        RC = enc_recs(rnames, sig)
        tag = "ksmm" + name.replace(".", "")
        for t in range(len(rnames)):
            check_stmt(sts, "%st%d" % (tag, t), "( %s KMrt %s )" % (DC, NUM(t)), unsig, nlev, tys[t])
            n += 1
        for jj in range(len(D[1][1])):
            check_stmt(sts, "%sh%d" % (tag, jj), "( ( %s KMrh %s ) ` %s )" % (RC, DC, NUM(jj)), unsig, nlev, rhs[jj])
            n += 1
    print("Step 4c smoke tests in %s: %d statements agree with %s" % (path, n, os.path.basename(EXPORT)))


def main(out, names):
    ex = R.Export(EXPORT)
    gen_knapval()
    for nm in names:
        gen(nm, ex)
    with open(out, "w") as f:
        f.write("\n".join(L) + "\n")


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "--check":
        check_mm(sys.argv[2], sys.argv[3:] or TESTS)
    else:
        main(sys.argv[1] if len(sys.argv) > 1 else "k39b.msrc", sys.argv[2:] or TESTS)
