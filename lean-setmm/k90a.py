#!/usr/bin/env python3
"""Step 4e, a structure with fields (k90a): the prelude extended by Lean's
Subtype, with its projections and its eta and reduction entries, lies in
KEnvF.

` kadmsubt ` proves the admissibility clause ` ADMS ` of ` df-kenvf ` (k58)
for the encoding of

    structure Subtype {a : Sort u} (p : a -> Prop) where
      val : a
      property : p val

at the prelude ` KPrl ` , with names 16 (Subtype), 17 (Subtype.mk), 18
(Subtype.rec) and the projection names 19 (Subtype.val) and 20
(Subtype.property); ` kenvfsubt ` : the extension (the inductive type, the
two projection constants, the eta entry and the two reduction entries) is
in KEnvF; ` kconssubt ` : no closed term of the extension has type
` forall A : Prop , A ` .  Subtype is the first structure of the smoke tests
with fields: a dependent second field in ` Prop ` , two parameters, one of
them a predicate, and the sort ` max 1 u ` .  The declaration is Lean 4.36.0's
export of Subtype ( INDS.ndjson.xz , read by k26a's ` decl ` and encoded by
ksmoke's ` enc_decl ` ) with k38's two changes of notation (the level list
of Subtype inside the constructor's type written ( z e. _om |-> <. 4o , z >. ) ,
the constructor map binding ` y ` ).  Writes k90a.msrc."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

import kh
from kh import P
from kpre import NUM, term_end
import ksmoke as S
import kasm
from kind import tstr
import gen4d
import k26a
import k58
import k89a
from k6b import FJ
del kh.L[:]

EXPORT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "INDS.ndjson.xz")
I_S, I_MK, R_S, I_VAL, I_PROP = 16, 17, 18, 19, 20
SIG = {"Subtype": I_S, "Subtype.mk": I_MK, "Subtype.rec": R_S}
ZLIST = k89a.ZLIST
SU1 = "<. 1o , <. 4o , (/) >. >."
PRED = "<. 5o , <. <. (/) , (/) >. , <. 1o , <. (/) , (/) >. >. >. >."
SORT = "<. 1o , <. 2o , <. <. 1o , <. (/) , (/) >. >. , <. 4o , (/) >. >. >. >."
A_S = "<. 5o , <. %s , <. 5o , <. %s , %s >. >. >. >." % (SU1, PRED, SORT)
HEAD = "<. 3o , <. <. 3o , <. <. 2o , <. %s , %s >. >. , <. (/) , 3o >. >. >. , <. (/) , 2o >. >. >." % (NUM(I_S), ZLIST)
C_MK = "<. 5o , <. %s , <. 5o , <. %s , <. 5o , <. <. (/) , 1o >. , <. 5o , <. <. 3o , <. <. (/) , 1o >. , <. (/) , (/) >. >. >. , %s >. >. >. >. >. >. >. >." % (SU1, PRED, HEAD)
CS_S = "( y e. 1o |-> if ( y = (/) , <. %s , <. %s , 2o >. >. , (/) ) )" % (NUM(I_MK), C_MK)
DC = "<. <. %s , %s >. , <. <. 2o , (/) >. , <. 1o , %s >. >. >." % (NUM(I_S), A_S, CS_S)
NMAP = "( y e. 2o |-> if ( y = (/) , %s , %s ) )" % (NUM(I_VAL), NUM(I_PROP))
SUBST = {"D": DC, "E": "KPrl", "R": NUM(R_S), "L": "1o", "M": "2o", "N": NMAP}
ADMT = kasm.tinst(k58.ADMS_t, SUBST)


def check_export():
    """DC is the export's Subtype up to the two changes of notation"""
    ex = gen4d.load(EXPORT)
    D, sig, order, nlev, ty, rhs, rname = k26a.decl(ex, "Subtype")
    assert order == ["Subtype", "Subtype.mk", "Subtype.rec"], order
    DC0 = S.enc_decl(D, SIG)
    LU = "( i e. _om |-> if ( i = (/) , <. 4o , (/) >. , <. (/) , (/) >. ) )"
    assert DC0.count(LU) == 1
    d = DC0.replace(LU, ZLIST).replace("( x e. 1o |-> if ( x = (/) ,", "( y e. 1o |-> if ( y = (/) ,")
    assert d == DC, (DC0, DC)


D1 = "( _om ^m _om )"


def kev_at(T, x):
    """L for T = ( ( KEv ` L ) ` x ) , else None"""
    tk = T.split()
    if tk[:4] != ["(", "(", "KEv", "`"] or term_end(tk, 0) != len(tk):
        return None
    e = term_end(tk, 1)
    if tk[e:] != ["`", x, ")"]:
        return None
    return " ".join(tk[4:e - 1])


class AdT(k89a.AdS):
    """k89a's evaluator with the inequality of pairs and inclusions of a numeral in itself ( k59 ) , levels at a
    valuation ( successor and maximum : kevsv , kevmv ) and ranges of maps on 1o ( fmptsng , rnsnop )"""

    def _isset(self, s):
        tk = s.split()
        if tk[0] == "{" and term_end(tk, 0) == len(tk) and "|" not in tk:
            n = len(S.split0(tk[1:-1], ","))
            if n > 1:
                return self.st({2: "prex", 3: "tpex"}[n], [], "%s e. _V" % s)
        return k89a.AdS._isset(self, s)

    def kev_eq(self, x, L):
        """( ( x e. D1 -> ( ( KEv ` L ) ` x ) = R ) , R ) for L a successor ( suc ) or a maximum ( union ) , else None"""
        pa = S.pair(L)
        H = "%s e. %s" % (x, D1)
        T = "( ( KEv ` %s ) ` %s )" % (L, x)
        if pa is None or S.numv(pa[0]) not in (1, 2):
            return None
        if S.numv(pa[0]) == 1:
            R_ = "suc ( ( KEv ` %s ) ` %s )" % (pa[1], x)
            return self.st("kevsv", [self.isset(pa[1])], "( %s -> %s = %s )" % (H, T, R_)), R_
        A_, B_ = S.pair(pa[1])
        R_ = "( ( ( KEv ` %s ) ` %s ) u. ( ( KEv ` %s ) ` %s ) )" % (A_, x, B_, x)
        return self.st("kevmv", [self.isset(A_), self.isset(B_)], "( %s -> %s = %s )" % (H, T, R_)), R_

    def level_ne0(self, x, L):
        """label of ( x e. D1 -> ( ( KEv ` L ) ` x ) =/= (/) ) for a successor , or a maximum with such a side"""
        H = "%s e. %s" % (x, D1)
        T = "( ( KEv ` %s ) ` %s )" % (L, x)
        eq, R_ = self.kev_eq(x, L)
        if S.numv(S.pair(L)[0]) == 1:
            n = self.st("a1i", [self.st("nsuceq0", [], "%s =/= (/)" % R_)], "( %s -> %s =/= (/) )" % (H, R_))
        else:
            A_, B_ = S.pair(S.pair(L)[1])
            KA, KB = "( ( KEv ` %s ) ` %s )" % (A_, x), "( ( KEv ` %s ) ` %s )" % (B_, x)
            try:
                side, rule, K = self.level_ne0(x, A_), "ssun1", KA
            except (ValueError, AssertionError, TypeError):
                side, rule, K = self.level_ne0(x, B_), "ssun2", KB
            ss = self.st("a1i", [self.st(rule, [], "%s C_ %s" % (K, R_))], "( %s -> %s C_ %s )" % (H, K, R_))
            n = self.st("syl2anc", [ss, side, self.st("ssn0", [], "( ( %s C_ %s /\\ %s =/= (/) ) -> %s =/= (/) )" % (K, R_, K, R_))], "( %s -> %s =/= (/) )" % (H, R_))
        return self.st("eqnetrd", [eq, n], "( %s -> %s =/= (/) )" % (H, T))

    def level_sub(self, x, L1, L2):
        """label of ( x e. D1 -> ( ( KEv ` L1 ) ` x ) C_ ( ( KEv ` L2 ) ` x ) ) for L1 = L2 or L1 below a side of the maximum L2"""
        H = "%s e. %s" % (x, D1)
        T1, T2 = "( ( KEv ` %s ) ` %s )" % (L1, x), "( ( KEv ` %s ) ` %s )" % (L2, x)
        if L1 == L2:
            return self.st("a1i", [self.st("ssid", [], "%s C_ %s" % (T1, T1))], "( %s -> %s C_ %s )" % (H, T1, T1))
        if L1 == "<. (/) , (/) >.":
            z = self.st("kev0v", [], "( %s -> %s = (/) )" % (H, T1))
            return self.st("eqsstrd", [z, self.st("a1i", [self.st("0ss", [], "(/) C_ %s" % T2)], "( %s -> (/) C_ %s )" % (H, T2))], "( %s -> %s C_ %s )" % (H, T1, T2))
        pa = S.pair(L2)
        assert pa is not None and S.numv(pa[0]) == 2, (L1, L2)
        A_, B_ = S.pair(pa[1])
        eq, R_ = self.kev_eq(x, L2)
        try:
            side, rule, K = self.level_sub(x, L1, A_), "ssun1", "( ( KEv ` %s ) ` %s )" % (A_, x)
        except AssertionError:
            side, rule, K = self.level_sub(x, L1, B_), "ssun2", "( ( KEv ` %s ) ` %s )" % (B_, x)
        ss = self.st("a1i", [self.st(rule, [], "%s C_ %s" % (K, R_))], "( %s -> %s C_ %s )" % (H, K, R_))
        u = self.st("sstrd", [side, ss], "( %s -> %s C_ %s )" % (H, T1, R_))
        return self.st("sseqtrrd", [u, eq], "( %s -> %s C_ %s )" % (H, T1, T2))

    def ral_d1(self, x, ph, st):
        tk = ph.split()
        if ph.endswith(" =/= (/)"):
            L = kev_at(" ".join(tk[:-2]), x)
            if L is not None:
                assert self.norm(L)[1] is None, L
                return self.st("rgen", [self.level_ne0(x, L)], st)
        ps = S.split0(tk, "C_")
        if len(ps) == 2:
            L1, L2 = kev_at(" ".join(ps[0]), x), kev_at(" ".join(ps[1]), x)
            if L1 is not None and L2 is not None:
                return self.st("rgen", [self.level_sub(x, L1, L2)], st)
        return k89a.AdS.ral_d1(self, x, ph, st)

    def type_of(self, G, X, EE):
        """( label of <. 1o , <. G , <. X , <. X , T >. >. >. >. e. ( KDer ` EE ) , T ) for X a bound variable ( kdrbvar ) or
        an application of such terms ( kdrappdf , T a value )"""
        key = ("typeof", G, X, EE)
        if key in self.memo:
            return self.memo[key]
        KD = "( KDer ` %s )" % EE
        J = lambda t: "<. 1o , <. %s , <. %s , <. %s , %s >. >. >. >. e. %s" % (G, X, X, t, KD)
        t, ps = S.parts(X)
        if t == 0:
            Ti = self.lookup(G, S.numv(ps[0]), EE)[1]
            r = (self.der_var(G, X, Ti, EE, J(Ti)), Ti)
        else:
            assert t == 3, X
            F, A_ = ps
            lF, TF = self.type_of(G, F, EE)
            lA, TA = self.type_of(G, A_, EE)
            tf, ab = S.parts(TF)
            assert tf == 5 and ab[0] == TA, (TF, TA)
            a, b = ab
            KI = "( ( KInst ` %s ) ` <. %s , (/) >. )" % (b, A_)
            SG = lambda g, o, h, a_, b_, x, w: "( ( %s e. _V /\\ ( ( %s e. KCtx /\\ %s e. KEx /\\ %s e. KEx ) /\\ ( ( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx ) /\\ %s e. KEx ) ) /\\ ( <. 1o , <. %s , <. %s , <. %s , <. 5o , <. %s , %s >. >. >. >. >. >. e. %s /\\ <. 1o , <. %s , <. %s , <. %s , %s >. >. >. >. e. %s ) ) -> <. 1o , <. %s , <. <. 3o , <. %s , %s >. >. , <. <. 3o , <. %s , %s >. >. , ( ( KInst ` %s ) ` <. %s , (/) >. ) >. >. >. >. e. %s )" % (
                EE, g, o, h, a_, b_, x, w, g, o, h, a_, b_, KD, g, x, w, a_, KD, g, o, x, h, w, b_, x, KD)
            lem = self.vinst("kdrappdf", SG, ["g", "o", "h", "a", "b", "x", "w"], [G, F, F, a, b, A_, A_])
            H2 = "( ( %s e. KCtx /\\ %s e. KEx /\\ %s e. KEx ) /\\ ( ( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx ) /\\ %s e. KEx ) )" % (G, F, F, a, b, A_, A_)
            h2 = self.st("pm3.2i", [self.st("3pm3.2i", [self.ctx(G), self.kex(F), self.kex(F)], "( %s e. KCtx /\\ %s e. KEx /\\ %s e. KEx )" % (G, F, F)),
                                    self.st("pm3.2i", [self.st("3pm3.2i", [self.kex(a), self.kex(b), self.kex(A_)], "( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx )" % (a, b, A_)), self.kex(A_)],
                                            "( ( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx ) /\\ %s e. KEx )" % (a, b, A_, A_))], H2)
            JD = lambda Z, t_: "<. 1o , <. %s , <. %s , <. %s , %s >. >. >. >. e. %s" % (G, Z, Z, t_, KD)
            D2 = "( %s /\\ %s )" % (JD(F, TF), JD(A_, TA))
            h3 = self.st("pm3.2i", [lF, lA], D2)
            h = self.st("3pm3.2i", [self.isset(EE), h2, h3], "( %s e. _V /\\ %s /\\ %s )" % (EE, H2, D2))
            lab = self.st("ax-mp", [h, lem], J(KI))
            Tv, lt = self.norm(KI)
            r = (self.conv(lab, J(KI), KI, Tv, lt)[0], Tv)
        self.memo[key] = r
        return r

    def _prove(self, st):
        tk = st.split()
        ps = S.split0(tk, "e.")
        if len(ps) == 2 and " ".join(ps[1]).startswith("( KDer ` "):
            G, X, Y, T = self.judg(" ".join(ps[0]))
            px = S.pair(X)
            if X == Y and px is not None and S.numv(px[0]) == 3 and S.pair(S.pair(px[1])[0]) is not None and S.parts(S.pair(px[1])[0])[0] in (0, 3):
                lab, T2 = self.type_of(G, X, " ".join(ps[1][3:-1]))
                assert T2 == T, (T2, T)
                return lab
        ps = S.split0(tk, "C_")
        if len(ps) == 2 and ps[0] == ps[1]:
            return self.st("ssid", [], st)
        return k89a.AdS._prove(self, st)

    def ex_lv(self, v, ph, st):
        """E. v e. ( KLv ` _om ) ( DER(v) /\\ bound ) for an application of bound variables : the witness is the level of
        its type , else k89a's"""
        tk = ph.split()
        dps = S.split0(S.split0(tk[1:-1], "/\\")[0], "e.")
        G, X, Y, T = self.judg(" ".join(dps[0]))
        if S.parts(X)[0] != 3:
            return k89a.AdS.ex_lv(self, v, ph, st)
        lab, Tt = self.type_of(G, X, " ".join(dps[1][3:-1]))
        tv, vs = S.parts(Tt)
        assert tv == 1 and T == "<. 1o , %s >." % v, (Tt, T)
        W = vs[0]
        phW = " ".join(W if x == v else x for x in tk)
        h = self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (v, W, ph, phW))
        r = self.st("rspcev", [h], "( ( %s e. %s /\\ %s ) -> %s )" % (W, k89a.LVO, phW, st))
        return self.st("mp2an", [self.lvmem(W), self.prove(phW), r], st)

    def v_ran(self, T):
        """ran ( v e. M |-> B ) for M with value 1o : { B at (/) } ( fmptsng , rnsnop ) , else None"""
        rp = self.ran_parts(T)
        if rp is None:
            return None
        v, M, B = rp
        Mv, lm = self.norm(M)
        if S.numv(Mv) != 1:
            return None
        G = "( %s e. %s |-> %s )" % (v, M, B)
        G1 = "( %s e. { (/) } |-> %s )" % (v, B)
        d1 = self.st("df1o2", [], "1o = { (/) }")
        l1 = self.st("mpteq1i", [d1 if lm is None else self.st("eqtri", [lm, d1], "%s = { (/) }" % M)], "%s = %s" % (G, G1))
        C0 = " ".join("(/)" if t == v else t for t in B.split())
        f = self.st("fmptsng", [self.st("!cong", [], "( %s = (/) -> %s = %s )" % (v, B, C0))], "( ( (/) e. _V /\\ %s e. _V ) -> { <. (/) , %s >. } = %s )" % (C0, C0, G1))
        f = self.st("mp2an", [self.isset("(/)"), self.isset(C0), f], "{ <. (/) , %s >. } = %s" % (C0, G1))
        g = self.st("eqtr4i", [l1, f], "%s = { <. (/) , %s >. }" % (G, C0))
        r = self.st("eqtri", [self.st("rneqi", [g], "%s = ran { <. (/) , %s >. }" % (T, C0)), self.st("rnsnop", [self.isset("(/)")], "ran { <. (/) , %s >. } = { %s }" % (C0, C0))], "%s = { %s }" % (T, C0))
        Cv, lC = self.norm(C0)
        return "{ %s }" % Cv, self.tr(T, "{ %s }" % C0, "{ %s }" % Cv, r, None if lC is None else self.st("sneqi", [lC], "{ %s } = { %s }" % (C0, Cv)))

    def _value(self, T):
        if T.startswith("ran "):
            r = self.v_ran(T)
            if r is not None:
                return r
        return k89a.AdS._value(self, T)

    def _refute(self, st):
        tk = st.split()
        ps = S.split0(tk, "=")
        if len(ps) == 2:
            A_, B_ = " ".join(ps[0]), " ".join(ps[1])
            pa, pb = S.pair(A_), S.pair(B_)
            if pa is not None and pb is not None:
                n1 = self.refute("%s = %s" % (pa[0], pb[0]))
                e = self.st("opth", [self.isset(pa[0]), self.isset(pa[1])], "( %s = %s <-> ( %s = %s /\\ %s = %s ) )" % (A_, B_, pa[0], pb[0], pa[1], pb[1]))
                n2 = self.st("intnanr", [n1], "-. ( %s = %s /\\ %s = %s )" % (pa[0], pb[0], pa[1], pb[1]))
                return self.st("mtbir", [n2, e], "-. %s" % st)
        return k89a.AdS._refute(self, st)


def dry(only):
    p = P("kscratch", "scratch")
    ev = AdT(p)
    for i, l in enumerate(kasm.leaves(ADMT)):
        if only and i not in only:
            continue
        try:
            ev.prove(l)
            print(i, "OK", flush=True)
        except (ValueError, AssertionError, KeyError, TypeError, IndexError) as e:
            print(i, "FAIL", type(e).__name__, str(e)[:300], flush=True)


def gen_kadmsubt():
    p = P("kadmsubt", "Lean's structure Subtype (names 16, 17 and its recursor 18, projection names 19 and 20) passes the admissibility clause of ` df-kenvf ` at the prelude.")
    ev = AdT(p)
    labs = {}
    for leaf in kasm.leaves(ADMT):
        labs[leaf] = ev.prove(leaf)
    k89a.build_tree(p, ADMT, labs)
    p.done()


def gen_kenvfsubt():
    p = P("kenvfsubt", "The prelude extended by Lean's structure Subtype (type former 16, constructor 17, recursor 18, projections 19 and 20), with its eta and projection reduction entries, is an environment of ` KEnvF ` .")
    ev = AdT(p)
    H = kasm.tinst(("E e. KEnvF", k58.ADMS_t, ("L e. _om", "M e. _om", "N e. _V")), SUBST)
    EXTS = kasm.tsub(k58.EXTS, SUBST)
    x4 = k89a.kprl_f(p)
    adm = p.st("kadmsubt", [], tstr(ADMT))
    lm = p.st("3pm3.2i", [ev.nn(1), ev.nn(2), ev.isset(NMAP)], "( 1o e. _om /\\ 2o e. _om /\\ %s e. _V )" % NMAP)
    h = p.st("3pm3.2i", [x4, adm, lm], tstr(H))
    k = p.st("kenvfadd", [], "( %s -> %s e. KEnvF )" % (tstr(H), EXTS))
    p.st("ax-mp", [h, k], "%s e. KEnvF" % EXTS)
    p.done()
    p = P("kconssubt", "Consistency of the prelude extended by Lean's structure Subtype with its projections and entries: no closed term has type ` forall A : Prop , A ` .")
    a = p.st("kenvfsubt", [], "%s e. KEnvF" % EXTS)
    b = p.st("kenvfcons", [], "( %s e. KEnvF -> -. %s e. ( KDer ` %s ) )" % (EXTS, FJ, EXTS))
    p.st("ax-mp", [a, b], "-. %s e. ( KDer ` %s )" % (FJ, EXTS))
    p.done()


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--dry":
        dry(set(int(x) for x in sys.argv[2:]))
    else:
        check_export()
        gen_kadmsubt()
        gen_kenvfsubt()
        open(sys.argv[1] if len(sys.argv) > 1 else "k90a.msrc", "w").write("\n".join(kh.L) + "\n")
