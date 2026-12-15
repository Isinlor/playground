#!/usr/bin/env python3
"""Smoke test of the record of Step 4b blocks (k91f): Lean's List at the
prelude, with its block recorded.

` kadmlist ` proves the admissibility clause of a declaration with
recursive fields ( k37a's ` ADMR ` ) for the encoding of Lean's ` List `
(one universe parameter ` u ` , the parameter ` ( a : Type u ) ` ,
constructors ` nil ` and ` cons ` with the recursive field ` tail ` ) at the
prelude ` KPrl ` , with names 16 (List), 17 (List.nil), 18 (List.cons) and
19 (List.rec); ` kenvhlist ` : the prelude extended by List, with the empty
record of Step 4a blocks and the record of Step 4b blocks that holds List's
block, is in KEnvH ( ` kenvfh ` , ` kenvhadd4br ` ); ` kconslist ` : no
closed term has type ` forall A : Prop , A ` there.  The declaration is
Lean's export of List ( rec_small.ndjson , read by k26a's ` decl ` and
encoded by ksmoke's ` enc_decl ` ) with k38's two changes of notation.  The
proofs evaluate the printed clause with k90a's evaluator.  Writes
k91f.msrc."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

import kh
from kh import P
from kpre import NUM, term_end
import ksmoke as S
import kasm
from kasm import tsub
from kind import tstr
import recgen as R
import k26a
import k37a
import k38
import k89a
import k90a
import k9spec as K9
from k44m import grp
from k6b import FJ
del kh.L[:]

EXPORT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "rec_small.ndjson")
I_L, I_NIL, I_CONS, R_L = 16, 17, 18, 19
SIG = {"List": I_L, "List.nil": I_NIL, "List.cons": I_CONS, "List.rec": R_L}
ZLIST = k89a.ZLIST
SU1 = k89a.SU1
HEAD = "<. 2o , <. %s , %s >. >." % (NUM(I_L), ZLIST)
A_L = "<. 5o , <. %s , %s >. >." % (SU1, SU1)
C_NIL = "<. 5o , <. %s , <. 3o , <. %s , <. (/) , (/) >. >. >. >. >." % (SU1, HEAD)
C_CONS = ("<. 5o , <. %s , <. 5o , <. <. (/) , (/) >. , <. 5o , <. <. 3o , <. %s , <. (/) , 1o >. >. >. , <. 3o , <. %s , <. (/) , 2o >. >. >. >. >. >. >. >. >."
          % (SU1, HEAD, HEAD))
CS_L = "( y e. 2o |-> if ( y = (/) , <. %s , <. %s , (/) >. >. , if ( y = 1o , <. %s , <. %s , 2o >. >. , (/) ) ) )" % (NUM(I_NIL), C_NIL, NUM(I_CONS), C_CONS)
DC_L = "<. <. %s , %s >. , <. <. 1o , (/) >. , <. 1o , %s >. >. >." % (NUM(I_L), A_L, CS_L)
SUBST_L = {"D": DC_L, "E": "KPrl", "R": NUM(R_L), "L": "1o"}
ADMT_L = kasm.tinst(k37a.ADMR_t, SUBST_L)
KBLK = k89a.KBLK
VL = {"E": "KPrl", "B": "(/)", "Q": "(/)", "D": DC_L, "R": NUM(R_L), "L": "1o", "M": "2o"}
EXT_L = tsub(k37a.EXTR, VL)
REC_L = "( (/) u. { %s } )" % DC_L
EE0 = "<. ( ( 1st ` KPrl ) u. { <. %s , <. 1o , %s >. >. } ) , ( 2nd ` KPrl ) >." % (NUM(I_L), A_L)
P1 = "( 1st ` KPrl )"
EEX = EE0.replace(P1, K9.A[16])
TRI = lambda e, b, q: "<. <. %s , %s >. , %s >. e. KEnvH" % (e, b, q)
ADD4BR_H = (grp([TRI("E", "B", "Q"), "D e. _V", "R e. _V", "L e. _om", "M e. _om"]), (k37a.ADMR_t, "D e. %s" % KBLK))


def subst(s, v, x):
    """s with the free occurrences of the variable v replaced by the term x : maps ( v e. M |-> B ) , classes { v e. M | ph } ,
    { v | ph } , quantifiers over v and LamL , PiL , U_ , X_ bind v ( the binder's domain is substituted )"""
    tk, xt = s.split(), x.split()

    def rng(i, j):
        out, k = [], i
        while k < j:
            t = tk[k]
            if t in ("(", "{", "<."):
                e = term_end(tk, k)
                if t in ("(", "{") and k + 2 < e and tk[k + 1] == v and tk[k + 2] in ("e.", "|"):
                    if tk[k + 2] == "e.":
                        dend = term_end(tk, k + 3)
                        out += tk[k:k + 3] + rng(k + 3, dend) + tk[dend:e]
                    else:
                        out += tk[k:e]
                else:
                    out += [t] + rng(k + 1, e - 1) + [tk[e - 1]]
                k = e
            elif t in ("A.", "E.", "E!", "E*") and k + 1 < j and tk[k + 1] == v:
                if k + 2 < j and tk[k + 2] == "e.":
                    dend = term_end(tk, k + 3)
                    out += tk[k:k + 3] + rng(k + 3, dend) + tk[dend:j]
                else:
                    out += tk[k:j]
                k = j
            elif t in ("PiL", "LamL", "U_", "X_") and k + 2 < j and tk[k + 2] == "e.":
                dend = term_end(tk, k + 3)
                bend = term_end(tk, dend)
                if tk[k + 1] == v:
                    out += tk[k:k + 3] + rng(k + 3, dend) + tk[dend:bend]
                else:
                    assert not (tk[k + 1] in xt and v in tk[dend:bend]), "capture of %s" % tk[k + 1]
                    out += tk[k:k + 3] + rng(k + 3, dend) + rng(dend, bend)
                k = bend
            elif t == v:
                out += xt
                k += 1
            else:
                out.append(t)
                k += 1
        return out
    return " ".join(rng(0, len(tk)))


assert subst("( i = (/) /\\ ( i e. _om |-> i ) = A. i i = i )", "i", "1o") == "( 1o = (/) /\\ ( i e. _om |-> i ) = A. i i = i )"


def check_export():
    """DC_L is the export's List up to the two changes of notation"""
    ex = R.Export(EXPORT)
    D, sig, order, nlev, ty, rhs, rname = k26a.decl(ex, "List")
    assert order == ["List", "List.nil", "List.cons", "List.rec"], order
    DC0 = S.enc_decl(D, SIG)
    LU = "( i e. _om |-> if ( i = (/) , <. 4o , (/) >. , <. (/) , (/) >. ) )"
    assert DC0.count(LU) == 3
    d = DC0.replace(LU, ZLIST).replace("( x e. 2o |-> if ( x = (/) ,", "( y e. 2o |-> if ( y = (/) ,").replace("if ( x = 1o ,", "if ( y = 1o ,")
    assert d == DC_L, (DC0, DC_L)


class AdL(k90a.AdT):
    """k90a's evaluator with the recursive positions of any constructor ( a set of numerals , k38 had none or all
    fields ) and quantifiers over finite sets of numerals"""

    def krp(self, X):
        """( KRp ` <. D , J >. ) for a numeral J : the set of the fields whose domain mentions the former"""
        pa = S.pair(X)
        if pa is None or S.numv(pa[1]) is None:
            return None
        D_, J = pa
        M = "( KRp ` %s )" % X
        RB = kasm.tsub(k38.RPB, {"D": D_, "J": J})
        x = self.st("krpval", [], "( ( %s e. _V /\\ %s e. _V ) -> %s = %s )" % (D_, J, M, RB))
        l1 = self.st("mp2an", [self.isset(D_), self.isset(J), x], "%s = %s" % (M, RB))
        tk = RB.split()
        j = term_end(tk, 3)
        assert tk[:4] == ["{", "k", "e.", "("] and tk[j] == "|", RB
        F, ps = " ".join(tk[3:j]), " ".join(tk[j + 1:-1])
        Fv, lf = self.norm(F)
        n = S.numv(Fv)
        assert n is not None, F
        RBn = lambda m: "{ k e. %s | %s }" % (NUM(m), ps)
        if lf is not None:
            l1 = self.st("eqtri", [l1, self.st("rabeqi", [lf], "%s = %s" % (RB, RBn(n)))], "%s = %s" % (M, RBn(n)))
        v, l2 = self.rab_num(ps, n)
        return v, self.st("eqtri", [l1, l2], "%s = %s" % (M, v))

    def rab_num(self, ps, n):
        """{ k e. NUM(n) | ps } as a finite set of numerals ( (/) , { a } , { a , b } ) : (value, label)"""
        T = "{ k e. %s | %s }" % (NUM(n), ps)
        if n == 0:
            return "(/)", self.st("rab0", [], "%s = (/)" % T)
        m = n - 1
        Nm = NUM(m)
        U = "( %s u. { %s } )" % (Nm, Nm)
        e1 = self.st("eqtri", [self.unf(n), self.st("df-suc", [], "suc %s = %s" % (Nm, U))], "%s = %s" % (NUM(n), U))
        TU = "{ k e. %s | %s }" % (U, ps)
        l1 = self.st("rabeqi", [e1], "%s = %s" % (T, TU))
        RA, SN = "{ k e. %s | %s }" % (Nm, ps), "{ k e. { %s } | %s }" % (Nm, ps)
        l2 = self.st("rabun2", [], "%s = ( %s u. %s )" % (TU, RA, SN))
        va, la = self.rab_num(ps, m)
        psm = subst(ps, "k", Nm)
        IF = "if ( %s , { %s } , (/) )" % (psm, Nm)
        l3 = self.st("rabsnif", [self.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (Nm, ps, psm))], "%s = %s" % (SN, IF))
        try:
            pl = self.prove(psm)
            vs = "{ %s }" % Nm
            l4 = self.st("ax-mp", [pl, self.st("iftrue", [], "( %s -> %s = %s )" % (psm, IF, vs))], "%s = %s" % (IF, vs))
        except (ValueError, AssertionError):
            vs = "(/)"
            l4 = self.st("ax-mp", [self.refute(psm), self.st("iffalse", [], "( -. %s -> %s = (/) )" % (psm, IF))], "%s = (/)" % IF)
        R2 = "( %s u. %s )" % (va, vs)
        l5 = self.st("uneq12i", [la, self.st("eqtri", [l3, l4], "%s = %s" % (SN, vs))], "( %s u. %s ) = %s" % (RA, SN, R2))
        cur = self.st("eqtri", [self.st("eqtri", [l1, l2], "%s = ( %s u. %s )" % (T, RA, SN)), l5], "%s = %s" % (T, R2))
        if vs == "(/)":
            return va, self.st("eqtri", [cur, self.st("un0", [], "%s = %s" % (R2, va))], "%s = %s" % (T, va))
        if va == "(/)":
            return vs, self.st("eqtri", [cur, self.st("0un", [], "%s = %s" % (R2, vs))], "%s = %s" % (T, vs))
        els = va.split()[1:-1] + [","] + vs.split()[1:-1]
        V = "{ %s }" % " ".join(els)
        assert va.count(",") == 0, va
        return V, self.st("eqtr4i", [cur, self.st("df-pr", [], "%s = %s" % (V, R2))], "%s = %s" % (T, V))

    def _prove(self, st):
        tk = st.split()
        if tk[0] == "A." and tk[2] == "e." and tk[3] in ("(", "<.", "{"):
            x = tk[1]
            j = term_end(tk, 3)
            M, ph = " ".join(tk[3:j]), " ".join(tk[j:])
            r = self.value(M)
            Mv, lm = (M, None) if r is None else r
            mt = Mv.split()
            lab = None
            if Mv == "(/)":
                lab = self.st("ral0", [], "A. %s e. (/) %s" % (x, ph))
            elif mt[0] == "{" and "|" not in mt and term_end(mt, 0) == len(mt) and all(S.numv(" ".join(e)) is not None for e in S.split0(mt[1:-1], ",")):
                lab = self.ral_set(x, Mv, ph)
            if lab is not None:
                if lm is None:
                    return lab
                return self.st("mpbir", [lab, self.st("raleqi", [lm], "( %s <-> A. %s e. %s %s )" % (st, x, Mv, ph))], st)
        ps = S.split0(tk, "e.")
        if len(ps) == 2 and " ".join(ps[1]).startswith("( KDer ` "):
            G, X, Y, T = self.judg(" ".join(ps[0]))
            px = S.pair(X)
            if X == Y and px is not None and S.numv(px[0]) == 3 and S.pair(S.pair(px[1])[0]) is not None and S.parts(S.pair(px[1])[0])[0] == 2:
                lab, T2 = self.type_of(G, X, " ".join(ps[1][3:-1]))
                assert T2 == T, (T2, T)
                return lab
        return k90a.AdT._prove(self, st)

    def apply_fn(self, T, F, X):
        ftk = F.split()
        if ftk[0] == "(" and ftk[1] == "KRc" and ftk[2] == "`" and S.pair(X) is not None:
            E = " ".join(ftk[3:-1])
            N, Y = S.pair(X)
            ve, le = self.norm(E)
            vn, ln = self.norm(N)
            vy, ly = self.norm(Y)
            n = S.numv(vn)
            if n is not None:
                l1 = self.c_fv("( KRc ` %s )" % E, X, "( KRc ` %s )" % ve, "<. %s , %s >." % (vn, vy), self.c_fv("KRc", E, "KRc", ve, None, le), self.c_op(N, Y, vn, vy, ln, ly))
                v, l2 = self.krc(ve, n, vy)
                return v, self.tr(T, "( ( KRc ` %s ) ` <. %s , %s >. )" % (ve, vn, vy), v, l1, l2)
        return k90a.AdT.apply_fn(self, T, F, X)

    def krc(self, e, n, y):
        """( ( KRc ` e ) ` <. NUM(n) , y >. ) for expression values e , y : the body after n binders of e replaced by y ( krc0 , krcsuc )"""
        key = ("krc", e, n, y)
        if key in self.memo:
            return self.memo[key]
        T = "( ( KRc ` %s ) ` <. %s , %s >. )" % (e, NUM(n), y)
        if n == 0:
            r = (y, self.st("mp2an", [self.lw(y), self.kex(e), self.st("krc0", [], "( ( %s e. LW /\\ %s e. KEx ) -> %s = %s )" % (y, e, T, y))], "%s = %s" % (T, y)))
        else:
            t, ps = S.parts(e)
            assert t == 5, e
            A_, B_ = ps
            Np = NUM(n - 1)
            T1 = "( ( KRc ` %s ) ` <. suc %s , %s >. )" % (e, Np, y)
            R1 = "<. 5o , <. %s , ( ( KRc ` %s ) ` <. %s , %s >. ) >. >." % (A_, B_, Np, y)
            l1 = self.c_fv("( KRc ` %s )" % e, "<. %s , %s >." % (NUM(n), y), "( KRc ` %s )" % e, "<. suc %s , %s >." % (Np, y), None, self.c_op(NUM(n), y, "suc %s" % Np, y, self.unf(n), None))
            x = self.st("krcsuc", [self.isset(A_), self.isset(B_)], "( ( %s e. _om /\\ %s e. LW ) -> %s = %s )" % (Np, y, T1, R1))
            l2 = self.st("mp2an", [self.nn(n - 1), self.lw(y), x], "%s = %s" % (T1, R1))
            vb, lb = self.krc(B_, n - 1, y)
            V = "<. 5o , <. %s , %s >. >." % (A_, vb)
            l3 = self.c_op("5o", "<. %s , ( ( KRc ` %s ) ` <. %s , %s >. ) >." % (A_, B_, Np, y), "5o", "<. %s , %s >." % (A_, vb), None, self.c_op(A_, "( ( KRc ` %s ) ` <. %s , %s >. )" % (B_, Np, y), A_, vb, None, lb))
            r = (V, self.tr(T, R1, V, self.tr(T, T1, R1, l1, l2), l3))
        self.memo[key] = r
        return r

    def vinst(self, lemma, SG, cur, vals):
        """k89a's vinst , substituting a setvar before every value in which it occurs ( bound: the identity level list binds
        i , a setvar of kdrlks and kdrbvar ) , so that no substitution meets a bound occurrence of a setvar still to come"""
        n = len(cur)
        need = [{k for k in range(n) if k != j and cur[k] in vals[j].split()} for j in range(n)]
        order, left = [], set(range(n))
        while left:
            j = min(j for j in left if not need[j] & left)
            order.append(j)
            left.remove(j)
        SG2 = lambda *a: SG(*[a[order.index(j)] for j in range(n)])
        return k90a.AdT.vinst(self, lemma, SG2, [cur[k] for k in order], [vals[k] for k in order])

    def der_var(self, G, X, T, EE, st):
        """k89a's der_var , at EE0 when the environment is written out ( see type_of )"""
        if EE == EEX:
            st0 = st.replace(EE, EE0)
            lab0 = k90a.AdT.der_var(self, G, X, T, EE0, st0)
            v, l = self.value(P1)
            assert st0.replace(P1, v) == st, st[:200]
            return self.conv(lab0, st0, P1, v, l)[0]
        return k90a.AdT.der_var(self, G, X, T, EE, st)

    def type_of(self, G, X, EE):
        """k90a's type_of with constants at their declared types instantiated at their levels ( kdrconstdf in any context ) ;
        an environment written out ( the prelude's entries , whose level lists bind i ) is replaced by EE0 first , since the
        variable lemmas are instantiated at setvars ( vtocl )"""
        if EE == EEX:
            key = ("typeofx", G, X)
            if key not in self.memo:
                lab0, T = self.type_of(G, X, EE0)
                J = lambda e: "<. 1o , <. %s , <. %s , <. %s , %s >. >. >. >. e. ( KDer ` %s )" % (G, X, X, T, e)
                v, l = self.value(P1)
                assert J(EE0).replace(P1, v) == J(EE), X[:200]
                self.memo[key] = (self.conv(lab0, J(EE0), P1, v, l)[0], T)
            return self.memo[key]
        if S.parts(X)[0] != 2:
            return k90a.AdT.type_of(self, G, X, EE)
        key = ("typeofc", G, X, EE)
        if key not in self.memo:
            self.memo[key] = self.der_const_g(G, X, EE)
        return self.memo[key]

    def der_const_g(self, G, X, EE):
        """( label of <. 1o , <. G , <. X , <. X , T >. >. >. >. e. ( KDer ` EE ) , T ) for a constant X declared by EE's last entry"""
        c, U = S.parts(X)[1]
        P1, Q, ENT, kk, t = self.entry(EE, c)
        KI = "( ( KInsL ` %s ) ` %s )" % (t, U)
        V, lv = self.kinsl(t, U)
        OMMO, D1_ = S.OMMO, k38.D1
        BODY = "( ( KEv ` ( %s ` o ) ) ` q ) = ( ( KEv ` ( %s ` o ) ) ` q )" % (U, U)
        ALLEV = "A. o e. _om A. q e. %s %s" % (D1_, BODY)
        al = self.st("rgen2", [self.st("a1i", [self.st("eqid", [], BODY)], "( ( o e. _om /\\ q e. %s ) -> %s )" % (D1_, BODY))], ALLEV)
        o1 = self.st("op1st", [self.isset(P1), self.isset(Q)], "( 1st ` %s ) = %s" % (EE, P1))
        SN = "{ %s }" % ENT
        tkP = P1.split()
        P0 = " ".join(tkP[1:self.top_index(tkP[1:-1], "u.") + 1])
        e1 = self.st("snid", [self.isset(ENT)], "%s e. %s" % (ENT, SN))
        e2 = self.st("ax-mp", [e1, self.st("elun2", [], "( %s e. %s -> %s e. ( %s u. %s ) )" % (ENT, SN, ENT, P0, SN))], "%s e. %s" % (ENT, P1))
        e3 = self.st("eleqtrri", [e2, o1], "%s e. ( 1st ` %s )" % (ENT, EE))
        h1 = self.st("3pm3.2i", [self.ctx(G), self.nn(S.numv(c)), self.uklv(U)], "( %s e. KCtx /\\ %s e. _om /\\ %s e. %s )" % (G, c, U, OMMO))
        h2 = self.st("3pm3.2i", [self.uklv(U), self.nn(S.numv(kk)), self.kex(t)], "( %s e. %s /\\ %s e. _om /\\ %s e. KEx )" % (U, OMMO, kk, t))
        h3 = self.st("pm3.2i", [e3, al], "( %s e. ( 1st ` %s ) /\\ %s )" % (ENT, EE, ALLEV))
        h4 = self.st("pm3.2i", [h2, h3], "( ( %s e. %s /\\ %s e. _om /\\ %s e. KEx ) /\\ ( %s e. ( 1st ` %s ) /\\ %s ) )" % (U, OMMO, kk, t, ENT, EE, ALLEV))
        H5 = "( ( %s e. KCtx /\\ %s e. _om /\\ %s e. %s ) /\\ ( ( %s e. %s /\\ %s e. _om /\\ %s e. KEx ) /\\ ( %s e. ( 1st ` %s ) /\\ %s ) ) )" % (G, c, U, OMMO, U, OMMO, kk, t, ENT, EE, ALLEV)
        h5 = self.st("pm3.2i", [h1, h4], H5)
        H = "( %s e. _V /\\ %s )" % (EE, H5)
        h6 = self.st("pm3.2i", [self.isset(EE), h5], H)
        J = lambda T_: "<. 1o , <. %s , <. %s , <. %s , %s >. >. >. >. e. ( KDer ` %s )" % (G, X, X, T_, EE)
        SG = lambda g, c_, u, w, k_, t_: "( ( %s e. _V /\\ ( ( %s e. KCtx /\\ %s e. _om /\\ %s e. %s ) /\\ ( ( %s e. %s /\\ %s e. _om /\\ %s e. KEx ) /\\ ( <. %s , <. %s , %s >. >. e. ( 1st ` %s ) /\\ A. o e. _om A. q e. %s ( ( KEv ` ( %s ` o ) ) ` q ) = ( ( KEv ` ( %s ` o ) ) ` q ) ) ) ) ) -> <. 1o , <. %s , <. <. 2o , <. %s , %s >. >. , <. <. 2o , <. %s , %s >. >. , ( ( KInsL ` %s ) ` %s ) >. >. >. >. e. ( KDer ` %s ) )" % (
            EE, g, c_, u, OMMO, w, OMMO, k_, t_, c_, k_, t_, EE, D1_, u, w, g, c_, u, c_, w, t_, u, EE)
        lem = self.vinst("kdrconstdf", SG, ["g", "c", "u", "w", "k", "t"], [G, c, U, U, kk, t])
        cc = self.st("ax-mp", [h6, lem], J(KI))
        return self.conv(cc, J(KI), KI, V, lv)[0], V

    def ral_num(self, x, n, ph):
        """k38's ral_num with the instances by substitution for the free occurrences of x"""
        R_ = self.st("ral0", [], "A. %s e. (/) %s" % (x, ph))
        for m in range(n):
            Nm = NUM(m)
            U = "( %s u. { %s } )" % (Nm, Nm)
            phm = subst(ph, x, Nm)
            h = self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, Nm, ph, phm))
            a = self.st("ralunsn", [h], "( %s e. _V -> ( A. %s e. %s %s <-> ( A. %s e. %s %s /\\ %s ) ) )" % (Nm, x, U, ph, x, Nm, ph, phm))
            a = self.st("ax-mp", [self.isset(Nm), a], "( A. %s e. %s %s <-> ( A. %s e. %s %s /\\ %s ) )" % (x, U, ph, x, Nm, ph, phm))
            y = self.st("pm3.2i", [R_, self.prove(phm)], "( A. %s e. %s %s /\\ %s )" % (x, Nm, ph, phm))
            z = self.st("mpbir", [y, a], "A. %s e. %s %s" % (x, U, ph))
            ds = self.st("eqcomi", [self.st("df-suc", [], "suc %s = %s" % (Nm, U))], "%s = suc %s" % (U, Nm))
            du = self.tr(U, "suc %s" % Nm, NUM(m + 1), ds, self.fold(m + 1))
            q = self.st("raleqi", [du], "( A. %s e. %s %s <-> A. %s e. %s %s )" % (x, U, ph, x, NUM(m + 1), ph))
            R_ = self.st("mpbi", [z, q], "A. %s e. %s %s" % (x, NUM(m + 1), ph))
        return R_

    def ral_set(self, x, Mv, ph):
        """A. x e. { a , ... } ph for one or two elements ( ralsn , ralpr )"""
        els = [" ".join(e) for e in S.split0(Mv.split()[1:-1], ",")]
        sub = lambda a: subst(ph, x, a)
        hs = [self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, a, ph, sub(a))) for a in els]
        st = "A. %s e. %s %s" % (x, Mv, ph)
        if len(els) == 1:
            bi = self.st("ralsn", [self.isset(els[0]), hs[0]], "( %s <-> %s )" % (st, sub(els[0])))
            return self.st("mpbir", [self.prove(sub(els[0])), bi], st)
        assert len(els) == 2, Mv
        conj = "( %s /\\ %s )" % (sub(els[0]), sub(els[1]))
        bi = self.st("ralpr", [self.isset(els[0]), self.isset(els[1])] + hs, "( %s <-> %s )" % (st, conj))
        return self.st("mpbir", [self.st("pm3.2i", [self.prove(sub(a)) for a in els], conj), bi], st)


def gen_kadmlist():
    p = P("kadmlist", "Lean's List (former 16, constructors 17 and 18, recursor 19, one universe parameter, the parameter ` ( a : Type u ) ` ) passes the admissibility clause of declarations with recursive fields at the prelude.")
    ev = AdL(p)
    labs = {leaf: ev.prove(leaf) for leaf in kasm.leaves(ADMT_L)}
    k89a.build_tree(p, ADMT_L, labs)
    p.done()


def gen_kenvhlist():
    p = P("kenvhlist", "The prelude extended by Lean's List (former 16, constructors 17 and 18, recursor 19), with the empty record of Step 4a blocks and the record of Step 4b blocks that holds List's block, is an environment of ` KEnvH ` .")
    ev = AdL(p)
    g0 = p.st("ax-mp", [k89a.kprl_f(p), p.st("kenvfh", [], "( KPrl e. KEnvF -> %s )" % TRI("KPrl", "(/)", "(/)"))], TRI("KPrl", "(/)", "(/)"))
    H = kasm.tinst(ADD4BR_H, VL)
    labs = {TRI("KPrl", "(/)", "(/)"): g0, "%s e. _V" % DC_L: ev.isset(DC_L), "%s e. _V" % NUM(R_L): ev.isset(NUM(R_L)),
            "1o e. _om": ev.nn(1), "2o e. _om": ev.nn(2), tstr(ADMT_L): p.st("kadmlist", [], tstr(ADMT_L)),
            "%s e. %s" % (DC_L, KBLK): k89a.blk_mem(ev, p, DC_L, CS_L, [(I_NIL, C_NIL, 0), (I_CONS, C_CONS, 2)])}
    assert H[1][0] == ADMT_L
    h1 = k89a.build_tree(p, H[0], labs)
    h2 = p.st("pm3.2i", [labs[tstr(ADMT_L)], labs["%s e. %s" % (DC_L, KBLK)]], tstr(H[1]))
    h = p.st("pm3.2i", [h1, h2], tstr(H))
    C = TRI(EXT_L, "(/)", REC_L)
    p.st("ax-mp", [h, p.st("kenvhadd4br", [], "( %s -> %s )" % (tstr(H), C))], C)
    p.done()
    p = P("kconslist", "Consistency of the prelude extended by Lean's List: no closed term has type ` forall A : Prop , A ` .")
    a = p.st("kenvhlist", [], C)
    b = p.st("kenvhcons", [], "( %s -> -. %s e. ( KDer ` %s ) )" % (C, FJ, EXT_L))
    p.st("ax-mp", [a, b], "-. %s e. ( KDer ` %s )" % (FJ, EXT_L))
    p.done()


def dry(only):
    p = P("kscratch", "scratch")
    ev = AdL(p)
    for i, l in enumerate(kasm.leaves(ADMT_L)):
        if only and i not in only:
            continue
        try:
            ev.prove(l)
            print(i, "OK")
        except (ValueError, AssertionError, KeyError, TypeError, IndexError) as e:
            print(i, "FAIL", type(e).__name__, str(e)[:300])


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--dry":
        check_export()
        dry(set(int(x) for x in sys.argv[2:]))
    else:
        check_export()
        gen_kadmlist()
        gen_kenvhlist()
        open(sys.argv[1] if len(sys.argv) > 1 else "k91f.msrc", "w").write("\n".join(kh.L) + "\n")
