#!/usr/bin/env python3
"""Smoke test of the nested clause, first part (k89a): Lean's Option at the
prelude, with its block recorded.

` kadmopt ` proves the admissibility clause of a Step 4a declaration
( k22a's ` ADM ` ) for the encoding of Lean's ` Option ` (one universe
parameter ` u ` , the parameter ` ( a : Type u ) ` , constructors ` none ` and
` some ` ) at the prelude ` KPrl ` , with names 16 (Option), 17
(Option.none), 18 (Option.some) and 19 (Option.rec); ` kenvgopt ` : the
prelude extended by Option, paired with the record that holds Option's
block, is in KEnvG ( ` kenvfg ` , ` kenvgadd4ar ` ).  The declaration is
Lean 4.36.0's export of Option ( INDS.ndjson.xz , read by k26a's ` decl ` and
encoded by ksmoke's ` enc_decl ` ) with k38's two changes of notation: the
level list of the constant Option inside the constructor types is written
( z e. _om |-> <. 4o , z >. ) (the list of the declaration's own level
parameters, which the clause asks for), and the constructor map binds
` y ` .  The proofs evaluate the printed clause with k53's evaluator,
extended by the operations Option's clause needs: spines and arguments of
applications ( ` KSp ` past the head, ` KAg ` ), telescopes ( ` KTl ` ,
` KTy ` ), instantiation ( ` KInst ` , ` KBa ` ) and the typing of bound
variables in a context ( ` kdrlk0 ` , ` kdrlks ` , ` kdrbvar ` ).  Writes k89a.msrc."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

import kh
from kh import P
from kpre import NUM, NUMS, term_end
import ksmoke as S
import kasm
from kasm import tsub
from kind import tstr
import gen4d
import k20c
import k22a as A
import k26a
import k38
import k53
import k9spec as K9
from k44m import grp
from k6b import FJ
del kh.L[:]

EXPORT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "INDS.ndjson.xz")
I_O, I_NONE, I_SOME, R_O = 16, 17, 18, 19
SIG = {"Option": I_O, "Option.none": I_NONE, "Option.some": I_SOME, "Option.rec": R_O}
ZLIST = k38.ZLIST
U1 = "<. 1o , <. 4o , (/) >. >."
SU1 = "<. 1o , %s >." % U1
HEAD = "<. 2o , <. %s , %s >. >." % (NUM(I_O), ZLIST)
A_O = "<. 5o , <. %s , %s >. >." % (SU1, SU1)
C_NONE = "<. 5o , <. %s , <. 3o , <. %s , <. (/) , (/) >. >. >. >. >." % (SU1, HEAD)
C_SOME = "<. 5o , <. %s , <. 5o , <. <. (/) , (/) >. , <. 3o , <. %s , <. (/) , 1o >. >. >. >. >. >. >." % (SU1, HEAD)
CS_O = "( y e. 2o |-> if ( y = (/) , <. %s , <. %s , (/) >. >. , if ( y = 1o , <. %s , <. %s , 1o >. >. , (/) ) ) )" % (NUM(I_NONE), C_NONE, NUM(I_SOME), C_SOME)
DC_O = "<. <. %s , %s >. , <. <. 1o , (/) >. , <. 1o , %s >. >. >." % (NUM(I_O), A_O, CS_O)
SUBST_O = {"D": DC_O, "E": "KPrl", "R": NUM(R_O)}
ADMT_O = kasm.tinst(A.ADM_t, SUBST_O)
LVO = "( KLv ` _om )"
KBLK = "( ( _om X. KEx ) X. ( ( _om X. _om ) X. ( _om X. ~P ( _om X. ( _om X. ( KEx X. _om ) ) ) ) ) )"
XC = "( _om X. ( KEx X. _om ) )"
VO = {"E": "KPrl", "B": "(/)", "D": DC_O, "R": NUM(R_O), "L": "1o", "M": "2o"}
EXT_O = tsub(k20c.EXT, VO)
REC_O = "( (/) u. { %s } )" % DC_O
ADD4AR_H = (grp(["<. E , B >. e. KEnvG", "D e. _V", "R e. _V", "L e. _om", "M e. _om"]), (A.ADM_t, "D e. %s" % KBLK))


def check_export():
    """DC_O is the export's Option up to the two changes of notation"""
    ex = gen4d.load(EXPORT)
    D, sig, order, nlev, ty, rhs, rname = k26a.decl(ex, "Option")
    assert order == ["Option", "Option.none", "Option.some", "Option.rec"], order
    DC0 = S.enc_decl(D, SIG)
    LU = "( i e. _om |-> if ( i = (/) , <. 4o , (/) >. , <. (/) , (/) >. ) )"
    assert DC0.count(LU) == 2
    d = DC0.replace(LU, ZLIST).replace("( x e. 2o |-> if ( x = (/) ,", "( y e. 2o |-> if ( y = (/) ,").replace("if ( x = 1o ,", "if ( y = 1o ,")
    assert d == DC_O, (DC0, DC_O)


class AdS(k53.AdM):
    """k53's evaluator with spines past the head, arguments, telescopes, instantiation and bound variables' typing"""

    def _isset(self, s):
        if s == "KPrl":
            return self.st("elexi", [self.st("kprlscp", [], "KPrl e. KScp")], "KPrl e. _V")
        tk = s.split()
        if tk[0] == "dom":
            X = " ".join(tk[1:])
            return self.st("dmex", [self.isset(X)], "%s e. _V" % s)
        if len(tk) > 4 and tk[0] == "(" and tk[2] == "e." and term_end(tk, 0) == len(tk):
            k = self.top_index(tk[3:-1], "|->")
            if k is not None:
                return self.st("mptex", [self.isset(" ".join(tk[3:3 + k]))], "%s e. _V" % s)
        return k53.AdM._isset(self, s)

    def v_dom(self, T, X):
        """dom X for X a union of finite sets of pairs and ( 1st ` KPrl ) ( dmun , dmprop , dmsnop ) , else None"""
        vx, lx = self.norm(X)
        if vx == K9.A[16]:
            return None
        tk = vx.split()
        if tk[0] == "{" and term_end(tk, 0) == len(tk) and "|" not in tk:
            ps = S.split0(tk[1:-1], ",")
            prs = [S.pair(" ".join(x)) for x in ps]
            if len(ps) not in (1, 2) or None in prs:
                return None
            if len(ps) == 1:
                V = "{ %s }" % prs[0][0]
                l2 = self.st("dmsnop", [self.isset(prs[0][1])], "dom %s = %s" % (vx, V))
            else:
                V0 = "{ %s , %s }" % (prs[0][0], prs[1][0])
                V = "( { %s } u. { %s } )" % (prs[0][0], prs[1][0])
                l2 = self.st("eqtri", [self.st("dmprop", [self.isset(prs[0][1]), self.isset(prs[1][1])], "dom %s = %s" % (vx, V0)), self.st("df-pr", [], "%s = %s" % (V0, V))], "dom %s = %s" % (vx, V))
            l1 = None if lx is None else self.st("dmeqi", [lx], "dom %s = dom %s" % (X, vx))
            return V, self.tr(T, "dom %s" % vx, V, l1, l2)
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            k = self.top_index(tk[1:-1], "u.")
            if k is None:
                return None
            A_, B_ = " ".join(tk[1:k + 1]), " ".join(tk[k + 2:-1])
            R_ = "( dom %s u. dom %s )" % (A_, B_)
            l2 = self.st("dmun", [], "dom %s = %s" % (vx, R_))
            va, la = self.norm("dom %s" % A_)
            vb, lb = self.norm("dom %s" % B_)
            V = "( %s u. %s )" % (va, vb)
            l3 = None if la is None and lb is None else self.st("uneq12i", [self.refl("dom %s" % A_, la), self.refl("dom %s" % B_, lb)], "%s = %s" % (R_, V))
            l1 = None if lx is None else self.st("dmeqi", [lx], "dom %s = dom %s" % (X, vx))
            return V, self.tr(T, R_, V, self.tr(T, "dom %s" % vx, R_, l1, l2), l3)
        return None

    def _value(self, T):
        tk = T.split()
        if tk[0] == "dom":
            r = self.v_dom(T, " ".join(tk[1:]))
            if r is not None:
                return r
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            inner = tk[1:-1]
            for op, fn in (("KSp", self.v_ksp), ("KAg", self.v_kag), ("KTl", self.v_ktl), ("KTy", self.v_kty)):
                k = self.top_index(inner, op)
                if k is not None:
                    r = fn(T, " ".join(inner[:k]), " ".join(inner[k + 1:]))
                    if r is not None:
                        return r
                    break
        return k53.AdM._value(self, T)

    def num_suc(self, n):
        """the numeral value m >= 1 of n: (m, label of n = suc NUM(m-1)) or None"""
        vn, l0 = self.norm(n)
        m = S.numv(vn)
        if m is None or m == 0:
            return None
        return m, self.tr(n, vn, "suc %s" % NUM(m - 1), l0, self.unf(m))

    def v_ksp(self, T, e, n):
        """( e KSp n ) , n >= 1 : ( ( 1st ` ( 2nd ` e ) ) KSp n - 1 ) ( kspsuc )"""
        ms = self.num_suc(n)
        if ms is None:
            return None
        m, ln = ms
        M = NUM(m - 1)
        ve, le = self.norm(e)
        T1 = "( %s KSp suc %s )" % (ve, M)
        R1 = "( ( 1st ` ( 2nd ` %s ) ) KSp %s )" % (ve, M)
        l1 = self.c_ov(e, "KSp", n, ve, "suc %s" % M, le, ln)
        x = self.st("kspsuc", [self.isset(ve)], "( %s e. _om -> %s = %s )" % (M, T1, R1))
        l2 = self.st("ax-mp", [self.nn(m - 1), x], "%s = %s" % (T1, R1))
        v, l3 = self.norm(R1)
        return v, self.tr(T, R1, v, self.tr(T, T1, R1, l1, l2), l3)

    def v_kag(self, T, e, n):
        """( e KAg n ) = ( 2nd ` ( 2nd ` ( e KSp n ) ) ) ( kagval )"""
        ve, le = self.norm(e)
        vn, ln = self.norm(n)
        m = S.numv(vn)
        if m is None:
            return None
        T1 = "( %s KAg %s )" % (ve, vn)
        R1 = "( 2nd ` ( 2nd ` ( %s KSp %s ) ) )" % (ve, vn)
        l1 = self.c_ov(e, "KAg", n, ve, vn, le, ln)
        x = self.st("kagval", [], "( ( %s e. _V /\\ %s e. _om ) -> %s = %s )" % (ve, vn, T1, R1))
        l2 = self.st("mp2an", [self.isset(ve), self.nn(m), x], "%s = %s" % (T1, R1))
        v, l3 = self.norm(R1)
        return v, self.tr(T, R1, v, self.tr(T, T1, R1, l1, l2), l3)

    def v_ktl(self, T, X, n):
        """( X KTl n ) , n >= 1 ( ktlsuc ); n = (/) is k38's"""
        ms = self.num_suc(n)
        if ms is None:
            return None
        m, ln = ms
        M = NUM(m - 1)
        vx, lx = self.norm(X)
        T1 = "( %s KTl suc %s )" % (vx, M)
        B = "( 1st ` ( 2nd ` ( ( KBd ` %s ) ` %s ) ) )" % (vx, M)
        R1 = "<. 1o , <. %s , ( %s KTl %s ) >. >." % (B, vx, M)
        l1 = self.c_ov(X, "KTl", n, vx, "suc %s" % M, lx, ln)
        x = self.st("ktlsuc", [], "( ( %s e. _V /\\ %s e. _om ) -> %s = %s )" % (vx, M, T1, R1))
        l2 = self.st("mp2an", [self.isset(vx), self.nn(m - 1), x], "%s = %s" % (T1, R1))
        v, l3 = self.norm(R1)
        return v, self.tr(T, R1, v, self.tr(T, T1, R1, l1, l2), l3)

    def v_kty(self, T, X, n):
        """( <. A , G >. KTy n ) ( kty0p , ktysucp )"""
        vx, lx = self.norm(X)
        pa = S.pair(vx)
        vn, ln = self.norm(n)
        m = S.numv(vn)
        if pa is None or m is None:
            return None
        A_, G = pa
        hAG = [self.isset(A_), self.isset(G)]
        if m == 0:
            T1 = "( %s KTy (/) )" % vx
            l1 = self.c_ov(X, "KTy", n, vx, "(/)", lx, ln)
            x = self.st("kty0p", [], "( ( %s e. _V /\\ %s e. _V ) -> %s = %s )" % (A_, G, T1, A_))
            l2 = self.st("mp2an", hAG + [x], "%s = %s" % (T1, A_))
            v, l3 = self.norm(A_)
            return v, self.tr(T, A_, v, self.tr(T, T1, A_, l1, l2), l3)
        M = NUM(m - 1)
        T1 = "( %s KTy suc %s )" % (vx, M)
        R1 = "( ( KInst ` ( 2nd ` ( 2nd ` ( %s KTy %s ) ) ) ) ` <. ( %s ` %s ) , (/) >. )" % (vx, M, G, M)
        l1 = self.c_ov(X, "KTy", n, vx, "suc %s" % M, lx, self.tr(n, vn, "suc %s" % M, ln, self.unf(m)))
        H = "( ( %s e. _V /\\ %s e. _V ) /\\ %s e. _om )" % (A_, G, M)
        h = self.st("pm3.2i", [self.st("pm3.2i", hAG, "( %s e. _V /\\ %s e. _V )" % (A_, G)), self.nn(m - 1)], H)
        x = self.st("ktysucp", [], "( %s -> %s = %s )" % (H, T1, R1))
        l2 = self.st("ax-mp", [h, x], "%s = %s" % (T1, R1))
        v, l3 = self.norm(R1)
        return v, self.tr(T, R1, v, self.tr(T, T1, R1, l1, l2), l3)

    def apply_fn(self, T, F, X):
        ftk = F.split()
        if ftk[0] == "(" and ftk[2] == "`" and ftk[1] in ("KInst", "KLift", "KInsL", "KBa"):
            e = " ".join(ftk[3:-1])
            ve, le = self.norm(e)
            vx, lx = self.norm(X)
            if ftk[1] == "KInsL":
                v, l2 = self.kinsl(ve, vx)
            elif ftk[1] == "KBa":
                pe = S.pair(ve)
                if pe is None or S.numv(pe[1]) is None or S.numv(vx) is None:
                    return None
                v, l2 = self.kba(pe[0], S.numv(vx), S.numv(pe[1]))
            else:
                pa = S.pair(vx)
                if pa is None or S.numv(pa[1]) is None:
                    return None
                if ftk[1] == "KInst":
                    v, l2 = self.kinst(ve, pa[0], S.numv(pa[1]))
                else:
                    if S.numv(pa[0]) is None:
                        return None
                    v, l2 = self.klift(ve, S.numv(pa[0]), S.numv(pa[1]))
            Fv = "( %s ` %s )" % (ftk[1], ve)
            l1 = self.c_fv(F, X, Fv, vx, self.c_fv(ftk[1], e, ftk[1], ve, None, le), lx)
            return v, self.tr(T, "( %s ` %s )" % (Fv, vx), v, l1, l2)
        return k53.AdM.apply_fn(self, T, F, X)

    def normlist(self, B, U):
        """( j e. _om |-> ( ( KInL ` ( B ` j ) ) ` U ) ) = U for the identity list B and a map U on _om , else ksmoke's"""
        mb, mu = S.mptparts(B), S.mptparts(U)
        if mb is None or mu is None or mb[1] != "_om" or mu[1] != "_om" or mb[2] != "<. 4o , %s >." % mb[0]:
            return k53.AdM.normlist(self, B, U)
        key = ("normlist_id", B, U)
        if key in self.memo:
            return self.memo[key]
        T = "( j e. _om |-> ( ( KInL ` ( %s ` j ) ) ` %s ) )" % (B, U)
        H = "j e. _om"
        P4 = "<. 4o , j >."
        h = self.st("!cong", [], "( %s = j -> <. 4o , %s >. = %s )" % (mb[0], mb[0], P4))
        a = self.st("fvmpt", [h, self.st("eqid", [], "%s = %s" % (B, B)), self.isset(P4)], "( %s -> ( %s ` j ) = %s )" % (H, B, P4))
        b = self.st("fveq2d", [a], "( %s -> ( KInL ` ( %s ` j ) ) = ( KInL ` %s ) )" % (H, B, P4))
        c = self.st("fveq1d", [b], "( %s -> ( ( KInL ` ( %s ` j ) ) ` %s ) = ( ( KInL ` %s ) ` %s ) )" % (H, B, U, P4, U))
        x = self.st("kinlpv", [self.isset("j")], "( %s e. %s -> ( ( KInL ` %s ) ` %s ) = ( %s ` j ) )" % (U, S.LWO, P4, U, U))
        k = self.st("ax-mp", [self.ulw(U), x], "( ( KInL ` %s ) ` %s ) = ( %s ` j )" % (P4, U, U))
        d = self.st("eqtrdi", [c, k], "( %s -> ( ( KInL ` ( %s ` j ) ) ` %s ) = ( %s ` j ) )" % (H, B, U, U))
        ETA = "( j e. _om |-> ( %s ` j ) )" % U
        e = self.st("mpteq2ia", [d], "%s = %s" % (T, ETA))
        fn = self.st("fnmpti", [self.isset(mu[2]), self.st("eqid", [], "%s = %s" % (U, U))], "%s Fn _om" % U)
        u = self.st("mpbi", [fn, self.st("dffn5", [], "( %s Fn _om <-> %s = %s )" % (U, U, ETA))], "%s = %s" % (U, ETA))
        r = (U, self.st("eqtr4i", [e, u], "%s = %s" % (T, U)))
        self.memo[key] = r
        return r

    def kinst(self, e, a, k):
        """( ( KInst ` e ) ` <. a , NUM(k) >. ) for expression values e and a"""
        key = ("kinst", e, a, k)
        if key in self.memo:
            return self.memo[key]
        K = NUM(k)
        P_ = "<. %s , %s >." % (a, K)
        T = "( ( KInst ` %s ) ` %s )" % (e, P_)
        t, ps = S.parts(e)
        pre = "( ( %s e. LW /\\ %s e. _om ) -> " % (a, K)

        def eq(R_):
            x = self.st("kinst%sp" % S.TAGL[t], self.comp_hyps(e), pre + "%s = %s )" % (T, R_))
            return self.st("mp2an", [self.lw(a), self.nn(k), x], "%s = %s" % (T, R_))
        if t == 0:
            A_ = ps[0]
            i = S.numv(A_)
            assert i is not None and i <= k, e
            R_ = "if ( %s e. %s , <. (/) , %s >. , if ( %s = %s , ( ( KLift ` %s ) ` <. %s , (/) >. ) , <. (/) , U. %s >. ) )" % (A_, K, A_, A_, K, a, K, A_)
            vi, li = self.ifsel(R_)
            l1 = self.tr(T, R_, vi, eq(R_), li)
            if i < k:
                r = (vi, l1)
            else:
                v, l3 = self.klift(a, k, 0)
                r = (v, self.tr(T, vi, v, l1, l3))
        elif t in (1, 2):
            r = (e, eq(e))
        else:
            A_, B = ps
            TG = NUMS[t]
            iA = "( ( KInst ` %s ) ` %s )" % (A_, P_)
            iB = "( ( KInst ` %s ) ` <. %s , %s >. )" % (B, a, "suc %s" % K if t > 3 else K)
            R_ = "<. %s , <. %s , %s >. >." % (TG, iA, iB)
            l1 = eq(R_)
            vA, lA = self.kinst(A_, a, k)
            if t > 3:
                iB2 = "( ( KInst ` %s ) ` <. %s , %s >. )" % (B, a, NUM(k + 1))
                ls = self.c_op(a, "suc %s" % K, a, NUM(k + 1), None, self.fold(k + 1))
                ls = self.c_fv("( KInst ` %s )" % B, "<. %s , suc %s >." % (a, K), "( KInst ` %s )" % B, "<. %s , %s >." % (a, NUM(k + 1)), None, ls)
                vB, lB = self.kinst(B, a, k + 1)
                lB = self.tr(iB, iB2, vB, ls, lB)
            else:
                vB, lB = self.kinst(B, a, k)
            l3 = self.c_op(iA, iB, vA, vB, lA, lB)
            l3 = self.c_op(TG, "<. %s , %s >." % (iA, iB), TG, "<. %s , %s >." % (vA, vB), None, l3)
            v = "<. %s , <. %s , %s >. >." % (TG, vA, vB)
            r = (v, self.tr(T, R_, v, l1, l3))
        self.memo[key] = r
        return r

    def fvmpt(self, F, a):
        """( F ` NUM(a) ) fully evaluated ( ksmoke's fvmpt normalizes only if-chains, successors and pairs )"""
        v, l1 = k53.AdM.fvmpt(self, F, a)
        v2, l2 = self.norm(v)
        return v2, self.tr("( %s ` %s )" % (F, NUM(a)), v, v2, l1, l2)

    def ral_d1(self, x, ph, st):
        """A. x e. ( _om ^m _om ) ( A C_ A ) ( ssid ), else k38's"""
        q = S.split0(ph.split(), "C_")
        if len(q) == 2 and q[0] == q[1]:
            A_ = " ".join(q[0])
            s1 = self.st("ssid", [], "%s C_ %s" % (A_, A_))
            return self.st("rgen", [self.st("a1i", [s1], "( %s e. %s -> %s )" % (x, k38.D1, ph))], st)
        return k53.AdM.ral_d1(self, x, ph, st)

    # ---------------- bound variables' typing
    def ctx(self, G):
        """G e. KCtx for a context value"""
        key = ("ctx", G)
        if key in self.memo:
            return self.memo[key]
        if G == "<. (/) , (/) >.":
            r = self.st("kctx0", [], "%s e. KCtx" % G)
        else:
            tg, rest = S.pair(G)
            assert tg == "1o", G
            a, G1 = S.pair(rest)
            x = self.st("kctxc", [], "( ( %s e. KEx /\\ %s e. KCtx ) -> %s e. KCtx )" % (a, G1, G))
            r = self.st("ax-mp", [self.st("pm3.2i", [self.kex(a), self.ctx(G1)], "( %s e. KEx /\\ %s e. KCtx )" % (a, G1)), x], "%s e. KCtx" % G)
        self.memo[key] = r
        return r

    def vinst(self, lemma, SG, cur, vals):
        """instantiate the setvars cur of lemma's statement SG ( a function of them ) at vals ( vtocl )"""
        lab = self.st(lemma, [], SG(*cur))
        cur = list(cur)
        for i_, val in enumerate(vals):
            nxt = list(cur)
            nxt[i_] = val
            if val != cur[i_]:
                h = self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (cur[i_], val, SG(*cur), SG(*nxt)))
                lab = self.st("vtocl", [self.isset(val), h, lab], SG(*nxt))
            cur = nxt
        return lab

    def conv(self, lab, A_, Ax, Av, la):
        """from lab : A_ ( a statement containing Ax ) and la : Ax = Av , the statement with Av"""
        if la is None:
            return lab, A_
        B_ = A_.replace(Ax, Av)
        bi = self.st("ax-mp", [la, self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (Ax, Av, A_, B_))], "( %s <-> %s )" % (A_, B_))
        return self.st("mpbi", [lab, bi], B_), B_

    def lookup(self, G, i, EE):
        """(label of <. (/) , <. G , <. NUM(i) , T >. >. >. e. ( KDer ` EE ) , T ) with T a value"""
        key = ("lookup", G, i, EE)
        if key in self.memo:
            return self.memo[key]
        tg, rest = S.pair(G)
        assert tg == "1o", G
        a, G1 = S.pair(rest)
        KD = "( KDer ` %s )" % EE
        hE = self.isset(EE)
        if i == 0:
            base = a
            LF = "( ( KLift ` %s ) ` <. 1o , (/) >. )" % a
            SG = lambda g, a_: "( ( %s e. _V /\\ ( %s e. KCtx /\\ %s e. KEx ) ) -> <. (/) , <. <. 1o , <. %s , %s >. >. , <. (/) , ( ( KLift ` %s ) ` <. 1o , (/) >. ) >. >. >. e. %s )" % (EE, g, a_, a_, g, a_, KD)
            lem = self.vinst("kdrlk0", SG, ["g", "a"], [G1, a])
            H = "( %s e. _V /\\ ( %s e. KCtx /\\ %s e. KEx ) )" % (EE, G1, a)
            h = self.st("pm3.2i", [hE, self.st("pm3.2i", [self.ctx(G1), self.kex(a)], "( %s e. KCtx /\\ %s e. KEx )" % (G1, a))], H)
            J = "<. (/) , <. %s , <. (/) , %s >. >. >. e. %s" % (G, LF, KD)
            lab = self.st("ax-mp", [h, lem], J)
        else:
            lb, b = self.lookup(G1, i - 1, EE)
            base = b
            M = NUM(i - 1)
            LF = "( ( KLift ` %s ) ` <. 1o , (/) >. )" % b
            SG = lambda g, a_, b_, i_: "( ( %s e. _V /\\ ( ( %s e. KCtx /\\ %s e. KEx /\\ %s e. KEx ) /\\ %s e. _om ) /\\ <. (/) , <. %s , <. %s , %s >. >. >. e. %s ) -> <. (/) , <. <. 1o , <. %s , %s >. >. , <. suc %s , ( ( KLift ` %s ) ` <. 1o , (/) >. ) >. >. >. e. %s )" % (
                EE, g, a_, b_, i_, g, i_, b_, KD, a_, g, i_, b_, KD)
            lem = self.vinst("kdrlks", SG, ["g", "a", "b", "i"], [G1, a, b, M])
            H3 = "( %s e. KCtx /\\ %s e. KEx /\\ %s e. KEx )" % (G1, a, b)
            H = "( %s e. _V /\\ ( %s /\\ %s e. _om ) /\\ <. (/) , <. %s , <. %s , %s >. >. >. e. %s )" % (EE, H3, M, G1, M, b, KD)
            h3 = self.st("3pm3.2i", [self.ctx(G1), self.kex(a), self.kex(b)], H3)
            h = self.st("3pm3.2i", [hE, self.st("pm3.2i", [h3, self.nn(i - 1)], "( %s /\\ %s e. _om )" % (H3, M)), lb], H)
            J = "<. (/) , <. %s , <. suc %s , %s >. >. >. e. %s" % (G, M, LF, KD)
            lab = self.st("ax-mp", [h, lem], J)
            lab, J = self.conv(lab, J, "suc %s" % M, NUM(i), self.fold(i))
        v, lv = self.klift(base, 1, 0)
        lab, J = self.conv(lab, J, LF, v, lv)
        r = (lab, v)
        self.memo[key] = r
        return r

    def der_var(self, G, X, T, EE, st):
        """<. 1o , <. G , <. X , <. X , T >. >. >. >. e. ( KDer ` EE ) for a bound variable X ( kdrbvar )"""
        I_ = S.parts(X)[1][0]
        i = S.numv(I_)
        lk, Ti = self.lookup(G, i, EE)
        assert Ti == T, (Ti, T)
        KD = "( KDer ` %s )" % EE
        SG = lambda g, i_, a_: "( ( %s e. _V /\\ ( %s e. KCtx /\\ %s e. _om /\\ %s e. KEx ) /\\ <. (/) , <. %s , <. %s , %s >. >. >. e. %s ) -> <. 1o , <. %s , <. <. (/) , %s >. , <. <. (/) , %s >. , %s >. >. >. >. e. %s )" % (
            EE, g, i_, a_, g, i_, a_, KD, g, i_, i_, a_, KD)
        lem = self.vinst("kdrbvar", SG, ["g", "i", "a"], [G, I_, T])
        H3 = "( %s e. KCtx /\\ %s e. _om /\\ %s e. KEx )" % (G, I_, T)
        H = "( %s e. _V /\\ %s /\\ <. (/) , <. %s , <. %s , %s >. >. >. e. %s )" % (EE, H3, G, I_, T, KD)
        h = self.st("3pm3.2i", [self.isset(EE), self.st("3pm3.2i", [self.ctx(G), self.nn(i), self.kex(T)], H3), lk], H)
        return self.st("ax-mp", [h, lem], st)

    def member(self, st):
        """(truth, label of st or of its negation) for NUM e. N with N a name set ( unions , singletons , ranges ) , or None"""
        ps = S.split0(st.split(), "e.")
        if len(ps) != 2 or S.numv(" ".join(ps[0])) is None:
            return None
        tN = ps[1]
        if tN[0] == "{" and term_end(tN, 0) == len(tN) and "|" not in tN and "," not in tN:
            return self.gname_in(S.numv(" ".join(ps[0])), " ".join(tN))
        if tN[0] == "(" and term_end(tN, 0) == len(tN) and self.top_index(tN[1:-1], "u.") is not None:
            return self.gname_in(S.numv(" ".join(ps[0])), " ".join(tN))
        return None

    def _refute(self, st):
        r = self.member(st)
        if r is not None:
            assert not r[0], st
            return r[1]
        return k53.AdM._refute(self, st)

    def _prove(self, st):
        r = self.member(st)
        if r is not None:
            assert r[0], st
            return r[1]
        tk = st.split()
        ps = S.split0(tk, "C_")
        if len(ps) == 2 and S.numv(" ".join(ps[0])) is not None and S.numv(" ".join(ps[1])) is not None:
            a, b = S.numv(" ".join(ps[0])), S.numv(" ".join(ps[1]))
            A_, B_ = NUM(a), NUM(b)
            assert a <= b, st
            if a == b:
                return self.st("ssid", [], st)
            od = self.st("ax-mp", [self.nn(b), self.st("nnord", [], "( %s e. _om -> Ord %s )" % (B_, B_))], "Ord %s" % B_)
            return self.st("mp2an", [od, self.lt(a, b), self.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s )" % (B_, A_, B_, st))], st)
        ps = S.split0(tk, "e.")
        if len(ps) == 2 and " ".join(ps[1]).startswith("( KDer ` "):
            st2, bl = self.rewrite(st)
            if bl is not None:
                return self.st("mpbir", [self.prove(st2), bl], st)
            G, X, Y, T = self.judg(" ".join(ps[0]))
            if X == Y and S.parts(X)[0] == 0:
                return self.der_var(G, X, T, " ".join(ps[1][3:-1]), st)
        return k53.AdM._prove(self, st)

    def ex_lv(self, v, ph, st):
        """E. v e. ( KLv ` _om ) ( DER(v) /\\ bound ) for a bound variable: the witness is its type's level in the context"""
        tk = ph.split()
        parts = S.split0(tk[1:-1], "/\\")
        dps = S.split0(parts[0], "e.")
        G, X, Y, T = self.judg(" ".join(dps[0]))
        if S.parts(X)[0] != 0:
            return k53.AdM.ex_lv(self, v, ph, st)
        lk, Ti = self.lookup(G, S.numv(S.parts(X)[1][0]), " ".join(dps[1][3:-1]))
        tv, vs = S.parts(Ti)
        assert tv == 1 and T == "<. 1o , %s >." % v, (Ti, T)
        W = vs[0]
        phW = " ".join(W if x == v else x for x in tk)
        h = self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (v, W, ph, phW))
        r = self.st("rspcev", [h], "( ( %s e. %s /\\ %s ) -> %s )" % (W, LVO, phW, st))
        return self.st("mp2an", [self.lvmem(W), self.prove(phW), r], st)


def gen_kadmopt():
    p = P("kadmopt", "Lean's Option (former 16 with one universe parameter and one parameter, constructors 17 and 18, recursor 19) passes the admissibility clause of an inductive declaration with one type former at the prelude.")
    ev = AdS(p)
    labs = {}
    for leaf in kasm.leaves(ADMT_O):
        labs[leaf] = ev.prove(leaf)

    def build(t):
        if isinstance(t, str):
            return labs[t]
        ls = [build(x) for x in t]
        return p.st("pm3.2i" if len(t) == 2 else "3pm3.2i", ls, tstr(t))
    build(ADMT_O)
    p.done()


def build_tree(p, t, labs):
    """the conjunction tree t from the labels of its leaves"""
    if isinstance(t, str):
        return labs[t]
    ls = [build_tree(p, x, labs) for x in t]
    return p.st("pm3.2i" if len(t) == 2 else "3pm3.2i", ls, tstr(t))


def blk_mem(ev, p, DC, CS, ents):
    """DC e. KBLK for a declaration DC = <. <. J , A >. , <. <. P , Q >. , <. G , CS >. >. >. with two constructors ents = [ ( name , type , fields ) ]"""
    assert len(ents) == 2
    J, A_ = S.pair(S.pair(DC)[0])
    PQ, GCS = S.pair(S.pair(DC)[1])
    Pv, Qv = S.pair(PQ)
    Gv, CS2 = S.pair(GCS)
    assert CS2 == CS

    def kex(C):
        Cv, lC = ev.norm(C)
        k = ev.kex(Cv)
        return k if lC is None else p.st("eqeltri", [lC, k], "%s e. KEx" % C)

    def ent(nm, C, f):
        a = p.st("opelxpii", [kex(C), ev.nn(f)], "<. %s , %s >. e. ( KEx X. _om )" % (C, NUM(f)))
        return p.st("opelxpii", [ev.nn(nm), a], "<. %s , <. %s , %s >. >. e. %s" % (NUM(nm), C, NUM(f), XC))
    E0 = "<. %s , <. %s , %s >. >." % (NUM(ents[0][0]), ents[0][1], NUM(ents[0][2]))
    E1 = "<. %s , <. %s , %s >. >." % (NUM(ents[1][0]), ents[1][1], NUM(ents[1][2]))
    IF = lambda y: "if ( %s = (/) , %s , if ( %s = 1o , %s , (/) ) )" % (y, E0, y, E1)
    assert CS == "( y e. 2o |-> %s )" % IF("y")
    t0 = p.st("iftrue", [], "( y = (/) -> %s = %s )" % (IF("y"), E0))
    c0 = p.st("eqeltrd", [t0, p.st("a1i", [ent(*ents[0])], "( y = (/) -> %s e. %s )" % (E0, XC))], "( y = (/) -> %s e. %s )" % (IF("y"), XC))
    cg = p.st("!cong", [], "( y = 1o -> %s = %s )" % (IF("y"), IF("1o")))
    v1, l1 = ev.ifsel(IF("1o"))
    assert v1 == E1
    t1 = p.st("eqtrdi", [cg, l1], "( y = 1o -> %s = %s )" % (IF("y"), E1))
    c1 = p.st("eqeltrd", [t1, p.st("a1i", [ent(*ents[1])], "( y = 1o -> %s e. %s )" % (E1, XC))], "( y = 1o -> %s e. %s )" % (IF("y"), XC))
    jo = p.st("jaoi", [c0, c1], "( ( y = (/) \\/ y = 1o ) -> %s e. %s )" % (IF("y"), XC))
    e2 = p.st("eleq2i", [p.st("df2o3", [], "2o = { (/) , 1o }")], "( y e. 2o <-> y e. { (/) , 1o } )")
    dj = p.st("sylbi", [e2, p.st("elpri", [], "( y e. { (/) , 1o } -> ( y = (/) \\/ y = 1o ) )")], "( y e. 2o -> ( y = (/) \\/ y = 1o ) )")
    ic = p.st("syl", [dj, jo], "( y e. 2o -> %s e. %s )" % (IF("y"), XC))
    fm = p.st("fmpti", [p.st("eqid", [], "%s = %s" % (CS, CS)), ic], "%s : 2o --> %s" % (CS, XC))
    fx = p.st("ax-mp", [fm, p.st("fssxp", [], "( %s : 2o --> %s -> %s C_ ( 2o X. %s ) )" % (CS, XC, CS, XC))], "%s C_ ( 2o X. %s )" % (CS, XC))
    o2 = p.st("mp2an", [p.st("ordom", [], "Ord _om"), p.st("2onn", [], "2o e. _om"), p.st("ordelss", [], "( ( Ord _om /\\ 2o e. _om ) -> 2o C_ _om )")], "2o C_ _om")
    xs = p.st("ax-mp", [o2, p.st("xpss1", [], "( 2o C_ _om -> ( 2o X. %s ) C_ ( _om X. %s ) )" % (XC, XC))], "( 2o X. %s ) C_ ( _om X. %s )" % (XC, XC))
    ss = p.st("sstri", [fx, xs], "%s C_ ( _om X. %s )" % (CS, XC))
    PW = "~P ( _om X. %s )" % XC
    pw = p.st("mpbir", [ss, p.st("ax-mp", [ev.isset(CS), p.st("elpwg", [], "( %s e. _V -> ( %s e. %s <-> %s C_ ( _om X. %s ) ) )" % (CS, CS, PW, CS, XC))], "( %s e. %s <-> %s C_ ( _om X. %s ) )" % (CS, PW, CS, XC))], "%s e. %s" % (CS, PW))
    gc = p.st("opelxpii", [ev.nn(S.numv(Gv)), pw], "%s e. ( _om X. %s )" % (GCS, PW))
    pq = p.st("opelxpii", [ev.nn(S.numv(Pv)), ev.nn(S.numv(Qv))], "%s e. ( _om X. _om )" % PQ)
    r2 = p.st("opelxpii", [pq, gc], "%s e. ( ( _om X. _om ) X. ( _om X. %s ) )" % (S.pair(DC)[1], PW))
    r1 = p.st("opelxpii", [ev.nn(S.numv(J)), kex(A_)], "%s e. ( _om X. KEx )" % S.pair(DC)[0])
    return p.st("opelxpii", [r1, r2], "%s e. %s" % (DC, KBLK))


def kprl_f(p):
    """KPrl e. KEnvF"""
    lab = p.st("kenvbpre", [], "KPrl e. KEnvB")
    for a, b, th in (("KEnvB", "KEnvC", "kenvbc"), ("KEnvC", "KEnvD", "kenvcd"), ("KEnvD", "KEnvE", "kenvde"), ("KEnvE", "KEnvF", "kenvef")):
        lab = p.st("sselii", [p.st(th, [], "%s C_ %s" % (a, b)), lab], "KPrl e. %s" % b)
    return lab


def gen_kenvgopt():
    p = P("kenvgopt", "The prelude extended by Lean's Option (former 16, constructors 17 and 18, recursor 19, one universe parameter, the recursor's two), paired with the record of Option's block, is an environment of ` KEnvG ` .")
    ev = AdS(p)
    g0 = p.st("ax-mp", [kprl_f(p), p.st("kenvfg", [], "( KPrl e. KEnvF -> <. KPrl , (/) >. e. KEnvG )")], "<. KPrl , (/) >. e. KEnvG")
    H = kasm.tinst(ADD4AR_H, VO)
    labs = {"<. KPrl , (/) >. e. KEnvG": g0, "%s e. _V" % DC_O: ev.isset(DC_O), "%s e. _V" % NUM(R_O): ev.isset(NUM(R_O)),
            "1o e. _om": ev.nn(1), "2o e. _om": ev.nn(2), tstr(ADMT_O): p.st("kadmopt", [], tstr(ADMT_O)),
            "%s e. %s" % (DC_O, KBLK): blk_mem(ev, p, DC_O, CS_O, [(I_NONE, C_NONE, 0), (I_SOME, C_SOME, 1)])}
    assert H[1][0] == ADMT_O
    h1 = build_tree(p, H[0], labs)
    h2 = p.st("pm3.2i", [labs[tstr(ADMT_O)], labs["%s e. %s" % (DC_O, KBLK)]], tstr(H[1]))
    h = p.st("pm3.2i", [h1, h2], tstr(H))
    C = "<. %s , %s >. e. KEnvG" % (EXT_O, REC_O)
    p.st("ax-mp", [h, p.st("kenvgadd4ar", [], "( %s -> %s )" % (tstr(H), C))], C)
    p.done()
    p = P("kconsopt", "Consistency of the prelude extended by Lean's Option: no closed term has type ` forall A : Prop , A ` .")
    a = p.st("kenvgopt", [], "<. %s , %s >. e. KEnvG" % (EXT_O, REC_O))
    b = p.st("kenvgcons", [], "( <. %s , %s >. e. KEnvG -> -. %s e. ( KDer ` %s ) )" % (EXT_O, REC_O, FJ, EXT_O))
    p.st("ax-mp", [a, b], "-. %s e. ( KDer ` %s )" % (FJ, EXT_O))
    p.done()


def dry(only):
    p = P("kscratch", "scratch")
    ev = AdS(p)
    for i, l in enumerate(kasm.leaves(ADMT_O)):
        if only and i not in only:
            continue
        try:
            ev.prove(l)
            print(i, "OK")
        except (ValueError, AssertionError, KeyError, TypeError, IndexError) as e:
            print(i, "FAIL", type(e).__name__, str(e)[:300])


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--dry":
        dry(set(int(x) for x in sys.argv[2:]))
    else:
        check_export()
        gen_kadmopt()
        gen_kenvgopt()
        open(sys.argv[1] if len(sys.argv) > 1 else "k89a.msrc", "w").write("\n".join(kh.L) + "\n")
