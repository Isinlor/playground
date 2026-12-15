#!/usr/bin/env python3
"""Step 4b, admissibility on a real declaration (k38): the prelude extended
by Lean's Nat lies in KEnvD.

` kadmnat ` proves the admissibility clause ` ADMR ` of ` df-kenvd ` (k37a)
for the encoding of Nat at the prelude ` KPrl ` , with names 16 (Nat), 17
(Nat.zero), 18 (Nat.succ) and 19 (Nat.rec); ` kenvdnat ` : the extension
is in KEnvD (by ` kenvdadd ` , ` kenvcd ` , ` kenvbc ` , ` kenvbpre ` );
` kconsnat ` : no closed term of the extension has type
` forall A : Prop , A ` .  The declaration is Lean's export of Nat
( rec_small.ndjson , read by k26a's ` decl ` and encoded by ksmoke's
` enc_decl ` ) with two changes of notation: the level lists of the
constant Nat inside the constructor types are written
( z e. _om |-> <. 4o , z >. ) (Nat has no level parameters, so this and the
export's list denote the same Lean term; k29 does the same for True), and
the constructor map binds ` y ` .  The proofs evaluate the printed clause
with k29's evaluator, extended by quantifiers over larger numerals, the
recursive positions ( ` KRp ` ), the names ( ` KNm ` ) of an expression
relative to the prelude's names, the level evaluations at every level
valuation, and one derivation: the field of Nat.succ has type Sort 1 in the
environment with Nat added (the constant rule, ` kdrconstdf ` ).  Writes
k38.msrc."""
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
import k29
import k22a as A
import k9spec as K9
import recgen as R
import k26a
import k28c
import k36a
import k37a
import k37b
del kh.L[:]

EXPORT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "rec_small.ndjson")
I_N, I_Z, I_S, R_N = 16, 17, 18, 19
SIG = {"Nat": I_N, "Nat.zero": I_Z, "Nat.succ": I_S, "Nat.rec": R_N}
ZLIST, ILIST = k29.ZLIST, k29.ILIST
AS = "<. 1o , <. 1o , <. (/) , (/) >. >. >."
C0 = "<. 2o , <. %s , %s >. >." % (NUM(I_N), ZLIST)
C1 = "<. 5o , <. %s , %s >. >." % (C0, C0)
CS = "( y e. 2o |-> if ( y = (/) , <. %s , <. %s , (/) >. >. , if ( y = 1o , <. %s , <. %s , 1o >. >. , (/) ) ) )" % (NUM(I_Z), C0, NUM(I_S), C1)
DC = "<. <. %s , %s >. , <. <. (/) , (/) >. , <. 1o , %s >. >. >." % (NUM(I_N), AS, CS)


def check_export():
    """DC is the export's Nat up to the two changes of notation"""
    ex = R.Export(EXPORT)
    D, sig, order, nlev, ty, rhs, rname = k26a.decl(ex, "Nat")
    assert order == ["Nat", "Nat.zero", "Nat.succ", "Nat.rec"], order
    DC0 = S.enc_decl(D, SIG)
    LZ = "( i e. _om |-> <. (/) , (/) >. )"
    d = DC0.replace(LZ, ZLIST).replace("( x e. 2o |-> if ( x = (/) ,", "( y e. 2o |-> if ( y = (/) ,").replace("if ( x = 1o ,", "if ( y = 1o ,")
    assert d == DC, (DC0, DC)


SUBST = {"D": DC, "E": "KPrl", "R": NUM(R_N), "L": "(/)"}
ADMT = kasm.tinst(k37a.ADMR_t, SUBST)
RPB = "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ { %s } ) ) = 1o }" % (k28c.fJ, k28c.dmK("k"), "( 1st ` ( 1st ` D ) )")
YN = "dom ( 1st ` KPrl )"
LVO = "( KLv ` _om )"
D1 = "( _om ^m _om )"


class AdN(k29.Ad):
    """k29's evaluator with the operations Nat's clause needs"""

    # ---------------- sethood of finite unions of singletons
    def _isset(self, s):
        tk = s.split()
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            k = self.top_index(tk[1:-1], "u.")
            if k is not None:
                a, b = " ".join(tk[1:k + 1]), " ".join(tk[k + 2:-1])
                return self.st("unex", [self.isset(a), self.isset(b)], "%s e. _V" % s)
        if tk[0] == "{" and tk[-1] == "}" and "|" not in tk and term_end(tk, 0) == len(tk):
            return self.st("snex", [], "%s e. _V" % s)
        return k29.Ad._isset(self, s)

    # ---------------- values
    def _value(self, T):
        tk = T.split()
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            k = self.top_index(tk[1:-1], "KTl")
            if k is not None:
                a, b = " ".join(tk[1:k + 1]), " ".join(tk[k + 2:-1])
                vb, lb = self.norm(b)
                if vb == "(/)":
                    va, la = self.norm(a)
                    V = "<. (/) , (/) >."
                    l1 = self.c_ov(a, "KTl", b, va, vb, la, lb)
                    l2 = self.st("ax-mp", [self.isset(va), self.st("ktl0", [], "( %s e. _V -> ( %s KTl (/) ) = %s )" % (va, va, V))], "( %s KTl (/) ) = %s" % (va, V))
                    return V, self.tr(T, "( %s KTl (/) )" % va, V, l1, l2)
        return k29.Ad._value(self, T)

    def apply_fn(self, T, F, X):
        if F == "KRp":
            return self.krp(X)
        if F == "KNy":
            vx, lx = self.norm(X)
            v, l2 = self.kny(vx)
            return v, self.tr(T, "( KNy ` %s )" % vx, v, self.c_fv("KNy", X, "KNy", vx, None, lx), l2)
        ftk = F.split()
        if ftk[0] == "(" and ftk[1] == "KNm" and ftk[2] == "`":
            return self.knm_at(T, " ".join(ftk[3:-1]), X)
        if ftk[0] == "(" and ftk[1] == "KCl" and ftk[2] == "`":
            e = " ".join(ftk[3:-1])
            vx, lx = self.norm(X)
            n = S.numv(vx)
            if n is None:
                return None
            ve, le = self.norm(e)
            v, l2 = self.kcl(ve, n)
            l1 = self.c_fv("( KCl ` %s )" % e, X, "( KCl ` %s )" % ve, vx, self.c_fv("KCl", e, "KCl", ve, None, le), lx)
            return v, self.tr(T, "( ( KCl ` %s ) ` %s )" % (ve, vx), v, l1, l2)
        return k29.Ad.apply_fn(self, T, F, X)

    def ifand(self, T, ifs, XA, XB, va, la, vb, lb, l1):
        """T = if ( ( XA = 1o /\\ XB = 1o ) , 1o , (/) ) by l1, XA = va by la, XB = vb by lb: (value, label)"""
        cond = "( %s = 1o /\\ %s = 1o )" % (XA, XB)
        ba = self.st("eqeq1i", [la], "( %s = 1o <-> %s = 1o )" % (XA, va)) if la is not None else self.st("biid", [], "( %s = 1o <-> %s = 1o )" % (XA, va))
        bb = self.st("eqeq1i", [lb], "( %s = 1o <-> %s = 1o )" % (XB, vb)) if lb is not None else self.st("biid", [], "( %s = 1o <-> %s = 1o )" % (XB, vb))
        cond2 = "( %s = 1o /\\ %s = 1o )" % (va, vb)
        bi = self.st("anbi12i", [ba, bb], "( %s <-> %s )" % (cond, cond2))
        ifs2 = "if ( %s , 1o , (/) )" % cond2
        l2 = self.st("ifbieq12i", [bi, self.st("eqid", [], "1o = 1o"), self.st("eqid", [], "(/) = (/)")], "%s = %s" % (ifs, ifs2))
        v, l3 = self.ifsel(ifs2)
        cur = self.tr(T, ifs, ifs2, l1, l2)
        return v, self.tr(T, ifs2, v, cur, l3)

    def kcl(self, e, k):
        """( ( KCl ` e ) ` NUM(k) ) for an expression value e: (value, label)"""
        key = ("kcl", e, k)
        if key in self.memo:
            return self.memo[key]
        K = NUM(k)
        T = "( ( KCl ` %s ) ` %s )" % (e, K)
        t, ps = S.parts(e)
        pre = "( %s e. _om -> " % K
        if t == 0:
            ifs = "if ( %s e. %s , 1o , (/) )" % (ps[0], K)
            x = self.st("kclbv", self.comp_hyps(e), pre + "%s = %s )" % (T, ifs))
            l1 = self.st("ax-mp", [self.nn(k), x], "%s = %s" % (T, ifs))
            v, l2 = self.ifsel(ifs)
            r = (v, self.tr(T, ifs, v, l1, l2))
        elif t in (1, 2):
            x = self.st("kcl%sv" % S.TAGL[t], self.comp_hyps(e), pre + "%s = 1o )" % T)
            r = ("1o", self.st("ax-mp", [self.nn(k), x], "%s = 1o" % T))
        else:
            A_, B_ = ps
            kb = k if t == 3 else k + 1
            KB = K if t == 3 else "suc %s" % K
            XA = "( ( KCl ` %s ) ` %s )" % (A_, K)
            XB = "( ( KCl ` %s ) ` %s )" % (B_, KB)
            ifs = "if ( ( %s = 1o /\\ %s = 1o ) , 1o , (/) )" % (XA, XB)
            x = self.st("kcl%sv" % S.TAGL[t], self.comp_hyps(e), pre + "%s = %s )" % (T, ifs))
            l1 = self.st("ax-mp", [self.nn(k), x], "%s = %s" % (T, ifs))
            va, la = self.kcl(A_, k)
            vb, lb = self.kcl(B_, kb)
            if t != 3:
                XB1 = "( ( KCl ` %s ) ` %s )" % (B_, NUM(k + 1))
                lb = self.tr(XB, XB1, vb, self.c_fv("( KCl ` %s )" % B_, KB, "( KCl ` %s )" % B_, NUM(k + 1), None, self.fold(k + 1)), lb)
            r = self.ifand(T, ifs, XA, XB, va, la, vb, lb, l1)
        self.memo[key] = r
        return r

    def kny(self, E):
        """( KNy ` E ) for an expression value E: the number of its leading Pi binders"""
        key = ("kny", E)
        if key in self.memo:
            return self.memo[key]
        T = "( KNy ` %s )" % E
        T1 = "|^| { n e. _om | -. %s }" % self.phi5(E, "n")
        l1 = self.st("knyval", [], "( %s e. _V -> %s = ( _om i^i %s ) )" % (E, T, T1))
        l1 = self.st("ax-mp", [self.isset(E), l1], "%s = ( _om i^i %s )" % (T, T1))
        c = 0
        while True:
            tg, lt = self.first_of_bd(E, c)
            if tg != 5:
                break
            c += 1
        K1 = "( 1st ` ( ( KBd ` %s ) ` %s ) )" % (E, NUM(c))
        bi = self.st("eqeq1i", [lt], "( %s = 5o <-> %s = 5o )" % (K1, NUM(tg)))
        notpi = self.st("mtbir", [self.neq(tg, 5), bi], "-. %s" % self.phi5(E, NUM(c)))
        allk = "A. k e. %s %s" % (NUM(c), self.phi5(E, "k"))
        R_ = self.prove(allk) if c > 0 else self.st("ral0", [], allk)
        x = self.st("knpival", [], "( ( %s e. _om /\\ -. %s /\\ %s ) -> %s = %s )" % (NUM(c), self.phi5(E, NUM(c)), allk, T1, NUM(c)))
        l2 = self.st("mp3an", [self.nn(c), notpi, R_, x], "%s = %s" % (T1, NUM(c)))
        l3 = self.st("ineq2i", [l2], "( _om i^i %s ) = ( _om i^i %s )" % (T1, NUM(c)))
        ss = self.st("mp2an", [self.st("ordom", [], "Ord _om"), self.nn(c), self.st("ordelss", [], "( ( Ord _om /\\ %s e. _om ) -> %s C_ _om )" % (NUM(c), NUM(c)))], "%s C_ _om" % NUM(c))
        l4 = self.st("mpbi", [ss, self.st("sseqin2", [], "( %s C_ _om <-> ( _om i^i %s ) = %s )" % (NUM(c), NUM(c), NUM(c)))], "( _om i^i %s ) = %s" % (NUM(c), NUM(c)))
        cur = self.tr(T, "( _om i^i %s )" % T1, "( _om i^i %s )" % NUM(c), l1, l3)
        r = (NUM(c), self.tr(T, "( _om i^i %s )" % NUM(c), NUM(c), cur, l4))
        self.memo[key] = r
        return r

    def canon_nset(self, N):
        """(N', label N = N' or None) with N' a name set name_set knows"""
        if N == YN:
            return YN, None
        if N == K9.DN[16]:
            return YN, self.st("eqcomi", [self.dn_value()[1]], "%s = %s" % (K9.DN[16], YN))
        tk = N.split()
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            k = self.top_index(tk[1:-1], "u.")
            if k is not None:
                X, Sg = " ".join(tk[1:k + 1]), " ".join(tk[k + 2:-1])
                st_ = Sg.split()
                if st_[0] == "{" and st_[-1] == "}":
                    c = " ".join(st_[1:-1])
                    X2, lX = self.canon_nset(X)
                    c2, lc = self.norm(c)
                    if X2 == YN and S.numv(c2) is not None:
                        N2 = "( %s u. { %s } )" % (YN, c2)
                        lS = None if lc is None else self.st("sneqi", [lc], "{ %s } = { %s }" % (c, c2))
                        if lX is None and lS is None:
                            return N2, None
                        lX = lX if lX is not None else self.st("eqid", [], "%s = %s" % (X, X))
                        lS = lS if lS is not None else self.st("eqid", [], "{ %s } = { %s }" % (c, c))
                        return N2, self.st("uneq12i", [lX, lS], "%s = %s" % (N, N2))
            k = self.top_index(tk[1:-1], "\\")
            if k is not None and " ".join(tk[1:k + 1]) == "_om":
                Sg = tk[k + 2:-1]
                if Sg[0] == "{" and Sg[-1] == "}":
                    c = " ".join(Sg[1:-1])
                    c2, lc = self.norm(c)
                    if S.numv(c2) is not None:
                        N2 = "( _om \\ { %s } )" % c2
                        if lc is None:
                            return N2, None
                        lS = self.st("sneqi", [lc], "{ %s } = { %s }" % (c, c2))
                        return N2, self.st("difeq2i", [lS], "%s = %s" % (N, N2))
        return N, None

    def krp(self, X):
        """( KRp ` <. DC , J >. ) for a numeral J: the recursive positions, (/) or all fields"""
        pa = S.pair(X)
        if pa is None:
            return None
        D_, J = pa
        if S.numv(J) is None or D_ != DC:
            return None
        M = "( KRp ` %s )" % X
        RB = kasm.tsub(RPB, {"D": D_, "J": J})
        x = self.st("krpval", [], "( ( %s e. _V /\\ %s e. _V ) -> %s = %s )" % (D_, J, M, RB))
        l1 = self.st("mp2an", [self.isset(D_), self.isset(J), x], "%s = %s" % (M, RB))
        tk = RB.split()
        j = term_end(tk, 3)
        F = " ".join(tk[3:j])
        ps = " ".join(tk[j + 1:-1])
        assert tk[:4] == ["{", "k", "e.", "("] and tk[j] == "|", RB
        Fv, lf = self.norm(F)
        n = S.numv(Fv)
        assert n is not None, F
        RB2 = "{ k e. %s | %s }" % (Fv, ps)
        if lf is not None:
            l2 = self.st("rabeqi", [lf], "%s = %s" % (RB, RB2))
            l1 = self.st("eqtri", [l1, l2], "%s = %s" % (M, RB2))
        if n == 0:
            return "(/)", self.st("eqtri", [l1, self.st("rab0", [], "%s = (/)" % RB2)], "%s = (/)" % M)
        allps = "A. k e. %s %s" % (Fv, ps)
        try:
            al = self.prove(allps)
            e = self.st("rabid2", [], "( %s = %s <-> %s )" % (Fv, RB2, allps))
            l3 = self.st("eqcomi", [self.st("mpbir", [al, e], "%s = %s" % (Fv, RB2))], "%s = %s" % (RB2, Fv))
            return Fv, self.st("eqtri", [l1, l3], "%s = %s" % (M, Fv))
        except (ValueError, AssertionError):
            pass
        nps = "A. k e. %s -. %s" % (Fv, ps)
        al = self.prove(nps)
        e = self.st("rabeq0", [], "( %s = (/) <-> %s )" % (RB2, nps))
        return "(/)", self.st("eqtri", [l1, self.st("mpbir", [al, e], "%s = (/)" % RB2)], "%s = (/)" % M)

    def name_set(self, N):
        """the kinds of name sets the clause uses: ( _om \\ { I } ) , the prelude's names, with one more name"""
        if N == YN:
            return "Y", None
        m = re.match(r"^\( dom \( 1st ` KPrl \) u\. \{ (.*) \} \)$", N)
        if m and S.numv(m.group(1)) is not None:
            return "YI", S.numv(m.group(1))
        m = re.match(r"^\( _om \\ \{ (.*) \} \)$", N)
        if m and S.numv(m.group(1)) is not None:
            return "OM", S.numv(m.group(1))
        return None, None

    def nset_pw(self, N):
        """N e. ~P _om"""
        key = ("nsetpw2", N)
        if key in self.memo:
            return self.memo[key]
        kind, c = self.name_set(N)
        om = self.st("omex", [], "_om e. _V")
        if kind == "OM":
            r = self.nsetpw(c)
        elif kind == "Y":
            EV1 = A.EV1
            e1 = self.st("ax-mp", [self.st("kprlev", [], "KPrl e. %s" % A.EV), self.st("xp1st", [], "( KPrl e. %s -> ( 1st ` KPrl ) e. ~P %s )" % (A.EV, EV1))], "( 1st ` KPrl ) e. ~P %s" % EV1)
            e2 = self.st("ax-mp", [e1, self.st("elpwi", [], "( ( 1st ` KPrl ) e. ~P %s -> ( 1st ` KPrl ) C_ %s )" % (EV1, EV1))], "( 1st ` KPrl ) C_ %s" % EV1)
            d1 = self.st("ax-mp", [e2, self.st("dmss", [], "( ( 1st ` KPrl ) C_ %s -> %s C_ dom %s )" % (EV1, YN, EV1))], "%s C_ dom %s" % (YN, EV1))
            d2 = self.st("sstri", [d1, self.st("dmxpss", [], "dom %s C_ _om" % EV1)], "%s C_ _om" % YN)
            ep = self.st("ax-mp", [om, self.st("elpw2g", [], "( _om e. _V -> ( %s e. ~P _om <-> %s C_ _om ) )" % (YN, YN))], "( %s e. ~P _om <-> %s C_ _om )" % (YN, YN))
            r = self.st("mpbir", [d2, ep], "%s e. ~P _om" % N)
        elif kind == "YI":
            ys = self.st("ax-mp", [self.nset_pw(YN), self.st("elpwi", [], "( %s e. ~P _om -> %s C_ _om )" % (YN, YN))], "%s C_ _om" % YN)
            SN = "{ %s }" % NUM(c)
            ss = self.st("ax-mp", [self.nn(c), self.st("snssi", [], "( %s e. _om -> %s C_ _om )" % (NUM(c), SN))], "%s C_ _om" % SN)
            u = self.st("mpbi", [self.st("pm3.2i", [ys, ss], "( %s C_ _om /\\ %s C_ _om )" % (YN, SN)), self.st("unss", [], "( ( %s C_ _om /\\ %s C_ _om ) <-> %s C_ _om )" % (YN, SN, N))], "%s C_ _om" % N)
            ep = self.st("ax-mp", [om, self.st("elpw2g", [], "( _om e. _V -> ( %s e. ~P _om <-> %s C_ _om ) )" % (N, N))], "( %s e. ~P _om <-> %s C_ _om )" % (N, N))
            r = self.st("mpbir", [u, ep], "%s e. ~P _om" % N)
        else:
            raise ValueError("nset_pw " + N)
        self.memo[key] = r
        return r

    def name_in(self, c, N):
        """(truth, label of NUM(c) e. N or its negation)"""
        kind, d = self.name_set(N)
        A_ = NUM(c)
        st = "%s e. %s" % (A_, N)
        if kind == "OM":
            return self.decide(st)
        dn = self.dn_value()
        if kind == "Y":
            if c >= 16:
                n = self.notin_dn(c, 16)
                e = self.st("eleq2i", [dn[1]], "( %s <-> %s e. %s )" % (st, A_, K9.DN[16]))
                return False, self.st("mtbir", [n, e], "-. %s" % st)
            raise ValueError("name_in " + st)
        if kind == "YI":
            SN = "{ %s }" % NUM(d)
            u = self.st("elun", [], "( %s <-> ( %s e. %s \\/ %s e. %s ) )" % (st, A_, YN, A_, SN))
            if c == d:
                x = self.st("snid", [self.isset(A_)], "%s e. %s" % (A_, SN))
                return True, self.st("mpbir", [self.st("olci", [x], "( %s e. %s \\/ %s e. %s )" % (A_, YN, A_, SN)), u], st)
            raise ValueError("name_in " + st)
        raise ValueError("name_in " + st)

    def dn_value(self):
        """dom ( 1st ` KPrl ) = DN[16]"""
        key = ("dnv",)
        if key not in self.memo:
            v = self.value(YN)
            assert v is not None and v[0] == K9.DN[16], v
            self.memo[key] = v
        return self.memo[key]

    def knm_at(self, T, e, N):
        """( ( KNm ` e ) ` N ) for an expression value e and a name set N"""
        N2, lN = self.canon_nset(N)
        kind, c = self.name_set(N2)
        if kind is None:
            return None
        ve, le = self.norm(e)
        if kind == "OM":
            v, l2 = self.knm(ve, c)
        else:
            v, l2 = self.knm_y(ve, N2)
        l1 = self.c_fv("( KNm ` %s )" % e, N, "( KNm ` %s )" % ve, N2, self.c_fv("KNm", e, "KNm", ve, None, le), lN)
        return v, self.tr(T, "( ( KNm ` %s ) ` %s )" % (ve, N2), v, l1, l2)

    def knm_y(self, e, N):
        """( ( KNm ` e ) ` N ) for an expression value e and N the prelude's names (with one more)"""
        key = ("knmy", e, N)
        if key in self.memo:
            return self.memo[key]
        T = "( ( KNm ` %s ) ` %s )" % (e, N)
        t, ps = S.parts(e)
        pre = "( %s e. ~P _om -> " % N
        if t <= 1:
            x = self.st("knm%sv" % S.TAGL[t], self.comp_hyps(e), pre + "%s = 1o )" % T)
            r = ("1o", self.st("ax-mp", [self.nset_pw(N), x], "%s = 1o" % T))
        elif t == 2:
            ifs = "if ( %s e. %s , 1o , (/) )" % (ps[0], N)
            x = self.st("knmcv", self.comp_hyps(e), pre + "%s = %s )" % (T, ifs))
            l1 = self.st("ax-mp", [self.nset_pw(N), x], "%s = %s" % (T, ifs))
            ok, lc = self.name_in(S.numv(ps[0]), N)
            if ok:
                v = "1o"
                l2 = self.st("ax-mp", [lc, self.st("iftrue", [], "( %s e. %s -> %s = 1o )" % (ps[0], N, ifs))], "%s = 1o" % ifs)
            else:
                v = "(/)"
                l2 = self.st("ax-mp", [lc, self.st("iffalse", [], "( -. %s e. %s -> %s = (/) )" % (ps[0], N, ifs))], "%s = (/)" % ifs)
            r = (v, self.tr(T, ifs, v, l1, l2))
        else:
            A_, B_ = ps
            XA = "( ( KNm ` %s ) ` %s )" % (A_, N)
            XB = "( ( KNm ` %s ) ` %s )" % (B_, N)
            ifs = "if ( ( %s = 1o /\\ %s = 1o ) , 1o , (/) )" % (XA, XB)
            x = self.st("knm%sv" % S.TAGL[t], self.comp_hyps(e), pre + "%s = %s )" % (T, ifs))
            l1 = self.st("ax-mp", [self.nset_pw(N), x], "%s = %s" % (T, ifs))
            va, la = self.knm_y(A_, N)
            vb, lb = self.knm_y(B_, N)
            r = self.ifand(T, ifs, XA, XB, va, la, vb, lb, l1)
        self.memo[key] = r
        return r

    # ---------------- deciding
    def _prove(self, st):
        tk = st.split()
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
            Mv, lm = (M, None) if r is None else r
            if M == D1:
                st2, bl = self.rewrite(st)
                if bl is not None:
                    return self.st("mpbir", [self.prove(st2), bl], st)
                return self.ral_d1(x, ph, st)
            n = S.numv(Mv)
            if n is not None and n >= 2:
                lab = self.ral_num(x, n, ph)
                if lm is None:
                    return lab
                e = self.st("raleqi", [lm], "( %s <-> A. %s e. %s %s )" % (st, x, Mv, ph))
                return self.st("mpbir", [lab, e], st)
        if tk[0] == "E." and tk[2] == "e." and " ".join(tk[3:8]) == LVO:
            st2, bl = self.rewrite(st)
            if bl is not None:
                return self.st("mpbir", [self.prove(st2), bl], st)
            return self.ex_lv(tk[1], " ".join(tk[8:]), st)
        ps = S.split0(tk, "e.")
        if len(ps) == 2:
            a, b = S.numv(" ".join(ps[0])), S.numv(" ".join(ps[1]))
            if a is not None and b is not None and a < b:
                return self.lt(a, b)
            if " ".join(ps[1]).startswith("( KDer ` "):
                st2, bl = self.rewrite(st)
                if bl is not None:
                    return self.st("mpbir", [self.prove(st2), bl], st)
                return self.der_const(" ".join(ps[0]), " ".join(ps[1][3:-1]), st)
        return k29.Ad._prove(self, st)

    def judg(self, J):
        """<. 1o , <. G , <. X , <. Y , T >. >. >. >. -> (G, X, Y, T)"""
        a = S.pair(J)
        assert a is not None and a[0] == "1o", J[:200]
        b = S.pair(a[1])
        c = S.pair(b[1])
        d = S.pair(c[1])
        return b[0], c[0], d[0], d[1]

    def entry(self, EE, c):
        """EE = <. ( P u. { <. c , <. k , t >. >. } ) , Q >.: (P1, Q, ENT, k, t)"""
        P1, Q = S.pair(EE)
        tk = P1.split()
        k = self.top_index(tk[1:-1], "u.")
        Sg = tk[k + 2:-1]
        assert Sg[0] == "{" and Sg[-1] == "}", P1[-200:]
        ENT = " ".join(Sg[1:-1])
        c2, rest = S.pair(ENT)
        kk, t = S.pair(rest)
        assert c2 == c, (c2, c)
        return P1, Q, ENT, kk, t

    def ex_lv(self, v, ph, st):
        """E. v e. ( KLv ` _om ) ( DER(v) /\\ bound ): the witness is the level of the constant's declared sort"""
        tk = ph.split()
        parts = S.split0(tk[1:-1], "/\\")
        assert len(parts) == 2, ph[:200]
        dps = S.split0(parts[0], "e.")
        G, X, Y, T = self.judg(" ".join(dps[0]))
        EE = " ".join(dps[1][3:-1])
        tg, xs = S.parts(X)
        assert tg == 2 and T == "<. 1o , %s >." % v, (X[:100], T)
        c, U = xs
        _, _, _, kk, t = self.entry(EE, c)
        V, _ = self.kinsl(t, U)
        tv, vs = S.parts(V)
        assert tv == 1, V
        W = vs[0]
        phW = " ".join(W if x == v else x for x in tk)
        h = self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (v, W, ph, phW))
        r = self.st("rspcev", [h], "( ( %s e. %s /\\ %s ) -> %s )" % (W, LVO, phW, st))
        return self.st("mp2an", [self.lvmem(W), self.prove(phW), r], st)

    def der_const(self, J, EE, st):
        """a constant's type in the empty context, by kdrconstdf"""
        G, X, Y, T = self.judg(J)
        assert X == Y and G == "<. (/) , (/) >.", J[:200]
        tg, xs = S.parts(X)
        assert tg == 2, X
        c, U = xs
        P1, Q, ENT, kk, t = self.entry(EE, c)
        KI = "( ( KInsL ` %s ) ` %s )" % (t, U)
        V, lv = self.kinsl(t, U)
        assert V == T, (V, T)
        OMMO = S.OMMO
        ALLEV = "A. o e. _om A. q e. %s ( ( KEv ` ( %s ` o ) ) ` q ) = ( ( KEv ` ( %s ` o ) ) ` q )" % (D1, U, U)
        BODY = "( ( KEv ` ( %s ` o ) ) ` q ) = ( ( KEv ` ( %s ` o ) ) ` q )" % (U, U)
        al = self.st("rgen2", [self.st("a1i", [self.st("eqid", [], BODY)], "( ( o e. _om /\\ q e. %s ) -> %s )" % (D1, BODY))], ALLEV)
        o1 = self.st("op1st", [self.isset(P1), self.isset(Q)], "( 1st ` %s ) = %s" % (EE, P1))
        SN = "{ %s }" % ENT
        tkP = P1.split()
        kU = self.top_index(tkP[1:-1], "u.")
        P0 = " ".join(tkP[1:kU + 1])
        e1 = self.st("snid", [self.isset(ENT)], "%s e. %s" % (ENT, SN))
        e2 = self.st("ax-mp", [e1, self.st("elun2", [], "( %s e. %s -> %s e. ( %s u. %s ) )" % (ENT, SN, ENT, P0, SN))], "%s e. %s" % (ENT, P1))
        e3 = self.st("eleqtrri", [e2, o1], "%s e. ( 1st ` %s )" % (ENT, EE))
        h1 = self.st("3pm3.2i", [self.st("kctx0", [], "%s e. KCtx" % G), self.nn(S.numv(c)), self.uklv(U)], "( %s e. KCtx /\\ %s e. _om /\\ %s e. %s )" % (G, c, U, OMMO))
        h2 = self.st("3pm3.2i", [self.uklv(U), self.nn(S.numv(kk)), self.kex(t)], "( %s e. %s /\\ %s e. _om /\\ %s e. KEx )" % (U, OMMO, kk, t))
        h3 = self.st("pm3.2i", [e3, al], "( %s e. ( 1st ` %s ) /\\ %s )" % (ENT, EE, ALLEV))
        h4 = self.st("pm3.2i", [h2, h3], "( ( %s e. %s /\\ %s e. _om /\\ %s e. KEx ) /\\ ( %s e. ( 1st ` %s ) /\\ %s ) )" % (U, OMMO, kk, t, ENT, EE, ALLEV))
        H5 = "( ( %s e. KCtx /\\ %s e. _om /\\ %s e. %s ) /\\ ( ( %s e. %s /\\ %s e. _om /\\ %s e. KEx ) /\\ ( %s e. ( 1st ` %s ) /\\ %s ) ) )" % (G, c, U, OMMO, U, OMMO, kk, t, ENT, EE, ALLEV)
        h5 = self.st("pm3.2i", [h1, h4], H5)
        H = "( %s e. _V /\\ %s )" % (EE, H5)
        h6 = self.st("pm3.2i", [self.isset(EE), h5], H)
        C = "<. 1o , <. %s , <. %s , <. %s , %s >. >. >. >. e. ( KDer ` %s )" % (G, X, X, KI, EE)
        # kdrconstdf has setvars g , c , u , w , k , t : instantiate them one at a time ( vtocl )
        SG = lambda g, c_, u, w, k_, t_: "( ( %s e. _V /\\ ( ( %s e. KCtx /\\ %s e. _om /\\ %s e. %s ) /\\ ( ( %s e. %s /\\ %s e. _om /\\ %s e. KEx ) /\\ ( <. %s , <. %s , %s >. >. e. ( 1st ` %s ) /\\ A. o e. _om A. q e. %s ( ( KEv ` ( %s ` o ) ) ` q ) = ( ( KEv ` ( %s ` o ) ) ` q ) ) ) ) ) -> <. 1o , <. %s , <. <. 2o , <. %s , %s >. >. , <. <. 2o , <. %s , %s >. >. , ( ( KInsL ` %s ) ` %s ) >. >. >. >. e. ( KDer ` %s ) )" % (
            EE, g, c_, u, OMMO, w, OMMO, k_, t_, c_, k_, t_, EE, D1, u, w, g, c_, u, c_, w, t_, u, EE)
        cur = ["g", "c", "u", "w", "k", "t"]
        lab = self.st("kdrconstdf", [], SG(*cur))
        for i_, val in enumerate([G, c, U, U, kk, t]):
            x = cur[i_]
            nxt = list(cur)
            nxt[i_] = val
            h = self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, val, SG(*cur), SG(*nxt)))
            lab = self.st("vtocl", [self.isset(val), h, lab], SG(*nxt))
            cur = nxt
        assert SG(*cur) == "( %s -> %s )" % (H, C)
        cc = self.st("ax-mp", [h6, lab], C)
        bi = self.st("ax-mp", [lv, self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (KI, V, C, st))], "( %s <-> %s )" % (C, st))
        return self.st("mpbi", [cc, bi], st)

    def ral_d1(self, x, ph, st):
        """A. x e. ( _om ^m _om ) ph for the level conditions of a closed level"""
        H = "%s e. %s" % (x, D1)
        m = re.match(r"^\( \( KEv ` <\. 1o , (.*) >\. \) ` %s \) =/= \(/\)$" % re.escape(x), ph)
        if m:
            A_ = m.group(1)
            L_ = "<. 1o , %s >." % A_
            V = "( ( KEv ` %s ) ` %s )" % (A_, x)
            a = self.st("kevsv", [self.isset(A_)], "( %s -> ( ( KEv ` %s ) ` %s ) = suc %s )" % (H, L_, x, V))
            b = self.st("a1i", [self.st("nsuceq0", [], "suc %s =/= (/)" % V)], "( %s -> suc %s =/= (/) )" % (H, V))
            c = self.st("eqnetrd", [a, b], "( %s -> %s )" % (H, ph))
            return self.st("rgen", [c], st)
        tk = ph.split()
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            parts = S.split0(tk[1:-1], "->")
            if len(parts) == 2:
                q = S.split0(parts[1], "C_")
                if len(q) == 2 and q[0] == q[1]:
                    X = " ".join(q[0])
                    a = self.st("a1i", [self.st("ssid", [], "%s C_ %s" % (X, X))], "( %s -> %s C_ %s )" % (" ".join(parts[0]), X, X))
                    return self.st("rgen", [self.st("a1i", [a], "( %s -> %s )" % (H, ph))], st)
        raise ValueError("level quantifier: " + st[:300])

    def ral_num(self, x, n, ph):
        """A. x e. NUM(n) ph, instance by instance"""
        sub = lambda m: " ".join(NUM(m) if t == x else t for t in ph.split())
        R_ = self.st("ral0", [], "A. %s e. (/) %s" % (x, ph))
        for m in range(n):
            Nm = NUM(m)
            U = "( %s u. { %s } )" % (Nm, Nm)
            h = self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, Nm, ph, sub(m)))
            a = self.st("ralunsn", [h], "( %s e. _V -> ( A. %s e. %s %s <-> ( A. %s e. %s %s /\\ %s ) ) )" % (Nm, x, U, ph, x, Nm, ph, sub(m)))
            a = self.st("ax-mp", [self.isset(Nm), a], "( A. %s e. %s %s <-> ( A. %s e. %s %s /\\ %s ) )" % (x, U, ph, x, Nm, ph, sub(m)))
            y = self.st("pm3.2i", [R_, self.prove(sub(m))], "( A. %s e. %s %s /\\ %s )" % (x, Nm, ph, sub(m)))
            z = self.st("mpbir", [y, a], "A. %s e. %s %s" % (x, U, ph))
            ds = self.st("eqcomi", [self.st("df-suc", [], "suc %s = %s" % (Nm, U))], "%s = suc %s" % (U, Nm))
            du = self.tr(U, "suc %s" % Nm, NUM(m + 1), ds, self.fold(m + 1))
            q = self.st("raleqi", [du], "( A. %s e. %s %s <-> A. %s e. %s %s )" % (x, U, ph, x, NUM(m + 1), ph))
            R_ = self.st("mpbi", [z, q], "A. %s e. %s %s" % (x, NUM(m + 1), ph))
        return R_


def gen_kadmnat():
    p = P("kadmnat", "The inductive type Nat (names 16, 17, 18 and its recursor 19) passes the admissibility clause of ` df-kenvd ` for declarations with recursive fields at the prelude.")
    ev = AdN(p)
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


def gen_kenvdnat():
    p = P("kenvdnat", "The prelude extended by the inductive type Nat (type former 16, constructors 17 and 18, recursor 19) is an environment of ` KEnvD ` .")
    ev = AdN(p)
    m = dict(SUBST, M="1o")
    KADDR_H = ("E e. KEnvD", k37a.ADMR_t, ("L e. _om", "M e. _om"))
    H = kasm.tinst(KADDR_H, m)
    EXT = kasm.tsub(k37a.EXTR, m)
    pre = p.st("kenvbpre", [], "KPrl e. KEnvB")
    bc = p.st("kenvbc", [], "KEnvB C_ KEnvC")
    cd = p.st("kenvcd", [], "KEnvC C_ KEnvD")
    ec = p.st("sselii", [bc, pre], "KPrl e. KEnvC")
    ed = p.st("sselii", [cd, ec], "KPrl e. KEnvD")
    adm = p.st("kadmnat", [], tstr(ADMT))
    lm = p.st("pm3.2i", [ev.nn(0), ev.nn(1)], "( (/) e. _om /\\ 1o e. _om )")
    h = p.st("3pm3.2i", [ed, adm, lm], tstr(H))
    k = p.st("kenvdadd", [], "( %s -> %s e. KEnvD )" % (tstr(H), EXT))
    p.st("ax-mp", [h, k], "%s e. KEnvD" % EXT)
    p.done()
    p = P("kconsnat", "Consistency of the prelude extended by the inductive type Nat: no closed term has type ` forall A : Prop , A ` .")
    FJ = "<. 1o , <. <. (/) , (/) >. , <. x , <. x , <. 5o , <. <. 1o , <. (/) , (/) >. >. , <. (/) , (/) >. >. >. >. >. >. >."
    a = p.st("kenvdnat", [], "%s e. KEnvD" % EXT)
    b = p.st("kenvdcons", [], "( %s e. KEnvD -> -. %s e. ( KDer ` %s ) )" % (EXT, FJ, EXT))
    p.st("ax-mp", [a, b], "-. %s e. ( KDer ` %s )" % (FJ, EXT))
    p.done()


def dry():
    check_export()
    p = P("kscratch", "scratch")
    ev = AdN(p)
    for i, l in enumerate(kasm.leaves(ADMT)):
        try:
            ev.prove(l)
            print(i, "OK")
        except (ValueError, AssertionError, KeyError) as e:
            print(i, "FAIL", str(e)[:400])


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--dry":
        dry()
    else:
        out = sys.argv[1] if len(sys.argv) > 1 else "k38.msrc"
        check_export()
        gen_kadmnat()
        gen_kenvdnat()
        open(out, "w").write("\n".join(kh.L) + "\n")
