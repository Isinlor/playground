#!/usr/bin/env python3
"""Smoke test of the nested clause, second part (k89b): a type nested
through Option,

  inductive T | node : Option T -> T

declared in the environment of k89a (the prelude with Lean's Option, its
block recorded).  The kernel's translation (gen4d.py) gives the auxiliary
block with formers T (20) and the copy of Option T (22), constructors
T.node (21), and the copies of Option.none (23) and Option.some (24),
recursors 25 and 26; the nested data: the recorded block Option, the
occurrence's levels ( Option.{0} ) and argument T, the constructor map
(23 to none, 24 to some), the templates Option.{0} T , @Option.none.{0} T and
@Option.some.{0} T , the declared type Option T -> T of T.node, and the
per-constructor maps of the restored recursors.  kadmnest: the data pass
` ADMNG ` (k89a's evaluator extended by recursor types ` KMrt ` , ` seqom `
iteration, ` KMtl ` , ` KMmn ` , quantifiers over finite sets, restricted
classes and differences, entries in unions of ranges, alpha-renamed maps);
the leaves quantified over a lift amount ` r e. _om ` or a level valuation
` s0 e. ( _om ^m _om ) ` come from kadmnestr and kadmnestv, which prove
them at a class variable ` Z ` in that set (weak deduction theorem,
` dedth ` with ` elimel ` ).  kenvgnest: the environment of Option extended
by T (with Option's block recorded) is in ` KEnvG ` ( ` kenvgaddn ` ;
k89a's environment written with explicit entries, ` rnmptpr ` );
kconsnest: it is consistent.  Writes k89b.msrc."""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

import kh
from kh import P
from kind import tstr
from kpre import NUM, term_end
import ksmoke as S
import kasm
from kasm import tsub, tinst
from k44m import grp
from k6b import FJ
import k39tpl as MT
from k26a import toksub
import k81b
import k86c
import k88c
import k88f
import k89a
del kh.L[:]

I_T, I_NODE, I_AUX, I_ANONE, I_ASOME, R_T, R_AUX = 20, 21, 22, 23, 24, 25, 26
D1 = "( _om ^m _om )"
ZL = k89a.ZLIST
S1 = "<. 1o , <. 1o , <. (/) , (/) >. >. >."
CT = "<. 2o , <. %s , %s >. >." % (NUM(I_T), ZL)
CA = "<. 2o , <. %s , %s >. >." % (NUM(I_AUX), ZL)
C_NODE = "<. 5o , <. %s , %s >. >." % (CA, CT)
C_ANONE = CA
C_ASOME = "<. 5o , <. %s , %s >. >." % (CT, CA)
TSN = "( b e. 2o |-> if ( b = (/) , <. %s , <. %s , (/) >. >. , if ( b = 1o , <. %s , <. %s , (/) >. >. , (/) ) ) )" % (NUM(I_T), S1, NUM(I_AUX), S1)
CSN = "( b e. 3o |-> if ( b = (/) , <. %s , <. %s , <. 1o , (/) >. >. >. , if ( b = 1o , <. %s , <. %s , <. (/) , 1o >. >. >. , if ( b = 2o , <. %s , <. %s , <. 1o , 1o >. >. >. , (/) ) ) ) )" % (
    NUM(I_NODE), C_NODE, NUM(I_ANONE), C_ANONE, NUM(I_ASOME), C_ASOME)
DN = "<. %s , <. <. (/) , 1o >. , %s >. >." % (TSN, CSN)
RN = "( b e. 2o |-> if ( b = (/) , %s , %s ) )" % (NUM(R_T), NUM(R_AUX))
ILST = "( i' e. _om |-> <. 4o , i' >. )"
# k89a's environment with its entries written out and its rules' map binding a' ( kenvgaddn has $d E j )
P1 = "( ( 1st ` KPrl ) u. ( { <. %s , <. 1o , %s >. >. , <. %s , <. 2o , ( KRt ` %s ) >. >. } u. { <. %s , <. 1o , %s >. >. , <. %s , <. 1o , %s >. >. } ) )" % (
    NUM(k89a.I_O), k89a.A_O, NUM(k89a.R_O), k89a.DC_O, NUM(k89a.I_NONE), k89a.C_NONE, NUM(k89a.I_SOME), k89a.C_SOME)
Q1 = "( ( 2nd ` KPrl ) u. ran ( a' e. dom ( 2nd ` ( 2nd ` ( 2nd ` %s ) ) ) |-> <. 2o , <. ( ( %s KRl %s ) ` a' ) , <. ( %s KRh a' ) , ( %s KRy a' ) >. >. >. ) )" % (
    k89a.DC_O, NUM(k89a.R_O), k89a.DC_O, k89a.DC_O, k89a.DC_O)
E1 = "<. %s , %s >." % (P1, Q1)
LV0 = "( h e. _om |-> <. (/) , (/) >. )"


class AdN2(k89a.AdS):
    """k89a's evaluator at the auxiliary block of the nested declaration, with quantifiers over finite sets,
    restricted classes and differences; the block is the class variable D , dlab the label of D = DN"""
    blk = DN

    def __init__(self, p, dlab):
        k89a.AdS.__init__(self, p)
        self.dlab = dlab

    def _isset(self, s):
        if s == "D":
            return self.st("eqeltri", [self.dlab, self.isset(DN)], "D e. _V")
        tk = s.split()
        if tk[0] == "{" and term_end(tk, 0) == len(tk) and "|" not in tk:
            n = len(S.split0(tk[1:-1], ","))
            if n > 1:
                return self.st({2: "prex", 3: "tpex"}[n], [], "%s e. _V" % s)
        return k89a.AdS._isset(self, s)

    def apply_fn(self, T, F, X):
        ftk = F.split()
        if F == "KMrp":
            vx, lx = self.norm(X)
            r = self.kmrp(vx)
            if r is None:
                return None
            return r[0], self.tr(T, "( KMrp ` %s )" % vx, r[0], self.c_fv("KMrp", X, "KMrp", vx, None, lx), r[1])
        if ftk[0] == "seqom" and ftk[1] == "(" and term_end(ftk, 1) == len(ftk):
            parts = S.split0(ftk[2:-1], ",")
            if len(parts) == 2:
                return self.seqom_at(T, " ".join(parts[0]), " ".join(parts[1]), X)
        if F in ("KMtl", "KMmn"):
            # the defining terms at the argument as written ( the block D unexpanded ) , evaluated after
            if F == "KMtl":
                D_, J_ = S.pair(X)
                R_ = k81b.TLB(D_, J_)
                x = self.st("kmtlval", [], "( ( %s e. _V /\\ %s e. _V ) -> %s = %s )" % (D_, J_, T, R_))
                l2 = self.st("mp2an", [self.isset(D_), self.isset(J_), x], "%s = %s" % (T, R_))
            else:
                R_ = k81b.MNB(X)
                x = self.st("kmmnval", [], "( %s e. _V -> %s = %s )" % (X, T, R_))
                l2 = self.st("ax-mp", [self.isset(X), x], "%s = %s" % (T, R_))
            v, l3 = self.norm(R_)
            return v, self.tr(T, R_, v, l2, l3)
        if ftk[0] == "(" and ftk[2] == "`" and ftk[1] in ("KRc", "KRs", "KPl"):
            e = " ".join(ftk[3:-1])
            ve, le = self.norm(e)
            vx, lx = self.norm(X)
            if ftk[1] == "KPl":
                n = S.numv(vx)
                if n is None:
                    return None
                v, l2 = self.kpl(ve, n)
            else:
                pa = S.pair(vx)
                if pa is None or S.numv(pa[0]) is None:
                    return None
                v, l2 = self.krc(ve, S.numv(pa[0]), pa[1], rs=(ftk[1] == "KRs"))
            Fv = "( %s ` %s )" % (ftk[1], ve)
            l1 = self.c_fv(F, X, Fv, vx, self.c_fv(ftk[1], e, ftk[1], ve, None, le), lx)
            return v, self.tr(T, "( %s ` %s )" % (Fv, vx), v, l1, l2)
        return k89a.AdS.apply_fn(self, T, F, X)

    def _value(self, T):
        if T == "D":
            return DN, self.dlab
        tk = T.split()
        m = re.match(r"^\|\^\| \{ (\S+) e\. _om \| -\. \( 1st ` \( \( KBd ` (.*) \) ` \1 \) \) = 5o \}$", T)
        if m:
            return self.npi(T, m.group(1), m.group(2))
        ip = S.ifparts(T)
        if ip is not None:
            ph, A_, B_ = ip
            ph2, bl = self.rewrite(ph)
            T2 = "if ( %s , %s , %s )" % (ph2, A_, B_)
            l1 = None if bl is None else self.st("ax-mp", [bl, self.st("ifbi", [], "( ( %s <-> %s ) -> %s = %s )" % (ph, ph2, T, T2))], "%s = %s" % (T, T2))
            ok, lp = self.decide(ph2)
            Br = A_ if ok else B_
            x = self.st("iftrue" if ok else "iffalse", [], "( %s%s -> %s = %s )" % ("" if ok else "-. ", ph2, T2, Br))
            l2 = self.st("ax-mp", [lp, x], "%s = %s" % (T2, Br))
            v, l3 = self.norm(Br)
            return v, self.tr(T, Br, v, self.tr(T, T2, Br, l1, l2), l3)
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            k = self.top_index(tk[1:-1], "KMrt")
            if k is not None:
                r = self.v_kmrt(T, " ".join(tk[1:k + 1]), " ".join(tk[k + 2:-1]))
                if r is not None:
                    return r
        if tk[0] == "suc" and len(tk) > 1 and tk[1] == "(":
            X = " ".join(tk[1:])
            vx, lx = self.norm(X)
            n = S.numv(vx)
            if n is not None:
                v, l2 = self.sucn("suc %s" % vx)
                return v, self.tr(T, "suc %s" % vx, v, self.c_suc(X, vx, lx), l2)
        return k89a.AdS._value(self, T)

    def v_kmrt(self, T, D_, t_):
        """( D_ KMrt t_ ) for the block D_ of this evaluator and a numeral-valued t_ ( df-kmrt , ovmpo , k39b's template evaluation ) , else None"""
        vt, lt = self.norm(t_)
        n = S.numv(vt)
        vD, lD = self.norm(D_)
        if vD != self.blk or n is None:
            return None
        # the template at D_ as written ( the block D unexpanded ) , its value through lD
        RTD = toksub(MT.RTM.pr(), "d", D_)
        RTT = toksub(RTD, "t", vt)
        _, X, lab = self.ev(MT.RTM, {"d": (D_, vD, lD), "t": (vt, vt, None)})
        h1 = self.st("!cong", [], "( d = %s -> %s = %s )" % (D_, MT.RTM.pr(), RTD))
        h2 = self.st("!cong", [], "( t = %s -> %s = %s )" % (vt, RTD, RTT))
        x = self.st("ovmpo", [h1, h2, self.st("df-kmrt", [], MT.DF_KMRT), self.isset(RTT)], "( ( %s e. _V /\\ %s e. _om ) -> ( %s KMrt %s ) = %s )" % (D_, vt, D_, vt, RTT))
        a = self.st("mp2an", [self.isset(D_), self.nn(n), x], "( %s KMrt %s ) = %s" % (D_, vt, RTT))
        T1 = "( %s KMrt %s )" % (D_, vt)
        l1 = self.c_ov(D_, "KMrt", t_, D_, vt, None, lt)
        v, l3 = self.norm(X)
        return v, self.tr(T, X, v, self.tr(T, T1, X, l1, self.tr(T1, RTT, X, a, lab)), l3)

    def alpha_eq(self, A, B):
        """A and B are equal up to the bound variables of maps ( x e. M |-> C ) , inside ordered pairs"""
        if A == B:
            return True
        pa, pb = S.pair(A), S.pair(B)
        if pa is not None and pb is not None:
            return self.alpha_eq(pa[0], pb[0]) and self.alpha_eq(pa[1], pb[1])
        ma, mb = S.mptparts(A), S.mptparts(B)
        if ma is None or mb is None or ma[1] != mb[1] or mb[0] in ma[2].split() or ma[0] in mb[2].split():
            return False
        return " ".join(mb[0] if t == ma[0] else t for t in ma[2].split()) == mb[2]

    def alpha(self, A, B):
        """label of A = B for alpha_eq A B ( opeq12i , cbvmptv )"""
        st = "%s = %s" % (A, B)
        if A == B:
            return self.st("eqid", [], st)
        pa, pb = S.pair(A), S.pair(B)
        if pa is not None:
            return self.st("opeq12i", [self.alpha(pa[0], pb[0]), self.alpha(pa[1], pb[1])], st)
        ma, mb = S.mptparts(A), S.mptparts(B)
        return self.st("cbvmptv", [self.st("!cong", [], "( %s = %s -> %s = %s )" % (ma[0], mb[0], ma[2], mb[2]))], st)

    def ran_mem(self, RG, c):
        """( ENT , label of ENT e. RG ) for the entry of constant c in RG , a union of ranges of maps over numerals and of
        singletons , or None"""
        tk = RG.split()
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            k = self.top_index(tk[1:-1], "u.")
            if k is not None:
                A_, B_ = " ".join(tk[1:k + 1]), " ".join(tk[k + 2:-1])
                for X, rule in ((A_, "elun1"), (B_, "elun2")):
                    r = self.ran_mem(X, c)
                    if r is not None:
                        ENT, l = r
                        x = self.st(rule, [], "( %s e. %s -> %s e. %s )" % (ENT, X, ENT, RG))
                        return ENT, self.st("ax-mp", [l, x], "%s e. %s" % (ENT, RG))
                return None
        if tk[0] == "{" and term_end(tk, 0) == len(tk) and len(S.split0(tk[1:-1], ",")) == 1:
            ENT = " ".join(tk[1:-1])
            if S.numv(S.pair(ENT)[0]) != S.numv(c):
                return None
            return ENT, self.st("snid", [self.isset(ENT)], "%s e. %s" % (ENT, RG))
        N2, l2, v, n, B = self.ran_num(RG)
        assert l2 is None, RG[:200]
        F = N2.split(None, 1)[1]
        Bm = lambda m: " ".join(NUM(m) if t_ == v else t_ for t_ in B.split())
        for m in range(n):
            ENT, lm = self.norm(Bm(m))
            if S.numv(S.pair(ENT)[0]) == S.numv(c):
                EX = "E. %s e. %s %s = %s" % (v, NUM(n), ENT, B)
                el = self.st("ax-mp", [self.isset(ENT), self.st("elrnmpt", [self.st("eqid", [], "%s = %s" % (F, F))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (ENT, ENT, RG, EX))], "( %s e. %s <-> %s )" % (ENT, RG, EX))
                q = self.st("eqcomi", [lm], "%s = %s" % (ENT, Bm(m))) if lm is not None else self.st("eqid", [], "%s = %s" % (ENT, ENT))
                h = self.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (v, NUM(m), ENT, B, ENT, Bm(m)))
                rx = self.st("rspcev", [h], "( ( %s e. %s /\\ %s = %s ) -> %s )" % (NUM(m), NUM(n), ENT, Bm(m), EX))
                return ENT, self.st("mpbir", [self.st("mp2an", [self.lt(m, n), q, rx], EX), el], "%s e. %s" % (ENT, RG))
        return None

    def ent_mem(self, EE, c):
        """k53's , also with the new entries a union of ranges and singletons"""
        key = ("entmem2", EE, c)
        if key in self.memo:
            return self.memo[key]
        P1, Q = S.pair(EE)
        tk = P1.split()
        kU = self.top_index(tk[1:-1], "u.")
        P0, RG = " ".join(tk[1:kU + 1]), " ".join(tk[kU + 2:-1])
        rg = RG.split()
        if self.ran_parts(RG) is not None or rg[0] == "{":
            return k89a.AdS.ent_mem(self, EE, c)
        ENT, e1 = self.ran_mem(RG, c)
        o1 = self.st("op1st", [self.isset(P1), self.isset(Q)], "( 1st ` %s ) = %s" % (EE, P1))
        e2 = self.st("ax-mp", [e1, self.st("elun2", [], "( %s e. %s -> %s e. ( %s u. %s ) )" % (ENT, RG, ENT, P0, RG))], "%s e. %s" % (ENT, P1))
        e3 = self.st("eleqtrri", [e2, o1], "%s e. ( 1st ` %s )" % (ENT, EE))
        kk, t = S.pair(S.pair(ENT)[1])
        r = (P1, Q, ENT, kk, t, e3)
        self.memo[key] = r
        return r

    def npi(self, T, V, E):
        """|^| { V e. _om | -. ( 1st ` ( ( KBd ` E ) ` V ) ) = 5o } : the number of leading Pi binders of E ( knpival )"""
        Ev, lE = self.norm(E)
        phi = lambda e, x: "( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (e, x)
        R0 = "{ %s e. _om | -. %s }" % (V, phi(E, V))
        Rn = "{ n e. _om | -. %s }" % phi(E, "n")
        Rv = "{ n e. _om | -. %s }" % phi(Ev, "n")
        l1 = None
        if V != "n":
            l1 = self.st("cbvrabv", [self.st("!cong", [], "( %s = n -> ( -. %s <-> -. %s ) )" % (V, phi(E, V), phi(E, "n")))], "%s = %s" % (R0, Rn))
        if lE is not None:
            bi = self.st("ax-mp", [lE, self.st("!cong", [], "( %s = %s -> ( -. %s <-> -. %s ) )" % (E, Ev, phi(E, "n"), phi(Ev, "n")))], "( -. %s <-> -. %s )" % (phi(E, "n"), phi(Ev, "n")))
            l1 = self.tr(R0, Rn, Rv, l1, self.st("rabbii", [bi], "%s = %s" % (Rn, Rv)))
        T1 = "|^| %s" % Rv
        l1 = self.st("inteqi", [l1], "%s = %s" % (T, T1)) if l1 is not None else None
        c, e = 0, Ev
        while S.parts(e)[0] == 5:
            e = S.parts(e)[1][1]
            c += 1
        notpi = self.refute(phi(Ev, NUM(c)))
        allk = "A. k e. %s %s" % (NUM(c), phi(Ev, "k"))
        R_ = self.prove(allk) if c > 0 else self.st("ral0", [], allk)
        x = self.st("knpival", [], "( ( %s e. _om /\\ -. %s /\\ %s ) -> %s = %s )" % (NUM(c), phi(Ev, NUM(c)), allk, T1, NUM(c)))
        l2 = self.st("mp3an", [self.nn(c), notpi, R_, x], "%s = %s" % (T1, NUM(c)))
        return NUM(c), self.tr(T, T1, NUM(c), l1, l2)

    def seqom_at(self, T, F, I, N):
        """( seqom ( F , I ) ` N ) for F = ( a e. _om , b e. _V |-> BODY ) and a numeral N , step by step ( seqom0g , seqomsuc , ovmpo )"""
        Nv, lN = self.norm(N)
        cnt = S.numv(Nv)
        if cnt is None:
            return None
        ft = F.split()
        assert ft[0] == "(" and ft[2] == "e." and ft[3] == "_om" and ft[4] == "," and ft[6] == "e." and ft[7] == "_V" and ft[8] == "|->", F[:80]
        a, b = ft[1], ft[5]
        BODY = " ".join(ft[9:-1])
        G = "seqom ( %s , %s )" % (F, I)
        eqG = self.st("eqid", [], "%s = %s" % (G, G))
        Iv, lI = self.norm(I)
        Y = Iv
        lY = self.st("ax-mp", [self.isset(I), self.st("seqom0g", [eqG], "( %s e. _V -> ( %s ` (/) ) = %s )" % (I, G, I))], "( %s ` (/) ) = %s" % (G, I))
        lY = self.tr("( %s ` (/) )" % G, I, Iv, lY, lI)
        for t in range(cnt):
            Nt, N1 = NUM(t), NUM(t + 1)
            Gt = "( %s ` %s )" % (G, Nt)
            l_a = self.c_fv(G, N1, G, "suc %s" % Nt, None, self.unf(t + 1))
            l_b = self.st("seqomsuc", [eqG], "( %s e. _om -> ( %s ` suc %s ) = ( %s %s %s ) )" % (Nt, G, Nt, Nt, F, Gt))
            l_b = self.st("ax-mp", [self.nn(t), l_b], "( %s ` suc %s ) = ( %s %s %s )" % (G, Nt, Nt, F, Gt))
            l_c = self.c_ov(Nt, F, Gt, Nt, Y, None, lY)
            ST = lambda x_, y_: " ".join(x_ if tok == a else (y_ if tok == b else tok) for tok in BODY.split())
            St = ST(Nt, Y)
            h1 = self.st("!cong", [], "( %s = %s -> %s = %s )" % (a, Nt, BODY, ST(Nt, b)))
            h2 = self.st("!cong", [], "( %s = %s -> %s = %s )" % (b, Y, ST(Nt, b), St))
            o = self.st("ovmpo", [h1, h2, self.st("eqid", [], "%s = %s" % (F, F)), self.isset(St)], "( ( %s e. _om /\\ %s e. _V ) -> ( %s %s %s ) = %s )" % (Nt, Y, Nt, F, Y, St))
            o = self.st("mp2an", [self.nn(t), self.isset(Y), o], "( %s %s %s ) = %s" % (Nt, F, Y, St))
            cur = self.tr("( %s ` %s )" % (G, N1), "( %s ` suc %s )" % (G, Nt), "( %s %s %s )" % (Nt, F, Gt), l_a, l_b)
            cur = self.tr("( %s ` %s )" % (G, N1), "( %s %s %s )" % (Nt, F, Gt), "( %s %s %s )" % (Nt, F, Y), cur, l_c)
            cur = self.tr("( %s ` %s )" % (G, N1), "( %s %s %s )" % (Nt, F, Y), St, cur, o)
            v, l3 = self.norm(St)
            lY = self.tr("( %s ` %s )" % (G, N1), St, v, cur, l3)
            Y = v
        l0 = self.c_fv(G, N, G, Nv, None, lN)
        return Y, self.tr(T, "( %s ` %s )" % (G, Nv), Y, l0, lY)

    def uklv(self, U):
        """U e. ( ( KLv ` _om ) ^m _om ) , also for the lists ( v e. _om |-> <. 4o , v >. ) and ( v e. _om |-> <. 4o , suc v >. ) in any bound variable"""
        mp = S.mptparts(U)
        if mp is None or mp[1] != "_om" or mp[2] not in ("<. 4o , %s >." % mp[0], "<. 4o , suc %s >." % mp[0]):
            return k89a.AdS.uklv(self, U)
        key = ("uklvv", U)
        if key in self.memo:
            return self.memo[key]
        v, M, B = mp
        H = "%s e. _om" % v
        A_ = " ".join(B.split()[3:-1])
        b = self.st("kulvp", [], "( ( _om e. ~P _om /\\ %s e. _om ) -> %s e. %s )" % (A_, B, S.LVO))
        c = self.st("mpan", [self.omp(), b], "( %s e. _om -> %s e. %s )" % (A_, B, S.LVO))
        if A_ == v:
            bm = c
        else:
            a = self.st("peano2", [], "( %s -> %s e. _om )" % (H, A_))
            bm = self.st("syl", [a, c], "( %s -> %s e. %s )" % (H, B, S.LVO))
        f = self.st("fmpti", [self.st("eqid", [], "%s = %s" % (U, U)), bm], "%s : _om --> %s" % (U, S.LVO))
        d = self.st("elmap", [self.st("fvex", [], "%s e. _V" % S.LVO), self.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> %s )" % (U, S.OMMO, U, S.LVO))
        r = self.st("mpbir", [f, d], "%s e. %s" % (U, S.OMMO))
        self.memo[key] = r
        return r

    def fvmpt(self, F, a):
        """( F ` NUM(a) ) for a map on a finite set { ... } of one to three elements , else k89a's"""
        m = S.mptparts(F)
        if m is None or not m[1].startswith("{ "):
            return k89a.AdS.fvmpt(self, F, a)
        v, M, B = m
        A_ = NUM(a)
        els = [" ".join(e) for e in S.split0(M.split()[1:-1], ",")]
        i = els.index(A_)
        rule = {1: ["snid"], 2: ["prid1", "prid2"], 3: ["tpid1", "tpid2", "tpid3"]}[len(els)][i]
        mem = self.st(rule, [self.isset(A_)], "%s e. %s" % (A_, M))
        C = " ".join(A_ if t == v else t for t in B.split())
        h = self.st("!cong", [], "( %s = %s -> %s = %s )" % (v, A_, B, C))
        x = self.st("fvmpt", [h, self.st("eqid", [], "%s = %s" % (F, F)), self.isset(C)], "( %s e. %s -> ( %s ` %s ) = %s )" % (A_, M, F, A_, C))
        l1 = self.st("ax-mp", [mem, x], "( %s ` %s ) = %s" % (F, A_, C))
        v2, l2 = self.norm(C)
        return v2, self.tr("( %s ` %s )" % (F, A_), C, v2, l1, l2)

    def set_member(self, st):
        """(truth, label) for NUM e. { a , b , c } ( one to three numerals ) , or None"""
        ps = S.split0(st.split(), "e.")
        if len(ps) != 2 or S.numv(" ".join(ps[0])) is None or ps[1][0] != "{" or "," not in ps[1] or "|" in ps[1]:
            return None
        A_ = " ".join(ps[0])
        els = [" ".join(e) for e in S.split0(ps[1][1:-1], ",")]
        if A_ in els:
            rule = {2: ["prid1", "prid2"], 3: ["tpid1", "tpid2", "tpid3"]}[len(els)][els.index(A_)]
            return True, self.st(rule, [self.isset(A_)], st)
        neqs = [self.neq(S.numv(A_), S.numv(e)) for e in els]
        if len(els) == 2:
            OR = "( %s = %s \\/ %s = %s )" % (A_, els[0], A_, els[1])
            bi = self.st("elpr", [self.isset(A_)], "( %s <-> %s )" % (st, OR))
            no = self.st("mpbir", [self.st("pm3.2i", neqs, "( -. %s = %s /\\ -. %s = %s )" % (A_, els[0], A_, els[1])),
                                   self.st("ioran", [], "( -. %s <-> ( -. %s = %s /\\ -. %s = %s ) )" % (OR, A_, els[0], A_, els[1]))], "-. %s" % OR)
        else:
            OR = "( %s = %s \\/ %s = %s \\/ %s = %s )" % (A_, els[0], A_, els[1], A_, els[2])
            bi = self.st("eltp", [self.isset(A_)], "( %s <-> %s )" % (st, OR))
            AN = "( -. %s = %s /\\ -. %s = %s /\\ -. %s = %s )" % (A_, els[0], A_, els[1], A_, els[2])
            no = self.st("mpbir", [self.st("3pm3.2i", neqs, AN), self.st("3ioran", [], "( -. %s <-> %s )" % (OR, AN))], "-. %s" % OR)
        return False, self.st("mtbir", [no, bi], "-. %s" % st)

    def rex_num(self, st):
        """E. x e. NUM(n) ph by the first instance that can be proved ( rspcev )"""
        tk = st.split()
        x, n = tk[1], S.numv(tk[3])
        ph = " ".join(tk[4:])
        for m in range(n):
            phm = " ".join(NUM(m) if t == x else t for t in ph.split())
            try:
                lab = self.prove(phm)
            except (ValueError, AssertionError):
                continue
            h = self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, NUM(m), ph, phm))
            r = self.st("rspcev", [h], "( ( %s e. %s /\\ %s ) -> %s )" % (NUM(m), tk[3], phm, st))
            return self.st("mp2an", [self.lt(m, n), lab, r], st)
        raise ValueError("no witness: " + st[:200])

    def _refute(self, st):
        r = self.set_member(st)
        if r is not None:
            assert not r[0], st
            return r[1]
        tk = st.split()
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            for conn in ("/\\", "\\/"):
                parts = [" ".join(q) for q in S.split0(tk[1:-1], conn)]
                if len(parts) < 2:
                    continue
                if conn == "\\/":
                    assert len(parts) == 2, st
                    return self.st("pm3.2ni", [self.refute(parts[0]), self.refute(parts[1])], "-. %s" % st)
                sel = {2: ["simpl", "simpr"], 3: ["simp1", "simp2", "simp3"]}[len(parts)]
                for i, q in enumerate(parts):
                    try:
                        lq = self.refute(q)
                    except (ValueError, AssertionError):
                        continue
                    return self.st("mto", [lq, self.st(sel[i], [], "( %s -> %s )" % (st, q))], "-. %s" % st)
                raise ValueError("cannot refute a conjunct: " + st[:200])
        ps = S.split0(tk, "e.")
        if len(ps) == 2 and S.numv(" ".join(ps[0])) is not None and S.numv(" ".join(ps[1])) is not None:
            a, b = S.numv(" ".join(ps[0])), S.numv(" ".join(ps[1]))
            assert a >= b, st
            return self.nlt(a, b)
        return k89a.AdS._refute(self, st)

    def ral_set(self, x, Mv, ph):
        """A. x e. { a , ... } ph for one to three elements ( ralsn , ralpr , raltp )"""
        els = [" ".join(e) for e in S.split0(Mv.split()[1:-1], ",")]
        sub = lambda a: " ".join(a if t == x else t for t in ph.split())
        hs = [self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (x, a, ph, sub(a))) for a in els]
        st = "A. %s e. %s %s" % (x, Mv, ph)
        if len(els) == 1:
            bi = self.st("ralsn", [self.isset(els[0]), hs[0]], "( %s <-> %s )" % (st, sub(els[0])))
            return self.st("mpbir", [self.prove(sub(els[0])), bi], st)
        conj = "( %s )" % " /\\ ".join(sub(a) for a in els)
        rule = {2: "ralpr", 3: "raltp"}[len(els)]
        bi = self.st(rule, [self.isset(a) for a in els] + hs, "( %s <-> %s )" % (st, conj))
        c = self.st({2: "pm3.2i", 3: "3pm3.2i"}[len(els)], [self.prove(sub(a)) for a in els], conj)
        return self.st("mpbir", [c, bi], st)

    def map_pw(self, F, C):
        """F e. ~P ( _om X. C ) for a map F on a finite set or a numeral , with values in C ( fmpt , fssxp , xpss1 )"""
        v, M, B = S.mptparts(F)
        al = self.prove("A. %s e. %s %s e. %s" % (v, M, B, C))
        fm = self.st("mpbi", [al, self.st("fmpt", [self.st("eqid", [], "%s = %s" % (F, F))], "( A. %s e. %s %s e. %s <-> %s : %s --> %s )" % (v, M, B, C, F, M, C))], "%s : %s --> %s" % (F, M, C))
        fx = self.st("ax-mp", [fm, self.st("fssxp", [], "( %s : %s --> %s -> %s C_ ( %s X. %s ) )" % (F, M, C, F, M, C))], "%s C_ ( %s X. %s )" % (F, M, C))
        xs = self.st("ax-mp", [self.prove("%s C_ _om" % M), self.st("xpss1", [], "( %s C_ _om -> ( %s X. %s ) C_ ( _om X. %s ) )" % (M, M, C, C))], "( %s X. %s ) C_ ( _om X. %s )" % (M, C, C))
        ss = self.st("sstri", [fx, xs], "%s C_ ( _om X. %s )" % (F, C))
        PW = "~P ( _om X. %s )" % C
        bi = self.st("ax-mp", [self.isset(F), self.st("elpwg", [], "( %s e. _V -> ( %s e. %s <-> %s C_ ( _om X. %s ) ) )" % (F, F, PW, F, C))], "( %s e. %s <-> %s C_ ( _om X. %s ) )" % (F, PW, F, C))
        return self.st("mpbir", [ss, bi], "%s e. %s" % (F, PW))

    def _prove(self, st):
        r = self.set_member(st)
        if r is not None:
            assert r[0], st
            return r[1]
        tk = st.split()
        q = S.split0(tk, "=")
        if len(q) == 2 and q[0] != q[1] and self.alpha_eq(" ".join(q[0]), " ".join(q[1])):
            return self.alpha(" ".join(q[0]), " ".join(q[1]))
        if st == "( _om X. { (/) } ) e. ( LW ^m _om )":
            return self.st("kr0", [], st)
        ps = S.split0(tk, "e.")
        if len(ps) == 2:
            X, Y = " ".join(ps[0]), " ".join(ps[1])
            if Y == S.OMMO:
                Xv, lx = self.norm(X)
                u = self.uklv(Xv)
                return u if lx is None else self.st("eqeltri", [lx, u], st)
            if Y == "~P _om":
                return self.nset_pw(X)
            if Y == "LW":
                Xv, lx = self.norm(X)
                u = self.lw(Xv)
                return u if lx is None else self.st("eqeltri", [lx, u], st)
            if Y == "KEx" and S.pair(X) is None:
                Xv, lx = self.norm(X)
                return self.st("eqeltri", [lx, self.kex(Xv)], st)
            if Y.startswith("~P ( _om X. ") and S.mptparts(X) is not None:
                return self.map_pw(X, " ".join(ps[1][4:-1]))
            yt = ps[1]
            if yt[0] == "(" and term_end(yt, 0) == len(yt):
                k = self.top_index(yt[1:-1], "u.")
                if k is not None and " ".join(yt[k + 2:-1]) == "{ %s }" % X:
                    sn = self.st("snid", [self.isset(X)], "%s e. { %s }" % (X, X))
                    return self.st("ax-mp", [sn, self.st("elun2", [], "( %s e. { %s } -> %s )" % (X, X, st))], st)
        if len(tk) > 2 and tk[0] == "{" and "," in tk:
            q = S.split0(tk, "C_")
            if len(q) == 2 and len(S.split0(q[0][1:-1], ",")) == 3:
                els = [" ".join(e) for e in S.split0(q[0][1:-1], ",")]
                C = " ".join(q[1])
                c3 = self.st("3pm3.2i", [self.prove("%s e. %s" % (e, C)) for e in els], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (els[0], C, els[1], C, els[2], C))
                return self.st("mpbi", [c3, self.st("tpss", [self.isset(e) for e in els], "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) <-> %s )" % (els[0], C, els[1], C, els[2], C, st))], st)
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            parts = [" ".join(q) for q in S.split0(tk[1:-1], "<->")]
            if len(parts) == 2:
                try:
                    la, lb = self.prove(parts[0]), self.prove(parts[1])
                    return self.st("2th", [la, lb], st)
                except (ValueError, AssertionError):
                    return self.st("2false", [self.refute(parts[0]), self.refute(parts[1])], st)
        if tk[:4] == ["A.", tk[1], "e.", "_om"] and tk[4] == "(" and term_end(tk, 4) == len(tk):
            x = tk[1]
            q = S.split0(tk[5:-1], "->")
            if len(q) == 2 and x not in q[0]:
                A_, B_ = " ".join(q[0]), " ".join(q[1])
                ph = " ".join(tk[4:])
                im = self.st("pm2.21i", [self.refute(A_)], ph)
                return self.st("rgen", [self.st("a1i", [im], "( %s e. _om -> %s )" % (x, ph))], st)
        if tk[0] == "E." and tk[2] == "e." and len(tk) > 4 and tk[3] != "(":
            if S.numv(tk[3]) is not None:
                return self.rex_num(st)
            j = term_end(tk, 4) if tk[3] in ("dom", "suc") else (term_end(tk, 3) if tk[3] in ("<.", "{") else 4)
            M, ph = " ".join(tk[3:j]), " ".join(tk[j:])
            Mv, lm = self.norm(M)
            if S.numv(Mv) is not None and lm is not None:
                st2 = "E. %s e. %s %s" % (tk[1], Mv, ph)
                e = self.st("rexeqi", [lm], "( %s <-> %s )" % (st, st2))
                return self.st("mpbir", [self.rex_num(st2), e], st)
        if tk[0] == "A." and tk[2] == "e.":
            x = tk[1]
            j = term_end(tk, 4) if tk[3] in ("dom", "suc") else (term_end(tk, 3) if tk[3] in ("(", "<.", "{") else 4)
            M, ph = " ".join(tk[3:j]), " ".join(tk[j:])
            Mv, lm = self.norm(M)
            mt = Mv.split()
            lab = None
            if S.numv(Mv) is not None and lm is not None:
                lab = self.prove("A. %s e. %s %s" % (x, Mv, ph))
            elif mt[0] == "{" and term_end(mt, 0) == len(mt) and "|" not in mt:
                lab = self.ral_set(x, Mv, ph)
            elif mt[0] == "{" and mt[2] == "e." and term_end(mt, 0) == len(mt):
                v = mt[1]
                k = term_end(mt, 4) if mt[3] == "dom" else term_end(mt, 3)
                assert mt[k] == "|", Mv
                A_, ps = " ".join(mt[3:k]), " ".join(mt[k + 1:-1])
                psx = " ".join(x if t == v else t for t in ps.split())
                st2 = "A. %s e. %s ( %s -> %s )" % (x, A_, psx, ph)
                bi = self.st("ralrab", [self.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (v, x, ps, psx))], "( A. %s e. %s %s <-> %s )" % (x, Mv, ph, st2))
                lab = self.st("mpbir", [self.prove(st2), bi], "A. %s e. %s %s" % (x, Mv, ph))
            elif mt[0] == "(" and term_end(mt, 0) == len(mt) and self.top_index(mt[1:-1], "\\") is not None:
                k = self.top_index(mt[1:-1], "\\")
                A_, B_ = " ".join(mt[1:k + 1]), " ".join(mt[k + 2:-1])
                st1 = "A. %s e. %s ( %s e/ %s -> %s )" % (x, A_, x, B_, ph)
                st2 = "A. %s e. %s ( -. %s e. %s -> %s )" % (x, A_, x, B_, ph)
                b1 = self.st("raldifb", [], "( %s <-> A. %s e. %s %s )" % (st1, x, Mv, ph))
                b2 = self.st("ralbii", [self.st("imbi1i", [self.st("df-nel", [], "( %s e/ %s <-> -. %s e. %s )" % (x, B_, x, B_))], "( ( %s e/ %s -> %s ) <-> ( -. %s e. %s -> %s ) )" % (x, B_, ph, x, B_, ph))], "( %s <-> %s )" % (st1, st2))
                lab = self.st("mpbi", [self.st("mpbir", [self.prove(st2), b2], st1), b1], "A. %s e. %s %s" % (x, Mv, ph))
            if lab is not None:
                if lm is None:
                    return lab
                e = self.st("raleqi", [lm], "( %s <-> A. %s e. %s %s )" % (st, x, Mv, ph))
                return self.st("mpbir", [lab, e], st)
        return k89a.AdS._prove(self, st)


class AdR(AdN2):
    """AdN2 with a class variable Z standing for a natural number ( hypothesis label zlab ) : sums that mention it , lift amounts
    of closed atoms and indices of bound variables"""

    def __init__(self, p, dlab, Z, zlab):
        AdN2.__init__(self, p, dlab)
        self.Z, self.zlab = Z, zlab

    def _isset(self, s):
        if s == self.Z:
            return self.st("elexi", [self.zlab], "%s e. _V" % s)
        return AdN2._isset(self, s)

    def om(self, T):
        """label of T e. _om for T built from numerals , Z , +o and closed terms with numeral values"""
        key = ("om", T)
        if key in self.memo:
            return self.memo[key]
        st = "%s e. _om" % T
        tk = T.split()
        k = None
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            k = self.top_index(tk[1:-1], "+o")
        if T == self.Z:
            r = self.zlab
        elif S.numv(T) is not None:
            r = self.nn(S.numv(T))
        elif k is not None:
            a, b = " ".join(tk[1:k + 1]), " ".join(tk[k + 2:-1])
            r = self.st("mp2an", [self.om(a), self.om(b), self.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s )" % (a, b, st))], st)
        else:
            v, l = self.norm(T)
            n = S.numv(v)
            assert n is not None and l is not None, T
            r = self.st("eqeltri", [l, self.nn(n)], st)
        self.memo[key] = r
        return r

    def _value(self, T):
        tk = T.split()
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            k = self.top_index(tk[1:-1], "+o")
            if k is not None:
                a, b = " ".join(tk[1:k + 1]), " ".join(tk[k + 2:-1])
                va, la = self.norm(a)
                vb, lb = self.norm(b)
                if S.numv(va) is None or S.numv(vb) is None:
                    if la is None and lb is None:
                        return None
                    return "( %s +o %s )" % (va, vb), self.c_ov(a, "+o", b, va, vb, la, lb)
        return AdN2._value(self, T)

    def apply_fn(self, T, F, X):
        ftk = F.split()
        if ftk[:3] == ["(", "KLift", "`"]:
            vx, lx = self.norm(X)
            pa = S.pair(vx)
            if pa is not None and S.numv(pa[0]) is None and S.numv(pa[1]) is not None:
                e = " ".join(ftk[3:-1])
                ve, le = self.norm(e)
                t = S.tag(ve)
                assert t in (1, 2), ve
                R_ = "( ( KLift ` %s ) ` %s )" % (ve, vx)
                x = self.st("klift%sp" % S.TAGL[t], self.comp_hyps(ve), "( ( %s e. _om /\\ %s e. _om ) -> %s = %s )" % (pa[0], pa[1], R_, ve))
                l2 = self.st("mp2an", [self.om(pa[0]), self.nn(S.numv(pa[1])), x], "%s = %s" % (R_, ve))
                l1 = self.c_fv(F, X, "( KLift ` %s )" % ve, vx, self.c_fv("KLift", e, "KLift", ve, None, le), lx)
                return ve, self.tr(T, R_, ve, l1, l2)
        return AdN2.apply_fn(self, T, F, X)

    def kex(self, X):
        t, ps = S.parts(X)
        if t != 0 or S.numv(ps[0]) is not None:
            return AdN2.kex(self, X)
        key = ("kexz", X)
        if key not in self.memo:
            x = self.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (ps[0], X))
            self.memo[key] = self.st("ax-mp", [self.om(ps[0]), x], "%s e. KEx" % X)
        return self.memo[key]


class AdV(AdN2):
    """AdN2 with a class variable Z standing for a level valuation ( hypothesis label zlab : Z e. ( _om ^m _om ) ) : the
    valuations of level lists at it ( kusucl ) and the value of a successor level ( kevsv )"""

    def __init__(self, p, dlab, Z, zlab):
        AdN2.__init__(self, p, dlab)
        self.Z, self.zlab = Z, zlab

    def _isset(self, s):
        if s == self.Z:
            return self.st("elexi", [self.zlab], "%s e. _V" % s)
        return AdN2._isset(self, s)

    def val(self, W):
        """label of W e. ( _om ^m _om ) for Z and ( v e. _om |-> ( ( KEv ` ( U ` v ) ) ` W' ) ) with W' such a term"""
        if W == self.Z:
            return self.zlab
        key = ("val", W)
        if key in self.memo:
            return self.memo[key]
        v, M, B = S.mptparts(W)
        tk = B.split()
        assert M == "_om" and tk[:4] == ["(", "(", "KEv", "`"], W
        e = term_end(tk, 4)
        tu = tk[4:e]
        assert tu[0] == "(" and tu[-3:] == ["`", v, ")"] and tk[e:e + 2] == [")", "`"], W
        U, W2 = " ".join(tu[1:-3]), " ".join(tk[e + 2:-1])
        assert "j" not in U.split() and "j" not in W2.split() and v not in U.split() and v not in W2.split(), W
        Uv, lU = self.norm(U)
        lu = self.uklv(Uv)
        if lU is not None:
            lu = self.st("eqeltri", [lU, lu], "%s e. %s" % (U, S.OMMO))
        Bj = "( ( KEv ` ( %s ` j ) ) ` %s )" % (U, W2)
        Wj = "( j e. _om |-> %s )" % Bj
        x = self.st("kusucl", [], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (W2, D1, U, S.OMMO, Wj, D1))
        r = self.st("mp2an", [self.val(W2), lu, x], "%s e. %s" % (Wj, D1))
        if v != "j":
            cb = self.st("cbvmptv", [self.st("!cong", [], "( j = %s -> %s = %s )" % (v, Bj, B))], "%s = %s" % (Wj, W))
            r = self.st("eqeltrri", [cb, r], "%s e. %s" % (W, D1))
        self.memo[key] = r
        return r

    def _prove(self, st):
        if st.endswith(" e. %s" % D1):
            W = st[:-len(" e. %s" % D1)]
            if W == self.Z or S.mptparts(W) is not None:
                return self.val(W)
        return AdN2._prove(self, st)

    def _refute(self, st):
        L = st.split()[:-2]
        if st.endswith(" = (/)") and L[:4] == ["(", "(", "KEv", "`"] and term_end(L, 0) == len(L):
            e = term_end(L, 1)
            X, W = " ".join(L[4:e - 1]), " ".join(L[e + 1:-1])
            if L[e] == "`":
                Xv, lX = self.norm(X)
                pa = S.pair(Xv)
                if pa is not None and S.numv(pa[0]) == 1:
                    A_ = pa[1]
                    V = "( ( KEv ` %s ) ` %s )" % (A_, W)
                    T0, T1 = "( ( KEv ` %s ) ` %s )" % (X, W), "( ( KEv ` %s ) ` %s )" % (Xv, W)
                    x = self.st("kevsv", [self.isset(A_)], "( %s e. %s -> %s = suc %s )" % (W, D1, T1, V))
                    a = self.st("ax-mp", [self.val(W), x], "%s = suc %s" % (T1, V))
                    a = self.tr(T0, T1, "suc %s" % V, self.c_fv("( KEv ` %s )" % X, W, "( KEv ` %s )" % Xv, W, self.c_fv("KEv", X, "KEv", Xv, None, lX), None), a)
                    n = self.st("eqnetri", [a, self.st("nsuceq0", [], "suc %s =/= (/)" % V)], "%s =/= (/)" % T0)
                    return self.st("neii", [n], "-. %s" % st)
        return AdN2._refute(self, st)


def lift_split(st):
    """A. x1 e. M1 ... A. r e. M ph with M _om or ( _om ^m _om ) : ( [ ( x1 , M1 ) , ... ] , r , M , ph ) ; None if the
    leading restricted quantifiers have no such M"""
    tk = st.split()
    qs = []
    i = 0
    while True:
        if tk[i] != "A." or tk[i + 2] != "e.":
            return None
        j = term_end(tk, i + 4) if tk[i + 3] == "dom" else term_end(tk, i + 3)
        M = " ".join(tk[i + 3:j])
        if M in ("_om", D1):
            return qs, tk[i + 1], M, " ".join(tk[j:])
        qs.append((tk[i + 1], M))
        i = j


def template(ev, name):
    """KInst ( KInsL ( KBa ( name applied to Option's parameter ) ) ` Option.{0} ) at T , as a value"""
    T = "( ( KInst ` ( ( KInsL ` ( ( KBa ` <. <. 2o , <. %s , %s >. >. , 1o >. ) ` (/) ) ) ` %s ) ) ` <. %s , (/) >. )" % (NUM(name), ILST, LV0, CT)
    v, _ = ev.norm(T)
    return v


def data(ev):
    t_opt, t_none, t_some = template(ev, k89a.I_O), template(ev, k89a.I_NONE), template(ev, k89a.I_SOME)
    return {
        "E": E1, "B": k89a.REC_O, "D": DN, "R": RN, "L": "(/)", 'M"': "1o", 'K"': "1o", "N": "1o",
        "M": "( b e. 3o |-> if ( b = 2o , 1o , (/) ) )",
        'W"': "( b e. 2o |-> %s )" % k89a.DC_O,
        'V"': "( b e. 2o |-> %s )" % LV0,
        'R"': "( b e. 2o |-> %s )" % CT,
        "C": "( b e. 2o |-> %s )" % t_opt,
        "M'": "( b e. { %s , %s , %s } |-> if ( b = %s , %s , if ( b = %s , %s , %s ) ) )" % (NUM(I_AUX), NUM(I_ANONE), NUM(I_ASOME), NUM(I_AUX), t_opt, NUM(I_ANONE), t_none, t_some),
        'C"': "( b e. 3o |-> <. 5o , <. %s , %s >. >. )" % (t_opt, CT),
        "F'": "( b e. 3o |-> if ( b = 1o , (/) , 1o ) )",
        "K'": "( b e. 3o |-> if ( b = (/) , %s , if ( b = 1o , %s , %s ) ) )" % (NUM(I_NODE), NUM(I_ANONE), NUM(I_ASOME)),
        "O'": "( b e. 3o |-> if ( b = (/) , (/) , 1o ) )",
        'A"': "( b e. 3o |-> (/) )",
        'G"': "( b e. 3o |-> if ( b = 1o , (/) , 1o ) )",
        "H'": "( b e. 3o |-> if ( b = 1o , (/) , 2o ) )",
        "X'": "( b e. 3o |-> if ( b = (/) , 1o , (/) ) )",
        'B"': "( b e. 3o |-> ( h e. _om |-> if ( b = (/) , %s , %s ) ) )" % (NUM(I_AUX), NUM(I_T)),
        "W'": "( b e. 3o |-> ( h e. _om |-> (/) ) )",
        "Q'": "( b e. 3o |-> ( h e. _om |-> if ( b = (/) , 1o , (/) ) ) )",
        "P'": "( b e. 3o |-> ( h e. _om |-> if ( b = (/) , (/) , 3o ) ) )",
    }


LIFT = {}
for _i, _x in enumerate(k88c.ADMNG_L):
    if lift_split(_x) is not None:
        LIFT.setdefault(lift_split(_x)[2], []).append(_i)
assert sorted(LIFT) == [D1, "_om"] and len(LIFT["_om"]) == 1
ZV = "Z"
LNAME = {"_om": "kadmnestr", D1: "kadmnestv"}


def lift_aux(leaf, z):
    """the leaf A. x1 e. M1 ... A. r e. M ph with the quantifier on r dropped and r replaced by z"""
    qs, r, M, ph = lift_split(leaf)
    return "".join("A. %s e. %s " % q for q in qs) + " ".join(z if t == r else t for t in ph.split())


DHYP = "D = %s" % DN


def nod(m):
    """the data without the block D , which the theorems with hypothesis D = DN keep as a class variable"""
    return dict((k, v) for k, v in m.items() if k != "D")


def gen_lift(M):
    """kadmnestr , kadmnestv : the leaves of ADMNG quantified over M , the quantifier dropped and the variable replaced by
    a class variable Z in M"""
    th = LNAME[M]
    if M == "_om":
        p = P(th, "Lemma for ` kadmnesth ` : the IH types of the recursive fields of the nested declaration ` T ` are expressions for a lift by a natural number ` Z ` .",
              hyps=["%s.1 |- %s e. _om" % (th, ZV), "%s.2 |- %s" % (th, DHYP)])
        ev = AdR(p, th + ".2", ZV, th + ".1")
    else:
        p = P(th, "Lemma for ` kadmnesth ` : the level conditions of the nested declaration ` T ` at a level valuation ` Z ` .",
              hyps=["%s.1 |- %s e. %s" % (th, ZV, D1), "%s.2 |- %s" % (th, DHYP)])
        ev = AdV(p, th + ".2", ZV, th + ".1")
    m = nod(data(ev))
    labs = {}
    for i in LIFT[M]:
        leaf = tsub(k88c.ADMNG_L[i], m)
        assert ZV not in leaf.split()
        labs[lift_aux(leaf, ZV)] = ev.prove(lift_aux(leaf, ZV))
    k89a.build_tree(p, grp(list(labs)), labs)
    p.done()


def zero_val(p):
    """( _om X. { (/) } ) e. ( _om ^m _om )"""
    f = p.st("fconst6", [p.st("peano1", [], "(/) e. _om")], "( _om X. { (/) } ) : _om --> _om")
    om = p.st("omex", [], "_om e. _V")
    e = p.st("elmap", [om, om], "( ( _om X. { (/) } ) e. %s <-> ( _om X. { (/) } ) : _om --> _om )" % D1)
    return p.st("mpbir", [f, e], "( _om X. { (/) } ) e. %s" % D1)


def lift_leaves(p, ev, m):
    """the lifted leaves of ADMNG at the data m , from kadmnestr and kadmnestv ( elimel , dedth , rgen , ralcom ) : leaf -> label"""
    out = {}
    for M, ids in LIFT.items():
        leaves = [tsub(k88c.ADMNG_L[i], m) for i in ids]
        r = lift_split(leaves[0])[1]
        assert all(lift_split(x)[1:3] == (r, M) for x in leaves)
        T = grp([lift_aux(x, ZV) for x in leaves])
        TS = lambda z: tsub(tstr(T), {ZV: z})
        Z0, hz = ("(/)", ev.nn(0)) if M == "_om" else ("( _om X. { (/) } )", zero_val(p))
        RR = "if ( %s e. %s , %s , %s )" % (r, M, r, Z0)
        h = p.st("elimel", [hz], "%s e. %s" % (RR, M))
        a = p.st(LNAME[M], [h, ev.dlab], TS(RR))
        cg = p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (r, RR, TS(r), TS(RR)))
        d = p.st("dedth", [cg, a], "( %s e. %s -> %s )" % (r, M, TS(r)))
        H = "%s e. %s" % (r, M)

        def proj(t, lab, target):
            """( H -> target ) from lab : ( H -> t ) for a leaf target of the tree t"""
            if isinstance(t, str):
                assert t == target
                return lab
            k = next(k for k, x in enumerate(t) if target in kasm.leaves(x))
            rule = ("simpld", "simprd")[k] if len(t) == 2 else ("simp1d", "simp2d", "simp3d")[k]
            return proj(t[k], p.st(rule, [lab], "( %s -> %s )" % (H, tstr(t[k]))), target)
        for leaf in leaves:
            qs, _, _, ph = lift_split(leaf)
            body = lift_aux(leaf, r)
            di = proj(tsub(T, {ZV: r}) if isinstance(T, str) else tinst(T, {ZV: r}), d, body)
            g = p.st("rgen", [di], "A. %s e. %s %s" % (r, M, body))
            out[leaf] = g if not qs else p.st("mpbi", [g, push_q(p, qs, r, M, ph)], leaf)
    return out


def push_q(p, q, r, M, ph):
    """( A. r e. M PRE ( q ) ph <-> PRE ( q ) A. r e. M ph ) ( ralcom , ralbii )"""
    PRE = lambda q_: "".join("A. %s e. %s " % x for x in q_)
    (x1, M1), rest = q[0], q[1:]
    R1 = PRE(rest) + ph
    c = p.st("ralcom", [], "( A. %s e. %s A. %s e. %s %s <-> A. %s e. %s A. %s e. %s %s )" % (r, M, x1, M1, R1, x1, M1, r, M, R1))
    if not rest:
        return c
    b = p.st("ralbii", [push_q(p, rest, r, M, ph)], "( A. %s e. %s A. %s e. %s %s <-> %s )" % (x1, M1, r, M, R1, PRE(q) + "A. %s e. %s %s" % (r, M, ph)))
    return p.st("bitri", [c, b], "( A. %s e. %s %s <-> %s )" % (r, M, PRE(q) + ph, PRE(q) + "A. %s e. %s %s" % (r, M, ph)))


def gen_kadmnesth():
    p = P("kadmnesth", "The nested declaration ` T ` (an inductive type nested through Option) passes the checks ` ADMNG ` of the nested clause of ` df-kenvg ` in the environment of Option, its block recorded, under a hypothesis naming its auxiliary block.",
          hyps=["kadmnesth.1 |- %s" % DHYP])
    ev = AdN2(p, "kadmnesth.1")
    m = nod(data(ev))
    labs = lift_leaves(p, ev, m)
    lifted = set(i for ids in LIFT.values() for i in ids)
    for i, x in enumerate(k88c.ADMNG_L):
        if i not in lifted:
            labs[tsub(x, m)] = ev.prove(tsub(x, m))
    k89a.build_tree(p, tinst(k88c.ADMNG_t, m), labs)
    p.done()


def ext_eq(p, ev):
    """k89a's environment EXT_O = E1 ( rnmptpr , cbvmptv )"""
    PA, QA = S.pair(k89a.EXT_O)
    PB_, QB = S.pair(E1)
    ta, tb = PA.split(), PB_.split()
    ka, kb = ev.top_index(ta[1:-1], "u."), ev.top_index(tb[1:-1], "u.")
    assert ta[1:ka + 1] == tb[1:kb + 1]
    P0 = " ".join(ta[1:ka + 1])
    XA, XB = " ".join(ta[ka + 2:-1]), " ".join(tb[kb + 2:-1])
    xa, xb = XA.split(), XB.split()
    ja, jb = ev.top_index(xa[1:-1], "u."), ev.top_index(xb[1:-1], "u.")
    PR, RG = " ".join(xa[1:ja + 1]), " ".join(xa[ja + 2:-1])
    PR2, ST = " ".join(xb[1:jb + 1]), " ".join(xb[jb + 2:-1])
    l_pr = ev.prove("%s = %s" % (PR, PR2))
    v, Mdom, BODY = ev.ran_parts(RG)
    G = RG.split(None, 1)[1]
    dv, ld = ev.norm(Mdom)
    assert dv == "2o"
    TWO = "{ (/) , 1o }"
    ld = ev.st("eqtri", [ld, ev.st("df2o3", [], "2o = %s" % TWO)], "%s = %s" % (Mdom, TWO))
    Gp = "( %s e. %s |-> %s )" % (v, TWO, BODY)
    f = ev.st("mpteq1i", [ld], "%s = %s" % (G, Gp))
    Bk = [" ".join(z if t == v else t for t in BODY.split()) for z in ("(/)", "1o")]
    ha = ev.st("a1i", [ev.isset("(/)")], "( T. -> (/) e. _V )")
    hb = ev.st("a1i", [ev.isset("1o")], "( T. -> 1o e. _V )")
    hd = ev.st("!cong", [], "( %s = (/) -> %s = %s )" % (v, BODY, Bk[0]))
    he = ev.st("!cong", [], "( %s = 1o -> %s = %s )" % (v, BODY, Bk[1]))
    R1 = "{ %s , %s }" % tuple(Bk)
    r = ev.st("mptru", [ev.st("rnmptpr", [ha, hb, f, hd, he], "( T. -> %s = %s )" % (RG, R1))], "%s = %s" % (RG, R1))
    st_ = ST.split()
    assert st_[0] == "{" and st_[-1] == "}"
    E0, E1_ = [" ".join(x) for x in S.split0(st_[1:-1], ",")]
    l_st = ev.st("preq12i", [ev.prove("%s = %s" % (Bk[0], E0)), ev.prove("%s = %s" % (Bk[1], E1_))], "%s = %s" % (R1, ST))
    l_rg = ev.st("eqtri", [r, l_st], "%s = %s" % (RG, ST))
    l_x = ev.st("uneq12i", [l_pr, l_rg], "%s = %s" % (XA, XB))
    l_p = ev.st("uneq2i", [l_x], "%s = %s" % (PA, PB_))
    qa, qb = QA.split(), QB.split()
    ia, ib = ev.top_index(qa[1:-1], "u."), ev.top_index(qb[1:-1], "u.")
    assert qa[1:ia + 1] == qb[1:ib + 1]
    Q0 = " ".join(qa[1:ia + 1])
    RA, RB = " ".join(qa[ia + 2:-1]), " ".join(qb[ib + 2:-1])
    (va, Ma, Ba), (vb, Mb, Bb) = ev.ran_parts(RA), ev.ran_parts(RB)
    assert Ma == Mb and " ".join(vb if t == va else t for t in Ba.split()) == Bb
    cb = ev.st("cbvmptv", [ev.st("!cong", [], "( %s = %s -> %s = %s )" % (va, vb, Ba, Bb))], "%s = %s" % (RA.split(None, 1)[1], RB.split(None, 1)[1]))
    l_q = ev.st("uneq2i", [ev.st("rneqi", [cb], "%s = %s" % (RA, RB))], "( %s u. %s ) = %s" % (Q0, RA, QB))
    assert QA == "( %s u. %s )" % (Q0, RA) and PA == "( %s u. %s )" % (P0, XA)
    return ev.st("opeq12i", [l_p, l_q], "%s = %s" % (k89a.EXT_O, E1))


def gen_kenvgnest():
    p = P("kenvgnesth", "The environment of Option extended by the nested declaration ` T ` (an inductive type nested through Option), paired with the record of Option's block, is an environment of ` KEnvG ` , under a hypothesis naming its auxiliary block.",
          hyps=["kenvgnesth.1 |- %s" % DHYP])
    ev = AdN2(p, "kenvgnesth.1")
    m = nod(data(ev))
    g0 = p.st("kenvgopt", [], "<. %s , %s >. e. KEnvG" % (k89a.EXT_O, k89a.REC_O))
    g1 = p.st("eqeltrri", [p.st("opeq1i", [ext_eq(p, ev)], "<. %s , %s >. = <. %s , %s >." % (k89a.EXT_O, k89a.REC_O, E1, k89a.REC_O)), g0], "<. %s , %s >. e. KEnvG" % (E1, k89a.REC_O))
    assert m["E"] == E1 and m["B"] == k89a.REC_O
    PRE_H = [k88f.PB] + ["%s e. _V" % k for k in k88f.NCV if k not in ("E", "B")]
    H = tinst((grp(PRE_H), k88c.ADMNG_t), m)
    labs = {tsub(k88f.PB, m): g1, "D e. _V": ev.isset("D")}
    for k in k88f.NCV:
        if k not in ("E", "B", "D"):
            labs["%s e. _V" % m[k]] = ev.isset(m[k])
    h1 = k89a.build_tree(p, H[0], labs)
    h2 = p.st("kadmnesth", ["kenvgnesth.1"], tstr(H[1]))
    h = p.st("pm3.2i", [h1, h2], tstr(H))
    C = "<. %s , %s >. e. KEnvG" % (tsub(k86c.EXTN, m), m["B"])
    p.st("ax-mp", [h, p.st("kenvgaddn", [], "( %s -> %s )" % (tstr(H), C))], C)
    p.done()
    p = P("kenvgnest", "The environment of Option extended by the nested declaration ` T ` (an inductive type nested through Option), paired with the record of Option's block, is an environment of ` KEnvG ` .")
    EN = tsub(k86c.EXTN, dict(m, D=DN))
    p.st("kenvgnesth", [p.st("eqid", [], "%s = %s" % (DN, DN))], "<. %s , %s >. e. KEnvG" % (EN, m["B"]))
    p.done()
    p = P("kconsnest", "Consistency of the environment of Option extended by the nested declaration ` T ` : no closed term has type ` forall A : Prop , A ` .")
    a = p.st("kenvgnest", [], "<. %s , %s >. e. KEnvG" % (EN, m["B"]))
    b = p.st("kenvgcons", [], "( <. %s , %s >. e. KEnvG -> -. %s e. ( KDer ` %s ) )" % (EN, m["B"], FJ, EN))
    p.st("ax-mp", [a, b], "-. %s e. ( KDer ` %s )" % (FJ, EN))
    p.done()


def dry(only):
    p = P("kscratch", "scratch", hyps=["kscratch.1 |- %s" % DHYP])
    ev = AdN2(p, "kscratch.1")
    m = nod(data(ev))
    L = [tsub(l, m) for l in k88c.ADMNG_L]
    for i, l in enumerate(L):
        if only and i not in only:
            continue
        try:
            ev.prove(l)
            print(i, "OK", flush=True)
        except (ValueError, AssertionError, KeyError, TypeError, IndexError) as e:
            print(i, "FAIL", type(e).__name__, str(e)[:300], flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--dry":
        dry(set(int(x) for x in sys.argv[2:]))
    else:
        gen_lift("_om")
        gen_lift(D1)
        gen_kadmnesth()
        gen_kenvgnest()
        open(sys.argv[1] if len(sys.argv) > 1 else "k89b.msrc", "w").write("\n".join(kh.L) + "\n")
