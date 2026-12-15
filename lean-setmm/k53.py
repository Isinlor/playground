#!/usr/bin/env python3
"""Step 4c, admissibility on a real mutual block (k53): the prelude extended
by Lean's mutual block Q1 , Q2 lies in KEnvE.

` kadmq ` proves the admissibility clause ` ADMM ` of ` df-kenve ` (k52c)
for the encoding of the block of mut_small.lean

  mutual
  inductive Q1 : Prop
    | a : Q1
    | b : Q2 -> Q1
  inductive Q2 : Prop
    | c : Q1 -> Q2
  end

at the prelude ` KPrl ` , with names 16 (Q1), 17 (Q2), 18 (Q1.a), 19
(Q1.b), 20 (Q2.c) and the recursors 21 (Q1.rec) and 22 (Q2.rec);
` kenveq ` : the extension is in KEnvE (by ` kenveadd ` , ` kenvde ` ,
` kenvcd ` , ` kenvbc ` , ` kenvbpre ` ); ` kconsq ` : no closed term of the
extension has type ` forall A : Prop , A ` .  The block is Lean's export
( mut_small.ndjson , read by k39b's ` block_names ` and encoded by its
` enc_block ` ).  The proofs evaluate the printed clause with k38's
evaluator, extended by the operations of the mutual clause.  Writes
k53.msrc."""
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
import recgen as R
import k38
import k39b
import k52c
from k6b import FJ
del kh.L[:]

D1 = k38.D1
EXPORT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "mut_small.ndjson")
BASE = 16


def encode():
    ex = R.Export(EXPORT)
    b = k39b.find_block(ex, "Q1")
    D, rnames, recs, nl, sig, order = k39b.block_names(ex, b)
    assert order == ["Q1", "Q2", "Q1.a", "Q1.b", "Q2.c", "Q1.rec", "Q2.rec"], order
    sig2 = {nm: BASE + k for k, nm in enumerate(order)}
    dc, rc = k39b.enc_block(D, sig2), k39b.enc_recs(rnames, sig2)
    # two changes of notation ( k38 ): the maps bind y , and the constants' level lists are written
    # ( z e. _om |-> <. 4o , z >. ) ( the block has no level parameters, so both lists denote the same Lean term )
    LZ = "( i e. _om |-> <. (/) , (/) >. )"
    assert dc.count(LZ) == 5 and LZ not in rc
    dc = kasm.tsub(dc.replace(LZ, k38.ZLIST), {"x": "y"})
    rc = kasm.tsub(rc, {"x": "y"})
    assert "x" not in (dc + " " + rc).split() and "i" not in dc.split()
    return dc, rc


DC, RC = encode()
SUBST = {"D": DC, "E": "KPrl", "R": RC, "L": "(/)"}
ADMT = kasm.tinst(k52c.ADMM_t, SUBST)


import k42c
import k42h
RPBT = "{ k e. %s | -. ( ( KNm ` %s ) ` ( _om \\ %s ) ) = 1o }" % (k42c.fJ, k42c.dmK("k"), k42h.NMS)
assert set(RPBT.split()) & {"D", "J"} == {"D", "J"}


NAP = re.compile(r"^\|\^\| \{ (\S+) e\. _om \| -\. \( 1st ` \( (.*) KSp \1 \) \) = 3o \}$")


def pair_dom(T):
    """<. dom X , B >. -> ( dom X , B ) or None"""
    tk = T.split()
    if len(tk) < 4 or tk[0] != "<." or tk[1] != "dom" or tk[2] not in ("(", "<.", "{"):
        return None
    e = term_end(tk, 2)
    if tk[e] != "," or tk[-1] != ">." or term_end(tk, 0) != len(tk):
        return None
    return " ".join(tk[1:e]), " ".join(tk[e + 1:-1])


class AdM(k38.AdN, k39b.EvM):
    """k38's evaluator with the operations of the mutual clause: pairs with a domain as first component,
    the recursive positions KMrp , name sets built from finite unions, differences and ranges of maps on
    numerals, disjointness from a range, and constants declared in a range of entries; blk is the block whose
    KTg and KMrp it evaluates"""
    blk = DC

    def _value(self, T):
        tk = T.split()
        if tk[0] == "suc" and S.numv(" ".join(tk[1:])) is not None:
            return self.sucn(T)
        m = NAP.match(T)
        if m:
            return self.nap(T, m.group(1), m.group(2))
        pd = pair_dom(T)
        if pd is not None:
            va, la = self.norm(pd[0])
            vb, lb = self.norm(pd[1])
            return "<. %s , %s >." % (va, vb), self.c_op(pd[0], pd[1], va, vb, la, lb)
        return k38.AdN._value(self, T)

    def nap(self, T, V, E):
        """|^| { V e. _om | -. ( 1st ` ( E KSp V ) ) = 3o } : the number of applications along E's spine ( knapval )"""
        Ev, lE = self.norm(E)
        phi = lambda e, x: "( 1st ` ( %s KSp %s ) ) = 3o" % (e, x)
        R0 = "{ %s e. _om | -. %s }" % (V, phi(E, V))
        Rq = "{ q e. _om | -. %s }" % phi(E, "q")
        Rv = "{ q e. _om | -. %s }" % phi(Ev, "q")
        l1 = None
        if V != "q":
            l1 = self.st("cbvrabv", [self.st("!cong", [], "( %s = q -> ( -. %s <-> -. %s ) )" % (V, phi(E, V), phi(E, "q")))], "%s = %s" % (R0, Rq))
        if lE is not None:
            bi = self.st("ax-mp", [lE, self.st("!cong", [], "( %s = %s -> ( -. %s <-> -. %s ) )" % (E, Ev, phi(E, "q"), phi(Ev, "q")))], "( -. %s <-> -. %s )" % (phi(E, "q"), phi(Ev, "q")))
            l1 = self.tr(R0, Rq, Rv, l1, self.st("rabbii", [bi], "%s = %s" % (Rq, Rv)))
        T1 = "|^| %s" % Rv
        l1 = self.st("inteqi", [l1], "%s = %s" % (T, T1)) if l1 is not None else None
        c = 0
        while True:
            tg, lt = self.tag_of_ksp(Ev, c)
            if tg != 3:
                break
            c += 1
        K1 = "( 1st ` ( %s KSp %s ) )" % (Ev, NUM(c))
        bi = self.st("eqeq1i", [lt], "( %s = 3o <-> %s = 3o )" % (K1, NUM(tg)))
        notap = self.st("mtbir", [self.neq(tg, 3), bi], "-. %s" % phi(Ev, NUM(c)))
        allk = "A. k e. %s %s" % (NUM(c), phi(Ev, "k"))
        R_ = self.prove(allk) if c > 0 else self.st("ral0", [], allk)
        x = self.st("knapval", [], "( ( %s e. _om /\\ -. %s /\\ %s ) -> %s = %s )" % (NUM(c), phi(Ev, NUM(c)), allk, T1, NUM(c)))
        l2 = self.st("mp3an", [self.nn(c), notap, R_, x], "%s = %s" % (T1, NUM(c)))
        return NUM(c), self.tr(T, T1, NUM(c), l1, l2)

    def _isset(self, s):
        tk = s.split()
        if tk[0] == "ran" and len(tk) > 1:
            X = " ".join(tk[1:])
            return self.st("rnex", [self.isset(X)], "%s e. _V" % s)
        return k38.AdN._isset(self, s)

    def apply_fn(self, T, F, X):
        if F == "KMrp":
            return self.kmrp(X)
        if F == "KTg":
            return self.ktg(T, X)
        if F == "KSb":
            vx, lx = self.norm(X)
            pa = S.pair(vx)
            if pa is None or S.numv(pa[0]) is None or S.numv(pa[1]) is None:
                return None
            v, l2 = self.ksb(S.numv(pa[0]), S.numv(pa[1]))
            return v, self.tr(T, "( KSb ` %s )" % vx, v, self.c_fv("KSb", X, "KSb", vx, None, lx), l2)
        return k38.AdN.apply_fn(self, T, F, X)

    def ktg(self, T, X):
        """( KTg ` <. blk , N >. ) for a numeral N: the last former named N, through ktgval and the seqom"""
        vx, lx = self.norm(X)
        pa = S.pair(vx)
        if pa is None or pa[0] != self.blk or S.numv(pa[1]) is None:
            return None
        D_, Nn = pa
        STEP = lambda o, a: "if ( ( 1st ` ( ( 1st ` %s ) ` %s ) ) = %s , %s , %s )" % (D_, o, Nn, o, a)
        F = "( o e. _om , a e. _V |-> %s )" % STEP("o", "a")
        G = "seqom ( %s , (/) )" % F
        NF_ = "dom ( 1st ` %s )" % D_
        T0 = "( KTg ` %s )" % vx
        x = self.st("ktgval", [], "( ( %s e. _V /\\ %s e. _V ) -> %s = ( %s ` %s ) )" % (D_, Nn, T0, G, NF_))
        l0 = self.st("mp2an", [self.isset(D_), self.isset(Nn), x], "%s = ( %s ` %s )" % (T0, G, NF_))
        mv, ml = self.norm(NF_)
        cnt = S.numv(mv)
        assert cnt is not None, NF_
        l0 = self.tr(T0, "( %s ` %s )" % (G, NF_), "( %s ` %s )" % (G, mv), l0, self.c_fv(G, NF_, G, mv, None, ml))
        eqG = self.st("eqid", [], "%s = %s" % (G, G))
        Y = "(/)"
        lY = self.st("ax-mp", [self.isset("(/)"), self.st("seqom0g", [eqG], "( (/) e. _V -> ( %s ` (/) ) = (/) )" % G)], "( %s ` (/) ) = (/)" % G)
        for t in range(cnt):
            Nt, N1 = NUM(t), NUM(t + 1)
            Gt = "( %s ` %s )" % (G, Nt)
            a = self.c_fv(G, N1, G, "suc %s" % Nt, None, self.unf(t + 1))
            b = self.st("seqomsuc", [eqG], "( %s e. _om -> ( %s ` suc %s ) = ( %s %s %s ) )" % (Nt, G, Nt, Nt, F, Gt))
            b = self.st("ax-mp", [self.nn(t), b], "( %s ` suc %s ) = ( %s %s %s )" % (G, Nt, Nt, F, Gt))
            c = self.c_ov(Nt, F, Gt, Nt, Y, None, lY)
            St = STEP(Nt, Y)
            h1 = self.st("!cong", [], "( o = %s -> %s = %s )" % (Nt, STEP("o", "a"), STEP(Nt, "a")))
            h2 = self.st("!cong", [], "( a = %s -> %s = %s )" % (Y, STEP(Nt, "a"), St))
            o = self.st("ovmpo", [h1, h2, self.st("eqid", [], "%s = %s" % (F, F)), self.isset(St)], "( ( %s e. _om /\\ %s e. _V ) -> ( %s %s %s ) = %s )" % (Nt, Y, Nt, F, Y, St))
            o = self.st("mp2an", [self.nn(t), self.isset(Y), o], "( %s %s %s ) = %s" % (Nt, F, Y, St))
            cur = self.tr("( %s ` %s )" % (G, N1), "( %s ` suc %s )" % (G, Nt), "( %s %s %s )" % (Nt, F, Gt), a, b)
            cur = self.tr("( %s ` %s )" % (G, N1), "( %s %s %s )" % (Nt, F, Gt), "( %s %s %s )" % (Nt, F, Y), cur, c)
            cur = self.tr("( %s ` %s )" % (G, N1), "( %s %s %s )" % (Nt, F, Y), St, cur, o)
            C1 = "( 1st ` ( ( 1st ` %s ) ` %s ) )" % (D_, Nt)
            cv, cl = self.norm(C1)
            St2 = "if ( %s = %s , %s , %s )" % (cv, Nn, Nt, Y)
            if cl is not None:
                bi = self.st("eqeq1i", [cl], "( %s = %s <-> %s = %s )" % (C1, Nn, cv, Nn))
                cur = self.tr("( %s ` %s )" % (G, N1), St, St2, cur, self.st("ifbieq12i", [bi, self.st("eqid", [], "%s = %s" % (Nt, Nt)), self.st("eqid", [], "%s = %s" % (Y, Y))], "%s = %s" % (St, St2)))
            v, l3 = self.ifsel(St2)
            lY = self.tr("( %s ` %s )" % (G, N1), St2, v, cur, l3)
            Y = v
        r = self.tr(T0, "( %s ` %s )" % (G, mv), Y, l0, lY)
        return Y, self.tr(T, T0, Y, self.c_fv("KTg", X, "KTg", vx, None, lx), r)

    def kmrp(self, X):
        """( KMrp ` <. blk , J >. ) for a numeral J: (/) or all fields"""
        pa = S.pair(X)
        if pa is None:
            return None
        D_, J = pa
        if S.numv(J) is None or D_ != self.blk:
            return None
        M = "( KMrp ` %s )" % X
        RB = kasm.tsub(RPBT, {"D": D_, "J": J})
        x = self.st("kmrpval", [], "( ( %s e. _V /\\ %s e. _V ) -> %s = %s )" % (D_, J, M, RB))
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

    # ---------------- constants declared in a range of entries
    def entry(self, EE, c):
        """EE = <. P1 , Q >. with P1 = ( P u. { ENT } ) or ( P u. ran ( e e. NUM |-> F ) ): (P1, Q, ENT, k, t)"""
        r = self.ent_mem(EE, c)
        return r[:5]

    def ent_mem(self, EE, c):
        """(P1, Q, ENT, k, t, label of ENT e. ( 1st ` EE )) for the entry of constant c"""
        key = ("entmem", EE, c)
        if key in self.memo:
            return self.memo[key]
        P1, Q = S.pair(EE)
        tk = P1.split()
        kU = self.top_index(tk[1:-1], "u.")
        P0, RG = " ".join(tk[1:kU + 1]), " ".join(tk[kU + 2:-1])
        o1 = self.st("op1st", [self.isset(P1), self.isset(Q)], "( 1st ` %s ) = %s" % (EE, P1))
        if self.ran_parts(RG) is None:
            Sg = RG.split()
            assert Sg[0] == "{" and Sg[-1] == "}", RG[:200]
            ENT = " ".join(Sg[1:-1])
            e1 = self.st("snid", [self.isset(ENT)], "%s e. %s" % (ENT, RG))
        else:
            N2, l2, v, n, B = self.ran_num(RG)
            assert l2 is None, RG[:200]
            F = N2.split(None, 1)[1]
            Bm = lambda m: " ".join(NUM(m) if t_ == v else t_ for t_ in B.split())
            hit = None
            for m in range(n):
                vm, lm = self.norm(Bm(m))
                if S.numv(S.pair(vm)[0]) == S.numv(c):
                    hit = (m, vm, lm)
                    break
            assert hit is not None, c
            m, ENT, lm = hit
            EX = "E. %s e. %s %s = %s" % (v, NUM(n), ENT, B)
            el = self.st("ax-mp", [self.isset(ENT), self.st("elrnmpt", [self.st("eqid", [], "%s = %s" % (F, F))], "( %s e. _V -> ( %s e. %s <-> %s ) )" % (ENT, ENT, RG, EX))], "( %s e. %s <-> %s )" % (ENT, RG, EX))
            q = self.st("eqcomi", [lm], "%s = %s" % (ENT, Bm(m))) if lm is not None else self.st("eqid", [], "%s = %s" % (ENT, ENT))
            h = self.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (v, NUM(m), ENT, B, ENT, Bm(m)))
            rx = self.st("rspcev", [h], "( ( %s e. %s /\\ %s = %s ) -> %s )" % (NUM(m), NUM(n), ENT, Bm(m), EX))
            e1 = self.st("mpbir", [self.st("mp2an", [self.lt(m, n), q, rx], EX), el], "%s e. %s" % (ENT, RG))
        e2 = self.st("ax-mp", [e1, self.st("elun2", [], "( %s e. %s -> %s e. ( %s u. %s ) )" % (ENT, RG, ENT, P0, RG))], "%s e. %s" % (ENT, P1))
        e3 = self.st("eleqtrri", [e2, o1], "%s e. ( 1st ` %s )" % (ENT, EE))
        c2, rest = S.pair(ENT)
        kk, t = S.pair(rest)
        assert c2 == c, (c2, c)
        r = (P1, Q, ENT, kk, t, e3)
        self.memo[key] = r
        return r

    def der_const(self, J, EE, st):
        """a constant's type in the empty context, by kdrconstdf ( k38's, with the entry's membership from ent_mem )"""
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
        e3 = self.ent_mem(EE, c)[5]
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

    # ---------------- disjointness from a range
    def _prove(self, st):
        tk = st.split()
        if len(tk) > 4 and tk[-2:] == ["=", "(/)"] and tk[0] == "(" and term_end(tk, 0) == len(tk) - 2:
            inner = tk[1:len(tk) - 3]
            k = self.top_index(inner, "i^i")
            if k is not None and self.ran_parts(" ".join(inner[k + 1:])) is not None:
                st2, bl = self.rewrite(st)
                if bl is not None:
                    return self.st("mpbir", [self.prove(st2), bl], st)
                return self.disj_ran(st, " ".join(inner[:k]), " ".join(inner[k + 1:]))
        return k38.AdN._prove(self, st)

    def disj_ran(self, st, A_, RG):
        """( A i^i ran ( v e. NUM |-> B ) ) = (/) by disjr and ralrnmptw"""
        N2, l2, v, n, B = self.ran_num(RG)
        assert l2 is None, RG[:200]
        F = N2.split(None, 1)[1]
        w = [x for x in ("w", "u", "t", "s", "r") if x not in st.split()][0]
        ALW = "A. %s e. %s -. %s e. %s" % (w, RG, w, A_)
        dj = self.st("disjr", [], "( %s <-> %s )" % (st, ALW))
        ALV = "A. %s e. %s -. %s e. %s" % (v, NUM(n), B, A_)
        SETS = "A. %s e. %s %s e. _V" % (v, NUM(n), B)
        h = self.st("!cong", [], "( %s = %s -> ( -. %s e. %s <-> -. %s e. %s ) )" % (w, B, w, A_, B, A_))
        rr = self.st("ralrnmptw", [self.st("eqid", [], "%s = %s" % (F, F)), h], "( %s -> ( %s <-> %s ) )" % (SETS, ALW, ALV))
        bi = self.st("ax-mp", [self.prove(SETS), rr], "( %s <-> %s )" % (ALW, ALV))
        return self.st("mpbir", [self.st("mpbir", [self.prove(ALV), bi], ALW), dj], st)

    # ---------------- general name sets
    def knm_at(self, T, e, N):
        r = k38.AdN.knm_at(self, T, e, N)
        if r is not None:
            return r
        ve, le = self.norm(e)
        v, l2 = self.knm_y(ve, N)
        l1 = self.c_fv("KNm", e, "KNm", ve, None, le)
        l1 = self.c_fv("( KNm ` %s )" % e, N, "( KNm ` %s )" % ve, N, l1, None)
        return v, self.tr(T, "( ( KNm ` %s ) ` %s )" % (ve, N), v, l1, l2)

    def name_in(self, c, N):
        if self.name_set(N)[0] is not None:
            return k38.AdN.name_in(self, c, N)
        return self.gname_in(c, N)

    def nset_pw(self, N):
        if self.name_set(N)[0] is not None:
            return k38.AdN.nset_pw(self, N)
        key = ("gnsetpw", N)
        if key not in self.memo:
            ss = self.gss(N)
            ep = self.st("ax-mp", [self.st("omex", [], "_om e. _V"), self.st("elpw2g", [], "( _om e. _V -> ( %s e. ~P _om <-> %s C_ _om ) )" % (N, N))], "( %s e. ~P _om <-> %s C_ _om )" % (N, N))
            self.memo[key] = self.st("mpbir", [ss, ep], "%s e. ~P _om" % N)
        return self.memo[key]

    def ran_parts(self, N):
        """ran ( v e. M |-> B ) -> ( v , M , B ) or None ( M may be dom X )"""
        tk = N.split()
        if len(tk) < 6 or tk[0] != "ran" or tk[1] != "(" or tk[3] != "e." or term_end(tk, 1) != len(tk):
            return None
        e = term_end(tk, 5) if tk[4] == "dom" else term_end(tk, 4)
        if tk[e] != "|->":
            return None
        return tk[2], " ".join(tk[4:e]), " ".join(tk[e + 1:-1])

    def ran_num(self, N):
        """for N = ran ( v e. M |-> B ): ( N' , label N = N' or None , v , n , B ) with the domain a numeral NUM(n)"""
        v, M, B = self.ran_parts(N)
        Mv, lm = self.norm(M)
        n = S.numv(Mv)
        assert n is not None, M
        N2 = "ran ( %s e. %s |-> %s )" % (v, Mv, B)
        if lm is None:
            return N, None, v, n, B
        e = self.st("mpteq1i", [lm], "( %s e. %s |-> %s ) = ( %s e. %s |-> %s )" % (v, M, B, v, Mv, B))
        return N2, self.st("rneqi", [e], "%s = %s" % (N, N2)), v, n, B

    def gss(self, N):
        """N C_ _om"""
        key = ("gss", N)
        if key in self.memo:
            return self.memo[key]
        tk = N.split()
        st = "%s C_ _om" % N
        Nv, lN = self.norm(N)
        if lN is not None and Nv != N:
            r = self.st("eqsstri", [lN, self.gss(Nv)], st)
        elif N == "(/)":
            r = self.st("0ss", [], st)
        elif N == "_om":
            r = self.st("ssid", [], st)
        elif tk[0] == "{" and tk[-1] == "}" and "|" not in tk and term_end(tk, 0) == len(tk):
            b = " ".join(tk[1:-1])
            r = self.st("ax-mp", [self.prove("%s e. _om" % b), self.st("snssi", [], "( %s e. _om -> %s C_ _om )" % (b, N))], st)
        elif self.ran_parts(N) is not None:
            N2, l2, v, n, B = self.ran_num(N)
            F = N2.split(None, 1)[1]
            al = self.prove("A. %s e. %s %s e. _om" % (v, NUM(n), B))
            x = self.st("rnmptss", [self.st("eqid", [], "%s = %s" % (F, F))], "( A. %s e. %s %s e. _om -> %s C_ _om )" % (v, NUM(n), B, N2))
            r = self.st("ax-mp", [al, x], "%s C_ _om" % N2)
            if l2 is not None:
                r = self.st("eqsstri", [l2, r], st)
        else:
            assert tk[0] == "(" and term_end(tk, 0) == len(tk), N
            k = self.top_index(tk[1:-1], "u.")
            if k is not None:
                A_, B_ = " ".join(tk[1:k + 1]), " ".join(tk[k + 2:-1])
                r = self.st("mpbi", [self.st("pm3.2i", [self.gss(A_), self.gss(B_)], "( %s C_ _om /\\ %s C_ _om )" % (A_, B_)),
                                     self.st("unss", [], "( ( %s C_ _om /\\ %s C_ _om ) <-> %s C_ _om )" % (A_, B_, N))], st)
            else:
                k = self.top_index(tk[1:-1], "\\")
                assert k is not None and " ".join(tk[1:k + 1]) == "_om", N
                r = self.st("difss", [], st)
        self.memo[key] = r
        return r

    def gname_in(self, c, N):
        """(truth, label of NUM(c) e. N or of its negation)"""
        key = ("gin", c, N)
        if key in self.memo:
            return self.memo[key]
        A_ = NUM(c)
        st = "%s e. %s" % (A_, N)
        tk = N.split()
        Nv, lN = self.norm(N)
        if lN is not None and Nv != N:
            t, l = self.gname_in(c, Nv)
            bi = self.st("eleq2i", [lN], "( %s <-> %s e. %s )" % (st, A_, Nv))
            r = (t, self.st("mpbir" if t else "mtbir", [l, bi], st if t else "-. %s" % st))
        elif N == "(/)":
            r = (False, self.st("noel", [], "-. %s" % st))
        elif N == "_om":
            r = (True, self.nn(c))
        elif tk[0] == "{" and tk[-1] == "}" and "|" not in tk and term_end(tk, 0) == len(tk):
            b = " ".join(tk[1:-1])
            bv, lb = self.norm(b)
            nb = S.numv(bv)
            assert nb is not None, b
            e = self.st("elsn", [self.isset(A_)], "( %s <-> %s = %s )" % (st, A_, b))
            bi = self.st("eqeq2i", [lb], "( %s = %s <-> %s = %s )" % (A_, b, A_, bv)) if lb is not None else None
            if c == nb:
                q = self.st("eqid", [], "%s = %s" % (A_, A_))
                if bi is not None:
                    q = self.st("mpbir", [q, bi], "%s = %s" % (A_, b))
                r = (True, self.st("mpbir", [q, e], st))
            else:
                q = self.neq(c, nb)
                if bi is not None:
                    q = self.st("mtbir", [q, bi], "-. %s = %s" % (A_, b))
                r = (False, self.st("mtbir", [q, e], "-. %s" % st))
        elif self.ran_parts(N) is not None:
            N2, l2, v, n, B = self.ran_num(N)
            F = N2.split(None, 1)[1]
            Bm = lambda m: " ".join(NUM(m) if t_ == v else t_ for t_ in B.split())
            EX = "E. %s e. %s %s = %s" % (v, NUM(n), A_, B)
            st2 = "%s e. %s" % (A_, N2)
            el = self.st("ax-mp", [self.isset(A_), self.st("elrnmpt", [self.st("eqid", [], "%s = %s" % (F, F))], "( %s e. _V -> ( %s <-> %s ) )" % (A_, st2, EX))], "( %s <-> %s )" % (st2, EX))
            hit = None
            for m in range(n):
                vm, lm = self.norm(Bm(m))
                if S.numv(vm) == c:
                    hit = (m, lm)
                    break
            if hit is not None:
                m, lm = hit
                q = self.st("eqcomi", [lm], "%s = %s" % (A_, Bm(m))) if lm is not None else self.st("eqid", [], "%s = %s" % (A_, A_))
                h = self.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (v, NUM(m), A_, B, A_, Bm(m)))
                rx = self.st("rspcev", [h], "( ( %s e. %s /\\ %s = %s ) -> %s )" % (NUM(m), NUM(n), A_, Bm(m), EX))
                ex = self.st("mp2an", [self.lt(m, n), q, rx], EX)
                t, l = True, self.st("mpbir", [ex, el], st2)
            else:
                al = self.prove("A. %s e. %s -. %s = %s" % (v, NUM(n), A_, B))
                nx = self.st("mpbi", [al, self.st("ralnex", [], "( A. %s e. %s -. %s = %s <-> -. %s )" % (v, NUM(n), A_, B, EX))], "-. %s" % EX)
                t, l = False, self.st("mtbir", [nx, el], "-. %s" % st2)
            if l2 is not None:
                bi = self.st("eleq2i", [l2], "( %s <-> %s )" % (st, st2))
                l = self.st("mpbir" if t else "mtbir", [l, bi], st if t else "-. %s" % st)
            r = (t, l)
        else:
            assert tk[0] == "(" and term_end(tk, 0) == len(tk), N
            k = self.top_index(tk[1:-1], "u.")
            if k is not None:
                X1, X2 = " ".join(tk[1:k + 1]), " ".join(tk[k + 2:-1])
                OR = "( %s e. %s \\/ %s e. %s )" % (A_, X1, A_, X2)
                e = self.st("elun", [], "( %s <-> %s )" % (st, OR))
                ta, la = self.gname_in(c, X1)
                if ta:
                    r = (True, self.st("mpbir", [self.st("orci", [la], OR), e], st))
                else:
                    tb, lb = self.gname_in(c, X2)
                    if tb:
                        r = (True, self.st("mpbir", [self.st("olci", [lb], OR), e], st))
                    else:
                        no = self.st("mpbir", [self.st("pm3.2i", [la, lb], "( -. %s e. %s /\\ -. %s e. %s )" % (A_, X1, A_, X2)),
                                               self.st("ioran", [], "( -. %s <-> ( -. %s e. %s /\\ -. %s e. %s ) )" % (OR, A_, X1, A_, X2))], "-. %s" % OR)
                        r = (False, self.st("mtbir", [no, e], "-. %s" % st))
            else:
                k = self.top_index(tk[1:-1], "\\")
                assert k is not None, N
                X1, X2 = " ".join(tk[1:k + 1]), " ".join(tk[k + 2:-1])
                AN = "( %s e. %s /\\ -. %s e. %s )" % (A_, X1, A_, X2)
                e = self.st("eldif", [], "( %s <-> %s )" % (st, AN))
                ta, la = self.gname_in(c, X1)
                tb, lb = self.gname_in(c, X2)
                if ta and not tb:
                    r = (True, self.st("mpbir", [self.st("pm3.2i", [la, lb], AN), e], st))
                elif not ta:
                    r = (False, self.st("mtbir", [self.st("intnanr", [la], "-. %s" % AN), e], "-. %s" % st))
                else:
                    r = (False, self.st("mtbir", [self.st("intnan", [self.st("notnoti", [lb], "-. -. %s e. %s" % (A_, X2))], "-. %s" % AN), e], "-. %s" % st))
        self.memo[key] = r
        return r


def gen_kadmq():
    p = P("kadmq", "The mutual block Q1 , Q2 (formers 16 and 17, constructors 18, 19 and 20, recursors 21 and 22) passes the admissibility clause ` ADMM ` of ` df-kenve ` at the prelude.")
    ev = AdM(p)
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


def gen_kenveq():
    p = P("kenveq", "The prelude extended by the mutual block Q1 , Q2 (formers 16 and 17, constructors 18, 19 and 20, recursors 21 and 22) is an environment of ` KEnvE ` .")
    ev = AdM(p)
    m = dict(SUBST, M="(/)")
    KADDM_H = ("E e. KEnvE", k52c.ADMM_t, ("L e. _om", "M e. _om"))
    H = kasm.tinst(KADDM_H, m)
    EXT = kasm.tsub(k52c.EXTM, m)
    pre = p.st("kenvbpre", [], "KPrl e. KEnvB")
    ec = p.st("sselii", [p.st("kenvbc", [], "KEnvB C_ KEnvC"), pre], "KPrl e. KEnvC")
    ed = p.st("sselii", [p.st("kenvcd", [], "KEnvC C_ KEnvD"), ec], "KPrl e. KEnvD")
    ee = p.st("sselii", [p.st("kenvde", [], "KEnvD C_ KEnvE"), ed], "KPrl e. KEnvE")
    adm = p.st("kadmq", [], tstr(ADMT))
    lm = p.st("pm3.2i", [ev.nn(0), ev.nn(0)], "( (/) e. _om /\\ (/) e. _om )")
    h = p.st("3pm3.2i", [ee, adm, lm], tstr(H))
    k = p.st("kenveadd", [], "( %s -> %s e. KEnvE )" % (tstr(H), EXT))
    p.st("ax-mp", [h, k], "%s e. KEnvE" % EXT)
    p.done()
    p = P("kconsq", "Consistency of the prelude extended by the mutual block Q1 , Q2 : no closed term has type ` forall A : Prop , A ` .")
    a = p.st("kenveq", [], "%s e. KEnvE" % EXT)
    b = p.st("kenvecons", [], "( %s e. KEnvE -> -. %s e. ( KDer ` %s ) )" % (EXT, FJ, EXT))
    p.st("ax-mp", [a, b], "-. %s e. ( KDer ` %s )" % (FJ, EXT))
    p.done()


def dry():
    p = P("kscratch", "scratch")
    ev = AdM(p)
    for i, l in enumerate(kasm.leaves(ADMT)):
        try:
            ev.prove(l)
            print(i, "OK")
        except (ValueError, AssertionError, KeyError, TypeError) as e:
            print(i, "FAIL", type(e).__name__, str(e)[:300])


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--dry":
        dry()
    else:
        out = sys.argv[1] if len(sys.argv) > 1 else "k53.msrc"
        gen_kadmq()
        gen_kenveq()
        open(out, "w").write("\n".join(kh.L) + "\n")
