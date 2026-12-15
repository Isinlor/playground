#!/usr/bin/env python3
"""Smoke test of the recording structure step (k102b): Lean's Array at the
environment of k91f (the prelude with Lean's List, its block recorded among
the Step 4b blocks), its block recorded among the Step 4a blocks.

` kadmarr ` proves the admissibility clause ` ADMS ` of a structure (k58)
for the encoding of

    structure Array (a : Type u) where
      mk ::
      toList : List a

at k91f's environment (written out as in k101d), with names 20 (Array), 21
(Array.mk), 22 (Array.rec) and the projection name 23 (Array.toList).  The
field's type is the first one of the smoke tests that applies a declared
inductive type (List, 16) to a parameter; its universe bound comes from
List's typing in a nonempty context ( ` kdrconstdf ` ).  ` kenvharr ` : the
extension (the inductive type, the projection, the eta and reduction
entries), with Array's block as the record of Step 4a blocks and List's
block as the record of Step 4b blocks, is in ` KEnvH ` ( ` kenvhaddsr ` ,
k102a); ` kconsarr ` : no closed term has type ` forall A : Prop , A `
there.  The declaration is Lean 4.36.0's export of Array (INDS.ndjson.xz,
read by k26a's ` decl ` and encoded by ksmoke's ` enc_decl ` ) with k38's
two changes of notation.  The evaluator is k101d's (List's constants typed
in any context).  Writes k102b.msrc."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

import kh
from kh import P
from kpre import NUM, term_end
import ksmoke as S
import kasm
from kasm import tinst, tsub
from kind import tstr
import gen4d
import k26a
import k58
import k89a
import k91d
import k91f
import k101d
from k44m import grp
from k6b import FJ
del kh.L[:]

EXPORT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "INDS.ndjson.xz")
I_A, I_MK, R_A, I_TOL = 20, 21, 22, 23
SIG = {"Array": I_A, "Array.mk": I_MK, "Array.rec": R_A, "List": k91f.I_L}
ZLIST = k89a.ZLIST
SU1 = k89a.SU1
A_A = "<. 5o , <. %s , %s >. >." % (SU1, SU1)
HEAD_L = "<. 2o , <. %s , %s >. >." % (NUM(k91f.I_L), ZLIST)
HEAD_A = "<. 2o , <. %s , %s >. >." % (NUM(I_A), ZLIST)
C_MK = "<. 5o , <. %s , <. 5o , <. <. 3o , <. %s , <. (/) , (/) >. >. >. , <. 3o , <. %s , <. (/) , 1o >. >. >. >. >. >. >." % (SU1, HEAD_L, HEAD_A)
CS_A = "( y e. 1o |-> if ( y = (/) , <. %s , <. %s , 1o >. >. , (/) ) )" % (NUM(I_MK), C_MK)
DC_A = "<. <. %s , %s >. , <. <. 1o , (/) >. , <. 1o , %s >. >. >." % (NUM(I_A), A_A, CS_A)
NMAP = "( y e. 1o |-> %s )" % NUM(I_TOL)
E1, REC_L = k101d.E1, k101d.REC_L
SUBST = {"D": DC_A, "E": E1, "R": NUM(R_A), "L": "1o", "M": "2o", "N": NMAP}
ADMT = tinst(k58.ADMS_t, SUBST)
KBLK = k89a.KBLK
REC_A = "( (/) u. { %s } )" % DC_A
PK = "( 1st ` KPrl )"
ZI = "( i e. _om |-> <. 4o , i >. )"


def check_export():
    """DC_A is the export's Array up to the two changes of notation"""
    ex = gen4d.load(EXPORT)
    D, sig, order, nlev, ty, rhs, rname = k26a.decl(ex, "Array")
    assert order == ["Array", "Array.mk", "Array.rec", "List"], order
    DC0 = S.enc_decl(D, SIG)
    LU = "( i e. _om |-> if ( i = (/) , <. 4o , (/) >. , <. (/) , (/) >. ) )"
    assert DC0.count(LU) == 2, DC0
    d = DC0.replace(LU, ZLIST).replace("( x e. 1o |-> if ( x = (/) ,", "( y e. 1o |-> if ( y = (/) ,")
    assert d == DC_A, (DC0, DC_A)


class EnvMixin:
    """judgments at an environment whose new entries are written out as unions of explicit sets : constants found in any
    entry ( ent_mem , der_const_g ) , and judgments at an environment with a bound i computed without it ( to_n )"""

    def to_n(self, EE):
        """for an environment with a bound i ( the evaluator writes the prelude's entries , whose level lists bind i , and
        List's level lists ZLIST as ( i e. _om |-> <. 4o , i >. ) ) : ( EEn , steps ) , EEn without a bound i and steps
        [ ( Ax , Av , label of Ax = Av ) ] turning EEn into EE ; else None ( as k91f's EE0 for EEX : the variable lemmas are
        instantiated at setvars , vtocl )"""
        if "i" not in EE.split():
            return None
        key = ("toN", EE)
        if key in self.memo:
            return self.memo[key]
        PV, lp = self.value(PK)
        EEn = EE.replace(PV, PK).replace(ZI, ZLIST)
        assert "i" not in EEn.split() and EEn.replace(ZLIST, ZI).replace(PK, PV) == EE, EE[:300]
        lz = self.st("cbvmptv", [self.st("!cong", [], "( z = i -> <. 4o , z >. = <. 4o , i >. )")], "%s = %s" % (ZLIST, ZI))
        r = (EEn, [(ZLIST, ZI, lz), (PK, PV, lp)])
        self.memo[key] = r
        return r

    def from_n(self, lab, st0, steps):
        for Ax, Av, l in steps:
            lab, st0 = self.conv(lab, st0, Ax, Av, l)
        return lab, st0

    def type_of(self, G, X, EE):
        """at an environment with a bound i : the judgment at EEn ( to_n ) , converted"""
        r = self.to_n(EE)
        if r is None:
            return super().type_of(G, X, EE)
        key = ("typeofN", G, X, EE)
        if key not in self.memo:
            EEn, steps = r
            lab0, T = self.type_of(G, X, EEn)
            J = lambda e: "<. 1o , <. %s , <. %s , <. %s , %s >. >. >. >. e. ( KDer ` %s )" % (G, X, X, T, e)
            lab, st = self.from_n(lab0, J(EEn), steps)
            assert st == J(EE), X[:200]
            self.memo[key] = (lab, T)
        return self.memo[key]

    def der_var(self, G, X, T, EE, st):
        """at an environment with a bound i : at EEn ( to_n ) , converted"""
        r = self.to_n(EE)
        if r is None:
            return super().der_var(G, X, T, EE, st)
        EEn, steps = r
        st0 = st.replace(EE, EEn)
        lab, st1 = self.from_n(super().der_var(G, X, T, EEn, st0), st0, steps)
        assert st1 == st, st[:200]
        return lab

    def der_const_g(self, G, X, EE):
        """k91f's der_const_g ( a constant's typing in any context , kdrconstdf ) with the entry's membership from ent_mem , so
        for any entry of EE , not only its last"""
        c, U = S.parts(X)[1]
        P1, Q, ENT, kk, t, e3 = self.ent_mem(EE, c)
        KI = "( ( KInsL ` %s ) ` %s )" % (t, U)
        V, lv = self.kinsl(t, U)
        OMMO, D1_ = S.OMMO, "( _om ^m _om )"
        BODY = "( ( KEv ` ( %s ` o ) ) ` q ) = ( ( KEv ` ( %s ` o ) ) ` q )" % (U, U)
        ALLEV = "A. o e. _om A. q e. %s %s" % (D1_, BODY)
        al = self.st("rgen2", [self.st("a1i", [self.st("eqid", [], BODY)], "( ( o e. _om /\\ q e. %s ) -> %s )" % (D1_, BODY))], ALLEV)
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

    def mem_in(self, c, X):
        """( ENT , label of ENT e. X ) for the entry of constant c in X , a union tree whose leaves are explicit sets of one
        to three entries ( snid , prid1 , prid2 , tpid1-3 , elun1 , elun2 ) ; None if X has no such entry"""
        tk = X.split()
        if tk[0] == "{" and term_end(tk, 0) == len(tk) and "|" not in tk:
            els = [" ".join(e) for e in S.split0(tk[1:-1], ",")]
            hits = [i for i, e in enumerate(els) if S.pair(e) is not None and S.numv(S.pair(e)[0]) == S.numv(c)]
            if not hits:
                return None
            assert len(hits) == 1 and len(els) <= 3, (c, X[:200])
            i = hits[0]
            ENT = els[i]
            rule = {1: ["snid"], 2: ["prid1", "prid2"], 3: ["tpid1", "tpid2", "tpid3"]}[len(els)][i]
            return ENT, self.st(rule, [self.isset(ENT)], "%s e. %s" % (ENT, X))
        if tk[0] == "(" and term_end(tk, 0) == len(tk):
            kU = self.top_index(tk[1:-1], "u.")
            if kU is None:
                return None
            A_, B_ = " ".join(tk[1:kU + 1]), " ".join(tk[kU + 2:-1])
            for rule, Y in (("elun1", A_), ("elun2", B_)):
                r = self.mem_in(c, Y)
                if r is not None:
                    ENT, l = r
                    im = self.st(rule, [], "( %s e. %s -> %s e. ( %s u. %s ) )" % (ENT, Y, ENT, A_, B_))
                    return ENT, self.st("ax-mp", [l, im], "%s e. %s" % (ENT, X))
        return None

    def ent_mem(self, EE, c):
        """at an environment whose new entries are written out as unions of explicit sets ( k91f's environment E1 and its
        forms , k102c's ) : ( P1 , Q , ENT , k , t , label of ENT e. ( 1st ` EE ) ) for the entry of constant c , else the
        base class's"""
        key = ("entmemA", EE, c)
        if key in self.memo:
            return self.memo[key]
        pr = S.pair(EE)
        r = None if pr is None else self.mem_in(c, pr[0])
        if r is None:
            return super().ent_mem(EE, c)
        P1, Q = pr
        ENT, e2 = r
        o1 = self.st("op1st", [self.isset(P1), self.isset(Q)], "( 1st ` %s ) = %s" % (EE, P1))
        e3 = self.st("eleqtrri", [e2, o1], "%s e. ( 1st ` %s )" % (ENT, EE))
        kk, t = S.pair(S.pair(ENT)[1])
        res = (P1, Q, ENT, kk, t, e3)
        self.memo[key] = res
        return res


def dry(only):
    p = P("kscratch", "scratch")
    ev = AdA(p)
    for i, l in enumerate(kasm.leaves(ADMT)):
        if only and i not in only:
            continue
        try:
            ev.prove(l)
            print(i, "OK", flush=True)
        except (ValueError, AssertionError, KeyError, TypeError, IndexError) as e:
            print(i, "FAIL", type(e).__name__, str(e)[:300], flush=True)
            print("   LEAF", l[:3000], flush=True)


def gen_kadmarr():
    p = P("kadmarr", "Lean's structure Array (names 20, 21 and its recursor 22, projection name 23) passes the admissibility clause of a structure at the environment of List.")
    ev = AdA(p)
    labs = {}
    for leaf in kasm.leaves(ADMT):
        labs[leaf] = ev.prove(leaf)
    k89a.build_tree(p, ADMT, labs)
    p.done()


class AdA(EnvMixin, k101d.AdN2):
    """k101d's evaluator ( List's constants typed in any context at k91f's environment written out ) , without its
    auxiliary block : the class variable D does not occur here"""

    def __init__(self, p):
        k101d.AdN2.__init__(self, p, None)

    def _isset(self, s):
        assert s != "D", s
        return k101d.AdN2._isset(self, s)


def blk_mem1(ev, p, DC, CS, ent0):
    """DC e. KBLK for a declaration DC = <. <. J , A >. , <. <. P , Q >. , <. G , CS >. >. >. with one constructor
    ent0 = ( name , type , fields ) ( k89a's blk_mem for two )"""
    XC = k89a.XC
    J, A_ = S.pair(S.pair(DC)[0])
    PQ, GCS = S.pair(S.pair(DC)[1])
    Pv, Qv = S.pair(PQ)
    Gv, CS2 = S.pair(GCS)
    assert CS2 == CS

    def kex(C):
        Cv, lC = ev.norm(C)
        k = ev.kex(Cv)
        return k if lC is None else p.st("eqeltri", [lC, k], "%s e. KEx" % C)
    nm, C0, f0 = ent0
    a = p.st("opelxpii", [kex(C0), ev.nn(f0)], "<. %s , %s >. e. ( KEx X. _om )" % (C0, NUM(f0)))
    E0 = "<. %s , <. %s , %s >. >." % (NUM(nm), C0, NUM(f0))
    en = p.st("opelxpii", [ev.nn(nm), a], "%s e. %s" % (E0, XC))
    IF = lambda y: "if ( %s = (/) , %s , (/) )" % (y, E0)
    assert CS == "( y e. 1o |-> %s )" % IF("y")
    t0 = p.st("iftrue", [], "( y = (/) -> %s = %s )" % (IF("y"), E0))
    c0 = p.st("eqeltrd", [t0, p.st("a1i", [en], "( y = (/) -> %s e. %s )" % (E0, XC))], "( y = (/) -> %s e. %s )" % (IF("y"), XC))
    ic = p.st("sylbi", [p.st("el1o", [], "( y e. 1o <-> y = (/) )"), c0], "( y e. 1o -> %s e. %s )" % (IF("y"), XC))
    fm = p.st("fmpti", [p.st("eqid", [], "%s = %s" % (CS, CS)), ic], "%s : 1o --> %s" % (CS, XC))
    fx = p.st("ax-mp", [fm, p.st("fssxp", [], "( %s : 1o --> %s -> %s C_ ( 1o X. %s ) )" % (CS, XC, CS, XC))], "%s C_ ( 1o X. %s )" % (CS, XC))
    o1 = p.st("mp2an", [p.st("ordom", [], "Ord _om"), p.st("1onn", [], "1o e. _om"), p.st("ordelss", [], "( ( Ord _om /\\ 1o e. _om ) -> 1o C_ _om )")], "1o C_ _om")
    xs = p.st("ax-mp", [o1, p.st("xpss1", [], "( 1o C_ _om -> ( 1o X. %s ) C_ ( _om X. %s ) )" % (XC, XC))], "( 1o X. %s ) C_ ( _om X. %s )" % (XC, XC))
    ss = p.st("sstri", [fx, xs], "%s C_ ( _om X. %s )" % (CS, XC))
    PW = "~P ( _om X. %s )" % XC
    pw = p.st("mpbir", [ss, p.st("ax-mp", [ev.isset(CS), p.st("elpwg", [], "( %s e. _V -> ( %s e. %s <-> %s C_ ( _om X. %s ) ) )" % (CS, CS, PW, CS, XC))],
                                 "( %s e. %s <-> %s C_ ( _om X. %s ) )" % (CS, PW, CS, XC))], "%s e. %s" % (CS, PW))
    gc = p.st("opelxpii", [ev.nn(S.numv(Gv)), pw], "%s e. ( _om X. %s )" % (GCS, PW))
    pq = p.st("opelxpii", [ev.nn(S.numv(Pv)), ev.nn(S.numv(Qv))], "%s e. ( _om X. _om )" % PQ)
    r2 = p.st("opelxpii", [pq, gc], "%s e. ( ( _om X. _om ) X. ( _om X. %s ) )" % (S.pair(DC)[1], PW))
    r1 = p.st("opelxpii", [ev.nn(S.numv(J)), kex(A_)], "%s e. ( _om X. KEx )" % S.pair(DC)[0])
    return p.st("opelxpii", [r1, r2], "%s e. %s" % (DC, KBLK))


SR = k91d.SD["sr"]
INV = dict((v, k) for k, v in k91d.VM.items())
ANT_C = tinst(SR.ant_t, INV)
assert ANT_C == (k58.ADMS_t, "D e. %s" % KBLK)
PRE_C = ["%s e. %s" % (INV[v], d if d else "_V") for v, d in SR.pre]
assert PRE_C == ["D e. _V", "R e. _V", "N e. _V", "L e. _om", "M e. _om"], PRE_C
ADD_H = (grp([k91d.PT] + PRE_C), ANT_C)
ADD_C = tinst(SR.concl_fn("KEnvH"), INV)


def gen_kenvharr():
    p = P("kenvharr", "The environment of List extended by Lean's structure Array (type former 20, constructor 21, recursor 22, projection 23), with its eta and projection reduction entries, with Array's block as the record of Step 4a blocks and List's block as the record of Step 4b blocks, is an environment of ` KEnvH ` .")
    ev = AdA(p)
    m = dict(SUBST, B="(/)", Q=REC_L)
    g0 = p.st("kenvhlist", [], k91f.TRI(k101d.EXT_L, "(/)", REC_L))
    eq1 = p.st("opeq1i", [k101d.ext_eq(p, ev)], "<. %s , (/) >. = <. %s , (/) >." % (k101d.EXT_L, E1))
    eq2 = p.st("opeq1i", [eq1], "<. <. %s , (/) >. , %s >. = <. <. %s , (/) >. , %s >." % (k101d.EXT_L, REC_L, E1, REC_L))
    g1 = p.st("eqeltrri", [eq2, g0], k91f.TRI(E1, "(/)", REC_L))
    H = tinst(ADD_H, m)
    labs = {tsub(k91d.PT, m): g1, "%s e. _V" % DC_A: ev.isset(DC_A), "%s e. _V" % NUM(R_A): ev.isset(NUM(R_A)), "%s e. _V" % NMAP: ev.isset(NMAP),
            "1o e. _om": ev.nn(1), "2o e. _om": ev.nn(2)}
    h1 = k89a.build_tree(p, H[0], labs)
    adm = p.st("kadmarr", [], tstr(ADMT))
    blk = blk_mem1(ev, p, DC_A, CS_A, (I_MK, C_MK, 1))
    h2 = p.st("pm3.2i", [adm, blk], tstr(H[1]))
    h = p.st("pm3.2i", [h1, h2], tstr(H))
    C = tsub(ADD_C, m)
    p.st("ax-mp", [h, p.st("kenvhaddsr", [], "( %s -> %s )" % (tstr(H), C))], C)
    p.done()
    EA = tsub(k58.EXTS, m)
    assert C == k91f.TRI(EA, "( (/) u. { %s } )" % DC_A, REC_L), C[:300]
    p = P("kconsarr", "Consistency of the environment of List extended by Lean's structure Array with its projection and entries: no closed term has type ` forall A : Prop , A ` .")
    a = p.st("kenvharr", [], C)
    b = p.st("kenvhcons", [], "( %s -> -. %s e. ( KDer ` %s ) )" % (C, FJ, EA))
    p.st("ax-mp", [a, b], "-. %s e. ( KDer ` %s )" % (FJ, EA))
    p.done()


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--dry":
        dry(set(int(x) for x in sys.argv[2:]))
    else:
        check_export()
        gen_kadmarr()
        gen_kenvharr()
        open(sys.argv[1] if len(sys.argv) > 1 else "k102b.msrc", "w").write("\n".join(kh.L) + "\n")
