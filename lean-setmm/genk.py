#!/usr/bin/env python3
"""Generator for the Lean4Lean layer (k*.msrc): recursion on rank over
syntax with finite-ordinal tags.  For each recursive definition it writes
the definition and, for each constructor, the function-level equation
  ( F ` <. T , D >. ) = ( s e. DOM |-> BRANCH )
and its pointwise form.  Hand-written parts are spliced in from k*h.msrc."""

TAGS = ["(/)", "1o", "2o", "3o", "4o", "5o"]
TAGON = {"(/)": "0elon", "1o": "1on", "2o": "2on", "3o": "3on", "4o": "4on", "5o": "5on"}
TAGDF = {"1o": "df-1o", "2o": "df-2o", "3o": "df-3o", "4o": "df-4o", "5o": "df-5o"}


def tag_helpers():
    """kutagKJ : |- Tk =/= Tj for j < k."""
    L = ["$( Distinctness of the ordinal tags. $)", ""]
    for k in range(1, len(TAGS)):
        for j in range(k):
            tk, tj = TAGS[k], TAGS[j]
            L += ["@thm kutag%d%d" % (k, j), "@desc Distinct syntax tags.",
                  ]
            # Tj e. Tk by a chain of sucid
            steps = []
            # m_i : |- T_i e. T_{i+1}
            for i in range(j, k):
                ti, tn = TAGS[i], TAGS[i + 1]
                steps.append("m%dv0 %s :: |- %s e. On" % (i, TAGON[ti], ti))
                steps.append("m%dv elexi m%dv0 :: |- %s e. _V" % (i, i, ti))
                steps.append("m%da sucid m%dv :: |- %s e. suc %s" % (i, i, ti, ti))
                steps.append("m%db %s :: |- %s = suc %s" % (i, TAGDF[tn], tn, ti))
                steps.append("m%d eleqtrri m%da m%db :: |- %s e. %s" % (i, i, i, ti, tn))
            cur = "m%d" % j
            for i in range(j + 1, k):
                # cur : Tj e. Ti ; m_i : Ti e. T_{i+1} ; Ord T_{i+1}
                tn = TAGS[i + 1]
                steps.append("o%da %s :: |- %s e. On" % (i, TAGON[tn], tn))
                steps.append("o%db onordi o%da :: |- Ord %s" % (i, i, tn))
                steps.append("o%dc ordtr1 :: |- ( Ord %s -> ( ( %s e. %s /\\ %s e. %s ) -> %s e. %s ) )"
                             % (i, tn, tj, TAGS[i], TAGS[i], tn, tj, tn))
                steps.append("o%dd ax-mp o%db o%dc :: |- ( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )"
                             % (i, i, i, tj, TAGS[i], TAGS[i], tn, tj, tn))
                steps.append("o%d mp2an %s m%d o%dd :: |- %s e. %s" % (i, cur, i, i, tj, tn))
                cur = "o%d" % i
            steps.append("z1a elneq :: |- ( %s e. %s -> %s =/= %s )" % (tj, tk, tj, tk))
            steps.append("z1 ax-mp %s z1a :: |- %s =/= %s" % (cur, tj, tk))
            steps.append("z2 necomi z1 :: |- %s =/= %s" % (tk, tj))
            L += steps + ["@end", ""]
    return L


def pred_helpers():
    return r"""
@thm kpred1
@desc The argument of a unary node lies below the node in the rank order.
@hyp kpred1.1 |- K e. _V
@hyp kpred1.2 |- A e. _V
1 lrkop2 kpred1.1 kpred1.2 :: |- ( rank ` A ) e. ( rank ` <. K , A >. )
2 opex :: |- <. K , A >. e. _V
3a brlrk :: |- ( ( A e. _V /\ <. K , A >. e. _V ) -> ( A LRk <. K , A >. <-> ( rank ` A ) e. ( rank ` <. K , A >. ) ) )
3 mp2an kpred1.2 2 3a :: |- ( A LRk <. K , A >. <-> ( rank ` A ) e. ( rank ` <. K , A >. ) )
4 mpbir 1 3 :: |- A LRk <. K , A >.
5 elpredg :: |- ( ( <. K , A >. e. _V /\ A e. _V ) -> ( A e. Pred ( LRk , _V , <. K , A >. ) <-> A LRk <. K , A >. ) )
6 mp2an 2 kpred1.2 5 :: |- ( A e. Pred ( LRk , _V , <. K , A >. ) <-> A LRk <. K , A >. )
7 mpbir 4 6 :: |- A e. Pred ( LRk , _V , <. K , A >. )
@end

@set KAB <. K , <. A , B >. >.
@thm kpred2
@desc The arguments of a binary node lie below the node in the rank order.
@hyp kpred2.1 |- K e. _V
@hyp kpred2.2 |- A e. _V
@hyp kpred2.3 |- B e. _V
1 opex :: |- <. A , B >. e. _V
2 lrkop1 kpred2.2 kpred2.3 :: |- ( rank ` A ) e. ( rank ` <. A , B >. )
3 lrkop2 kpred2.2 kpred2.3 :: |- ( rank ` B ) e. ( rank ` <. A , B >. )
4 lrkop2 kpred2.1 1 :: |- ( rank ` <. A , B >. ) e. ( rank ` $KAB$ )
5a rankon :: |- ( rank ` $KAB$ ) e. On
5b onordi 5a :: |- Ord ( rank ` $KAB$ )
5c ordtr1 :: |- ( Ord ( rank ` $KAB$ ) -> ( ( ( rank ` A ) e. ( rank ` <. A , B >. ) /\ ( rank ` <. A , B >. ) e. ( rank ` $KAB$ ) ) -> ( rank ` A ) e. ( rank ` $KAB$ ) ) )
5d ax-mp 5b 5c :: |- ( ( ( rank ` A ) e. ( rank ` <. A , B >. ) /\ ( rank ` <. A , B >. ) e. ( rank ` $KAB$ ) ) -> ( rank ` A ) e. ( rank ` $KAB$ ) )
5 mp2an 2 4 5d :: |- ( rank ` A ) e. ( rank ` $KAB$ )
6c ordtr1 :: |- ( Ord ( rank ` $KAB$ ) -> ( ( ( rank ` B ) e. ( rank ` <. A , B >. ) /\ ( rank ` <. A , B >. ) e. ( rank ` $KAB$ ) ) -> ( rank ` B ) e. ( rank ` $KAB$ ) ) )
6d ax-mp 5b 6c :: |- ( ( ( rank ` B ) e. ( rank ` <. A , B >. ) /\ ( rank ` <. A , B >. ) e. ( rank ` $KAB$ ) ) -> ( rank ` B ) e. ( rank ` $KAB$ ) )
6 mp2an 3 4 6d :: |- ( rank ` B ) e. ( rank ` $KAB$ )
7 opex :: |- $KAB$ e. _V
8a brlrk :: |- ( ( A e. _V /\ $KAB$ e. _V ) -> ( A LRk $KAB$ <-> ( rank ` A ) e. ( rank ` $KAB$ ) ) )
8b mp2an kpred2.2 7 8a :: |- ( A LRk $KAB$ <-> ( rank ` A ) e. ( rank ` $KAB$ ) )
8c mpbir 5 8b :: |- A LRk $KAB$
8d elpredg :: |- ( ( $KAB$ e. _V /\ A e. _V ) -> ( A e. Pred ( LRk , _V , $KAB$ ) <-> A LRk $KAB$ ) )
8e mp2an 7 kpred2.2 8d :: |- ( A e. Pred ( LRk , _V , $KAB$ ) <-> A LRk $KAB$ )
8 mpbir 8c 8e :: |- A e. Pred ( LRk , _V , $KAB$ )
9a brlrk :: |- ( ( B e. _V /\ $KAB$ e. _V ) -> ( B LRk $KAB$ <-> ( rank ` B ) e. ( rank ` $KAB$ ) ) )
9b mp2an kpred2.3 7 9a :: |- ( B LRk $KAB$ <-> ( rank ` B ) e. ( rank ` $KAB$ ) )
9c mpbir 6 9b :: |- B LRk $KAB$
9d elpredg :: |- ( ( $KAB$ e. _V /\ B e. _V ) -> ( B e. Pred ( LRk , _V , $KAB$ ) <-> B LRk $KAB$ ) )
9e mp2an 7 kpred2.3 9d :: |- ( B e. Pred ( LRk , _V , $KAB$ ) <-> B LRk $KAB$ )
9 mpbir 9c 9e :: |- B e. Pred ( LRk , _V , $KAB$ )
10 pm3.2i 8 9 :: |- ( A e. Pred ( LRk , _V , $KAB$ ) /\ B e. Pred ( LRk , _V , $KAB$ ) )
@end
""".strip("\n").split("\n") + [""]


class Rec:
    """A recursive definition F = frecs ( LRk , _V , ( x e. _V , h e. _V |-> ( v e. DOM |-> BODY ) ) ).
    branches: list of (tag index, arity, branch template, label suffix, existence steps).
    The last branch is the default (else) branch.  Templates use @C1 @C2
    (components) and @H1 @H2 (h applied to them); the parameter variable is v."""

    def __init__(self, const, lab, cname, v, dom, domex, branches, desc, dvars, pt="S", pair=None, triple=None):
        self.const, self.lab, self.cname, self.v, self.dom = const, lab, cname, v, dom
        self.pt = pt
        self.pair = pair
        self.triple = triple
        self.domex = domex
        self.branches = branches
        self.desc = desc
        self.dvars = dvars

    def comps_x(self, arity):
        if arity == 0:
            return {}
        if arity == 1:
            return {"@C1": "( 2nd ` x )"}
        return {"@C1": "( 1st ` ( 2nd ` x ) )", "@C2": "( 2nd ` ( 2nd ` x ) )"}

    @staticmethod
    def fill(t, comps, hname):
        out = t
        for key in ("@H1", "@H2"):
            c = comps.get(key.replace("H", "C"))
            if c is not None:
                out = out.replace(key, "( %s ` %s )" % (hname, c))
        for key in ("@C1", "@C2"):
            if key in comps:
                out = out.replace(key, comps[key])
        return out

    def body(self, xterm_comps=None):
        """the if-chain with x and h"""
        parts = []
        for (ti, ar, tpl, suf, ex) in self.branches:
            parts.append((ti, self.fill(tpl, self.comps_x(ar), "h")))
        s = parts[-1][1]
        for (ti, b) in reversed(parts[:-1]):
            s = "if ( ( 1st ` x ) = %s , %s , %s )" % (TAGS[ti], b, s)
        return s

    def G(self):
        return "( x e. _V , h e. _V |-> ( %s e. %s |-> %s ) )" % (self.v, self.dom, self.body())

    def definition(self):
        return ["$c %s $." % self.const,
                "$( Extend class notation with %s. $)" % self.desc,
                "%s $a class %s $." % (self.cname, self.const),
                "${",
                "  $d %s $." % self.dvars,
                "  $( Define %s by recursion on rank. $)" % self.desc,
                "  df-%s $a |- %s = frecs ( LRk , _V , %s ) $." % (self.lab, self.const, self.G()),
                "$}", ""]

    def equations(self):
        out = []
        F = self.const
        G = self.G()
        nb = len(self.branches)
        for bi, (ti, ar, tpl, suf, ex) in enumerate(self.branches):
            T = TAGS[ti]
            if ar == 0:
                X = "<. %s , (/) >." % T
                D = "(/)"
                hyps = []
                comps_val = {}
            elif ar == 1:
                X = "<. %s , A >." % T
                D = "A"
                hyps = ["A"]
                comps_val = {"@C1": "A"}
            else:
                X = "<. %s , <. A , B >. >." % T
                D = "<. A , B >."
                hyps = ["A", "B"]
                comps_val = {"@C1": "A", "@C2": "B"}
            name = self.lab + suf
            HR = "( %s |` Pred ( LRk , _V , %s ) )" % (F, X)
            v = self.v
            L = ["@thm " + name, "@desc Recursion equation of %s." % self.desc]
            hl = {}
            for k, hh in enumerate(hyps):
                L.append("@hyp %s.%d |- %s e. _V" % (name, k + 1, hh))
                hl[hh] = "%s.%d" % (name, k + 1)
            # x-level substituted body pieces
            bodyx = self.body()
            def subst_x(s, xt):
                # replace the bound x by xt token-wise
                return " ".join(xt if t == "x" else t for t in s.split())
            def subst_h(s, ht):
                return " ".join(ht if t == "h" else t for t in s.split())
            VALX = "( %s e. %s |-> %s )" % (v, self.dom, subst_x(bodyx, X))
            VAL0 = "( %s e. %s |-> %s )" % (v, self.dom, subst_h(subst_x(bodyx, X), HR))
            L += ["f1 df-%s :: |- %s = frecs ( LRk , _V , %s )" % (self.lab, F, G),
                  "f2 frr2 f1 :: |- ( ( ( LRk Fr _V /\\ LRk Se _V ) /\\ %s e. _V ) -> ( %s ` %s ) = ( %s %s %s ) )" % (X, F, X, X, G, HR),
                  "f3 lrkfr :: |- LRk Fr _V",
                  "f4 lrkse :: |- LRk Se _V",
                  "f5 pm3.2i f3 f4 :: |- ( LRk Fr _V /\\ LRk Se _V )",
                  "f6 opex :: |- %s e. _V" % X,
                  "f7 mp2an f5 f6 f2 :: |- ( %s ` %s ) = ( %s %s %s )" % (F, X, X, G, HR),
                  "h1 frr1 f1 :: |- ( ( LRk Fr _V /\\ LRk Se _V ) -> %s Fn _V )" % F,
                  "h2 ax-mp f5 h1 :: |- %s Fn _V" % F,
                  "h3 fnfun :: |- ( %s Fn _V -> Fun %s )" % (F, F),
                  "h4 ax-mp h2 h3 :: |- Fun %s" % F,
                  "h5 setlikespec :: |- ( ( %s e. _V /\\ LRk Se _V ) -> Pred ( LRk , _V , %s ) e. _V )" % (X, X),
                  "h6 mp2an f6 f4 h5 :: |- Pred ( LRk , _V , %s ) e. _V" % X,
                  "h7 resfunexg :: |- ( ( Fun %s /\\ Pred ( LRk , _V , %s ) e. _V ) -> %s e. _V )" % (F, X, HR),
                  "h8 mp2an h4 h6 h7 :: |- %s e. _V" % HR,
                  "o1 !cong :: |- ( x = %s -> ( %s e. %s |-> %s ) = %s )" % (X, v, self.dom, subst_h(bodyx, "h"), VALX),
                  "o2 !cong :: |- ( h = %s -> %s = %s )" % (HR, VALX, VAL0),
                  "o3 eqid :: |- %s = %s" % (G, G),
                  "o4 ovmpog o1 o2 o3 :: |- ( ( %s e. _V /\\ %s e. _V /\\ %s e. _V ) -> ( %s %s %s ) = %s )" % (X, HR, VAL0, X, G, HR, VAL0)]
            L += self.domex("o5")
            L += ["o6 mptex o5 :: |- %s e. _V" % VAL0,
                  "o7 mp3an f6 h8 o6 o4 :: |- ( %s %s %s ) = %s" % (X, G, HR, VAL0),
                  "o8 eqtri f7 o7 :: |- ( %s ` %s ) = %s" % (F, X, VAL0)]
            # components
            if ar == 0:
                L += ["c1 0ex :: |- (/) e. _V"]
                dex = "c1"
            elif ar == 1:
                dex = hl["A"]
            else:
                L += ["c1 opex :: |- <. A , B >. e. _V"]
                dex = "c1"
            tex = "t0"
            L += ["t0a %s :: |- %s e. On" % (TAGON[T], T), "t0 elexi t0a :: |- %s e. _V" % T]
            L += ["p1 op1st t0 %s :: |- ( 1st ` %s ) = %s" % (dex, X, T),
                  "p2 op2nd t0 %s :: |- ( 2nd ` %s ) = %s" % (dex, X, D)]
            cur = subst_h(subst_x(bodyx, X), HR)
            def rep_tok(s, a, b):
                return s.replace(a, b)
            nxt = rep_tok(cur, "( 1st ` %s )" % X, T)
            L += ["p3 !cong :: |- ( ( 1st ` %s ) = %s -> %s = %s )" % (X, T, cur, nxt),
                  "p4 ax-mp p1 p3 :: |- %s = %s" % (cur, nxt)]
            cur = nxt
            nxt = rep_tok(cur, "( 2nd ` %s )" % X, D)
            L += ["p5 !cong :: |- ( ( 2nd ` %s ) = %s -> %s = %s )" % (X, D, cur, nxt),
                  "p6 ax-mp p2 p5 :: |- %s = %s" % (cur, nxt)]
            cur = nxt
            last = "p6"
            if ar == 2:
                L += ["q1 op1st %s %s :: |- ( 1st ` <. A , B >. ) = A" % (hl["A"], hl["B"]),
                      "q2 op2nd %s %s :: |- ( 2nd ` <. A , B >. ) = B" % (hl["A"], hl["B"])]
                nxt = rep_tok(cur, "( 1st ` <. A , B >. )", "A")
                L += ["q3 !cong :: |- ( ( 1st ` <. A , B >. ) = A -> %s = %s )" % (cur, nxt),
                      "q4 ax-mp q1 q3 :: |- %s = %s" % (cur, nxt)]
                cur = nxt
                nxt = rep_tok(cur, "( 2nd ` <. A , B >. )", "B")
                L += ["q6 !cong :: |- ( ( 2nd ` <. A , B >. ) = B -> %s = %s )" % (cur, nxt),
                      "q7 ax-mp q2 q6 :: |- %s = %s" % (cur, nxt)]
                cur = nxt
            # chain p4 p6 into one equation ORIG = cur
            ORIG = subst_h(subst_x(bodyx, X), HR)
            # build the if-chain reduction on cur (which has literal tag T)
            # cur = if ( T = T0 , b0 , if ( T = T1 , b1 , ... default ) )
            # compute the sequence of tails
            parts = []
            for (tj, arj, tplj, sufj, exj) in self.branches:
                parts.append(tj)
            steps = []
            tail = cur
            red = []
            for j in range(bi if bi < nb - 1 else nb - 1):
                tj = parts[j]
                # tail = if ( T = Tj , bj , REST )
                assert tail.startswith("if ( %s = %s , " % (T, TAGS[tj])), (tail[:60], T, TAGS[tj])
                rest = split_if_else(tail)
                L += ["r%da kutag%d%d :: |- %s =/= %s" % (j, ti, tj, T, TAGS[tj]),
                      "r%db ifnefalse :: |- ( %s =/= %s -> %s = %s )" % (j, T, TAGS[tj], tail, rest),
                      "r%d ax-mp r%da r%db :: |- %s = %s" % (j, j, j, tail, rest)]
                red.append(("r%d" % j, tail, rest))
                tail = rest
            if bi < nb - 1:
                thn = split_if_then(tail)
                L += ["s0a eqid :: |- %s = %s" % (T, T),
                      "s0b iftrue :: |- ( %s = %s -> %s = %s )" % (T, T, tail, thn),
                      "s0 ax-mp s0a s0b :: |- %s = %s" % (tail, thn)]
                red.append(("s0", tail, thn))
                tail = thn
            eqs = []  # (label, lhs, rhs)
            # p4: ORIG -> A1 ; p6: A1 -> A2 ; q4: A2 -> A3 ; q7: A3 -> A4
            A1 = rep_tok(ORIG, "( 1st ` %s )" % X, T)
            A2 = rep_tok(A1, "( 2nd ` %s )" % X, D)
            chain = [("p4", ORIG, A1), ("p6", A1, A2)]
            if ar == 2:
                A3 = rep_tok(A2, "( 1st ` <. A , B >. )", "A")
                A4 = rep_tok(A3, "( 2nd ` <. A , B >. )", "B")
                chain += [("q4", A2, A3), ("q7", A3, A4)]
            chain += red
            prev = chain[0][0]
            lhs = chain[0][1]
            for k, (lab, a, b) in enumerate(chain[1:]):
                L.append("e%d eqtri %s %s :: |- %s = %s" % (k, prev, lab, lhs, b))
                prev = "e%d" % k
            BR_HR = chain[-1][2]
            # mpteq2ia
            L += ["g1 a1i %s :: |- ( %s e. %s -> %s = %s )" % (prev, v, self.dom, ORIG, BR_HR),
                  "g2 mpteq2ia g1 :: |- %s = ( %s e. %s |-> %s )" % (VAL0, v, self.dom, BR_HR),
                  "g3 eqtri o8 g2 :: |- ( %s ` %s ) = ( %s e. %s |-> %s )" % (F, X, v, self.dom, BR_HR)]
            # replace HR ` comp by F ` comp
            cur = BR_HR
            last = "g3"
            comps = []
            if ar == 1:
                comps = [("A", "u1", ["u1 kpred1 t0 %s :: |- A e. Pred ( LRk , _V , %s )" % (hl["A"], X)])]
            elif ar == 2:
                comps = [("A", "u1", ["u0 kpred2 t0 %s %s :: |- ( A e. Pred ( LRk , _V , %s ) /\\ B e. Pred ( LRk , _V , %s ) )" % (hl["A"], hl["B"], X, X),
                                      "u1 simpli u0 :: |- A e. Pred ( LRk , _V , %s )" % X]),
                         ("B", "u2", ["u2 simpri u0 :: |- B e. Pred ( LRk , _V , %s )" % X])]
            emitted = set()
            for k, (cv, plab, plines) in enumerate(comps):
                a = "( %s ` %s )" % (HR, cv)
                b = "( %s ` %s )" % (F, cv)
                if a not in cur:
                    continue
                for pl in (comps[0][2] if cv == "B" and "u0" not in emitted else []) + plines:
                    lab0 = pl.split()[0]
                    if lab0 not in emitted:
                        L.append(pl)
                        emitted.add(lab0)
                nxt = cur.replace(a, b)
                L += ["v%da fvres :: |- ( %s e. Pred ( LRk , _V , %s ) -> %s = %s )" % (k, cv, X, a, b),
                      "v%db ax-mp %s v%da :: |- %s = %s" % (k, plab, k, a, b),
                      "v%dc !cong :: |- ( %s = %s -> ( %s e. %s |-> %s ) = ( %s e. %s |-> %s ) )" % (k, a, b, v, self.dom, cur, v, self.dom, nxt),
                      "v%dd ax-mp v%db v%dc :: |- ( %s e. %s |-> %s ) = ( %s e. %s |-> %s )" % (k, k, k, v, self.dom, cur, v, self.dom, nxt),
                      "v%d eqtri %s v%dd :: |- ( %s ` %s ) = ( %s e. %s |-> %s )" % (k, last, k, F, X, v, self.dom, nxt)]
                cur = nxt
                last = "v%d" % k
            L.append("@end")
            L.append("")
            out += L
            # pointwise corollary
            P = name + "v"
            Sv = self.pt
            br = cur
            brS = " ".join(Sv if t == v else t for t in br.split())
            L = ["@thm " + P, "@desc Recursion equation of %s, at a point." % self.desc]
            for k, hh in enumerate(hyps):
                L.append("@hyp %s.%d |- %s e. _V" % (P, k + 1, hh))
            L += ["1 %s %s :: |- ( %s ` %s ) = ( %s e. %s |-> %s )" % (name, " ".join("%s.%d" % (P, k + 1) for k in range(len(hyps))), F, X, v, self.dom, br),
                  "2 fveq1i 1 :: |- ( ( %s ` %s ) ` %s ) = ( ( %s e. %s |-> %s ) ` %s )" % (F, X, Sv, v, self.dom, br, Sv),
                  "3 !cong :: |- ( %s = %s -> %s = %s )" % (v, Sv, br, brS),
                  "4 eqid :: |- ( %s e. %s |-> %s ) = ( %s e. %s |-> %s )" % (v, self.dom, br, v, self.dom, br)]
            L += ex("5", brS)
            L += ["6 fvmptg 3 4 :: |- ( ( %s e. %s /\\ %s e. _V ) -> ( ( %s e. %s |-> %s ) ` %s ) = %s )" % (Sv, self.dom, brS, v, self.dom, br, Sv, brS),
                  "7 mpan2 5 6 :: |- ( %s e. %s -> ( ( %s e. %s |-> %s ) ` %s ) = %s )" % (Sv, self.dom, v, self.dom, br, Sv, brS),
                  "8 eqtrid 2 7 :: |- ( %s e. %s -> ( ( %s ` %s ) ` %s ) = %s )" % (Sv, self.dom, F, X, Sv, brS),
                  "@end", ""]
            out += L
            if self.pair:
                N, K, D1, D2 = self.pair
                NK = "<. %s , %s >." % (N, K)
                H = "( %s e. %s /\\ %s e. %s )" % (N, D1, K, D2)
                b1 = " ".join(NK if t == v else t for t in br.split())
                b2 = b1.replace("( 1st ` %s )" % NK, N)
                b3 = b2.replace("( 2nd ` %s )" % NK, K)
                Q = name + "p"
                L = ["@thm " + Q, "@desc Recursion equation of %s, at a pair." % self.desc]
                for k, hh in enumerate(hyps):
                    L.append("@hyp %s.%d |- %s e. _V" % (Q, k + 1, hh))
                L += ["1 opelxpi :: |- ( %s -> %s e. ( %s X. %s ) )" % (H, NK, D1, D2),
                      "2 %s %s :: |- ( %s e. %s -> ( ( %s ` %s ) ` %s ) = %s )" % (P, " ".join("%s.%d" % (Q, k + 1) for k in range(len(hyps))), NK, self.dom, F, X, NK, b1),
                      "3 syl 1 2 :: |- ( %s -> ( ( %s ` %s ) ` %s ) = %s )" % (H, F, X, NK, b1)]
                last = "3"
                if b2 != b1:
                    L += ["4 op1stg :: |- ( %s -> ( 1st ` %s ) = %s )" % (H, NK, N),
                          "5 !cong :: |- ( ( 1st ` %s ) = %s -> %s = %s )" % (NK, N, b1, b2),
                          "6 syl 4 5 :: |- ( %s -> %s = %s )" % (H, b1, b2),
                          "7 eqtrd %s 6 :: |- ( %s -> ( ( %s ` %s ) ` %s ) = %s )" % (last, H, F, X, NK, b2)]
                    last = "7"
                if b3 != b2:
                    L += ["8 op2ndg :: |- ( %s -> ( 2nd ` %s ) = %s )" % (H, NK, K),
                          "9 !cong :: |- ( ( 2nd ` %s ) = %s -> %s = %s )" % (NK, K, b2, b3),
                          "10 syl 8 9 :: |- ( %s -> %s = %s )" % (H, b2, b3),
                          "11 eqtrd %s 10 :: |- ( %s -> ( ( %s ` %s ) ` %s ) = %s )" % (last, H, F, X, NK, b3)]
                L += ["@end", ""]
                out += L
            if self.triple:
                S3, R3, T3, D1, D2, D3 = self.triple
                RT = "<. %s , %s >." % (R3, T3)
                SRT = "<. %s , %s >." % (S3, RT)
                H = "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (S3, D1, R3, D2, T3, D3)
                b1 = " ".join(SRT if t == v else t for t in br.split())
                b2 = b1.replace("( 1st ` %s )" % SRT, S3)
                b3 = b2.replace("( 2nd ` %s )" % SRT, RT)
                b4 = b3.replace("( 1st ` %s )" % RT, R3)
                b5 = b4.replace("( 2nd ` %s )" % RT, T3)
                Q = name + "t"
                L = ["@thm " + Q, "@desc Recursion equation of %s, at a valuation." % self.desc]
                for k, hh in enumerate(hyps):
                    L.append("@hyp %s.%d |- %s e. _V" % (Q, k + 1, hh))
                L += ["h1 simp1 :: |- ( %s -> %s e. %s )" % (H, S3, D1),
                      "h2 simp2 :: |- ( %s -> %s e. %s )" % (H, R3, D2),
                      "h3 simp3 :: |- ( %s -> %s e. %s )" % (H, T3, D3),
                      "h4 opelxpi :: |- ( ( %s e. %s /\\ %s e. %s ) -> %s e. ( %s X. %s ) )" % (R3, D2, T3, D3, RT, D2, D3),
                      "h5 syl2anc h2 h3 h4 :: |- ( %s -> %s e. ( %s X. %s ) )" % (H, RT, D2, D3),
                      "h6 opelxpi :: |- ( ( %s e. %s /\\ %s e. ( %s X. %s ) ) -> %s e. ( %s X. ( %s X. %s ) ) )" % (S3, D1, RT, D2, D3, SRT, D1, D2, D3),
                      "h7 syl2anc h1 h5 h6 :: |- ( %s -> %s e. %s )" % (H, SRT, self.dom),
                      "2 %s %s :: |- ( %s e. %s -> ( ( %s ` %s ) ` %s ) = %s )" % (P, " ".join("%s.%d" % (Q, k + 1) for k in range(len(hyps))), SRT, self.dom, F, X, SRT, b1),
                      "3 syl h7 2 :: |- ( %s -> ( ( %s ` %s ) ` %s ) = %s )" % (H, F, X, SRT, b1)]
                last = "3"
                steps = [(b1, b2, "op1stg", "h1", "h5", "( 1st ` %s ) = %s" % (SRT, S3), "%s e. %s" % (S3, D1), "%s e. ( %s X. %s )" % (RT, D2, D3)),
                         (b2, b3, "op2ndg", "h1", "h5", "( 2nd ` %s ) = %s" % (SRT, RT), "%s e. %s" % (S3, D1), "%s e. ( %s X. %s )" % (RT, D2, D3)),
                         (b3, b4, "op1stg", "h2", "h3", "( 1st ` %s ) = %s" % (RT, R3), "%s e. %s" % (R3, D2), "%s e. %s" % (T3, D3)),
                         (b4, b5, "op2ndg", "h2", "h3", "( 2nd ` %s ) = %s" % (RT, T3), "%s e. %s" % (R3, D2), "%s e. %s" % (T3, D3))]
                for n, (x0, x1, lem, ha, hb, eq, ma, mb) in enumerate(steps):
                    if x0 == x1:
                        continue
                    L += ["s%da %s :: |- ( ( %s /\\ %s ) -> %s )" % (n, lem, ma, mb, eq),
                          "s%db syl2anc %s %s s%da :: |- ( %s -> %s )" % (n, ha, hb, n, H, eq),
                          "s%dc !cong :: |- ( %s -> %s = %s )" % (n, eq, x0, x1),
                          "s%dd syl s%db s%dc :: |- ( %s -> %s = %s )" % (n, n, n, H, x0, x1),
                          "s%d eqtrd %s s%dd :: |- ( %s -> ( ( %s ` %s ) ` %s ) = %s )" % (n, last, n, H, F, X, SRT, x1)]
                    last = "s%d" % n
                L += ["@end", ""]
                out += L
        return out


def split_args(s):
    """split 'if ( C , A , B )' into C, A, B (top-level commas)."""
    assert s.startswith("if ( ") and s.endswith(" )")
    inner = s[5:-2].split(" ")
    depth = 0
    parts = [[]]
    for t in inner:
        if t in ("(", "{", "<."):
            depth += 1
        elif t in (")", "}", ">."):
            depth -= 1
        if t == "," and depth == 0:
            parts.append([])
        else:
            parts[-1].append(t)
    assert len(parts) == 3, s[:80]
    return [" ".join(p) for p in parts]


def split_if_else(s):
    return split_args(s)[2]


def split_if_then(s):
    return split_args(s)[1]



OPEN = ("(", "{", "<.")
CLOSE = (")", "}", ">.")


def top_split(toks, sep):
    depth = 0
    parts = [[]]
    for t in toks:
        if t in OPEN:
            depth += 1
        elif t in CLOSE:
            depth -= 1
        if t == sep and depth == 0:
            parts.append([])
        else:
            parts[-1].append(t)
    return parts


def ex_proof(term, lab):
    """steps proving |- term e. _V ; the last step has label lab"""
    t = term.split()
    out = []
    cnt = [0]

    def go(tk, L):
        s = " ".join(tk)
        if s in ("(/)",):
            out.append("%s 0ex :: |- (/) e. _V" % L)
        elif s == "1o":
            out.append("%s 1oex :: |- 1o e. _V" % L)
        elif s == "2o":
            out.append("%s 2oex :: |- 2o e. _V" % L)
        elif tk[0] == "<." and tk[-1] == ">." and len(top_split(tk[1:-1], ",")) == 2:
            out.append("%s opex :: |- %s e. _V" % (L, s))
        elif tk[0] == "if" and tk[1] == "(" and tk[-1] == ")":
            parts = top_split(tk[2:-1], ",")
            assert len(parts) == 3, s
            la, lb = L + "a", L + "b"
            go(parts[1], la)
            go(parts[2], lb)
            out.append("%s ifex %s %s :: |- %s e. _V" % (L, la, lb, s))
        elif tk[0] in ("LamL", "PiL"):
            y = tk[1]
            assert tk[2] == "e."
            rest = tk[3:]
            if rest[0] == "(":
                depth = 0
                for k, x in enumerate(rest):
                    if x in OPEN:
                        depth += 1
                    elif x in CLOSE:
                        depth -= 1
                    if depth == 0:
                        break
                A, B = rest[:k + 1], rest[k + 1:]
            else:
                A, B = rest[:1], rest[1:]
            la, lb, lc = L + "a", L + "b", L + "c"
            go(A, la)
            go(B, lb)
            out.append("%s rgenw %s :: |- A. %s e. %s %s e. _V" % (lc, lb, y, " ".join(A), " ".join(B)))
            out.append("%s %s :: |- ( ( %s e. _V /\\ A. %s e. %s %s e. _V ) -> %s e. _V )" % (L + "d", "lamlex" if tk[0] == "LamL" else "pilex", " ".join(A), y, " ".join(A), " ".join(B), s))
            out.append("%s mp2an %s %s %s :: |- %s e. _V" % (L, la, lc, L + "d", s))
        elif tk[0] == "suc":
            la = L + "a"
            go(tk[1:], la)
            out.append("%s sucex %s :: |- %s e. _V" % (L, la, s))
        elif tk[0] == "{" and tk[-1] == "}":
            out.append("%s snex :: |- %s e. _V" % (L, s))
        elif tk[0] == "U_":
            y = tk[1]
            assert tk[2] == "e."
            rest = tk[3:]
            if rest[0] == "(":
                depth = 0
                for k, x in enumerate(rest):
                    if x in OPEN:
                        depth += 1
                    elif x in CLOSE:
                        depth -= 1
                    if depth == 0:
                        break
                A, B = rest[:k + 1], rest[k + 1:]
            else:
                A, B = rest[:1], rest[1:]
            la, lb = L + "a", L + "b"
            go(A, la)
            go(B, lb)
            out.append("%s iunex %s %s :: |- %s e. _V" % (L, la, lb, s))
        elif tk[0] == "(" and tk[-1] == ")":
            inner = tk[1:-1]
            # binary operators at top level
            depth = 0
            for k, x in enumerate(inner):
                if x in OPEN:
                    depth += 1
                elif x in CLOSE:
                    depth -= 1
                elif depth == 0 and x in ("`", "i^i", "u.", "+o", '"'):
                    op = x
                    a, b = inner[:k], inner[k + 1:]
                    break
            else:
                raise ValueError("ex_proof: " + s)
            if op == "`":
                out.append("%s fvex :: |- %s e. _V" % (L, s))
            elif op == '"':
                la = L + "a"
                go(a, la)
                out.append("%s imaex %s :: |- %s e. _V" % (L, la, s))
            elif op == "+o":
                out.append("%s ovex :: |- %s e. _V" % (L, s))
            elif op == "i^i":
                la = L + "a"
                go(a, la)
                out.append("%s inex1 %s :: |- %s e. _V" % (L, la, s))
            elif op == "u.":
                la, lb = L + "a", L + "b"
                go(a, la)
                go(b, lb)
                out.append("%s unex %s %s :: |- %s e. _V" % (L, la, lb, s))
        else:
            raise ValueError("ex_proof: " + s)
    go(t, lab)
    return out


def ex_auto(lab, brS):
    return ex_proof(brS, lab)


if __name__ == "__main__":
    import sys
    exec(open(sys.argv[1]).read())
