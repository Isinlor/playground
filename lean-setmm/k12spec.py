#!/usr/bin/env python3
"""Step 4a, syntax (k12): the functions on expressions from which the
recursor of a non-recursive, non-mutual inductive declaration is built, and
the recursor type and rules themselves (Lean4Lean's mkRecInfos/mkRecRules for
this case, in pure de Bruijn form; gen4a.py is the same construction in
Python, checked against Lean's exports).

  KBd   ( ( KBd ` e ) ` k )             the body of e after k binders
  KRc   ( ( KRc ` e ) ` <. n , x >. )   e with the body after n binders replaced by x
  KRs   ( ( KRs ` e ) ` <. n , h >. )   e with the head of its application spine,
                                        after dropping n trailing arguments, replaced by h
  KPl   ( ( KPl ` e ) ` k )             e with its first k binders turned into lambdas
  KBa   ( ( KBa ` <. h , c >. ) ` s )   h applied to bvar (s+c-1), ..., bvar s
  KSb   ( KSb ` <. a , b >. )           a - b for natural numbers b <_ a
  KRt   ( KRt ` d )                     the recursor's type
  KRh   ( KRh ` <. d , j >. )           the right-hand side of rule j
A declaration is d = <. <. I , A >. , <. <. P , Q >. , <. L , CS >. >. >.: the
type former's name I and type A, P parameters, Q indices, L = (/) for
elimination into Prop only and 1o for elimination into every universe, and the
constructors CS, a function on a natural number M (their count) with
( CS ` j ) = <. c , <. C , F >. >.: name, type, number of fields.
Writes k12.msrc."""
from genk import Rec, ex_auto

E = ex_auto


def dom_steps(*items):
    def f(lab):
        return [ln.replace("@L", lab) for ln in items]
    return f


SELF = {0: "<. (/) , @C1 >.", 1: "<. 1o , @C1 >.", 2: "<. 2o , <. @C1 , @C2 >. >.",
        3: "<. 3o , <. @C1 , @C2 >. >.", 4: "<. 4o , <. @C1 , @C2 >. >.", 5: "<. 5o , <. @C1 , @C2 >. >."}
ARITY = {0: 1, 1: 1, 2: 2, 3: 2, 4: 2, 5: 2}
SUF = {0: "b", 1: "s", 2: "c", 3: "a", 4: "l", 5: "f"}

KBD = Rec("KBd", "kbd", "ckbd", "k", "_om", dom_steps("@L omex :: |- _om e. _V"), [
    (t, ARITY[t], "if ( k = (/) , %s , %s )" % (SELF[t], "( @H2 ` U. k )" if t == 5 else "(/)"), SUF[t], E)
    for t in range(6)], "the body ` e ` after ` k ` binders", "k x h", pt="K")

NP = "( 1st ` p )"
XP = "( 2nd ` p )"
DOWN = "<. U. ( 1st ` p ) , ( 2nd ` p ) >."

KRC = Rec("KRc", "krc", "ckrc", "p", "( _om X. LW )",
          dom_steps("@La omex :: |- _om e. _V", "@Lb lwex :: |- LW e. _V", "@L xpex @La @Lb :: |- ( _om X. LW ) e. _V"), [
    (t, ARITY[t], "if ( %s = (/) , %s , %s )" % (NP, XP, "<. 5o , <. @C1 , ( @H2 ` %s ) >. >." % DOWN if t == 5 else "(/)"), SUF[t], E)
    for t in range(6)], "an expression with the body after ` n ` binders replaced by ` x ` , at ` p = <. n , x >. `",
    "p x h", pt="P", pair=("N", "X", "_om", "LW"))

KRS = Rec("KRs", "krs", "ckrs", "p", "( _om X. LW )",
          dom_steps("@La omex :: |- _om e. _V", "@Lb lwex :: |- LW e. _V", "@L xpex @La @Lb :: |- ( _om X. LW ) e. _V"), [
    (t, ARITY[t], "if ( %s = (/) , %s , %s )" % (NP, XP, "<. 3o , <. ( @H1 ` %s ) , @C2 >. >." % DOWN if t == 3 else "(/)"), SUF[t], E)
    for t in range(6)], "an application spine with its head, after ` n ` trailing arguments, replaced by ` h ` , at ` p = <. n , h >. `",
    "p x h", pt="P", pair=("N", "X", "_om", "LW"))

KPL = Rec("KPl", "kpl", "ckpl", "k", "_om", dom_steps("@L omex :: |- _om e. _V"), [
    (t, ARITY[t], "if ( k = (/) , %s , %s )" % (SELF[t], "<. 4o , <. @C1 , ( @H2 ` U. k ) >. >." if t == 5 else "(/)"), SUF[t], E)
    for t in range(6)], "an expression with its first ` k ` binders turned into lambdas", "k x h", pt="K")

out = ["$( Step 4a: the recursor of a non-recursive inductive declaration.  First the",
       "   functions on expressions it is built from. $)", ""]
for R in (KBD, KRC, KRS, KPL):
    out += R.definition()
    out += R.equations()

G = "( g e. _V |-> ( s e. _om |-> <. 3o , <. ( g ` suc s ) , <. (/) , s >. >. >. ) )"
REC = lambda H: "( rec ( %s , ( s e. _om |-> %s ) ) |` _om )" % (G, H)
out += r"""$c KBa $.
$( Extend class notation with application to a run of bound variables. $)
ckba $a class KBa $.
${
  $d g s x $.
  $( Define ` ( ( KBa ` <. h , c >. ) ` s ) ` , the expression ` h ` applied to
     the bound variables ` s + c - 1 ` , ... , ` s ` , in that order. $)
  df-kba $a |- KBa = ( x e. _V |-> ( ( rec ( %s , ( s e. _om |-> ( 1st ` x ) ) ) |` _om ) ` ( 2nd ` x ) ) ) $.
$}
""".replace("%s", G).split("\n")


R0 = REC("H")
Y = "( %s ` C )" % R0
STEP = "( s e. _om |-> <. 3o , <. ( %s ` suc s ) , <. (/) , s >. >. >. )" % Y
lem = r"""
@thm kbaval
@desc The value of ` KBa ` at a pair is a value of the recursion.
@hyp kbaval.1 |- H e. _V
1 opex :: |- <. H , C >. e. _V
2a !cong :: |- ( x = <. H , C >. -> ( s e. _om |-> ( 1st ` x ) ) = ( s e. _om |-> ( 1st ` <. H , C >. ) ) )
2b rdgeq2 :: |- ( ( s e. _om |-> ( 1st ` x ) ) = ( s e. _om |-> ( 1st ` <. H , C >. ) ) -> rec ( G , ( s e. _om |-> ( 1st ` x ) ) ) = rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) )
2c syl 2a 2b :: |- ( x = <. H , C >. -> rec ( G , ( s e. _om |-> ( 1st ` x ) ) ) = rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) )
2d reseq1d 2c :: |- ( x = <. H , C >. -> ( rec ( G , ( s e. _om |-> ( 1st ` x ) ) ) |` _om ) = ( rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) |` _om ) )
2e fveq2 :: |- ( x = <. H , C >. -> ( 2nd ` x ) = ( 2nd ` <. H , C >. ) )
2 fveq12d 2d 2e :: |- ( x = <. H , C >. -> ( ( rec ( G , ( s e. _om |-> ( 1st ` x ) ) ) |` _om ) ` ( 2nd ` x ) ) = ( ( rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) |` _om ) ` ( 2nd ` <. H , C >. ) ) )
3 df-kba :: |- KBa = ( x e. _V |-> ( ( rec ( G , ( s e. _om |-> ( 1st ` x ) ) ) |` _om ) ` ( 2nd ` x ) ) )
4 fvex :: |- ( ( rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) |` _om ) ` ( 2nd ` <. H , C >. ) ) e. _V
5 fvmpt 2 3 4 :: |- ( <. H , C >. e. _V -> ( KBa ` <. H , C >. ) = ( ( rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) |` _om ) ` ( 2nd ` <. H , C >. ) ) )
6 ax-mp 1 5 :: |- ( KBa ` <. H , C >. ) = ( ( rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) |` _om ) ` ( 2nd ` <. H , C >. ) )
7 op1stg :: |- ( ( H e. _V /\ C e. _om ) -> ( 1st ` <. H , C >. ) = H )
8 mpan kbaval.1 7 :: |- ( C e. _om -> ( 1st ` <. H , C >. ) = H )
9 op2ndg :: |- ( ( H e. _V /\ C e. _om ) -> ( 2nd ` <. H , C >. ) = C )
10 mpan kbaval.1 9 :: |- ( C e. _om -> ( 2nd ` <. H , C >. ) = C )
11a !cong :: |- ( ( 1st ` <. H , C >. ) = H -> ( s e. _om |-> ( 1st ` <. H , C >. ) ) = ( s e. _om |-> H ) )
11b rdgeq2 :: |- ( ( s e. _om |-> ( 1st ` <. H , C >. ) ) = ( s e. _om |-> H ) -> rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) = rec ( G , ( s e. _om |-> H ) ) )
11c syl 11a 11b :: |- ( ( 1st ` <. H , C >. ) = H -> rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) = rec ( G , ( s e. _om |-> H ) ) )
11d reseq1d 11c :: |- ( ( 1st ` <. H , C >. ) = H -> ( rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) |` _om ) = ( rec ( G , ( s e. _om |-> H ) ) |` _om ) )
11 fveq1d 11d :: |- ( ( 1st ` <. H , C >. ) = H -> ( ( rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) |` _om ) ` ( 2nd ` <. H , C >. ) ) = ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` ( 2nd ` <. H , C >. ) ) )
12 syl 8 11 :: |- ( C e. _om -> ( ( rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) |` _om ) ` ( 2nd ` <. H , C >. ) ) = ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` ( 2nd ` <. H , C >. ) ) )
13 fveq2 :: |- ( ( 2nd ` <. H , C >. ) = C -> ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` ( 2nd ` <. H , C >. ) ) = ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` C ) )
14 syl 10 13 :: |- ( C e. _om -> ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` ( 2nd ` <. H , C >. ) ) = ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` C ) )
15 eqtrd 12 14 :: |- ( C e. _om -> ( ( rec ( G , ( s e. _om |-> ( 1st ` <. H , C >. ) ) ) |` _om ) ` ( 2nd ` <. H , C >. ) ) = ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` C ) )
16 eqtrid 6 15 :: |- ( C e. _om -> ( KBa ` <. H , C >. ) = ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` C ) )
@end

@thm kba0
@desc ` h ` applied to no bound variables is ` h ` .
@hyp kba0.1 |- H e. _V
1 peano1 :: |- (/) e. _om
2 kbaval kba0.1 :: |- ( (/) e. _om -> ( KBa ` <. H , (/) >. ) = ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` (/) ) )
3 ax-mp 1 2 :: |- ( KBa ` <. H , (/) >. ) = ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` (/) )
4 omex :: |- _om e. _V
5 mptex 4 :: |- ( s e. _om |-> H ) e. _V
6 fr0g :: |- ( ( s e. _om |-> H ) e. _V -> ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` (/) ) = ( s e. _om |-> H ) )
7 ax-mp 5 6 :: |- ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` (/) ) = ( s e. _om |-> H )
8 eqtri 3 7 :: |- ( KBa ` <. H , (/) >. ) = ( s e. _om |-> H )
9 fveq1i 8 :: |- ( ( KBa ` <. H , (/) >. ) ` S ) = ( ( s e. _om |-> H ) ` S )
10 eqidd :: |- ( s = S -> H = H )
11 eqid :: |- ( s e. _om |-> H ) = ( s e. _om |-> H )
12 fvmpt 10 11 kba0.1 :: |- ( S e. _om -> ( ( s e. _om |-> H ) ` S ) = H )
13 eqtrid 9 12 :: |- ( S e. _om -> ( ( KBa ` <. H , (/) >. ) ` S ) = H )
@end

@thm kbag
@desc The step of the recursion defining ` KBa ` .
1 !cong :: |- ( g = z -> ( s e. _om |-> <. 3o , <. ( g ` suc s ) , <. (/) , s >. >. >. ) = ( s e. _om |-> <. 3o , <. ( z ` suc s ) , <. (/) , s >. >. >. ) )
2 eqid :: |- G = G
3 omex :: |- _om e. _V
4 mptex 3 :: |- ( s e. _om |-> <. 3o , <. ( z ` suc s ) , <. (/) , s >. >. >. ) e. _V
5 fvmpt 1 2 4 :: |- ( z e. _V -> ( G ` z ) = ( s e. _om |-> <. 3o , <. ( z ` suc s ) , <. (/) , s >. >. >. ) )
6 vex :: |- z e. _V
7 ax-mp 6 5 :: |- ( G ` z ) = ( s e. _om |-> <. 3o , <. ( z ` suc s ) , <. (/) , s >. >. >. )
8 fveq1i 7 :: |- ( ( G ` z ) ` S ) = ( ( s e. _om |-> <. 3o , <. ( z ` suc s ) , <. (/) , s >. >. >. ) ` S )
9 !cong :: |- ( s = S -> <. 3o , <. ( z ` suc s ) , <. (/) , s >. >. >. = <. 3o , <. ( z ` suc S ) , <. (/) , S >. >. >. )
10 eqid :: |- ( s e. _om |-> <. 3o , <. ( z ` suc s ) , <. (/) , s >. >. >. ) = ( s e. _om |-> <. 3o , <. ( z ` suc s ) , <. (/) , s >. >. >. )
11 opex :: |- <. 3o , <. ( z ` suc S ) , <. (/) , S >. >. >. e. _V
12 fvmpt 9 10 11 :: |- ( S e. _om -> ( ( s e. _om |-> <. 3o , <. ( z ` suc s ) , <. (/) , s >. >. >. ) ` S ) = <. 3o , <. ( z ` suc S ) , <. (/) , S >. >. >. )
13 eqtrid 8 12 :: |- ( S e. _om -> ( ( G ` z ) ` S ) = <. 3o , <. ( z ` suc S ) , <. (/) , S >. >. >. )
@end

@thm kbas
@desc ` h ` applied to ` c + 1 ` bound variables starting at ` s ` .
@hyp kbas.1 |- H e. _V
1 peano2 :: |- ( C e. _om -> suc C e. _om )
2 kbaval kbas.1 :: |- ( suc C e. _om -> ( KBa ` <. H , suc C >. ) = ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` suc C ) )
3 syl 1 2 :: |- ( C e. _om -> ( KBa ` <. H , suc C >. ) = ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` suc C ) )
4 frsuc :: |- ( C e. _om -> ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` suc C ) = ( G ` ( ( rec ( G , ( s e. _om |-> H ) ) |` _om ) ` C ) ) )
5 eqtrd 3 4 :: |- ( C e. _om -> ( KBa ` <. H , suc C >. ) = ( G ` Y ) )
6 fveq1d 5 :: |- ( C e. _om -> ( ( KBa ` <. H , suc C >. ) ` S ) = ( ( G ` Y ) ` S ) )
7 fvex :: |- Y e. _V
8 !cong :: |- ( z = Y -> ( ( S e. _om -> ( ( G ` z ) ` S ) = <. 3o , <. ( z ` suc S ) , <. (/) , S >. >. >. ) <-> ( S e. _om -> ( ( G ` Y ) ` S ) = <. 3o , <. ( Y ` suc S ) , <. (/) , S >. >. >. ) ) )
9 kbag :: |- ( S e. _om -> ( ( G ` z ) ` S ) = <. 3o , <. ( z ` suc S ) , <. (/) , S >. >. >. )
10 vtocl 7 8 9 :: |- ( S e. _om -> ( ( G ` Y ) ` S ) = <. 3o , <. ( Y ` suc S ) , <. (/) , S >. >. >. )
11 kbaval kbas.1 :: |- ( C e. _om -> ( KBa ` <. H , C >. ) = Y )
12 fveq1d 11 :: |- ( C e. _om -> ( ( KBa ` <. H , C >. ) ` suc S ) = ( Y ` suc S ) )
13 eqcomd 12 :: |- ( C e. _om -> ( Y ` suc S ) = ( ( KBa ` <. H , C >. ) ` suc S ) )
14 !cong :: |- ( ( Y ` suc S ) = ( ( KBa ` <. H , C >. ) ` suc S ) -> <. 3o , <. ( Y ` suc S ) , <. (/) , S >. >. >. = <. 3o , <. ( ( KBa ` <. H , C >. ) ` suc S ) , <. (/) , S >. >. >. )
15 syl 13 14 :: |- ( C e. _om -> <. 3o , <. ( Y ` suc S ) , <. (/) , S >. >. >. = <. 3o , <. ( ( KBa ` <. H , C >. ) ` suc S ) , <. (/) , S >. >. >. )
16 sylan9eqr 10 15 :: |- ( ( C e. _om /\ S e. _om ) -> ( ( G ` Y ) ` S ) = <. 3o , <. ( ( KBa ` <. H , C >. ) ` suc S ) , <. (/) , S >. >. >. )
17 adantr 6 :: |- ( ( C e. _om /\ S e. _om ) -> ( ( KBa ` <. H , suc C >. ) ` S ) = ( ( G ` Y ) ` S ) )
18 eqtrd 17 16 :: |- ( ( C e. _om /\ S e. _om ) -> ( ( KBa ` <. H , suc C >. ) ` S ) = <. 3o , <. ( ( KBa ` <. H , C >. ) ` suc S ) , <. (/) , S >. >. >. )
@end
"""
TOK = {"G": G, "STEP": STEP, "Y": Y}
out += [" ".join(TOK.get(t, t) for t in ln.split(" ")) for ln in lem.split("\n")]

KSB = r"""$c KSb $.
$( Extend class notation with subtraction of natural numbers. $)
cksb $a class KSb $.
${
  $d x z $.
  $( Define ` ( KSb ` <. a , b >. ) ` , the natural number ` z ` with
     ` b + z = a ` (for ` b <_ a ` ). $)
  df-ksb $a |- KSb = ( x e. _V |-> ( iota_ z e. _om ( ( 2nd ` x ) +o z ) = ( 1st ` x ) ) ) $.
$}

@thm ksbadd
@desc Subtraction undoes addition of natural numbers.
1a !cong :: |- ( x = <. ( A +o B ) , A >. -> ( ( ( 2nd ` x ) +o z ) = ( 1st ` x ) <-> ( ( 2nd ` <. ( A +o B ) , A >. ) +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) )
1b eqidd :: |- ( x = <. ( A +o B ) , A >. -> _om = _om )
1 riotaeqbidv 1b 1a :: |- ( x = <. ( A +o B ) , A >. -> ( iota_ z e. _om ( ( 2nd ` x ) +o z ) = ( 1st ` x ) ) = ( iota_ z e. _om ( ( 2nd ` <. ( A +o B ) , A >. ) +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) )
2 df-ksb :: |- KSb = ( x e. _V |-> ( iota_ z e. _om ( ( 2nd ` x ) +o z ) = ( 1st ` x ) ) )
3 riotaex :: |- ( iota_ z e. _om ( ( 2nd ` <. ( A +o B ) , A >. ) +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) e. _V
4 fvmpt 1 2 3 :: |- ( <. ( A +o B ) , A >. e. _V -> ( KSb ` <. ( A +o B ) , A >. ) = ( iota_ z e. _om ( ( 2nd ` <. ( A +o B ) , A >. ) +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) )
5 opex :: |- <. ( A +o B ) , A >. e. _V
6 ax-mp 5 4 :: |- ( KSb ` <. ( A +o B ) , A >. ) = ( iota_ z e. _om ( ( 2nd ` <. ( A +o B ) , A >. ) +o z ) = ( 1st ` <. ( A +o B ) , A >. ) )
7 ovex :: |- ( A +o B ) e. _V
8 op1stg :: |- ( ( ( A +o B ) e. _V /\ A e. _om ) -> ( 1st ` <. ( A +o B ) , A >. ) = ( A +o B ) )
9 mpan 7 8 :: |- ( A e. _om -> ( 1st ` <. ( A +o B ) , A >. ) = ( A +o B ) )
10 op2ndg :: |- ( ( ( A +o B ) e. _V /\ A e. _om ) -> ( 2nd ` <. ( A +o B ) , A >. ) = A )
11 mpan 7 10 :: |- ( A e. _om -> ( 2nd ` <. ( A +o B ) , A >. ) = A )
12a !cong :: |- ( ( 2nd ` <. ( A +o B ) , A >. ) = A -> ( ( ( 2nd ` <. ( A +o B ) , A >. ) +o z ) = ( 1st ` <. ( A +o B ) , A >. ) <-> ( A +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) )
12b eqidd :: |- ( ( 2nd ` <. ( A +o B ) , A >. ) = A -> _om = _om )
12 riotaeqbidv 12b 12a :: |- ( ( 2nd ` <. ( A +o B ) , A >. ) = A -> ( iota_ z e. _om ( ( 2nd ` <. ( A +o B ) , A >. ) +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) = ( iota_ z e. _om ( A +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) )
13 syl 11 12 :: |- ( A e. _om -> ( iota_ z e. _om ( ( 2nd ` <. ( A +o B ) , A >. ) +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) = ( iota_ z e. _om ( A +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) )
14a !cong :: |- ( ( 1st ` <. ( A +o B ) , A >. ) = ( A +o B ) -> ( ( A +o z ) = ( 1st ` <. ( A +o B ) , A >. ) <-> ( A +o z ) = ( A +o B ) ) )
14b eqidd :: |- ( ( 1st ` <. ( A +o B ) , A >. ) = ( A +o B ) -> _om = _om )
14 riotaeqbidv 14b 14a :: |- ( ( 1st ` <. ( A +o B ) , A >. ) = ( A +o B ) -> ( iota_ z e. _om ( A +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) = ( iota_ z e. _om ( A +o z ) = ( A +o B ) ) )
15 syl 9 14 :: |- ( A e. _om -> ( iota_ z e. _om ( A +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) = ( iota_ z e. _om ( A +o z ) = ( A +o B ) ) )
16 eqtrd 13 15 :: |- ( A e. _om -> ( iota_ z e. _om ( ( 2nd ` <. ( A +o B ) , A >. ) +o z ) = ( 1st ` <. ( A +o B ) , A >. ) ) = ( iota_ z e. _om ( A +o z ) = ( A +o B ) ) )
17 eqtrid 6 16 :: |- ( A e. _om -> ( KSb ` <. ( A +o B ) , A >. ) = ( iota_ z e. _om ( A +o z ) = ( A +o B ) ) )
18 adantr 17 :: |- ( ( A e. _om /\ B e. _om ) -> ( KSb ` <. ( A +o B ) , A >. ) = ( iota_ z e. _om ( A +o z ) = ( A +o B ) ) )
19 nnacan :: |- ( ( A e. _om /\ z e. _om /\ B e. _om ) -> ( ( A +o z ) = ( A +o B ) <-> z = B ) )
20 3expa 19 :: |- ( ( ( A e. _om /\ z e. _om ) /\ B e. _om ) -> ( ( A +o z ) = ( A +o B ) <-> z = B ) )
21 an32s 20 :: |- ( ( ( A e. _om /\ B e. _om ) /\ z e. _om ) -> ( ( A +o z ) = ( A +o B ) <-> z = B ) )
22 reubidva 21 :: |- ( ( A e. _om /\ B e. _om ) -> ( E! z e. _om ( A +o z ) = ( A +o B ) <-> E! z e. _om z = B ) )
23 simpr :: |- ( ( A e. _om /\ B e. _om ) -> B e. _om )
24 reueq :: |- ( B e. _om <-> E! z e. _om z = B )
25 sylib 23 24 :: |- ( ( A e. _om /\ B e. _om ) -> E! z e. _om z = B )
26 mpbird 25 22 :: |- ( ( A e. _om /\ B e. _om ) -> E! z e. _om ( A +o z ) = ( A +o B ) )
27 !cong :: |- ( z = B -> ( ( A +o z ) = ( A +o B ) <-> ( A +o B ) = ( A +o B ) ) )
28 riota2 27 :: |- ( ( B e. _om /\ E! z e. _om ( A +o z ) = ( A +o B ) ) -> ( ( A +o B ) = ( A +o B ) <-> ( iota_ z e. _om ( A +o z ) = ( A +o B ) ) = B ) )
29 syl2anc 23 26 28 :: |- ( ( A e. _om /\ B e. _om ) -> ( ( A +o B ) = ( A +o B ) <-> ( iota_ z e. _om ( A +o z ) = ( A +o B ) ) = B ) )
30 eqid :: |- ( A +o B ) = ( A +o B )
31 mpbii 30 29 :: |- ( ( A e. _om /\ B e. _om ) -> ( iota_ z e. _om ( A +o z ) = ( A +o B ) ) = B )
32 eqtrd 18 31 :: |- ( ( A e. _om /\ B e. _om ) -> ( KSb ` <. ( A +o B ) , A >. ) = B )
@end
"""
out += KSB.split("\n")

import k12tpl as KT
out += ["$c KRt KRh $.",
        "$( Extend class notation with the recursor type of a non-recursive inductive declaration. $)",
        "ckrt $a class KRt $.",
        "$( Extend class notation with the rules of that recursor. $)",
        "ckrh $a class KRh $.",
        "${",
        "  $d d j k y i $.",
        "  $( Define the type of the recursor of the inductive declaration ` d ` (no",
        "     recursive fields, one type former), following Lean4Lean's",
        "     ` mkRecInfos ` : parameters, motive, one minor premise per constructor,",
        "     indices, major premise.  ` k12tpl.py ` interprets this term on",
        "     declarations from Lean exports and compares it with Lean's recursors. $)",
        "  df-krt $a |- %s $." % KT.DF_KRT,
        "  $( Define the right-hand side of rule ` j ` of that recursor ( ` mkRecRules ` ):",
        "     ` fun params motive minors fields => minor_j fields ` . $)",
        "  df-krh $a |- %s $." % KT.DF_KRH,
        "$}", ""]

open("k12.msrc", "w").write("\n".join(out) + "\n")
