#!/usr/bin/env python3
"""Step 4a, semantics of telescopes (k13, definitions).  For an expression e with at least
n leading binders, a level valuation S, bound-variable values R and constant
values T:

  ( ( KXt ` e ) ` <. n , <. S , <. R , T >. >. >. )
      the bound-variable values reached from R through the first n binders
      of e (each binder adds a value of its domain);
  ( ( KCu ` e ) ` <. n , <. F , <. S , <. R , T >. >. >. >. )
      the iterated lambda of the model over those n binders, with value
      ( F ` R' ) at the values R' reached.
Writes k13.msrc."""
from genk import Rec, ex_auto

E = ex_auto
D1 = "( _om ^m _om )"
D2 = "( LW ^m _om )"
D3 = "( ( LW ^m ( _om ^m _om ) ) ^m _om )"
WD = "( %s X. ( %s X. %s ) )" % (D1, D2, D3)
FD = "( LW ^m %s )" % D2
ARITY = {0: 1, 1: 1, 2: 2, 3: 2, 4: 2, 5: 2}
SUF = {0: "b", 1: "s", 2: "c", 3: "a", 4: "l", 5: "f"}


def dom_steps(*items):
    def f(lab):
        return [ln.replace("@L", lab) for ln in items]
    return f


WDSTEPS = ["@La omex :: |- _om e. _V", "@Lb ovex :: |- %s e. _V" % D1, "@Lc ovex :: |- %s e. _V" % D2,
           "@Ld ovex :: |- %s e. _V" % D3, "@Le xpex @Lc @Ld :: |- ( %s X. %s ) e. _V" % (D2, D3),
           "@Lf xpex @Lb @Le :: |- %s e. _V" % WD]
N_ = "( 1st ` p )"
X_ = "( 2nd ` p )"
# KXt: X = <. S , <. R , T >. >.
S_ = "( 1st ` %s )" % X_
R_ = "( 1st ` ( 2nd ` %s ) )" % X_
T_ = "( 2nd ` ( 2nd ` %s ) )" % X_
KXT = Rec("KXt", "kxt", "ckxt", "p", "( _om X. %s )" % WD,
          dom_steps(*(WDSTEPS + ["@L xpex @La @Lf :: |- ( _om X. %s ) e. _V" % WD])), [
    (t, ARITY[t], "if ( %s = (/) , { %s } , %s )" % (
        N_, R_, "U_ y e. ( ( ( KI ` @C1 ) ` %s ) i^i LW ) ( @H2 ` <. U. %s , <. %s , <. ( %s KCons y ) , %s >. >. >. )" % (X_, N_, S_, R_, T_)
        if t == 5 else "(/)"), SUF[t], E) for t in range(6)],
    "the values reached through the first ` n ` binders, at ` p = <. n , <. S , <. R , T >. >. >. `",
    "p x h y", pt="P", pair=("N", "X", "_om", WD))
# KCu: X = <. F , <. S , <. R , T >. >. >.
F2 = "( 1st ` %s )" % X_
W2 = "( 2nd ` %s )" % X_
S2 = "( 1st ` %s )" % W2
R2 = "( 1st ` ( 2nd ` %s ) )" % W2
T2 = "( 2nd ` ( 2nd ` %s ) )" % W2
KCU = Rec("KCu", "kcu", "ckcu", "p", "( _om X. ( %s X. %s ) )" % (FD, WD),
          dom_steps(*(WDSTEPS + ["@Lg ovex :: |- %s e. _V" % FD, "@Lh xpex @Lg @Lf :: |- ( %s X. %s ) e. _V" % (FD, WD),
                                 "@L xpex @La @Lh :: |- ( _om X. ( %s X. %s ) ) e. _V" % (FD, WD)])), [
    (t, ARITY[t], "if ( %s = (/) , ( %s ` %s ) , %s )" % (
        N_, F2, R2, "LamL y e. ( ( ( KI ` @C1 ) ` %s ) i^i LW ) ( @H2 ` <. U. %s , <. %s , <. %s , <. ( %s KCons y ) , %s >. >. >. >. )" % (W2, N_, F2, S2, R2, T2)
        if t == 5 else "(/)"), SUF[t], E) for t in range(6)],
    "the iterated lambda over the first ` n ` binders, at ` p = <. n , <. F , <. S , <. R , T >. >. >. >. `",
    "p x h y", pt="P", pair=("N", "X", "_om", "( %s X. %s )" % (FD, WD)))

out = ["$( Step 4a: semantics of telescopes. $)", ""]
for R in (KXT, KCU):
    out += R.definition()
    out += R.equations()
open("k13a.msrc", "w").write("\n".join(out) + "\n")
