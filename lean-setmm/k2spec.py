from genk import *

E = ex_auto


def dom_steps(*items):
    def f(lab):
        return [ln.replace("@L", lab) for ln in items]
    return f


P1, P2 = "( 1st ` p )", "( 2nd ` p )"
UP = "<. ( 1st ` p ) , suc ( 2nd ` p ) >."

KLIFT = Rec("KLift", "klift", "cklift", "p", "( _om X. _om )",
            dom_steps("@La omex :: |- _om e. _V", "@L xpex @La @La :: |- ( _om X. _om ) e. _V"), [
    (0, 1, "<. (/) , if ( @C1 e. %s , @C1 , ( %s +o @C1 ) ) >." % (P2, P1), "b", E),
    (1, 1, "<. 1o , @C1 >.", "s", E),
    (2, 2, "<. 2o , <. @C1 , @C2 >. >.", "c", E),
    (3, 2, "<. 3o , <. ( @H1 ` p ) , ( @H2 ` p ) >. >.", "a", E),
    (4, 2, "<. 4o , <. ( @H1 ` p ) , ( @H2 ` %s ) >. >." % UP, "l", E),
    (5, 2, "<. 5o , <. ( @H1 ` p ) , ( @H2 ` %s ) >. >." % UP, "f", E),
], "the lifting ` liftN n e k ` of an expression, at ` p = <. n , k >. `", "p x h", pt="P", pair=("N", "K", "_om", "_om"))

KINST = Rec("KInst", "kinst", "ckinst", "p", "( LW X. _om )",
            dom_steps("@La lwex :: |- LW e. _V", "@Lb omex :: |- _om e. _V", "@L xpex @La @Lb :: |- ( LW X. _om ) e. _V"), [
    (0, 1, "if ( @C1 e. %s , <. (/) , @C1 >. , if ( @C1 = %s , ( ( KLift ` %s ) ` <. %s , (/) >. ) , <. (/) , U. @C1 >. ) )" % (P2, P2, P1, P2), "b", E),
    (1, 1, "<. 1o , @C1 >.", "s", E),
    (2, 2, "<. 2o , <. @C1 , @C2 >. >.", "c", E),
    (3, 2, "<. 3o , <. ( @H1 ` p ) , ( @H2 ` p ) >. >.", "a", E),
    (4, 2, "<. 4o , <. ( @H1 ` p ) , ( @H2 ` %s ) >. >." % UP, "l", E),
    (5, 2, "<. 5o , <. ( @H1 ` p ) , ( @H2 ` %s ) >. >." % UP, "f", E),
], "the instantiation ` inst e a k ` of an expression, at ` p = <. a , k >. `", "p x h", pt="P", pair=("E", "K", "LW", "_om"))

KINSL = Rec("KInsL", "kinsl", "ckinsl", "u", "( LW ^m _om )",
            dom_steps("@L ovex :: |- ( LW ^m _om ) e. _V"), [
    (0, 1, "<. (/) , @C1 >.", "b", E),
    (1, 1, "<. 1o , ( ( KInL ` @C1 ) ` u ) >.", "s", E),
    (2, 2, "<. 2o , <. @C1 , ( j e. _om |-> ( ( KInL ` ( @C2 ` j ) ) ` u ) ) >. >.", "c", E),
    (3, 2, "<. 3o , <. ( @H1 ` u ) , ( @H2 ` u ) >. >.", "a", E),
    (4, 2, "<. 4o , <. ( @H1 ` u ) , ( @H2 ` u ) >. >.", "l", E),
    (5, 2, "<. 5o , <. ( @H1 ` u ) , ( @H2 ` u ) >. >.", "f", E),
], "the level instantiation ` instL ls e ` of an expression, at the list ` u `", "u x h j", pt="U")

KCL = Rec("KCl", "kcl", "ckcl", "k", "_om",
          dom_steps("@L omex :: |- _om e. _V"), [
    (0, 1, "if ( @C1 e. k , 1o , (/) )", "b", E),
    (1, 1, "1o", "s", E),
    (2, 2, "1o", "c", E),
    (3, 2, "if ( ( ( @H1 ` k ) = 1o /\\ ( @H2 ` k ) = 1o ) , 1o , (/) )", "a", E),
    (4, 2, "if ( ( ( @H1 ` k ) = 1o /\\ ( @H2 ` suc k ) = 1o ) , 1o , (/) )", "l", E),
    (5, 2, "if ( ( ( @H1 ` k ) = 1o /\\ ( @H2 ` suc k ) = 1o ) , 1o , (/) )", "f", E),
], "closedness ` ClosedN e k ` of an expression ( ` 1o ` if closed, else ` (/) ` )", "k x h", pt="K")

KNM = Rec("KNm", "knm", "cknm", "m", "~P _om",
          dom_steps("@La omex :: |- _om e. _V", "@L pwex @La :: |- ~P _om e. _V"), [
    (0, 1, "1o", "b", E),
    (1, 1, "1o", "s", E),
    (2, 2, "if ( @C1 e. m , 1o , (/) )", "c", E),
    (3, 2, "if ( ( ( @H1 ` m ) = 1o /\\ ( @H2 ` m ) = 1o ) , 1o , (/) )", "a", E),
    (4, 2, "if ( ( ( @H1 ` m ) = 1o /\\ ( @H2 ` m ) = 1o ) , 1o , (/) )", "l", E),
    (5, 2, "if ( ( ( @H1 ` m ) = 1o /\\ ( @H2 ` m ) = 1o ) , 1o , (/) )", "f", E),
], "whether all constants of an expression have names in m ( ` 1o ` if so, else ` (/) ` )", "m x h", pt="N")

out = open("k2h0.msrc").read().split("\n")
for R, doc in [(KLIFT, "Lifting (Lean4Lean's ` VExpr.liftN ` , with ` liftVar ` inlined)."),
               (KINST, "Instantiation (Lean4Lean's ` VExpr.inst ` , with ` instVar ` inlined)."),
               (KINSL, "Level instantiation (Lean4Lean's ` VExpr.instL ` )."),
               (KCL, "Closedness (Lean4Lean's ` VExpr.ClosedN ` )."),
               (KNM, "The constants of an expression lie in a given set of names.")]:
    out += ["$( %s $)" % doc, ""]
    out += R.definition()
    out += R.equations()
import os
if os.path.exists("k2h1.msrc"):
    out += open("k2h1.msrc").read().split("\n")
open("k2.msrc", "w").write("\n".join(out) + "\n")
