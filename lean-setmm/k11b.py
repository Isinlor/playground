#!/usr/bin/env python3
"""Stage E, closedness and scope (part b): well-formed contexts.
( ( KCg ` G ) ` <. N , M >. ) = 1o says that G is a context of length N
whose entries are each closed below the length of the context after them
(Lean4Lean's CtxClosed) and mention only constants in M.  Writes k11b.msrc."""
from genk import *

E = ex_auto


def dom_steps(*items):
    def f(lab):
        return [ln.replace("@L", lab) for ln in items]
    return f


KCG = Rec("KCg", "kcg", "ckcg", "p", "( _om X. ~P _om )",
          dom_steps("@La omex :: |- _om e. _V", "@Lb pwex @La :: |- ~P _om e. _V",
                    "@L xpex @La @Lb :: |- ( _om X. ~P _om ) e. _V"), [
    (0, 1, "if ( ( 1st ` p ) = (/) , 1o , (/) )", "n", E),
    (1, 2, "if ( ( ( ( 1st ` p ) =/= (/) /\\ ( @H2 ` <. U. ( 1st ` p ) , ( 2nd ` p ) >. ) = 1o ) /\\ "
           "( ( ( KCl ` @C1 ) ` U. ( 1st ` p ) ) = 1o /\\ ( ( KNm ` @C1 ) ` ( 2nd ` p ) ) = 1o ) ) , 1o , (/) )", "c", E),
], "the well-formedness ` CtxClosed ` of a context, with a bound on its constants", "p x h", pt="P",
    pair=("N", "M", "_om", "~P _om"))

out = ["$( Well-formed contexts: length, closedness of each entry below the length",
       "   of the rest (Lean4Lean's ` CtxClosed ` ), constants in a given set. $)", ""]
out += KCG.definition()
out += KCG.equations()
open("k11b.msrc", "w").write("\n".join(out) + "\n")
