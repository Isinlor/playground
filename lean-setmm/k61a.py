#!/usr/bin/env python3
"""Step 4d (k61, first part): the restoration ` KRst ` of nested occurrences
(DESIGN4d.md, core 1; Lean's restore_nested, transcribed in gen4d.py).
( ( KRst ` e ) ` <. N , M >. ) replaces in ` e ` every application spine
whose head is a constant named in ` dom M ` and which has exactly ` N `
arguments (the block's parameters) by the template ` ( M ` name ) ` (the
occurrence ` J Ds ` with the parameters as its loose bound variables) at the
constant's levels, instantiated at the spine's arguments (restored first,
the last argument for bound variable ` (/) ` ); a constant named in
` dom M ` with ` N = (/) ` is replaced by its template at its levels; all
else is structural.  Writes the definition and its recursion equations
(genk's Rec) to k61a.msrc."""
from genk import Rec, ex_auto, TAGS

E = ex_auto


def dom_steps(*items):
    def f(lab):
        return [ln.replace("@L", lab) for ln in items]
    return f


N_, M_ = "( 1st ` q )", "( 2nd ` q )"
X3 = "<. 3o , <. @C1 , @C2 >. >."
SPN = "( %s KSp %s )" % (X3, N_)
FULL = "( A. i e. %s ( 1st ` ( %s KSp i ) ) = 3o /\\ ( 1st ` %s ) = 2o /\\ ( 1st ` ( 2nd ` %s ) ) e. dom %s )" % (N_, X3, SPN, SPN, M_)
S3 = "<. 3o , <. ( @H1 ` q ) , ( @H2 ` q ) >. >."
MI = ("( seqom ( ( i e. _om , y e. _V |-> ( ( KInst ` y ) ` <. ( 2nd ` ( 2nd ` ( %s KSp i ) ) ) , (/) >. ) ) , "
      "( ( KInsL ` ( %s ` ( 1st ` ( 2nd ` %s ) ) ) ) ` ( 2nd ` ( 2nd ` %s ) ) ) ) ` %s )") % (S3, M_, SPN, SPN, N_)
C2B = "if ( ( @C1 e. dom %s /\\ %s = (/) ) , ( ( KInsL ` ( %s ` @C1 ) ) ` @C2 ) , <. 2o , <. @C1 , @C2 >. >. )" % (M_, N_, M_)

KRST = Rec("KRst", "krst", "ckrst", "q", "( _om X. ~P ( _om X. LW ) )",
           dom_steps("@La omex :: |- _om e. _V", "@Lb lwex :: |- LW e. _V", "@Lc xpex @La @Lb :: |- ( _om X. LW ) e. _V",
                     "@Ld pwex @Lc :: |- ~P ( _om X. LW ) e. _V", "@L xpex @La @Ld :: |- ( _om X. ~P ( _om X. LW ) ) e. _V"), [
    (0, 1, "<. (/) , @C1 >.", "b", E),
    (1, 1, "<. 1o , @C1 >.", "s", E),
    (2, 2, C2B, "c", E),
    (3, 2, "if ( %s , %s , %s )" % (FULL, MI, S3), "a", E),
    (4, 2, "<. 4o , <. ( @H1 ` q ) , ( @H2 ` q ) >. >.", "l", E),
    (5, 2, "<. 5o , <. ( @H1 ` q ) , ( @H2 ` q ) >. >.", "f", E),
], "the restoration of the nested occurrences in an expression, at ` q = <. n , m >. `", "q x h i y", pt="Q", pair=("N", "M", "_om", "~P ( _om X. LW )"))

if __name__ == "__main__":
    out = ["$( Step 4d: the restoration of nested occurrences (Lean's",
           "   ` restore_nested ` , gen4d.py). $)", ""]
    out += KRST.definition()
    out += KRST.equations()
    open("k61a.msrc", "w").write("\n".join(out) + "\n")
