from genk import *

def ex_steps(items):
    def f(lab, brS):
        return [ln.replace("@L", lab).replace("@B", brS) for ln in items]
    return f

def domex_omom(lab):
    return ["%s ovex :: |- ( _om ^m _om ) e. _V" % lab]

KEV = Rec("KEv", "kev", "ckev", "s", "( _om ^m _om )", domex_omom, [
    (0, 0, "(/)", "0", ex_steps(["@L 0ex :: |- (/) e. _V"])),
    (1, 1, "suc ( @H1 ` s )", "s", ex_steps(["@La fvex :: |- ( ( KEv ` A ) ` S ) e. _V", "@L sucex @La :: |- @B e. _V"])),
    (2, 2, "( ( @H1 ` s ) u. ( @H2 ` s ) )", "m",
     ex_steps(["@La fvex :: |- ( ( KEv ` A ) ` S ) e. _V", "@Lb fvex :: |- ( ( KEv ` B ) ` S ) e. _V", "@L unex @La @Lb :: |- @B e. _V"])),
    (3, 2, "if ( ( @H2 ` s ) = (/) , (/) , ( ( @H1 ` s ) u. ( @H2 ` s ) ) )", "i",
     ex_steps(["@La fvex :: |- ( ( KEv ` A ) ` S ) e. _V", "@Lb fvex :: |- ( ( KEv ` B ) ` S ) e. _V",
               "@Lc unex @La @Lb :: |- ( ( ( KEv ` A ) ` S ) u. ( ( KEv ` B ) ` S ) ) e. _V", "@Ld 0ex :: |- (/) e. _V",
               "@L ifex @Ld @Lc :: |- @B e. _V"])),
    (4, 1, "( s ` @C1 )", "p", ex_steps(["@L fvex :: |- @B e. _V"])),
], "the value of a universe level under an assignment", "s x h")

out = ["$(",
       "  Lean4Lean layer, stage A: universe levels.  A level is zero",
       "  <. (/) , (/) >. , succ <. 1o , l >. , max <. 2o , <. a , b >. >. ,",
       "  imax <. 3o , <. a , b >. >. or param <. 4o , i >. ; ` ( ( KEv ` l ) ` s ) `",
       "  is its value under the assignment s : _om --> _om (Lean4Lean's",
       "  ` VLevel.eval ` , with assignments as functions instead of lists).",
       "$)", ""]
out += tag_helpers()
out += pred_helpers()
out += KEV.definition()
out += KEV.equations()
out += open("k1h1.msrc").read().split("\n")

def domex_lwom(lab):
    return ["%s ovex :: |- ( LW ^m _om ) e. _V" % lab]

KINL = Rec("KInL", "kinl", "ckinl", "u", "( LW ^m _om )", domex_lwom, [
    (0, 0, "<. (/) , (/) >.", "0", ex_steps(["@L opex :: |- @B e. _V"])),
    (1, 1, "<. 1o , ( @H1 ` u ) >.", "s", ex_steps(["@L opex :: |- @B e. _V"])),
    (2, 2, "<. 2o , <. ( @H1 ` u ) , ( @H2 ` u ) >. >.", "m", ex_steps(["@L opex :: |- @B e. _V"])),
    (3, 2, "<. 3o , <. ( @H1 ` u ) , ( @H2 ` u ) >. >.", "i", ex_steps(["@L opex :: |- @B e. _V"])),
    (4, 1, "( u ` @C1 )", "p", ex_steps(["@L fvex :: |- @B e. _V"])),
], "the instantiation of the parameters of a universe level by a list of levels", "u x h", pt="U")
out += ["$(", "  Level instantiation (Lean4Lean's ` VLevel.inst ` ): parameter i is replaced",
        "  by ` ( u ` i ) ` .  A list of levels is a function from ` _om ` ; Lean4Lean's",
        "  list ` ls ` corresponds to ` i |-> ls.getD i .zero ` , and ` ls.map ( inst us ) `",
        "  to the composite, since zero instantiates to zero.", "$)", ""]
out += KINL.definition()
out += KINL.equations()
out += open("k1h2.msrc").read().split("\n")
open("k1.msrc", "w").write("\n".join(out) + "\n")
