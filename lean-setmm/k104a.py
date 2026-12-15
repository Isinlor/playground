#!/usr/bin/env python3
"""v3 (k104, first part): ` KPo ` , the occurrences of the template names
applied to the parameters (DESIGN4d.md, v3 (4)).
( ( KPo ` e ) ` <. d , <. P , <. m , L >. >. >. ) is ` 1o ` when every
application spine in ` e ` whose head is a constant named in ` m ` and which
has exactly ` P ` arguments (` KRst ` 's condition at ` <. P , M >. ` with
` m = dom M ` ) has as its arguments the bound variables of the parameters,
` ( e KAg i ) = <. (/) , ( d +o i ) >. ` for ` i e. P ` ( ` d ` the binder
depth, incremented under binders), and the levels ` L ` at its head, and
when no constant named in ` m ` occurs otherwise (with ` P = (/) ` a bare
constant named in ` m ` with the levels ` L ` is allowed: v1's occurrences);
else ` (/) ` .  Writes the definition and its recursion equations (genk's
Rec) to k104a.msrc."""
from genk import Rec, ex_auto
from k13b import OMM

E = ex_auto


def dom_steps(*items):
    def f(lab):
        return [ln.replace("@L", lab) for ln in items]
    return f


D_, P_ = "( 1st ` q )", "( 1st ` ( 2nd ` q ) )"
m_, L_ = "( 1st ` ( 2nd ` ( 2nd ` q ) ) )", "( 2nd ` ( 2nd ` ( 2nd ` q ) ) )"
X3 = "<. 3o , <. @C1 , @C2 >. >."
SPN = "( %s KSp %s )" % (X3, P_)
FULL = "( A. i e. %s ( 1st ` ( %s KSp i ) ) = 3o /\\ ( 1st ` %s ) = 2o /\\ ( 1st ` ( 2nd ` %s ) ) e. %s )" % (P_, X3, SPN, SPN, m_)
ARGS = "( A. i e. %s ( %s KAg i ) = <. (/) , ( %s +o i ) >. /\\ ( 2nd ` ( 2nd ` %s ) ) = %s )" % (P_, X3, D_, SPN, L_)
BOTH = "if ( ( ( @H1 ` q ) = 1o /\\ ( @H2 ` q ) = 1o ) , 1o , (/) )"
BIND = "if ( ( ( @H1 ` q ) = 1o /\\ ( @H2 ` <. suc %s , ( 2nd ` q ) >. ) = 1o ) , 1o , (/) )" % D_
DQ3 = "( ~P _om X. %s )" % OMM
DOM = "( _om X. ( _om X. %s ) )" % DQ3

KPO = Rec("KPo", "kpo", "ckpo", "q", DOM,
          dom_steps("@La omex :: |- _om e. _V", "@Lb pwex @La :: |- ~P _om e. _V", "@Lc ovex :: |- %s e. _V" % OMM,
                    "@Ld xpex @Lb @Lc :: |- %s e. _V" % DQ3, "@Le xpex @La @Ld :: |- ( _om X. %s ) e. _V" % DQ3,
                    "@L xpex @La @Le :: |- %s e. _V" % DOM), [
    (0, 1, "1o", "b", E),
    (1, 1, "1o", "s", E),
    (2, 2, "if ( @C1 e. %s , if ( ( %s = (/) /\\ @C2 = %s ) , 1o , (/) ) , 1o )" % (m_, P_, L_), "c", E),
    (3, 2, "if ( %s , if ( %s , 1o , (/) ) , %s )" % (FULL, ARGS, BOTH), "a", E),
    (4, 2, BIND, "l", E),
    (5, 2, BIND, "f", E),
], "whether the constants named in ` m ` occur in an expression applied to the parameters, at ` q = <. d , <. P , <. m , L >. >. >. `",
    "q x h i", pt="V", triple=("D", "P", "Q", "_om", "_om", DQ3))

if __name__ == "__main__":
    out = ["$( v3: the occurrences of the template names applied to the parameters. $)", ""]
    out += KPO.definition()
    out += KPO.equations()
    open("k104a.msrc", "w").write("\n".join(out) + "\n")
