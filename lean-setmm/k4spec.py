from genk import *

E = ex_auto
D1, D2, D3 = "( _om ^m _om )", "( LW ^m _om )", "( ( LW ^m ( _om ^m _om ) ) ^m _om )"
VD = "( %s X. ( %s X. %s ) )" % (D1, D2, D3)


def domvd(lab):
    return ["%sa ovex :: |- %s e. _V" % (lab, D1), "%sb ovex :: |- %s e. _V" % (lab, D2),
            "%sc ovex :: |- %s e. _V" % (lab, D3), "%sd xpex %sb %sc :: |- ( %s X. %s ) e. _V" % (lab, lab, lab, D2, D3),
            "%s xpex %sa %sd :: |- %s e. _V" % (lab, lab, lab, VD)]


RHO, ETA, LV = "( 1st ` ( 2nd ` r ) )", "( 2nd ` ( 2nd ` r ) )", "( 1st ` r )"
SHR = "<. %s , <. ( v e. _om |-> ( %s ` suc v ) ) , %s >. >." % (LV, RHO, ETA)
KSAT = Rec("KSat", "ksat", "cksat", "r", VD, domvd, [
    (0, 0, "1o", "0", E),
    (1, 2, "if ( ( %s ` (/) ) e. ( ( KI ` @C1 ) ` %s ) , ( @H2 ` %s ) , (/) )" % (RHO, SHR, SHR), "c", E),
    (2, 0, "(/)", "x", E),
], "the satisfaction of a context by a valuation ( ` 1o ` if satisfied)", "r x h v", pt="Q", triple=("S", "R", "T", D1, D2, D3))

out = open("k4h0.msrc").read().split("\n")
out += ["$( Satisfaction: a valuation satisfies ` A :: G ` when its value at",
        "   ` bvar 0 ` lies in the value of A at the tail and the tail satisfies G . $)", ""]
out += KSAT.definition()
out += KSAT.equations()
import os
for f in ["k4h1.msrc"]:
    if os.path.exists(f):
        out += open(f).read().split("\n")
open("k4.msrc", "w").write("\n".join(out) + "\n")
