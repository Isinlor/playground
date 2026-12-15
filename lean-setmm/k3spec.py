from genk import *

E = ex_auto
D1, D2, D3 = "( _om ^m _om )", "( LW ^m _om )", "( ( LW ^m ( _om ^m _om ) ) ^m _om )"
VD = "( %s X. ( %s X. %s ) )" % (D1, D2, D3)


def domvd(lab):
    return ["%sa ovex :: |- %s e. _V" % (lab, D1), "%sb ovex :: |- %s e. _V" % (lab, D2),
            "%sc ovex :: |- %s e. _V" % (lab, D3), "%sd xpex %sb %sc :: |- ( %s X. %s ) e. _V" % (lab, lab, lab, D2, D3),
            "%s xpex %sa %sd :: |- %s e. _V" % (lab, lab, lab, VD)]


RHO, ETA, LV = "( 1st ` ( 2nd ` r ) )", "( 2nd ` ( 2nd ` r ) )", "( 1st ` r )"
EXT = "<. %s , <. ( %s KCons y ) , %s >. >." % (LV, RHO, ETA)
KI = Rec("KI", "ki", "cki", "r", VD, domvd, [
    (0, 1, "( %s ` @C1 )" % RHO, "b", E),
    (1, 1, "( LSort ` ( ( KEv ` @C1 ) ` %s ) )" % LV, "s", E),
    (2, 2, "( ( %s ` @C1 ) ` ( n e. _om |-> ( ( KEv ` ( @C2 ` n ) ) ` %s ) ) )" % (ETA, LV), "c", E),
    (3, 2, "( ( @H1 ` r ) \" { ( @H2 ` r ) } )", "a", E),
    (4, 2, "LamL y e. ( ( @H1 ` r ) i^i LW ) ( @H2 ` %s )" % EXT, "l", E),
    (5, 2, "PiL y e. ( ( @H1 ` r ) i^i LW ) ( @H2 ` %s )" % EXT, "f", E),
], "the interpretation of an expression at a valuation", "r x h n y", pt="Q", triple=("S", "R", "T", D1, D2, D3))

out = open("k3h0.msrc").read().split("\n")
out += ["$( The interpretation: sorts are ` LSort ` of the value of the level, a",
        "   constant is its value at the evaluated level list, application is image,",
        "   and lam and forallE are ` LamL ` and ` PiL ` over the elements of the",
        "   domain in ` LW ` . $)", ""]
out += KI.definition()
out += KI.equations()
import os
if os.path.exists("k3h1.msrc"):
    out += open("k3h1.msrc").read().split("\n")
open("k3.msrc", "w").write("\n".join(out) + "\n")
