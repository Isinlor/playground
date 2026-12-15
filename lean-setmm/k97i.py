#!/usr/bin/env python3
"""v2 copy of Step 4d (k82, first part): the model of the nested step, as two updates
of Step 4c's model ` U ` (k48b's ` gen_mupd ` ).  knupdcw: ` T1 ` , the
assignment that gives each original constructor ` j ` (owner in ` N ` ) the
curried function of ` kontypw ` over its declared type ` ( C" ` j ) ` ;
knupdrw: ` T' ` , the assignment that gives the
recursor of each former ` t ` the restored value ` KCUR ` (k74a) with the
auxiliary recursor's value ` ( ( U ` ( R ` t ) ) ` s ) ` , the preimage map
` ( ( L" ` s ) ` t ) ` , the minor premises' conversion ` YTA ` and the
constant values ` V1 = TT ( M' , T1 ) ` .  Writes k97i.msrc."""
import kh
import k92b
from kasm import tinst
from k13b import D1
from k41h import NF, Mm, Ks, Os, Fs
from k48b import gen_mupd, MUPD
from k94b import FCN
from k71b import TT
from k96a import KCUR
from k97h import SGN, YTA
from k81b import KMMN
from k42a import BV
del kh.L[:]

KTW = k92b.KTW

E1 = "e1"
ORC = "{ %s e. %s | %s e. N }" % (E1, Mm, Os(E1))
FCNj = lambda j: tinst(FCN, {"J": j, "S": "s"})
VALJ = lambda j: "( ( KCu ` ( C\" ` %s ) ) ` <. %s , <. %s , <. s , <. Z , U >. >. >. >. )" % (j, Fs(j), FCNj(j))
VCJ = lambda j: "( s e. %s |-> %s )" % (D1, VALJ(j))
V1X = tinst(TT, {"M": "M'", "T": "T1", "o": "w1", "s": "s1"})
KCURt = lambda t: tinst(KCUR, {"E": t, "G": "( ( U ` ( R ` %s ) ) ` s )" % t, "L": "( ( L\" ` s ) ` %s )" % t, "V": V1X, "Y'": YTA, "S": SGN})
VRT = lambda t: "( s e. %s |-> %s )" % (D1, KCURt(t))
RN = lambda t: "( R ` %s )" % t
NVC, BVC, NVR, BVR = "q0", "r0", "q0", "r0"
MUC = MUPD(ORC, Ks, VCJ, NVC, BVC)
MUR = MUPD(NF, RN, VRT, NVR, BVR)
T1X = tinst(MUC["UV"], {"V": "U"})
TPX = tinst(MUR["UV"], {"V": "T1"})
_TOK = set(VCJ("j").split()) | set(VRT("j").split())
assert not set([NVC, BVC, "m0", "d'", "b'"]) & _TOK and E1 not in set(FCN.split()) | set(KCUR.split())


def gen_knupd():
    gen_mupd("knupdcw", "The assignment that gives the original constructors of a nested block the curried values of their declared types over the auxiliary constructors' bodies (made total) and keeps the values of ` V ` elsewhere.",
             ORC, Ks, VCJ, "m0", NVC, BVC)
    gen_mupd("knupdrw", "The assignment that gives the recursors of a nested block their restored values (made total) and keeps the values of ` V ` elsewhere.",
             NF, RN, VRT, "m0", NVR, BVR)


if __name__ == "__main__":
    gen_knupd()
    open("k97i.msrc", "w").write("\n".join(kh.L) + "\n")
