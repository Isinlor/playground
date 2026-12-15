#!/usr/bin/env python3
"""Step 4b (k27, the recursor's value), seventh part: a valuation reached
through the binders of a recursor type with minor premises ` ( G ` k ) `,
taken apart ( kvgd1 - kvgd4 ).  These are the k16 lemmas kvrd1 - kvrd4,
whose proofs use the minor premises only through the chain's binder
types; the generator runs k16d's code for them with the generic recursor
type of k27f.  Writes k27g.msrc."""
import re
import kh
import k16d
from k27f import RTG, CHG, PITG, GM, HDG_t

SRC = open(k16d.__file__).read()
CODE = SRC[SRC.index('VTd = vr_terms("D", "S", "T", "U")'):SRC.index("NMFj = lambda j:")]
for a, b in ((r"\bRTp\b", "RTG"), (r"\bCH\b", "CHG"), (r"\bPIT\b", "PITG"), (r"\bMNkk\b", "GM"), (r"\bHD_t\b", "HDG_t"),
             (r'"krtsh"', '"krtgsh"'), (r"kvrd", "kvgd")):
    CODE = re.sub(a, b, CODE)
NS = dict(k16d.__dict__)
NS.update(RTG=RTG, CHG=CHG, PITG=PITG, GM=GM, HDG_t=HDG_t, P=kh.P)
exec(compile(CODE, "k16d-generic", "exec"), NS)
VRD_H, D1C = NS["VRD_H"], NS["D1C"]

if __name__ == "__main__":
    for k in (1, 2, 3, 4):
        NS["gen_kvgd%d" % k]()
    open("k27g.msrc", "w").write("\n".join(kh.L) + "\n")
