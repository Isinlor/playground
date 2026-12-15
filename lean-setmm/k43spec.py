#!/usr/bin/env python3
"""Step 4c, M4 (k43): the typing of the recursors' and constructors'
values of a mutual block, ported from Step 4b's k27g, k28o and k28p (k43a
the decomposition of a valuation reached through the recursor type's
binders, k43b-k43e the context, the coherent trees, the value of the body
and ` kmvrbtyp ` , k43f-k43g ` kmblsh ` , ` kmchcb ` and ` kmvcbtyp ` ).
Runs k43a.py - k43g.py; writes k43.msrc."""

import subprocess
PARTS = ["k43a", "k43b", "k43c", "k43d", "k43e", "k43f", "k43g"]
for g in PARTS:
    subprocess.check_call(["python3", g + ".py"])
out = "\n".join(open(f + ".msrc").read() for f in PARTS)
open("k43.msrc", "w").write(out)
