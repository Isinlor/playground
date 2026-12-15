#!/usr/bin/env python3
"""Step 4a, the model of a block, second part (k16): the recursor.  Facts
about expressions and their spines (k16a), the shape of the recursor type
(k16b), reached valuations through instantiated, lifted and replaced
binders and the inversion of iterated lambdas (k16c), and the value of
the recursor ( KVr ) with its typing kvrtyp (k16d).  Runs k16a.py -
k16d.py; writes k16.msrc."""
import subprocess
for g in ["k16a.py", "k16b.py", "k16c.py", "k16d.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k16a.msrc", "k16b.msrc", "k16c.msrc", "k16d.msrc"])
open("k16.msrc", "w").write(out)
