#!/usr/bin/env python3
"""Step 4b, the recursor's value (k25): induction over the coherent trees
( kcoind , k25a); extensionality of the iterated lambdas ( kcuext , k25b);
their eta rule ( kcueta , k25c).
Runs k25a.py - k25c.py; writes k25.msrc."""
import subprocess
fs = ["k25a", "k25b", "k25c"]
for g in fs:
    subprocess.check_call(["python3", g + ".py"])
out = "\n".join(open(f + ".msrc").read() for f in fs)
open("k25.msrc", "w").write(out)
