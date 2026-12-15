#!/usr/bin/env python3
"""Step 4b, the recursor's value, first part (k27): the chain of induction
hypotheses in a minor premise (k27a), the number of leading binder types
(k27b, k27c), the induction hypotheses (k27d) and minor premises (k27e)
of df-krtr, and the shape of ` KRtr ` and of its reached valuations
through a recursor type with minor premises given by a map (k27f, k27g).
Runs k27a.py - k27g.py; writes k27.msrc."""
import subprocess
GENS = ["k27a.py", "k27b.py", "k27c.py", "k27d.py", "k27e.py", "k27f.py", "k27g.py"]
for g in GENS:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f.replace(".py", ".msrc")).read() for f in GENS)
open("k27.msrc", "w").write(out)
