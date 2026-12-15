#!/usr/bin/env python3
"""Step 4b, the iota rules with recursive calls, closing part (k31): the
right side's induction hypotheses and body closed, the right side closed,
and the rule at every tail (k31a); the names of the minor premises and of
the recursor type (k31b) and of the rule terms (k31c).
Runs k31a.py - k31c.py; writes k31.msrc."""
import subprocess
GENS = ["k31a.py", "k31b.py", "k31c.py"]
for g in GENS:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f.replace(".py", ".msrc")).read() for f in GENS)
open("k31.msrc", "w").write(out)
