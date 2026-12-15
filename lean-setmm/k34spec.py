#!/usr/bin/env python3
"""Step 4b, the environment step for declarations with recursive fields
(k34): discharging the semantic hypotheses, first part: blanking and
rebasing (k34a-k34c), the non-recursive field domains (k34d), the
recursive fields' branch valuations, branch tuple sets and codomain
index values, and the result type's index arguments (k34e).
Runs k34a.py - k34e.py; writes k34.msrc."""
import subprocess
GENS = ["k34a.py", "k34b.py", "k34c.py", "k34d.py", "k34e.py"]
for g in GENS:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f.replace(".py", ".msrc")).read() for f in GENS)
open("k34.msrc", "w").write(out)
