#!/usr/bin/env python3
"""Step 4b, the environment step for declarations with recursive fields,
assembly (k36): the admissibility leaves and the level leaves of k33b's
context from them (k36a); at every level valuation and every assignment
that agrees with the constants and gives the type former its value, the
per-constructor semantic leaves (k36b) and the leaves at the type former's
parameter valuations (k36c); the semantic hypothesis ` HSEM ` and the
model of the extended environment under the admissibility conditions
( kindexar , k36c).
Runs k36a.py ... k36c.py; writes k36.msrc."""
import subprocess
GENS = ["k36a.py", "k36b.py", "k36c.py"]
for g in GENS:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f.replace(".py", ".msrc")).read() for f in GENS)
open("k36.msrc", "w").write(out)
