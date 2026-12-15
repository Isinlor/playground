#!/usr/bin/env python3
"""Step 4b, the environment step for declarations with recursive fields
(k33): the model of the extended environment under semantic hypotheses
(k33a), its existence and scoping (k33b).
Runs k33a.py, k33b.py; writes k33.msrc."""
import subprocess
GENS = ["k33a.py", "k33b.py"]
for g in GENS:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f.replace(".py", ".msrc")).read() for f in GENS)
open("k33.msrc", "w").write(out)
