#!/usr/bin/env python3
"""Step 4b, the environment step for declarations with recursive fields
(k32): values depending only on the names their types mention (k32a,
k32b).
Runs k32a.py - k32b.py; writes k32.msrc."""
import subprocess
GENS = ["k32a.py", "k32b.py"]
for g in GENS:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f.replace(".py", ".msrc")).read() for f in GENS)
open("k32.msrc", "w").write(out)
