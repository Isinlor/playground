#!/usr/bin/env python3
"""Step 4b, the environments with declarations with recursive fields (k37):
the admissibility conditions ` ADMR ` , the extended environment is an
environment with closed entries (k37a); ` df-kenvd ` , the invariant kept
by the step ( kenvdstep ), consistency ( kenvdcons ), ` KEnvC C_ KEnvD ` ,
closure under both steps (k37b).
Runs k37a.py, k37b.py; writes k37.msrc."""
import subprocess
GENS = ["k37a.py", "k37b.py"]
for g in GENS:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f.replace(".py", ".msrc")).read() for f in GENS)
open("k37.msrc", "w").write(out)
