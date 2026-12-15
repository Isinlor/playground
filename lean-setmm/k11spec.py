#!/usr/bin/env python3
"""Stage E, closedness and scope of derivable judgments (Lean4Lean's
IsDefEq.closedN') and the environments KEnvB built by Lean4Lean's declaration
rules.  Runs k11a.py, k11b.py, k11d.py (with k11c.py), k11e.py; writes k11.msrc."""
import subprocess
for g in ["k11a.py", "k11b.py", "k11d.py", "k11e.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k11a.msrc", "k11b.msrc", "k11cd.msrc", "k11e.msrc"])
open("k11.msrc", "w").write(out)
