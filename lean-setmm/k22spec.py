#!/usr/bin/env python3
"""Step 4a, environments with inductive declarations (k22).  KEnvC is the
least class of environments containing the base environment and closed
under definitions, opaque declarations and non-recursive inductive
declarations that pass Lean's checks (k22a); every member is scoped, has
a model and is consistent ( kenvccons ), contains KEnvB ( kenvbc ) and is
closed under the inductive step ( kenvcadd ) (k22b).  Runs k22a.py and
k22b.py; writes k22.msrc."""
import subprocess
for g in ["k22a.py", "k22b.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k22a.msrc", "k22b.msrc"])
open("k22.msrc", "w").write(out)
