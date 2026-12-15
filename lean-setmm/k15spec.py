#!/usr/bin/env python3
"""Step 4a, the model of a block, first part (k15): the values of the type
former ( KFs , KVi ) and of the constructors ( KVc ) of an inductive
declaration without recursive fields, and their typing kvityp, kvctyp,
under semantic hypotheses on the declaration (to be discharged from the
admissibility checks).  Runs k15a.py - k15d.py; writes k15.msrc."""
import subprocess
for g in ["k15a.py", "k15b.py", "k15c.py", "k15d.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k15a.msrc", "k15b.msrc", "k15c.msrc", "k15d.msrc"])
open("k15.msrc", "w").write(out)
