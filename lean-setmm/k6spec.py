#!/usr/bin/env python3
"""Stage E: locality of the interpretation (k6a.py), environments built by
declarations (k6b.py), general model surgery (k6c.py).  Writes k6.msrc."""
import subprocess
for g in ["k6a.py", "k6b.py", "k6c.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k6a.msrc", "k6b.msrc", "k6c.msrc"])
open("k6.msrc", "w").write(out)
