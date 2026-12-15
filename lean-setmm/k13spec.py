#!/usr/bin/env python3
"""Step 4a, semantics of telescopes (k13): the definitions of ` KXt ` and
` KCu ` (k13a.py), their equations at zero and through a binder and the
typing lemma ` kcutyp ` (k13b.py), and the remaining telescope lemmas
(k13c.py).  Writes k13.msrc."""
import subprocess
for g in ["k13a.py", "k13b.py", "k13c.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k13a.msrc", "k13b.msrc", "k13c.msrc"])
open("k13.msrc", "w").write(out)
