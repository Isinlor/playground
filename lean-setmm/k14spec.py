#!/usr/bin/env python3
"""Step 4a, telescope facts for the model of a block (k14): binder contexts
( KTl ), application spines ( KSp , KAg ), instantiated types ( KTy ),
prepended valuations ( KPv ), and the lemmas kxtsnoc, kxtsat, kisp, kclbd,
kbdinst, kiinsd, kity0, kity.  Runs k14a.py - k14e.py; writes k14.msrc."""
import subprocess
for g in ["k14a.py", "k14b.py", "k14c.py", "k14d.py", "k14e.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k14a.msrc", "k14b.msrc", "k14c.msrc", "k14d.msrc", "k14e.msrc"])
open("k14.msrc", "w").write(out)
