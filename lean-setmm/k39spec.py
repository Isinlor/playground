#!/usr/bin/env python3
"""Step 4c, mutual inductive blocks (k39): the recursors' types, the rules'
right sides with the recursive calls, their left sides and types (k39a,
from the templates of k39tpl.py).  Runs k39a.py; writes k39.msrc."""

import subprocess
for g in ["k39a.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k39a.msrc"])
open("k39.msrc", "w").write(out)
