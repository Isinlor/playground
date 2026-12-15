#!/usr/bin/env python3
"""Step 4b, the recursor with recursive fields (k23): its type, the rules'
right sides with the recursive calls, their left sides and types (k23a);
the value of an expression lifted over a variable does not depend on that
variable ( kiind , k23b).  Runs k23a.py and k23b.py; writes k23.msrc."""

import subprocess
for g in ["k23a.py", "k23b.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k23a.msrc", "k23b.msrc"])
open("k23.msrc", "w").write(out)
