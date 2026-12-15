#!/usr/bin/env python3
"""Step 4a, the model of a block, third part (k17): the iota rules.  The
definitions of the rules' left sides and types with the shape of their
telescopes (k17a), the congruence of iterated lambdas and the recursor's
body at a constructor value (k17b), the valuation of the recursor's
binders given by a rule's arguments (k17c), and the rule's model
condition kiota (k17d).  Runs k17a.py - k17d.py; writes k17.msrc."""
import subprocess
for g in ["k17a.py", "k17b.py", "k17c.py", "k17d.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k17a.msrc", "k17b.msrc", "k17c.msrc", "k17d.msrc"])
open("k17.msrc", "w").write(out)
