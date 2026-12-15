#!/usr/bin/env python3
"""Step 4a, closedness of the iota rules (k18).  Generic closedness lemmas
for telescopes, replaced bodies, runs of bound variables, spines with a
replaced head and binder types turned into lambdas (k18a); the recursor
type is closed (k18b); the rules' terms are closed and the rules hold at
every tail (k18c); the hypothesis IXH of kiota from the typing of the
constructor's result type (k18d).  Runs k18a.py - k18d.py; writes k18.msrc."""
import subprocess
for g in ["k18a.py", "k18b.py", "k18c.py", "k18d.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k18a.msrc", "k18b.msrc", "k18c.msrc", "k18d.msrc"])
open("k18.msrc", "w").write(out)
