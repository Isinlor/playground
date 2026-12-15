#!/usr/bin/env python3
"""Step 4a, names of the declaration's terms (k19).  Generic lemmas on the
names an expression mentions ( KNm ) for telescopes, replaced bodies, runs
of bound variables, spines with a replaced head and lambdas over binder
types (k19a); the recursor type mentions only the type former, the
constructors and the names of the declaration's types (k19b); likewise the
rules' terms (k19c).  Runs k19a.py - k19c.py; writes k19.msrc."""
import subprocess
for g in ["k19a.py", "k19b.py", "k19c.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k19a.msrc", "k19b.msrc", "k19c.msrc"])
open("k19.msrc", "w").write(out)
