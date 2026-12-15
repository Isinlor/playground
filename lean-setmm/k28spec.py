#!/usr/bin/env python3
"""Step 4b, the recursor's value, second part (k28): the definition of the
value of the recursor with induction hypotheses ( df-kvrb , k28a), the
coherence of children and the generic typing of the W recursion (k28b),
the children at a branch (k28c), the fields' valuation (k28d, k28f), the
valuation of a minor premise's field binders (k28e), valuations
through a lift above a cut (k28g), induction hypotheses' binders read
back as field domains (k28h, k28j), the valuation of the induction
hypotheses' binders and its typing (k28i, k28k) and the constructor's
value at the fields' valuation (k28l), the minor premise's value in
the motive (k28m), the recursion's typing at every tree (k28n) and the
recursor's value at a reached valuation and its typing (k28o), and the
constructors' typing with restated semantic hypotheses (k28p).  Runs
k28a.py - k28p.py; writes k28.msrc."""
import subprocess
GENS = ["k28a.py", "k28b.py", "k28c.py", "k28d.py", "k28e.py", "k28f.py", "k28g.py", "k28h.py", "k28i.py", "k28j.py", "k28k.py", "k28l.py", "k28m.py", "k28n.py", "k28o.py", "k28p.py"]
for g in GENS:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f.replace(".py", ".msrc")).read() for f in GENS)
open("k28.msrc", "w").write(out)
