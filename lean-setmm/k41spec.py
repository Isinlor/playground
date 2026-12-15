#!/usr/bin/env python3
"""Step 4c, M4 (k41): the structure of the recursors of a mutual block
( df-kmrt ), ported from Step 4b's k27 with the terms of k41h.py (k41a the
minor premise's binders and induction over the coherent trees, k41b the
chain of induction hypotheses, k41c an induction hypothesis, k41d a minor
premise, k41e the index telescope and motive types, k41f the shape of the
recursor type with a chain of motives, k41g ` KMrt ` with renamed bound
variables at the maps of its motive types and minor premises).  Runs
k41a.py-k41g.py; writes k41.msrc."""

import subprocess
PARTS = ["k41a", "k41b", "k41c", "k41d", "k41e", "k41f", "k41g"]
for g in PARTS:
    subprocess.check_call(["python3", g + ".py"])
out = "\n".join(open(f + ".msrc").read() for f in PARTS)
open("k41.msrc", "w").write(out)
