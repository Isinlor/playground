#!/usr/bin/env python3
"""Step 4c, M3 (k40): the model of a mutual block's formers and
constructors, ported from Step 4b's k24 (k40a definitions, k40b ` KTg ` and
` KMut ` , k40c-k40g the labels, branching, trees, coherence and the
formers' typing).  Runs k40a.py-k40g.py; writes k40.msrc."""

import subprocess
PARTS = ["k40a", "k40b", "k40c", "k40d", "k40e", "k40f", "k40g"]
for g in PARTS:
    subprocess.check_call(["python3", g + ".py"])
out = "\n".join(open(f + ".msrc").read() for f in PARTS)
open("k40.msrc", "w").write(out)
