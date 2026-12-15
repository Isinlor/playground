#!/usr/bin/env python3
"""Step 4c, M4 (k42): the value of the recursors of a mutual block, ported
from Step 4b's k28 (k42a the definitions ` df-kmsq ` , ` df-kmih ` ,
` df-kmvrb ` ).  Runs k42a.py; writes k42.msrc."""

import subprocess
PARTS = ["k42a", "k42b", "k42c", "k42d", "k42e", "k42f", "k42g", "k42i", "k42j", "k42k", "k42l", "k42m", "k42n"]
for g in PARTS:
    subprocess.check_call(["python3", g + ".py"])
out = "\n".join(open(f + ".msrc").read() for f in PARTS)
open("k42.msrc", "w").write(out)
