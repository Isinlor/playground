#!/usr/bin/env python3
"""Step 4c, M5 (k48): the environment extended by a mutual block (k48a the
model under semantic hypotheses: ` kmindir ` , ` kmindcr ` , ` kmindrr ` ,
` kmindlr ` , ` kmindx1r ` , ` kmindx2r ` , ` kmindmodr ` ; k48b the
assignment and the model: ` kmupdi ` , ` kmupdc ` , ` kmupdr ` , ` kmspkm ` ,
` kmindur ` , ` kmindexr ` ; k48c the scoping: ` kmindscpr ` ).  Runs the
parts, each writing its own .msrc (expanded and built part by part); with
--parts prints the parts."""

import subprocess
import sys
PARTS = ["k48a", "k48b", "k48c"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    for g in PARTS:
        subprocess.check_call(["python3", g + ".py"])
