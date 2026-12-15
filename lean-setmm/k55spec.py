#!/usr/bin/env python3
"""Step 4e (k55): the eta entry's telescope is k14's KTy ( ktyagree :
` KTy ` depends only on the instantiated arguments, k55a; ketsq : the
state's telescope after ` M ` steps, k55b).  Runs the parts, each writing
its own .msrc (expanded and built part by part); with --parts prints the
parts."""

import subprocess
import sys
PARTS = ["k55a", "k55b"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    for g in PARTS:
        subprocess.check_call(["python3", g + ".py"])
