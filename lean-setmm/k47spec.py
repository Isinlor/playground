#!/usr/bin/env python3
"""Step 4c, M5 (k47): the values of a mutual block's constructors and
recursors depend only on the values of the constants that the block's types
mention (k47a ` kmvcbnm ` , k47b ` kmiasnm ` and ` kmvrbnm ` ).  Runs
k47a.py and k47b.py, each writing its own .msrc (expanded and built part by
part); with --parts prints the parts."""

import subprocess
import sys
PARTS = ["k47a", "k47b"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    for g in PARTS:
        subprocess.check_call(["python3", g + ".py"])
