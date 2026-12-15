#!/usr/bin/env python3
"""Step 4c, M5 (k46): the names of a mutual block's minor premises,
recursor types and rule terms (k46a ` kmnmih ` , ` kmihn ` , ` kmnmseq ` ,
` kmnmmnr ` , ` kmnmmt ` , ` kmnmrtg ` and ` kmnmrtr ` , k46b ` kmnmtl ` ,
` kmnmry ` , ` kmnmrl ` , ` kmnmihr ` , ` kmnmxr ` and ` kmnmrh ` ).  Runs
k46a.py and k46b.py, each writing its own .msrc (expanded and built part
by part); with --parts prints the parts."""

import subprocess
import sys
PARTS = ["k46a", "k46b"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    for g in PARTS:
        subprocess.check_call(["python3", g + ".py"])
