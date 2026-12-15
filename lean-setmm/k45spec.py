#!/usr/bin/env python3
"""Step 4c, M5 (k45): the rule terms of a mutual block are closed and the
rules hold at every tail (k45a ` kmclrtg ` and ` kmclmt ` , k45b ` kmclih ` ,
` kmihs ` and ` kmclseq ` , k45c ` kmclmnr ` , k45d ` kmclrtr ` , k45e
` kmcltl ` , ` kmclry ` and ` kmclrl ` , k45f ` kmclihr ` , ` kmclxr ` ,
` kmclrh ` and ` kmiotrf ` ).  Runs k45a.py - k45f.py, each writing its own
.msrc (expanded and built part by part); with --parts prints the parts."""

import subprocess
import sys
PARTS = ["k45a", "k45b", "k45c", "k45d", "k45e", "k45f"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    for g in PARTS:
        subprocess.check_call(["python3", g + ".py"])
