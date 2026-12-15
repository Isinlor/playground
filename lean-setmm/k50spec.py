#!/usr/bin/env python3
"""Step 4c, M5 (k50): the semantic leaves of the environment step for a
mutual block, second part (k35b, k35d, k35e for a mutual block): ` KMut `
is a model of the environment with the formers added and so is an
assignment that gives the formers values in their types ( ` kmutent ` ,
` kmutmod ` , ` kmuent ` , ` kmumod ` ); the universe bounds of the fields
( ` kmg4b ` ); the recursive fields' domains at ` KMut ` ( ` kmzrxk ` ,
` kmsrcp ` , ` kmsrc ` , ` kmspone ` , ` kmhr0 ` ).  Runs the parts, each
writing its own .msrc (expanded and built part by part); with --parts
prints the parts."""

import subprocess
import sys
PARTS = ["k50a", "k50b", "k50c"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    for g in PARTS:
        subprocess.check_call(["python3", g + ".py"])
