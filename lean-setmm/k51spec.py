#!/usr/bin/env python3
"""Step 4c, M5 (k51): the environment step for a mutual block under the
admissibility conditions (k36 for a mutual block): the level leaves
( ` kmls0s ` , ` kmls0 ` , ` kmvty ` ), the per-constructor leaves
( ` kmlsja ` - ` kmlsjall ` ), the per-former leaves ( ` kmlsua ` -
` kmlsus ` ), the semantic hypothesis ( ` kmlsx ` ) and ` kmindexar ` .
Runs the parts, each writing its own .msrc (expanded and built part by
part); with --parts prints the parts."""

import subprocess
import sys
PARTS = ["k51a", "k51b", "k51c"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    for g in PARTS:
        subprocess.check_call(["python3", g + ".py"])
