#!/usr/bin/env python3
"""Step 4c, M5 (k49): the per-constructor semantic leaves of the environment
step for a mutual block, first part (k34d, k34e for a mutual block): the
non-recursive field domains ( ` kmsnr ` ), the recursive positions are
fields ( ` kmrpss ` ), the recursive fields at a valuation and its blanking
( ` kmrecz ` ), the result type's index arguments ( ` kmsrx ` ).  Runs the
parts, each writing its own .msrc (expanded and built part by part); with
--parts prints the parts."""

import subprocess
import sys
PARTS = ["k49a", "k49b"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    for g in PARTS:
        subprocess.check_call(["python3", g + ".py"])
