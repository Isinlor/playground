#!/usr/bin/env python3
"""Step 4e (k57): the model of a structure's projection constants and
entries at the tail ` R0 ` : the elements of a structure's value (k57c),
the Prop case (k57d), the projections' bodies (k57e), the projections'
types (k57f-k57i), the spine lemmas for the eta entry (k57j-k57l), the eta
entry ( ` keeta ` , k57m) and the reduction entries ( ` kprred ` , k57n,
k57o); closedness and constants of the new types and entries (k57p-k57r);
the model of the extension ( ` kmods ` , k57s-k57u); the extension is an
environment with closed entries, in scope (k57v).  Runs the parts, each writing its own .msrc (expanded and built
part by part); with --parts prints the parts."""

import subprocess
import sys
PARTS = ["k57a", "k57b", "k57c", "k57d", "k57e", "k57f", "k57g", "k57h", "k57i", "k57j", "k57k", "k57l", "k57m", "k57n", "k57o",
         "k57p", "k57q", "k57r", "k57s", "k57t", "k57u", "k57v"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    for g in PARTS:
        subprocess.check_call(["python3", g + ".py"])
