#!/usr/bin/env python3
"""Step 4c, M5-M6 (k52): the environments with mutual blocks (k37 for a
mutual block): an environment extended by a mutual block with closed types
is an environment with closed entries ( ` kmextevr ` , ` kclecbq ` ,
` kmextclr ` , k52a); the expression facts that follow from the other
conditions ( ` kmmkj ` , ` kmmkall ` , ` kmrtgx ` , ` kmperex ` , k52b, from
k35a); the admissibility conditions ` ADMM ` , the step ` kmenvestep ` , the
environments ` KEnvE ` ( ` df-kenve ` ) and their consistency
( ` kenvess ` , ` kenveind ` , ` kenvecons ` , ` kenvde ` , ` kenveadd ` ,
` kenveaddr ` , ` kenveadda ` , k52c).  Runs the parts, each writing its own
.msrc (expanded and built part by part); with --parts prints the parts."""

import subprocess
import sys
PARTS = ["k52a", "k52b", "k52c"]
if "--parts" in sys.argv:
    print(" ".join(PARTS))
else:
    for g in PARTS:
        subprocess.check_call(["python3", g + ".py"])
