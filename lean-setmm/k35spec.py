#!/usr/bin/env python3
"""Step 4b, the environment step for declarations with recursive fields
(k35): discharging the semantic hypotheses, structural part (k35a: the
induction hypotheses, the minor premises and the recursor type are
expressions), the model ` KUt ` of the environment with the type former
added (k35b); the names of instantiated binder types, typing of index
arguments from derivable judgments, universe bounds from derivable sort
judgments, valuations through a replaced body (k35c); the universe bounds
of the fields at the constant values (k35d); the recursive fields' domains
at the constant values: the blanked valuations are reached through the
earlier fields, the domains contain ` (/) ` and are subsets of ` 1o `
(k35e); large elimination from a Prop with recursive fields: at most one
coherent tree per root index valuation (k35f).
Runs k35a.py ... k35f.py; writes k35.msrc."""
import subprocess
GENS = ["k35a.py", "k35b.py", "k35c.py", "k35d.py", "k35e.py", "k35f.py"]
for g in GENS:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f.replace(".py", ".msrc")).read() for f in GENS)
open("k35.msrc", "w").write(out)
