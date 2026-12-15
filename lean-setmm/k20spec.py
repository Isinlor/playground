#!/usr/bin/env python3
"""Step 4a, the model of an environment extended by a declaration (k20).
The values of the constructors and the recursor depend only on the
constants their binder domains mention (k20a); a model stays a model under
an assignment agreeing on the declared names, and adding entries that hold
keeps a model (k20b); an assignment giving the type former, constructors
and recursor their values is a model of the environment with the
declaration's constants and iota rules, under the semantic hypotheses
(k20c); such an assignment exists when the names are fresh and distinct,
and the constructors' types mention only declared names (k20d); so the
extended environment has a model and is scoped (k20e).  Runs k20a.py -
k20e.py; writes k20.msrc."""
import subprocess
for g in ["k20a.py", "k20b.py", "k20c.py", "k20d.py", "k20e.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k20a.msrc", "k20b.msrc", "k20c.msrc", "k20d.msrc", "k20e.msrc"])
open("k20.msrc", "w").write(out)
