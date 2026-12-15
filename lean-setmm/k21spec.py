#!/usr/bin/env python3
"""Step 4a, discharging the semantic hypotheses (k21).  A typing judgment
derivable in an environment, in the context of the first binder domains
of an expression, holds in every model at every valuation reached through
those binders ( kderxt ); hence the typing of a constructor's index
arguments ( ktypx ) and the universe bounds of the fields ( kubs ) from
derivable judgments; the universe-level conditions
on the fields give the bound used by the model ( khle ); the semantic
hypotheses of kindex hold ( ksems ), so an environment with a model,
extended by an admissible non-recursive inductive declaration, has a
model ( kindexa ).  Runs k21a.py - k21c.py; writes k21.msrc."""
import subprocess
for g in ["k21a.py", "k21b.py", "k21c.py"]:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f).read() for f in ["k21a.msrc", "k21b.msrc", "k21c.msrc"])
open("k21.msrc", "w").write(out)
