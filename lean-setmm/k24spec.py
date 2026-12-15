#!/usr/bin/env python3
"""Step 4b, the model of the type former with recursive fields (k24):
definitions of the labels, branching, W-type of trees, coherent trees and
the values of the former and constructors (k24a); their basic facts and the
universe bounds of labels and branching sets (k24b); the W-type in a
universe (k24c); the typing of the former's value ( kvibtyp , k24d); the
closure of the coherent trees under the constructor ( kcocl , k24e); the
label of a constructor's fields ( kzrxt , k24f); the valuation of a label
( kvqeq , k24g); splitting a reached valuation ( kxtsplit , k24h); the label of a
constructor's tree ( klabcb , k24i); the value of a spine headed by the
former ( kspfi , k24j); a body replaced by itself ( krcself , k24k); branches
and their valuations ( kvyxt , k24l); field values and helpers ( kxtfld ,
kpvpos , k24m); the children of a constructor's tree ( kchcb , k24n); the
body of a constructor's value in ` LW ` and coherent trees built from
children ( kfcbfd , kcymk , k24o); constructor typing ( kvcbtyp , k24p).
Runs k24a.py - k24p.py; writes k24.msrc."""
import subprocess
fs = ["k24a", "k24b", "k24c", "k24d", "k24e", "k24f", "k24g", "k24h", "k24i", "k24j", "k24k", "k24l", "k24m", "k24n", "k24o", "k24p"]
for g in fs:
    subprocess.check_call(["python3", g + ".py"])
out = "\n".join(open(f + ".msrc").read() for f in fs)
open("k24.msrc", "w").write(out)
