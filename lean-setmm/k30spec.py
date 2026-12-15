#!/usr/bin/env python3
"""Step 4b, the iota rules with recursive calls (k30): iterated lambdas
over two telescopes with agreeing domains (k30a), the values of the rule
definitions and the shape of the rule telescope (k30b), the coherent tree
of a constructor at a valuation of its binders (k30c), the recursor's
value at a tree (k30d), the value of a recursor application (k30e), a
valuation of the rule's binders taken apart (k30f), the recursor's
valuation at the constructor's tree (k30g), the W recursion at a tree
(k30h), the right side by induction along the fields (k30i), the
domains of twice lifted field types (k30j), the tests for an induction
hypothesis (k30k), the recursor's valuation past the indices (k30l), a
spine through two lifts (k30m), the read-back valuation of an induction
hypothesis's binders (k30n), an induction hypothesis's body at the
child (k30o), the branch read back from a tree (k30p), the value of an
induction hypothesis of the right side (k30q) and the state of the
induction hypotheses' valuation with k28n's facts before ` kvrbmin `
(k30r), the fields' valuation read back from a label and its children
(k30s), the rule's context with the constructor's tree (k30t), the
recursor's step at that tree (k30u), the left side with the recursor's
valuation at the tree (k30v), the rule at a valuation of its binders
(k30w), the rule at the tail ` R0 ` (k30x), the minor premises and the
recursor type closed (k30y) and the rule telescope, its type and its left
side closed (k30z).
Runs k30a.py - k30z.py; writes k30.msrc."""
import subprocess
GENS = ["k30a.py", "k30b.py", "k30c.py", "k30d.py", "k30e.py", "k30f.py", "k30g.py", "k30h.py", "k30i.py", "k30j.py", "k30k.py", "k30l.py", "k30m.py", "k30n.py", "k30o.py", "k30p.py", "k30q.py", "k30r.py", "k30s.py", "k30t.py", "k30u.py", "k30v.py", "k30w.py", "k30x.py", "k30y.py", "k30z.py"]
for g in GENS:
    subprocess.check_call(["python3", g])
out = "\n".join(open(f.replace(".py", ".msrc")).read() for f in GENS)
open("k30.msrc", "w").write(out)
