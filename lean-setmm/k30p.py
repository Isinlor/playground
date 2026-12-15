#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), sixteenth part:
` kihbr ` : a valuation ` Q ` reached through the binders of the minor
premise's induction hypothesis of recursive field ` K ` gives a branch
` <. K , ( Q KTu NY ) >. ` of the label.  The proof is the first part of
k28k's ` kihq ` (the read-back valuation of the field's domain, ` kchild `
at it, and the tuple of ` Q ` ), stopped at the branch.  Used to take the
right side's induction hypothesis body to the child at that branch.
Writes k30p.msrc."""
import inspect
import kh
from kh import P
import k28k

KIHBR_C = "<. K , ( Q KTu %s ) >. e. %s" % (k28k.NYKK, k28k.BRX)


def _src():
    src = inspect.getsource(k28k.gen_kihq)
    src = src.replace("def gen_kihq():", "def gen_kihbr():", 1)
    a = src[src.index('    p = P("kihq",'):src.index("\n    c = Ctx(p, KIHQ_H)")]
    src = src.replace(a, '    p = P("kihbr", "A valuation reached through the binders of the minor premise\'s induction hypothesis of a recursive field gives a branch of the label with its tuple.")', 1)
    cut = '    gbq = c.st("imaeq2d", '
    assert cut in src
    i = src.index(cut)
    src = src[:i] + '''    c.st("eqeltrd", [c.st("opeq2d", [tue], "%s = %s" % (BQ, BBm)), bb], KIHBR_C)
    p.done()
'''
    return src


def gen_kihbr():
    ns = dict(vars(k28k))
    ns.update(KIHBR_C=KIHBR_C, P=P)
    exec(_src(), ns)
    ns["gen_kihbr"]()


if __name__ == "__main__":
    gen_kihbr()
    open("k30p.msrc", "w").write("\n".join(kh.L) + "\n")
