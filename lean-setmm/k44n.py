#!/usr/bin/env python3
"""Step 4c, M5 (k44, fourteenth part): ` kmihbr ` (k30p's ` kihbr ` for a
mutual block): a valuation ` Q ` reached through the binders of the minor
premise's induction hypothesis of recursive field ` K ` gives a branch
` <. K , ( Q KTu NY ) >. ` of the label.  The proof is the first part of
k42j's ` kmihq ` , stopped at the branch.  Writes k44n.msrc."""
import inspect
import kh
from kh import P
import k42j

KIHBR_C = "<. K , ( Q KTu %s ) >. e. %s" % (k42j.NYKK, k42j.BRX)


def _src():
    src = inspect.getsource(k42j.gen_kmihq)
    src = src.replace("def gen_kmihq():", "def gen_kmihbr():", 1)
    a = src[src.index('    p = P("kmihq",'):src.index("\n    c = Ctx(p, KIHQ_H)")]
    src = src.replace(a, '    p = P("kmihbr", "A valuation reached through the binders of the minor premise\'s induction hypothesis of a recursive field of a '
                      'constructor of a mutual block gives a branch of the label with its tuple.")', 1)
    cut = '    gbq = c.st("imaeq2d", '
    assert src.count(cut) == 1
    i = src.index(cut)
    src = src[:i] + '''    c.st("eqeltrd", [c.st("opeq2d", [tue], "%s = %s" % (BQ, BBm)), bb], KIHBR_C)
    p.done()
'''
    return src


def gen_kmihbr():
    ns = dict(vars(k42j))
    ns.update(KIHBR_C=KIHBR_C, P=P)
    exec(_src(), ns)
    ns["gen_kmihbr"]()


if __name__ == "__main__":
    gen_kmihbr()
    open("k44n.msrc", "w").write("\n".join(kh.L) + "\n")
