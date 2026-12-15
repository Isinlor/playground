#!/usr/bin/env python3
"""Step 4c, M5 (k47, first part): the value of a constructor of a mutual
block depends only on the values of the constants its type's binder domains
mention ( ` kmvcbnm ` , k32a's ` kvcbnm ` with ` KMvc ` 's body; the generic
lemmas ` kcunm2 ` , ` kxtnm2 ` , ` kseqomb ` of k32a are used as they are).
Writes k47a.msrc."""
import inspect
import kh
from kh import P
from k13b import D1, D2, D3
from k15b import R0
from k20a import NMS, AGR
import k32a
from k40a import MVC, MVCbody, MFC
from k41h import Pp, Fs, Cs

NJm = "( %s +o %s )" % (Pp, Fs("J"))
KMVCBNM_H = ((("D e. _V", "J e. _V", "T e. _V"), ("U e. %s" % D3, "V e. %s" % D3)),
             (("Y e. ~P _om", AGR("U", "V")), ("%s e. KEx" % Cs("J"), "%s e. _om" % NJm, k32a.KPS(Cs("J"), NJm)), NMS(Cs("J"), NJm)))
KMVCBNM_C = "%s = %s" % (MVC("D", "J", "T", "U"), MVC("D", "J", "T", "V"))


def gen_kmvcbnm():
    src = inspect.getsource(k32a.gen_kvcbnm)
    R = [("def gen_kvcbnm():", "def gen_kmvcbnm():", 1),
         ('p = P("kvcbnm", "The value of a constructor of a declaration with recursive fields', 'p = P("kmvcbnm", "The value of a constructor of a mutual block', 1),
         ('p.st("kvcbval", []', 'p.st("kmvcval", []', 1), ("KVCBNM_H", "KMVCBNM_H", 1), ("KVCBNM_C", "KMVCBNM_C", 1), ("    q = dpr(\"D\")\n", "", 1)]
    for old, new, n in R:
        assert src.count(old) == n, (old, src.count(old))
        src = src.replace(old, new)
    ns = dict(vars(k32a))
    ns.update(P=P, VCB=MVC, VCBbody=MVCbody, FCb=MFC, NJ_=NJm, Cs=Cs, KMVCBNM_H=KMVCBNM_H, KMVCBNM_C=KMVCBNM_C)
    exec(src, ns)
    ns["gen_kmvcbnm"]()


if __name__ == "__main__":
    gen_kmvcbnm()
    open("k47a.msrc", "w").write("\n".join(kh.L) + "\n")
