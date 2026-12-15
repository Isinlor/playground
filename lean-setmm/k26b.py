#!/usr/bin/env python3
"""Step 5 smoke tests for Step 4b: the printed definitions df-krtr and
df-krhr (recursors with recursive fields) evaluated in Metamath on concrete
declarations of Lean's export (rec_small.ndjson), with the normal forms read
back and compared with the export's recursor type and rule right sides.

For each declaration NAME the file proves ksmkNAMErt: ( KRtr ` DC ) = X and,
for each constructor index J, ksmkNAMErhJ: ( ( R KRhr DC ) ` J ) = X', where
DC encodes the declaration and R numbers the recursor's name.

  python3 -I k26b.py [OUT.msrc [NAME...]]   generate the proofs
  python3 -I k26b.py --check lean.mm        compare the proved statements
                                            in lean.mm with the export"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

from kh import P, L
from kpre import NUM
import ksmoke as S
import k23tpl as KR
import recgen as R
from k26a import decl, check, toksub, mm_statements, check_stmt

EXPORT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "rec_small.ndjson")
TESTS = ["Nat", "List", "Acc"]


def gen(name, ex):
    D, sig, unsig, nlev, ty, rhs, rname = decl(ex, name)
    DC = S.enc_decl(D, sig)
    RN = NUM(sig[rname])
    tag = "ksmk" + name.replace(".", "")
    th = tag + "rth"
    p = P(th, "Evaluation of the recursor type ` KRtr ` (df-krtr) at the encoding of Lean's "
          "` %s ` (Step 5 smoke test, under a hypothesis naming the encoding)." % name,
          hyps=["%s.1 |- D = %s" % (th, DC)])
    ev = S.Ev(p, DC, th + ".1")
    RTD = S.pr(KR.RTR, {"d": "D"})
    assert RTD == toksub(KR.RTR.pr(), "d", "D")
    _, X, lab = ev.ev(KR.RTR, {"d": ("D", DC, th + ".1")})
    check(X, unsig, nlev, ty, name + " type")
    h = p.st("!cong", [], "( d = D -> %s = %s )" % (KR.RTR.pr(), RTD))
    df = p.st("df-krtr", [], KR.DF_KRTR)
    x = p.st("fvmpt", [h, df, ev.isset(RTD)], "( D e. _V -> ( KRtr ` D ) = %s )" % RTD)
    de = p.st("eqeltri", [th + ".1", p.st("opex", [], "%s e. _V" % DC)], "D e. _V")
    a = p.st("ax-mp", [de, x], "( KRtr ` D ) = %s" % RTD)
    p.st("eqtri", [a, lab], "( KRtr ` D ) = %s" % X)
    p.done()
    p = P(tag + "rt", "The recursor type ` KRtr ` (df-krtr) at the encoding of Lean's ` %s ` is "
          "the encoding of ` %s.rec `'s type in Lean's export (Step 5 smoke test)." % (name, name))
    e = p.st("eqid", [], "%s = %s" % (DC, DC))
    p.st(th, [e], "( KRtr ` %s ) = %s" % (DC, X))
    p.done()
    M0 = "( j e. _om |-> %s )" % KR.RHR.pr()
    M1 = toksub(M0, "r", RN)
    M2 = toksub(M1, "d", "D")
    for jj in range(len(rhs)):
        J = NUM(jj)
        th = "%srh%dh" % (tag, jj)
        p = P(th, "Evaluation of the recursor rule ` KRhr ` (df-krhr) at the encoding of Lean's "
              "` %s ` and constructor %d (Step 5 smoke test, under a hypothesis naming the "
              "encoding)." % (name, jj), hyps=["%s.1 |- D = %s" % (th, DC)])
        ev = S.Ev(p, DC, th + ".1")
        B2 = S.pr(KR.RHR, {"d": "D", "j": J, "r": RN})
        env = {"d": ("D", DC, th + ".1"), "j": (J, J, None), "r": (RN, RN, None)}
        _, X, lab = ev.ev(KR.RHR, env)
        check(X, unsig, nlev, rhs[jj], "%s rule %d" % (name, jj))
        h1 = p.st("!cong", [], "( r = %s -> %s = %s )" % (RN, M0, M1))
        h2 = p.st("!cong", [], "( d = D -> %s = %s )" % (M1, M2))
        df = p.st("df-krhr", [], KR.DF_KRHR)
        om = p.st("omex", [], "_om e. _V")
        x = p.st("ovmpo", [h1, h2, df, p.st("mptex", [om], "%s e. _V" % M2)],
                 "( ( %s e. _V /\\ D e. _V ) -> ( %s KRhr D ) = %s )" % (RN, RN, M2))
        de = p.st("eqeltri", [th + ".1", p.st("opex", [], "%s e. _V" % DC)], "D e. _V")
        a = p.st("mp2an", [ev.isset(RN), de, x], "( %s KRhr D ) = %s" % (RN, M2))
        a = p.st("fveq1i", [a], "( ( %s KRhr D ) ` %s ) = ( %s ` %s )" % (RN, J, M2, J))
        body = M2[len("( j e. _om |-> "):-2]
        assert toksub(body, "j", J) == B2
        hj = p.st("!cong", [], "( j = %s -> %s = %s )" % (J, body, B2))
        f = p.st("fvmpt", [hj, p.st("eqid", [], "%s = %s" % (M2, M2)), ev.isset(B2)],
                 "( %s e. _om -> ( %s ` %s ) = %s )" % (J, M2, J, B2))
        f = p.st("ax-mp", [ev.nn(jj), f], "( %s ` %s ) = %s" % (M2, J, B2))
        a = p.st("eqtri", [a, f], "( ( %s KRhr D ) ` %s ) = %s" % (RN, J, B2))
        p.st("eqtri", [a, lab], "( ( %s KRhr D ) ` %s ) = %s" % (RN, J, X))
        p.done()
        p = P("%srh%d" % (tag, jj), "The recursor rule ` KRhr ` (df-krhr) at the encoding of Lean's "
              "` %s ` and constructor %d is the encoding of the rule's right side in Lean's "
              "export (Step 5 smoke test)." % (name, jj))
        e = p.st("eqid", [], "%s = %s" % (DC, DC))
        p.st(th, [e], "( ( %s KRhr %s ) ` %s ) = %s" % (RN, DC, J, X))
        p.done()


def check_mm(path, names):
    """read the smoke tests back from a built lean.mm and compare with the export"""
    ex = R.Export(EXPORT)
    sts = mm_statements(path)
    n = 0
    for name in names:
        D, sig, unsig, nlev, ty, rhs, rname = decl(ex, name)
        DC = S.enc_decl(D, sig)
        RN = NUM(sig[rname])
        tag = "ksmk" + name.replace(".", "")
        check_stmt(sts, tag + "rt", "( KRtr ` %s )" % DC, unsig, nlev, ty)
        n += 1
        for jj in range(len(rhs)):
            check_stmt(sts, "%srh%d" % (tag, jj), "( ( %s KRhr %s ) ` %s )" % (RN, DC, NUM(jj)), unsig, nlev, rhs[jj])
            n += 1
    print("Step 4b smoke tests in %s: %d statements agree with %s" % (path, n, os.path.basename(EXPORT)))


def main(out, names):
    ex = R.Export(EXPORT)
    for nm in names:
        gen(nm, ex)
    with open(out, "w") as f:
        f.write("\n".join(L) + "\n")


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "--check":
        check_mm(sys.argv[2], sys.argv[3:] or TESTS)
    else:
        main(sys.argv[1] if len(sys.argv) > 1 else "k26b.msrc", sys.argv[2:] or TESTS)
