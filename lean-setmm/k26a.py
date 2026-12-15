#!/usr/bin/env python3
"""Step 5 smoke tests for Step 4a: the printed definitions df-krt and df-krh
evaluated in Metamath on concrete declarations of Lean's export
(classical_em.ndjson), with the normal forms read back and compared with
the export's recursor type and rule right sides.

For each declaration NAME the file proves ksmkNAMEt: ( KRt ` DC ) = X and,
for each constructor index J, ksmkNAMEhJ: ( DC KRh J ) = X', where DC
encodes the declaration (names numbered in order of first occurrence: the
type former, its constructors, its recursor, then the other constants).

  python3 -I k26a.py [OUT.msrc [NAME...]]   generate the proofs
  python3 -I k26a.py --check lean.mm        read the proved statements back
                                            from lean.mm and compare them
                                            with the export"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)

from kh import P, L
from kpre import NUM
import ksmoke as S
import k12tpl as KT
import recgen as R
import gen4a as G4

EXPORT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "classical_em.ndjson")
TESTS = ["True", "Eq", "Or"]


def consts(e, out):
    t = e[0]
    if t == "c":
        if e[1] not in out:
            out.append(e[1])
    elif t in ("a", "l", "P"):
        consts(e[1], out)
        consts(e[2], out)
    return out


def decl(ex, name):
    """the declaration of inductive NAME as k12tpl.main builds it, with its
    name numbering and the expected recursor type and rule right sides"""
    N = ex.names
    for b in ex.blocks:
        t = b["types"][0]
        if N[t["name"]] == name:
            break
    else:
        raise KeyError(name)
    lps = [N[x] for x in t["levelParams"]]
    p, q = t["numParams"], t["numIndices"]
    sub = {u: ("p", kk) for kk, u in enumerate(lps)}
    A = G4.strip_ann(KT.zeta(R.e_inst_levels(ex.expr(t["type"]), sub)), p + q)
    cs = []
    for c in b["ctors"]:
        C = KT.zeta(R.e_inst_levels(ex.expr(c["type"]), sub))
        C = G4.repl_cod(C, p, G4.strip_ann(G4.body(C, p), c["numFields"]))
        cs.append((N[c["name"]], (C, c["numFields"])))
    rec = b["recs"][0]
    rlps = [N[x] for x in rec["levelParams"]]
    large = len(rlps) == len(lps) + 1
    D = ((name, A), ((p, q), (1 if large else 0, cs)))
    rname = N[rec["name"]]
    order = [name] + [c[0] for c in cs] + [rname]
    consts(A, order)
    for c in cs:
        consts(c[1][0], order)
    sig = {nm: k for k, nm in enumerate(order)}
    nl = {name: len(lps), rname: len(rlps)}
    for c in cs:
        nl[c[0]] = len(lps)

    def nlev(nm):
        return nl[nm] if nm in nl else len(ex.consts[nm]["lps"])
    ty = KT.zeta(R.lp_index(ex.expr(rec["type"]), rlps))
    rhs = [KT.zeta(R.lp_index(ex.expr(er["rhs"]), rlps)) for er in rec["rules"]]
    return D, sig, order, nlev, ty, rhs, rname


def check(X, unsig, nlev, want, what):
    got = S.read_expr(X, unsig, nlev)
    if got != want:
        raise SystemExit("smoke test %s: Metamath normal form differs from the export\n  got  %s\n  want %s" % (what, got, want))


def toksub(s, v, x):
    return " ".join(x if t == v else t for t in s.split())


def gen(name, ex):
    D, sig, unsig, nlev, ty, rhs, _ = decl(ex, name)
    DC = S.enc_decl(D, sig)
    tag = "ksmk" + name
    # recursor type
    th = tag + "th"
    p = P(th, "Evaluation of the recursor type ` KRt ` (df-krt) at the encoding of Lean's "
          "` %s ` (Step 5 smoke test, under a hypothesis naming the encoding)." % name,
          hyps=["%s.1 |- D = %s" % (th, DC)])
    ev = S.Ev(p, DC, th + ".1")
    RTD = S.pr(KT.RT, {"d": "D"})
    assert RTD == toksub(KT.RT.pr(), "d", "D")
    _, X, lab = ev.ev(KT.RT, {"d": ("D", DC, th + ".1")})
    check(X, unsig, nlev, ty, name + " type")
    h = p.st("!cong", [], "( d = D -> %s = %s )" % (KT.RT.pr(), RTD))
    df = p.st("df-krt", [], KT.DF_KRT)
    x = p.st("fvmpt", [h, df, ev.isset(RTD)], "( D e. _V -> ( KRt ` D ) = %s )" % RTD)
    de = p.st("eqeltri", [th + ".1", p.st("opex", [], "%s e. _V" % DC)], "D e. _V")
    a = p.st("ax-mp", [de, x], "( KRt ` D ) = %s" % RTD)
    p.st("eqtri", [a, lab], "( KRt ` D ) = %s" % X)
    p.done()
    p = P(tag + "t", "The recursor type ` KRt ` (df-krt) at the encoding of Lean's ` %s ` is the "
          "encoding of ` %s.rec `'s type in Lean's export (Step 5 smoke test)." % (name, name))
    e = p.st("eqid", [], "%s = %s" % (DC, DC))
    p.st(th, [e], "( KRt ` %s ) = %s" % (DC, X))
    p.done()
    # rule right sides
    for jj in range(len(rhs)):
        J = NUM(jj)
        th = "%sh%dh" % (tag, jj)
        p = P(th, "Evaluation of the recursor rule ` KRh ` (df-krh) at the encoding of Lean's "
              "` %s ` and constructor %d (Step 5 smoke test, under a hypothesis naming the "
              "encoding)." % (name, jj), hyps=["%s.1 |- D = %s" % (th, DC)])
        ev = S.Ev(p, DC, th + ".1")
        RH0 = KT.RH.pr()
        RH1 = toksub(RH0, "d", "D")
        RH2 = S.pr(KT.RH, {"d": "D", "j": J})
        assert RH2 == toksub(RH1, "j", J)
        _, X, lab = ev.ev(KT.RH, {"d": ("D", DC, th + ".1"), "j": (J, J, None)})
        check(X, unsig, nlev, rhs[jj], "%s rule %d" % (name, jj))
        h1 = p.st("!cong", [], "( d = D -> %s = %s )" % (RH0, RH1))
        h2 = p.st("!cong", [], "( j = %s -> %s = %s )" % (J, RH1, RH2))
        df = p.st("df-krh", [], KT.DF_KRH)
        x = p.st("ovmpo", [h1, h2, df, ev.isset(RH2)],
                 "( ( D e. _V /\\ %s e. _om ) -> ( D KRh %s ) = %s )" % (J, J, RH2))
        de = p.st("eqeltri", [th + ".1", p.st("opex", [], "%s e. _V" % DC)], "D e. _V")
        a = p.st("mp2an", [de, ev.nn(jj), x], "( D KRh %s ) = %s" % (J, RH2))
        p.st("eqtri", [a, lab], "( D KRh %s ) = %s" % (J, X))
        p.done()
        p = P("%sh%d" % (tag, jj), "The recursor rule ` KRh ` (df-krh) at the encoding of Lean's "
              "` %s ` and constructor %d is the encoding of the rule's right side in Lean's "
              "export (Step 5 smoke test)." % (name, jj))
        e = p.st("eqid", [], "%s = %s" % (DC, DC))
        p.st(th, [e], "( %s KRh %s ) = %s" % (DC, J, X))
        p.done()


def mm_statements(path, prefix="ksmk"):
    """label -> statement (after |-) of the $p statements in a Metamath file"""
    tk = open(path).read().split()
    out = {}
    for i in range(len(tk) - 2):
        if tk[i + 1] == "$p" and tk[i].startswith(prefix):
            assert tk[i + 2] == "|-", tk[i]
            j = tk.index("$=", i)
            out[tk[i]] = " ".join(tk[i + 3:j])
    return out


def check_stmt(sts, label, lhs, unsig, nlev, want):
    """the statement of label is  lhs = X  with X the encoding of want"""
    if label not in sts:
        raise SystemExit("smoke test %s missing" % label)
    st = sts[label]
    if not st.startswith(lhs + " = "):
        raise SystemExit("smoke test %s: unexpected left side" % label)
    check(st[len(lhs) + 3:], unsig, nlev, want, label)


def check_mm(path, names):
    """read the smoke tests back from a built lean.mm and compare with the export"""
    ex = R.Export(EXPORT)
    sts = mm_statements(path)
    n = 0
    for name in names:
        D, sig, unsig, nlev, ty, rhs, _ = decl(ex, name)
        DC = S.enc_decl(D, sig)
        check_stmt(sts, "ksmk%st" % name, "( KRt ` %s )" % DC, unsig, nlev, ty)
        n += 1
        for jj in range(len(rhs)):
            check_stmt(sts, "ksmk%sh%d" % (name, jj), "( %s KRh %s )" % (DC, NUM(jj)), unsig, nlev, rhs[jj])
            n += 1
    print("Step 4a smoke tests in %s: %d statements agree with %s" % (path, n, os.path.basename(EXPORT)))


def main(out, names):
    ex = R.Export(EXPORT)
    S.lemmas()
    for nm in names:
        gen(nm, ex)
    with open(out, "w") as f:
        f.write("\n".join(L) + "\n")


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "--check":
        check_mm(sys.argv[2], sys.argv[3:] or TESTS)
    else:
        main(sys.argv[1] if len(sys.argv) > 1 else "k26a.msrc", sys.argv[2:] or TESTS)
