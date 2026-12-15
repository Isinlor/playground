#!/usr/bin/env python3
"""Step 4d (k83, fourth part): kliftz, lifting by zero changes nothing:
` ( ( KLift ` A ) ` <. (/) , K >. ) = A ` for every expression ` A ` and cut
` K ` (induction on expressions: a bound variable ` i ` goes to
` if ( i e. K , i , ( (/) +o i ) ) = i ` ).  Writes k83d.msrc."""
import kh
from kh import P
from kind import Ctx, Ind, wrap, node, LIFT, BINDING, tstr
from k11a import BV, SO, CO, vex, LIFTEQ
from k13b import eq_sub
del kh.L[:]

KA = "(/) e. _om"
KLIFTZ_H = ("A e. KEx", "K e. _om")
KLIFTZ_C = "%s = A" % LIFT("A", "(/)", "K")


def gen_kliftz():
    p = P("kliftz", "Lifting an expression by zero, above any cut, gives the expression.")
    body = lambda w, v: "%s = %s" % (LIFT(w, "(/)", v["k"]), w)
    ind = Ind(p, KA, [("k", "_om")], body, ren={"k": "s"})
    out = {}
    # bvar
    base = "( %s /\\ i e. _om )" % KA
    c = Ctx(p, ((KA, "i e. _om"), "k e. _om"))
    z0 = c.get(KA)
    V = "if ( i e. k , i , ( (/) +o i ) )"
    e = p.st("kliftbp", [vex(p, "i")], "( ( (/) e. _om /\\ k e. _om ) -> %s = <. (/) , %s >. )" % (LIFT(BV, "(/)", "k"), V))
    e2 = c.st("syl2anc", [z0, c.get("k e. _om"), e], "%s = <. (/) , %s >." % (LIFT(BV, "(/)", "k"), V))
    a0 = c.st("syl", [c.get("i e. _om"), p.st("nna0r", [], "( i e. _om -> ( (/) +o i ) = i )")], "( (/) +o i ) = i")
    e3, V2 = eq_sub(p, c, a0, "( (/) +o i )", "i", "<. (/) , %s >." % V)
    assert V2 == "<. (/) , if ( i e. k , i , i ) >."
    e4 = c.st("a1i", [p.st("opeq2i", [p.st("ifid", [], "if ( i e. k , i , i ) = i")], "<. (/) , if ( i e. k , i , i ) >. = %s" % BV)], "<. (/) , if ( i e. k , i , i ) >. = %s" % BV)
    bv = c.st("eqtrd", [c.st("eqtrd", [e2, e3], "%s = %s" % (LIFT(BV, "(/)", "k"), V2)), e4], body(BV, {"k": "k"}))
    out["bv"] = ind.close_leaf(base, bv, BV)
    # sort, const
    for key, w, eqn, vs, srt in (("so", SO, "kliftsp", ["l"], "l e. %s" % kh.LV), ("co", CO, "kliftcp", ["c", "u"], ("c e. _om", "u e. %s" % kh.OMM))):
        b0 = "( %s /\\ %s )" % (KA, tstr(srt))
        c = Ctx(p, ((KA, srt), "k e. _om"))
        e = p.st(eqn, [vex(p, v) for v in vs], "( ( (/) e. _om /\\ k e. _om ) -> %s = %s )" % (LIFT(w, "(/)", "k"), w))
        out[key] = ind.close_leaf(b0, c.st("syl2anc", [c.get(KA), c.get("k e. _om"), e], body(w, {"k": "k"})), w)
    # binary
    labs = {}
    for op in ("app", "lam", "pi"):
        w = node(op, "a", "b")
        c = Ctx(p, ((KA, (("a e. KEx", ind.PH("a", True)), ("b e. KEx", ind.PH("b", True)))), "k e. _om"))
        kk = c.get("k e. _om")
        k2 = "suc k" if BINDING[op] else "k"
        kk2 = c.st("syl", [kk, p.st("peano2", [], "( k e. _om -> suc k e. _om )")], "suc k e. _om") if BINDING[op] else kk
        LA, LB = LIFT("a", "(/)", "k"), LIFT("b", "(/)", k2)
        W2 = node(op, LA, LB)
        e = p.st(LIFTEQ[op], [vex(p, "a"), vex(p, "b")], "( ( (/) e. _om /\\ k e. _om ) -> %s = %s )" % (LIFT(w, "(/)", "k"), W2))
        e2 = c.st("syl2anc", [c.get(KA), kk, e], "%s = %s" % (LIFT(w, "(/)", "k"), W2))
        iha = ind.ih(c.H, "a", {"k": "k"}, [kk])
        ihb = ind.ih(c.H, "b", {"k": k2}, [kk2])
        x1, W3 = eq_sub(p, c, iha, LA, "a", W2)
        x2, W4 = eq_sub(p, c, ihb, LB, "b", W3)
        assert W4 == w
        labs[op] = c.st("eqtrd", [c.st("eqtrd", [e2, x1], "%s = %s" % (LIFT(w, "(/)", "k"), W3)), x2], body(w, {"k": "k"}))
    b = ind.finish_bin(labs)
    R = ind.run(out["bv"], out["so"], out["co"], b)
    wrap(p, R, ind, "A", KLIFTZ_H, lambda c: c.st("a1i", [p.st("peano1", [], KA)], KA), {"k": "K"}, {"k": "K e. _om"})
    p.done()


if __name__ == "__main__":
    gen_kliftz()
    open("k83d.msrc", "w").write("\n".join(kh.L) + "\n")
