"""Shared helpers for the stage-E generators (k6*.py): proof-step emitter,
common terms, context accessors."""
import os
import sys

D1, D2, D3 = "( _om ^m _om )", "( LW ^m _om )", "( ( LW ^m ( _om ^m _om ) ) ^m _om )"
LV = "( KLv ` _om )"
OMM = "( ( KLv ` _om ) ^m _om )"
Z0 = "( _om X. { (/) } )"
L = []
# KHTRACE=path : every step's theorem , label and the generator lines that emitted it ( for repairing steps the build
# has to fix )
TRACE = open(os.environ["KHTRACE"], "a") if os.environ.get("KHTRACE") else None


class P:
    def __init__(self, name, desc, hyps=()):
        self.name = name
        self.lines = ["@thm " + name, "@desc " + desc] + ["@hyp " + h for h in hyps]
        self.n = 0
        self.stmt = {}

    def st(self, rule, refs, stmt, lab=None):
        # weakening a statement to itself ( adantr with the same antecedent ) is the statement's own step
        if rule == "adantr" and lab is None and self.stmt.get(refs[0]) == stmt:
            return refs[0]
        self.n += 1
        lab = lab or "s%d" % self.n
        self.lines.append("%s %s %s :: |- %s" % (lab, rule, " ".join(refs), stmt))
        self.stmt[lab] = stmt
        if TRACE is not None:
            fr, where = sys._getframe(1), []
            while fr is not None and len(where) < 4:
                where.append("%s:%d" % (os.path.basename(fr.f_code.co_filename), fr.f_lineno))
                fr = fr.f_back
            TRACE.write("%s %s %s %s\n" % (self.name, lab, rule, " ".join(where)))
        return lab

    def done(self):
        L.extend(self.lines + ["@end", ""])


def dom_set(p, A):
    """label of A e. _V for a map's domain : _om , LW , an operation value ( A F B ) or a function value ( F ` X )"""
    if A == "_om":
        return p.st("omex", [], "_om e. _V")
    if A == "LW":
        return p.st("lwex", [], "LW e. _V")
    t = A.split()
    assert t[0] == "(" and t[-1] == ")", A
    depth, ops = 0, []
    for i, x in enumerate(t[1:-1], 1):
        if x in ("(", "<.", "{"):
            depth += 1
        elif x in (")", ">.", "}"):
            depth -= 1
        elif depth == 0 and x in ("`", "^m", "X.", "+o", "u.", "i^i", "\\"):
            ops.append(x)
    assert len(ops) == 1, A
    return p.st("fvex" if ops[0] == "`" else "ovex", [], "%s e. _V" % A)


def setex(p, X):
    """label of X e. _V for a setvar , (/) , an ordered pair , a map , a function value or an operation value"""
    t = X.split()
    if len(t) == 1 and t[0][0].islower():
        return p.st("vex", [], "%s e. _V" % X)
    if X == "(/)":
        return p.st("0ex", [], "(/) e. _V")
    if t[0] == "<.":
        return p.st("opex", [], "%s e. _V" % X)
    if t[0] == "(" and len(t) > 3 and t[2] == "e." and "|->" in t:
        return mptex(p, X)
    return dom_set(p, X)


def mptex(p, F):
    """label of F e. _V for F = ( x e. A |-> B ) ( mptex at A's sethood )"""
    t = F.split()
    assert t[0] == "(" and t[2] == "e.", F
    depth = 0
    for i, x in enumerate(t[3:-1], 3):
        if x in ("(", "<.", "{"):
            depth += 1
        elif x in (")", ">.", "}"):
            depth -= 1
        elif depth == 0 and x == "|->":
            return p.st("mptex", [dom_set(p, " ".join(t[3:i]))], "%s e. _V" % F)
    raise AssertionError(F)


def IV(e, v):
    return "( ( KI ` %s ) ` %s )" % (e, v)


def VS(s, f, t):
    return "<. %s , <. %s , %s >. >." % (s, f, t)


class Cj:
    """a conjunction ( a /\\ b ) or ( a /\\ b /\\ c ), nested"""

    def __init__(self, *kids):
        assert len(kids) in (2, 3)
        self.kids = kids

    def __str__(self):
        return "( " + " /\\ ".join(str(k) for k in self.kids) + " )"


def proj(p, H, lab, node, path):
    """lab proves ( H -> node ); follow path of child indices"""
    for i in path:
        n = len(node.kids)
        rule = ("simpld", "simprd")[i] if n == 2 else ("simp1d", "simp2d", "simp3d")[i]
        node = node.kids[i]
        lab = p.st(rule, [lab], "( %s -> %s )" % (H, node))
    return lab


def ctx(items):
    """left-nested context string ( ( ( a /\\ b ) /\\ c ) /\\ d )"""
    s = str(items[0])
    for x in items[1:]:
        s = "( %s /\\ %s )" % (s, x)
    return s


def cget(p, items, k):
    """( ctx(items) -> items[k] )"""
    Lh = len(items)
    H = ctx(items)
    if Lh == 1:
        return p.st("id", [], "( %s -> %s )" % (H, items[0]))
    if k == Lh - 1:
        rule = "simpr"
    elif k == 0:
        rule = {2: "simpl", 3: "simpll", 4: "simplll"}.get(Lh, "simp-%dl" % (Lh - 1))
    else:
        d = Lh - 1 - k
        rule = {1: "simplr", 2: "simpllr"}.get(d, "simp-%dr" % (d + 1))
    return p.st(rule, [], "( %s -> %s )" % (H, items[k]))


def rsp_chain(p, H, lab, binders, body):
    """lab proves ( H -> A. x1 e. X1 ... A. xn e. Xn body ); binders = [(x, X, memlab)] with
    memlab proving ( H -> x e. X ).  Returns label of ( H -> body ) (same variable names)."""
    cur = lab
    for k, (x, X, mem) in enumerate(binders):
        rest = body
        for (x2, X2, _) in reversed(binders[k + 1:]):
            rest = "A. %s e. %s %s" % (x2, X2, rest)
        full = "A. %s e. %s %s" % (x, X, rest)
        r = p.st("rsp", [], "( %s -> ( %s e. %s -> %s ) )" % (full, x, X, rest))
        cur = p.st("sylc", [cur, mem, r], "( %s -> %s )" % (H, rest))
    return cur
