#!/usr/bin/env python3
"""Step 4a (k15, the model of a block, first part): the values of the type
former and of the constructors.  For a declaration ` D ` , a level valuation ` S ` , constant values
` T ` and a valuation ` Y ` of the former's binders (indices on top of the
parameters):

  ( KFs ` <. D , <. S , <. T , Y >. >. >. )
      the tagged constructor fields with indices matching ` Y ` :
      ` LamL j e. M ` of the tuples of field values of constructor ` j `
      over the parameters ` Y ` shifted by ` Q ` , ended by ` (/) ` when
      the constructor's index arguments evaluate to ` Y ` ;
  ( KVi ` <. D , T >. )
      at each level valuation, the iterated lambda over the former's
      ` P + Q ` binders of ` KFs ` (Type) or of its truth (Prop);
  ( KVc ` <. D , <. J , T >. >. )
      at each level valuation, the iterated lambda over the binders of
      constructor ` J ` of ` <. J , fields >. ` (Type) or of ` (/) ` (Prop).
Writes k15b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up, vexl
from k13c import opg, rewrite


def dpr(d):
    """projections of a declaration"""
    I = "( 1st ` ( 1st ` %s ) )" % d
    A = "( 2nd ` ( 1st ` %s ) )" % d
    Pp = "( 1st ` ( 1st ` ( 2nd ` %s ) ) )" % d
    Qq = "( 2nd ` ( 1st ` ( 2nd ` %s ) ) )" % d
    L = "( 1st ` ( 2nd ` ( 2nd ` %s ) ) )" % d
    CS = "( 2nd ` ( 2nd ` ( 2nd ` %s ) ) )" % d
    return dict(I=I, A=A, P=Pp, Q=Qq, L=L, CS=CS, M="dom %s" % CS,
                C=lambda j: "( 1st ` ( 2nd ` ( %s ` %s ) ) )" % (CS, j),
                f=lambda j: "( 2nd ` ( 2nd ` ( %s ` %s ) ) )" % (CS, j),
                c=lambda j: "( 1st ` ( %s ` %s ) )" % (CS, j),
                u="( 2nd ` ( ( KBd ` %s ) ` ( %s +o %s ) ) )" % (A, Pp, Qq))


R0 = "( _om X. { (/) } )"


def FSbody(d, S, T, Y):
    q = dpr(d)
    C, f = q["C"], q["f"]
    B = "( ( KBd ` %s ) ` ( %s +o %s ) )" % (C("o"), q["P"], f("o"))
    G = "( h e. %s |-> if ( A. i e. %s ( ( KI ` ( %s KAg i ) ) ` <. %s , <. h , %s >. >. ) = ( %s ` i ) , 1o , (/) ) )" % (D2, q["Q"], B, S, T, Y)
    PAR = "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (Y, q["Q"])
    return "LamL o e. %s ( ( KCu ` ( ( KBd ` %s ) ` %s ) ) ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (q["M"], C("o"), q["P"], f("o"), G, S, PAR, T)


def FS(d, S, T, Y):
    return "( KFs ` <. %s , <. %s , <. %s , %s >. >. >. )" % (d, S, T, Y)


def FIfun(d, s, T):
    q = dpr(d)
    return "( z e. %s |-> if ( ( ( KEv ` %s ) ` %s ) = (/) , if ( %s = (/) , (/) , 1o ) , %s ) )" % (D2, q["u"], s, FS(d, s, T, "z"), FS(d, s, T, "z"))


def VIbody(d, T):
    q = dpr(d)
    return "( s e. %s |-> ( ( KCu ` %s ) ` <. ( %s +o %s ) , <. %s , <. s , <. %s , %s >. >. >. >. ) )" % (D1, q["A"], q["P"], q["Q"], FIfun(d, "s", T), R0, T)


def VI(d, T):
    return "( KVi ` <. %s , %s >. )" % (d, T)


def FCfun(d, J, s):
    q = dpr(d)
    return "( z e. %s |-> if ( ( ( KEv ` %s ) ` %s ) = (/) , (/) , <. %s , ( z KTu %s ) >. ) )" % (D2, q["u"], s, J, q["f"](J))


def VCbody(d, J, T):
    q = dpr(d)
    return "( s e. %s |-> ( ( KCu ` %s ) ` <. ( %s +o %s ) , <. %s , <. s , <. %s , %s >. >. >. >. ) )" % (D1, q["C"](J), q["P"], q["f"](J), FCfun(d, J, "s"), R0, T)


def VC(d, J, T):
    return "( KVc ` <. %s , <. %s , %s >. >. )" % (d, J, T)


class TupleDef:
    def __init__(self, name, desc, cvars, body, dvars):
        self.name, self.desc, self.cvars, self.body, self.dvars = name, desc, cvars, body, dvars

    def tup(self, vs):
        t = vs[-1]
        for v in reversed(vs[:-1]):
            t = "<. %s , %s >." % (v, t)
        return t

    def projs(self, x):
        k = len(self.cvars)
        out, cur = [], x
        for i in range(k - 1):
            out.append("( 1st ` %s )" % cur)
            cur = "( 2nd ` %s )" % cur
        out.append(cur)
        return out

    def emit(self):
        n = self.name
        kh.L.extend(("""$c %s $.
$( Extend class notation with ` %s ` . $)
c%s $a class %s $.
${
  $d %s $.
  $( Define ` %s ` , %s $)
  df-%s $a |- %s = ( x e. _V |-> %s ) $.
$}
""" % (n, n, n.lower(), n, " ".join(sorted(set(self.dvars + ["x"]))), n, self.desc, n.lower(), n, self.body(*self.projs("x")))).split("\n"))
        p = P("%sval" % n.lower(), "The value of ` %s ` ." % n)
        cv = self.cvars
        X = self.tup(cv)
        hyps = ["%s e. _V" % v for v in cv]
        H_t = hyps[0] if len(hyps) == 1 else (tuple(hyps) if len(hyps) <= 3 else ((hyps[0], hyps[1]), tuple(hyps[2:]) if len(hyps[2:]) > 1 else hyps[2]))
        c = Ctx(p, H_t)
        bx = self.body(*self.projs("x"))
        bX = self.body(*self.projs(X))
        cg = p.st("!cong", [], "( x = %s -> %s = %s )" % (X, bx, bX))
        df = p.st("df-%s" % n.lower(), [], "%s = ( x e. _V |-> %s )" % (n, bx))
        e = p.st("fvmpt", [cg, df, self.ex(p, bX)], "( %s e. _V -> ( %s ` %s ) = %s )" % (X, n, X, bX))
        e2 = c.st("a1i", [p.st("ax-mp", [p.st("opex", [], "%s e. _V" % X), e], "( %s ` %s ) = %s" % (n, X, bX))], "( %s ` %s ) = %s" % (n, X, bX))
        rules = []
        tl = [self.tup(cv[i:]) for i in range(len(cv))]
        for i in range(len(cv) - 1):
            a, b = cv[i], tl[i + 1]
            la = c.get("%s e. _V" % a)
            lb = c.st("a1i", [p.st("opex", [], "%s e. _V" % b)], "%s e. _V" % b) if i + 1 < len(cv) - 1 else c.get("%s e. _V" % b)
            rules += [("( 2nd ` %s )" % tl[i], b, opg(p, c, 2, a, b, la, lb, "_V", "_V")), ("( 1st ` %s )" % tl[i], a, opg(p, c, 1, a, b, la, lb, "_V", "_V"))]
        cur, curt = rewrite(p, c, e2, "( %s ` %s )" % (n, X), bX, rules)
        assert curt == self.body(*cv), (curt, self.body(*cv))
        p.done()

    def ex(self, p, bX):
        return self.exf(p, bX)


def gen_defs():
    fs = TupleDef("KFs", "the constructor fields of an inductive declaration ` d ` with indices matching a valuation ` y ` , at levels ` s ` and constant values ` t ` , for ` x = <. d , <. s , <. t , y >. >. >. ` .",
                  ["D", "S", "T", "Y"], FSbody, ["h", "i", "o", "w"])
    fs.exf = lamlex
    fs.emit()
    vi = TupleDef("KVi", "the value of the type former of ` d ` at constant values ` t ` , for ` x = <. d , t >. ` .",
                  ["D", "T"], VIbody, ["s", "z"])
    vi.exf = lambda p, b: p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % b)
    vi.emit()
    vc = TupleDef("KVc", "the value of constructor ` j ` of ` d ` at constant values ` t ` , for ` x = <. d , <. j , t >. >. ` : the iterated lambda over the constructor's binders of the constructor's index paired with its fields (Type), or ` (/) ` (Prop).",
                  ["D", "J", "T"], VCbody, ["s", "z"])
    vc.exf = lambda p, b: p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % b)
    vc.emit()


def lamlex(p, b):
    """b = LamL j e. M X : a set (from df-laml: an indexed union of products of sets)"""
    assert b.startswith("LamL o e. ")
    rest = b[len("LamL o e. "):]
    # split M and body: M is 'dom ( ... )'
    toks = rest.split()
    assert toks[0] == "dom"
    depth, i = 0, 1
    while True:
        t = toks[i]
        if t == "(":
            depth += 1
        elif t == ")":
            depth -= 1
        i += 1
        if depth == 0:
            break
    M = " ".join(toks[:i])
    X = " ".join(toks[i:])
    d = p.st("df-laml", [], "%s = U_ o e. %s ( { o } X. %s )" % (b, M, X))
    dm = p.st("dmex", [p.st("fvex", [], "%s e. _V" % M[4:])], "%s e. _V" % M)
    xp = p.st("xpex", [p.st("snex", [], "{ o } e. _V"), p.st("fvex", [], "%s e. _V" % X)], "( { o } X. %s ) e. _V" % X)
    iu = p.st("iunex", [dm, xp], "U_ o e. %s ( { o } X. %s ) e. _V" % (M, X))
    return p.st("eqeltri", [d, iu], "%s e. _V" % b)


if __name__ == "__main__":
    gen_defs()
    open("k15b.msrc", "w").write("\n".join(kh.L) + "\n")
